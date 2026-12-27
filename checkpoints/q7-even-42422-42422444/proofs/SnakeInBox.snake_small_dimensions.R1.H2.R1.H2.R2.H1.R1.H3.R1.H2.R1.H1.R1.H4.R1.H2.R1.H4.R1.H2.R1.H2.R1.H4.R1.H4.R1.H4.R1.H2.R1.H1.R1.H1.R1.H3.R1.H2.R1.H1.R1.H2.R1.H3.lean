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
private def s38970 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3473729) (lf 1071946878649925654) (lf 1138821)) (node (lf 1384489) (lf 9298140884738121613342) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 1157552656979132428) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 909801896485994504) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112710479093899) (lf 3539313) (lf 1107970178647638042) (lf 112710479093899)) (node (lf 11879702673) (lf 7600878309163263246382) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 141300800765974) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 8781388846397831544844) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99516339658901) (lf 8043483061248158040088) (lf 134148203626534) (lf 99516339658901)) (node (lf 16711622825) (lf 9371900852629469298742) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 137449758998566) (lf 8120901705) (lf 8120901705)) (node (lf 68727731871803) (lf 7231862345302922264590) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 9371765730346996776988) (lf 9224416987425234813010) (lf 1286173)) (node (lf 1548473) (lf 9372081013107238862932) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 6051171642093026263048) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 8559982885914686996500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188425) (lf 3195211) (lf 127550328553494) (lf 188425)) (node (lf 828759099802157192) (lf 8043591156435308150824) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12249052440094493409292) (lf 88520215904270) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15369609389) (lf 9076707886164538376200) (lf 15369609389) (lf 15369609389))) (node (node (lf 25840603766799) (lf 3187075) (lf 9002920919765170602010) (lf 25840603766799)) (node (lf 64324987412517) (lf 9150539919346505515054) (lf 64324987412517) (lf 64324987412517)) (node (lf 981902380739747986) (lf 738678859909857306) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298276040563618513108) (lf 1098955282677383180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 30238650343447) (lf 9371765728147973521432) (lf 1044950569250865190) (lf 30238650343447)) (node (lf 8389107771) (lf 9150485882748046737466) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 1157540566109143108) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052860663513274) (lf 1125977980355788814) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 6936696433977169445004) (lf 8043744272225569259548) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178126521466949) (lf 141296773898254) (lf 178126521466949) (lf 178126521466949)) (node (lf 778329) (lf 7231790284410349322248) (lf 778329) (lf 778329)) (node (lf 3424537) (lf 882786895388786708) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110510650499205) (lf 3391829) (lf 1107996566926999574) (lf 110510650499205)) (node (lf 1351112876781576204) (lf 9371846801737359360040) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 61028197556239) (lf 1157560353694859278) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 6051171644292049518604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361898509) (lf 7822104113566684741648) (lf 1044925280483065892) (lf 44531361898509)) (node (lf 1098979476296204436) (lf 9371765743541136310324) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134705007206611) (lf 1157559254988521498) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775538391) (lf 666610813532012558) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 119307280490633) (lf 7379409283991684235292) (lf 1071964470836232242) (lf 119307280490633)) (node (lf 16980091037) (lf 9372062984415078187066) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356763) (lf 1157552661676752978) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445872513900345000124) (lf 9002920913168100835342) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550765582) (lf 6862972508620426952734) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1753288) (lf 1157515273314795528) (lf 1753288) (lf 1753288)) (node (lf 1810593) (lf 1071931485487022088) (lf 1810593) (lf 1810593)) (node (lf 3178789) (lf 7748515297854340235284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10403045515) (lf 3228003) (lf 738675003834531866) (lf 10403045515)) (node (lf 11879702671) (lf 9372062974519473537064) (lf 11879702671) (lf 11879702671)) (node (lf 5436465225) (lf 1071945231933227028) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 882782497342144524) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14161240211) (lf 7527091316375616405520) (lf 8781559996377811468324) (lf 14161240211)) (node (lf 16510337207) (lf 9298239976024551850036) (lf 16510337207) (lf 16510337207)) (node (lf 1761367) (lf 1157559255659610148) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 1044913185855029262) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407194837147) (lf 6862963500321660567580) (lf 9002956971651933814852) (lf 120407194837147)) (node (lf 12819226783) (lf 9372081008709192351820) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 1126035157578367094) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 693635708220522516) (lf 2105599) (lf 2105599))) (node (node (lf 1315079681447624741) (lf 7822257243650597011486) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14564270217) (lf 1157562552315494408) (lf 14564270217) (lf 14564270217)) (node (lf 1876133) (lf 7231862342004387381256) (lf 1876133) (lf 1876133)) (node (lf 3522861) (lf 84664945688598) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 9463472261) (lf 3178821) (lf 3355754518) (lf 9463472261)) (node (lf 57727112241189) (lf 9372080983420424912926) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593524939) (lf 1157560353560641548) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117020815994978472) (lf 1125974681821003784) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 112711552868493) (lf 3342709) (lf 945840589646479386) (lf 112711552868493)) (node (lf 16174686381) (lf 9150404811357684154414) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 141302814277654) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768852) (lf 882782497342275596) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 117110136316053) (lf 7822131139562495524888) (lf 945863679390810150) (lf 117110136316053)) (node (lf 67624193450035) (lf 8855419040162426601526) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384969) (lf 111061479538738) (lf 14564384969) (lf 14564384969)) (node (lf 67627146502203) (lf 8781388847497343172622) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 33537051025421) (lf 7822257242551085383708) (lf 9224471030620763357266) (lf 33537051025421)) (node (lf 1515697) (lf 9150666044325327929434) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 7453124191697502322696) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 9224065672569438814228) (lf 3408145) (lf 3408145)))) (node (node (node (lf 319511) (lf 3342667) (lf 137447141163030) (lf 319511)) (node (lf 1044936280432255112) (lf 7896026211044618059816) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 13758980293) (lf 909805195020738574) (lf 13758980293) (lf 13758980293)) (node (lf 131956697825452) (lf 9076743914961557405704) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 5301854223) (lf 3342715) (lf 9224317877447106904090) (lf 5301854223)) (node (lf 64324987297813) (lf 9371909855430677545006) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 141297579343898) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 8781532961585907662860) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691241495) (lf 8855419023669752184856) (lf 1126015363751493670) (lf 3691241495)) (node (lf 4094009373) (lf 8043708259921224646714) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 1098986072023400516) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 1071934784022134798) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 9371927859933582409756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377215173) (lf 134151224172660) (lf 125908377215173) (lf 125908377215173)) (node (lf 729169) (lf 8781316786604770230280) (lf 729169) (lf 729169)) (node (lf 3244315) (lf 1071938082556919828) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110511187435657) (lf 3391835) (lf 1098993765584617494) (lf 110511187435657)) (node (lf 1450157) (lf 9371873823335123632168) (lf 1450157) (lf 1450157)) (node (lf 14027448523) (lf 141297176461332) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 9076437672385918910476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82208726765350394861289480) (lf 7822122127965194256400) (lf 1125990074983694372) (lf 82208726765350394861289480)) (node (lf 65424767508531) (lf 9150485879449511854132) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319253) (lf 1157562553523453978) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775308983) (lf 8559955861018387841038) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454280) (lf 7895918118056491204636) (lf 1126010965704917042) (lf 972878685320454280)) (node (lf 8523341883) (lf 8855419050058031251528) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 1157560358258262098) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634747966) (lf 8781596013080202592270) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8191210140627843104910) (lf 6862999530218191224862) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57730333745221) (lf 909815644542287880) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105553) (lf 6051225685288554807304) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 8560199058696801173524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624369291) (lf 3178857) (lf 7748371185964799000602) (lf 13624369291)) (node (lf 16040452239) (lf 9150404810258172526636) (lf 16040452239) (lf 16040452239)) (node (lf 7583965261) (lf 1157562553120800788) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 1107962482066112524) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46731190542357) (lf 8043618164838932889616) (lf 8560235096289913225252) (lf 46731190542357)) (node (lf 3825639449) (lf 9372080995515052818484) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856315822102) (lf 10804936742) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 136905775456473) (lf 1125977980355657742) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407060603019) (lf 8043564128240474112028) (lf 9003083072441500418116) (lf 120407060603019)) (node (lf 516145) (lf 9150666037728258162766) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 630578716099051528) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 882786895388655636) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 9150422816960100646942) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 1157506477490077708) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 9002749773083725561864) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 945840589646282774) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 10000375941) (lf 3293509) (lf 127550328455190) (lf 10000375941)) (node (lf 89464347826477860678582280) (lf 7600842277067709333544) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119860593516682) (lf 88520215674894) (lf 119860593516682) (lf 119860593516682)) (node (lf 8255266891) (lf 8781532959386884407304) (lf 8255266891) (lf 8255266891))) (node (node (lf 6346382602072256233604) (lf 3277175) (lf 1125984577425653786) (lf 6346382602072256233604)) (node (lf 1378133375436881971) (lf 8855337970971087274030) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953392339) (lf 134149076582422) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 1071933684510408716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 9297915701458217795608) (lf 1107993268392067110) (lf 117110136283269)) (node (lf 12685107355) (lf 9150666024534118629430) (lf 12685107355) (lf 12685107355)) (node (lf 16711885013) (lf 141302814277682) (lf 16711885013) (lf 16711885013)) (node (lf 13946306040904549089338) (lf 78068681326606) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 85837127663781805736280084) (lf 9297996768450533867548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 9372063002007264231514) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 9002650693891923230728) (lf 14967070927) (lf 14967070927)) (node (lf 3522833) (lf 7453223277486374420500) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4899086345) (lf 3359055) (lf 1071964470836232214) (lf 4899086345)) (node (lf 12550774923) (lf 9371765736944066543656) (lf 12550774923) (lf 12550774923)) (node (lf 14027432133) (lf 945844441963970574) (lf 14027432133) (lf 14027432133)) (node (lf 69826572574827) (lf 9003083039456151584776) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113811198828687) (lf 3441021) (lf 9224443978236673507354) (lf 113811198828687)) (node (lf 134702591025317) (lf 9150666020136072118318) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 1157536165243994138) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511223) (lf 8781596011980690964492) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256777044239291973655) (lf 9298275989428408090648) (lf 1126027458379579430) (lf 10256777044239291973655)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 945866983227408458) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 7748515294555805351950) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870927) (lf 9372062967922403770396) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026937276964864197) (lf 725157614459142152) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 106390194915959185433296928) (lf 693629111150755848) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391773) (lf 882786895388885012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900803498022609028) (lf 3408225) (lf 1099005860212703254) (lf 900803498022609028)) (node (lf 12684992653) (lf 8855419032465845207080) (lf 12684992653) (lf 12684992653)) (node (lf 14966972619) (lf 141297176592404) (lf 14966972619) (lf 14966972619)) (node (lf 139654084813006) (lf 666609714020384780) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 79724190736521) (lf 8043492064049366286352) (lf 7453367401470543560740) (lf 79724190736521)) (node (lf 65424633258023) (lf 9371873829932193398836) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 1157532867380150308) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050661371822294) (lf 9224038647673139658766) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50029859676187) (lf 9297870667660967264284) (lf 1099005860212703282) (lf 50029859676187)) (node (lf 8523341871) (lf 9372026963314640552008) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 1157559260223012968) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099733975230) (lf 9003056021156922195982) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270365) (lf 6863008537417445982238) (lf 270365) (lf 270365)) (node (lf 99135754527527676485861384) (lf 1157552656710696968) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990885) (lf 7748326140072920563720) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 9224281845351552991252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42333143965709) (lf 3244399) (lf 9224110711864247484442) (lf 42333143965709)) (node (lf 3288703017) (lf 8855419034664868462636) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 2550407190) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 693631311784656908) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039680132481045) (lf 9371927853336512643088) (lf 9003083054849314373668) (lf 1243039680132481045)) (node (lf 8120639513) (lf 8855337975369133785142) (lf 8120639513) (lf 8120639513)) (node (lf 16577650899) (lf 111061479538726) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302006923448) (lf 7453178238191565750286) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120409073901723) (lf 9297969746852769595420) (lf 8560235117180634153034) (lf 120409073901723)) (node (lf 1056825) (lf 9372081009808703979598) (lf 1056825) (lf 1056825)) (node (lf 14832804045) (lf 7453115184498247565320) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 1071938082556788756) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682631073957) (lf 8043699237328807100446) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1663051) (lf 1157509776025010188) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 909801896485896200) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359035) (lf 1107970178647539734) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 13221666949) (lf 3457353) (lf 137447141064726) (lf 13221666949)) (node (lf 101716168319113) (lf 6715425583125804515368) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 738678859104550926) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517037) (lf 7748542312855034740744) (lf 16980517037) (lf 16980517037))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 9002893898167406329882) (lf 7527046286980775231620)) (node (lf 1482805) (lf 8855364992568851546158) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 135248588226582) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 882782497342373900) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7822230218758660702340) (lf 7896017195049270280216) (lf 1071967769371164710) (lf 7822230218758660702340)) (node (lf 1126004373065261210) (lf 9372062982216054931510) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 141303753916466) (lf 1794139) (lf 1794139)) (node (lf 140204578857147) (lf 1044913185855160334) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 121506572230805) (lf 8043699236229295472668) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459212463857270853) (lf 9372081028500401651824) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 5682263782215928414216) (lf 17114587351) (lf 17114587351)) (node (lf 3326229) (lf 9002749779680795328532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852274697) (lf 3227987) (lf 945866977925742614) (lf 40133852274697)) (node (lf 11678351498) (lf 9150422822457658785832) (lf 11678351498) (lf 11678351498)) (node (lf 13758931085) (lf 1071945231530573838) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574767) (lf 9224479997138087886856) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837191354318991) (lf 3359103) (lf 90163309232164) (lf 927837191354318991)) (node (lf 134702322458773) (lf 7822239241346715402292) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 1157552657918656538) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684415537923153974) (lf 9076870017950147264524) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 84628054252200188107210772) (lf 6420178592157042720796) (lf 1108019656671526950) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 9150666026733141884986) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 1157555959674814538) (lf 122610245066955) (lf 122610245066955)) (node (lf 16980599005) (lf 9224254820455253835790) (lf 16980599005) (lf 16980599005))) (node (node (lf 52228882882575) (lf 9150341752166807830558) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026937276964839556) (lf 141296371154952) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1826977) (lf 882780298318888968) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 1071938082557018132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597722763) (lf 3514795) (lf 1126030756914511894) (lf 9597722763)) (node (lf 12684992677) (lf 9150666016837537234984) (lf 12684992677) (lf 12684992677)) (node (lf 16040845519) (lf 1157536164841340948) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 693631310174011404) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850312) (lf 9371702673355143708688) (lf 9002893903664964468772) (lf 7674638256168252850312)) (node (lf 135252682408119) (lf 9371900851529957670964) (lf 135252682408119) (lf 135252682408119)) (node (lf 9003002018649834406036) (lf 1157540563961659428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050111280234678) (lf 78068681195534) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1270064576834273307) (lf 8043537106642709839900) (lf 8781560013969997512772) (lf 1270064576834273307)) (node (lf 12819325087) (lf 8043708269816829296716) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 1157560360137310318) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 9224443971639603740686) (lf 1056895) (lf 1056895))) (node (node (lf 1319069) (lf 9371765731446508404766) (lf 1319069) (lf 1319069)) (node (lf 13490495625) (lf 1157559253780561928) (lf 13490495625) (lf 13490495625)) (node (lf 15638241477) (lf 9076491713382424199176) (lf 15638241477) (lf 15638241477)) (node (lf 3522857) (lf 9003083046053221351444) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1207006484530167821) (lf 3441009) (lf 945840589646381082) (lf 1207006484530167821)) (node (lf 7583703081) (lf 9298276000423524368428) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 10804936726) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 738667307253137420) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235091) (lf 5829873772398985314328) (lf 111055640870950) (lf 117108257235091)) (node (lf 12416622761) (lf 9150512902146787754038) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 141302814277670) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 9076491716680959082510) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618172539944263826) (lf 8043600157037493141532) (lf 9224317903835385970762) (lf 8043618172539944263826)) (node (lf 1564857) (lf 9298239993616737894484) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 9076428662987640897544) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 6051225691885624573972) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 8043735266125826129950) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486237360290627659) (lf 141296639721484) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 128108474212521) (lf 1098953083654029320) (lf 128108474212521) (lf 128108474212521)) (node (lf 3350935) (lf 882795691481792534) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1204357) (lf 3506497) (lf 1098968476816801814) (lf 1204357)) (node (lf 26940786663461) (lf 9371927861033094037534) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455051) (lf 1157555955514064908) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621449416) (lf 945830694041829384) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 112711552835723) (lf 3178869) (lf 1125984577425555482) (lf 112711552835723)) (node (lf 16174686383) (lf 7822239238048180518958) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 115459526115350) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 9002749775282748817420) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117108525703317) (lf 6641539518842936737816) (lf 135247849472038) (lf 117108525703317)) (node (lf 16711622809) (lf 8855401025763917086774) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 141304022384678) (lf 5973286937) (lf 5973286937)) (node (lf 69827243630683) (lf 7453223274187839537166) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 15944730714125) (lf 7379535384781250838556) (lf 9003083080138081812562) (lf 15944730714125)) (node (lf 1548465) (lf 9150666042126304673878) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 639585916427550728) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 8781343814799604269076) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319497) (lf 3244363) (lf 130849266090006) (lf 319497)) (node (lf 1044936280432255140) (lf 9150395800859894513704) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114912724082885) (lf 141296774037518) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980222125) (lf 9224281838754483224584) (lf 16980222125) (lf 16980222125))) (node (node (lf 43432789811215) (lf 3219847) (lf 9224281848650087874586) (lf 43432789811215)) (node (lf 64324987412501) (lf 9298113871936450363438) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089988771796639890) (lf 1157515274522755098) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040563618513076) (lf 1107962482066341900) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47830836387863) (lf 8043618169236979400728) (lf 1071972167417741350) (lf 47830836387863)) (node (lf 4094074925) (lf 9298059835337991585850) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 1157552660737228868) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052860663316666) (lf 882783596854001678) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8117288054694580748428) (lf 8855419025868775440412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747322053) (lf 88521021857818) (lf 117111747322053) (lf 117111747322053)) (node (lf 778321) (lf 7453151213295266594824) (lf 778321) (lf 778321)) (node (lf 3473689) (lf 909808493555662868) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187370117) (lf 3424597) (lf 1126010965704917014) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 9150503887250951602216) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61029271330831) (lf 1125988427059118094) (lf 61029271330831) (lf 61029271330831)) (node (lf 13503584177088541573166) (lf 639588115450806284) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 26939175837705) (lf 5829873768000938803216) (lf 1071946878649942052) (lf 26939175837705)) (node (lf 1098981675319459988) (lf 7822257255745224917044) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 121510330785941) (lf 1107974029354909722) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775538359) (lf 7231790287708884205582) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 119309428007049) (lf 7526983236581629083676) (lf 1098986069003108402) (lf 119309428007049)) (node (lf 4228341815) (lf 9372080998813587701818) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 1157555960211685458) (lf 138003407855819) (lf 138003407855819)) (node (lf 2089087) (lf 9076707889463073259534) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076303) (lf 7600842271570151194654) (lf 122606218076303) (lf 122606218076303)) (node (lf 1753294) (lf 88519813152776) (lf 1753294) (lf 1753294)) (node (lf 1777873) (lf 1098953083653898248) (lf 1777873) (lf 1777873)) (node (lf 3195173) (lf 8781532965983954173972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171595) (lf 3260771) (lf 738675004639838234) (lf 1171595)) (node (lf 16040468655) (lf 9372080988917983051816) (lf 16040468655) (lf 16040468655)) (node (lf 7583965263) (lf 1157555956050935828) (lf 7583965263) (lf 7583965263)) (node (lf 16175194345) (lf 945832893064855564) (lf 16175194345) (lf 16175194345))) (node (node (lf 115459056894099) (lf 8043600150440423374864) (lf 9002920925262728740900) (lf 115459056894099)) (node (lf 3825655833) (lf 9372026952319524274228) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907539) (lf 1157560355171254308) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445145505848) (lf 1071934784021905422) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102814874558611) (lf 8043555121041219354652) (lf 9076743947946906239044) (lf 102814874558611)) (node (lf 17114325167) (lf 9150539936938691559502) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 1157562559697469558) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 738671705165316116) (lf 2105597) (lf 2105597))) (node (node (lf 160531650773029) (lf 7896044219945569435678) (lf 160531650773029) (lf 160531650773029)) (node (lf 15638012041) (lf 725157614727577612) (lf 15638012041) (lf 15638012041)) (node (lf 16443547845) (lf 7453223270889304653832) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 84665750994966) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 10000343173) (lf 3195205) (lf 107756703236118) (lf 10000343173)) (node (lf 57727112241161) (lf 8043555127638289121320) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300426) (lf 1125988426924900364) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1117024664621220008) (lf 7453367386077380771848) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 95118293049477) (lf 3162487) (lf 1044919782925025306) (lf 95118293049477)) (node (lf 11879653521) (lf 9297978763947629002798) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 130852689133590) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407239156768820) (lf 909804095509151756) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 99516339626117) (lf 8043492068447412797464) (lf 1044942872669356070) (lf 99516339626117)) (node (lf 67624193450011) (lf 9150566945342316298294) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 141300800766002) (lf 16711885015) (lf 16711885015)) (node (lf 13946306041455445884986) (lf 9002749776382260445198) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 51129237069837) (lf 8043618171436002656284) (lf 9076897093423981297774) (lf 51129237069837)) (node (lf 1515681) (lf 9298239996915272777818) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 7748272096877392019464) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 738671705299648532) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3391821) (lf 909834881834975254) (lf 1122313)) (node (lf 8560118009301034107016) (lf 8043600163634562908200) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 112713566560397) (lf 909815644944941070) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554572898476) (lf 9224317867551502254088) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113809185431691) (lf 3375485) (lf 9003056027753991962650) (lf 113809185431691)) (node (lf 93091568025198314593337364) (lf 8855419035764380090414) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 882794047985975322) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040562678857908) (lf 7748542315054057996300) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838725143) (lf 9150566928849641881624) (lf 1071984262045827110) (lf 5838725143)) (node (lf 8389107757) (lf 8043735281518988918842) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 1157559257807093828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084829) (lf 1098956382189010958) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 17044242358287) (lf 9298239962830412316700) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111478853765) (lf 137449759055994) (lf 117111478853765) (lf 117111478853765)) (node (lf 1056857) (lf 9002677715489687502856) (lf 1056857) (lf 1056857)) (node (lf 3277083) (lf 1098959680723795988) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261177481) (lf 3162463) (lf 1108000964973576214) (lf 110512261177481)) (node (lf 12684992677) (lf 8855392010868080934952) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300559) (lf 738678859507204116) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 666609712141336588) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907429036952849072140) (lf 8043483056850111528976) (lf 882795691481907236) (lf 82209907429036952849072140)) (node (lf 34638307680295) (lf 7822338320538517733428) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771141) (lf 141298250334244) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421719) (lf 8781316789903305113614) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7969822190145161560200) (lf 8043492070646436053020) (lf 1071972167417741362) (lf 7969822190145161560200)) (node (lf 4228309023) (lf 9298140907827865796680) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675210) (lf 1126015366369067090) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634616894) (lf 9002956941965119864846) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581619609742) (lf 7822230222052832739358) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259970569) (lf 1157536164036034568) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 693629111956094984) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 8781559987581718446100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1663115) (lf 3211625) (lf 8560027925209495666714) (lf 1663115)) (node (lf 1071961176731410574) (lf 9371765739143089799212) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448785) (lf 88521021014038) (lf 5436448785) (lf 5436448785)) (node (lf 16175145169) (lf 1125976880844029964) (lf 16175145169) (lf 16175145169))) (node (node (lf 46732801155093) (lf 8043681215233716191248) (lf 8781596025174830497828) (lf 46732801155093)) (node (lf 8120639541) (lf 8043618185729653817398) (lf 8120639541) (lf 8120639541)) (node (lf 14564384979) (lf 17247387686) (lf 14564384979) (lf 14564384979)) (node (lf 136905641238745) (lf 6051225688587089690638) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073885339) (lf 6862999529118679597084) (lf 9076870048736472842308) (lf 120409073885339)) (node (lf 499769) (lf 9298239990318203011150) (lf 499769) (lf 499769)) (node (lf 14832853197) (lf 5682227753418909384712) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 909808493555531796) (lf 3219847) (lf 3219847))) (node (node (lf 99517145063557) (lf 9297996769550045495326) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035209) (lf 88520081457164) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 9224110701968642834440) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 1044919782924828694) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 11074117765) (lf 3342661) (lf 130849265991702) (lf 11074117765)) (node (lf 89464347826477860678565896) (lf 8855220874082240544808) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 141296773808142) (lf 1679437) (lf 1679437)) (node (lf 16980517093) (lf 9002893888271801679880) (lf 16980517093) (lf 16980517093))) (node (node (lf 7526974222789667537028) (lf 3309943) (lf 7748515301152875118618) (lf 7526974222789667537028)) (node (lf 168228903354419) (lf 9150485876150976970798) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605092925651) (lf 141303619682326) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576181) (lf 1098955282677284876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6641530511650192507012) (lf 6715425574329711493144) (lf 1126007667169984550) (lf 6641530511650192507012)) (node (lf 16845873339) (lf 9298239977124063477814) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 130852689133618) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140467) (lf 882783596853903374) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 85837127663781805736280076) (lf 9371783744745506291740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 9372081016405773746266) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 9076437670186895654920) (lf 17114587355) (lf 17114587355)) (node (lf 3178773) (lf 7748371182666264117268) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4899151881) (lf 3457359) (lf 1098986069003108374) (lf 4899151881)) (node (lf 12550791307) (lf 7379535391378320605224) (lf 12550791307) (lf 12550791307)) (node (lf 114912724033677) (lf 1157540562485264398) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 9076870015751124008968) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 783713206245908618) (lf 3473789) (lf 9076897047244492931098) (lf 783713206245908618)) (node (lf 134702591025301) (lf 9298239972726016966702) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 945844442769276954) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 9076743917160580661260) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 9372080980121890029592) (lf 1099009158747635750) (lf 1253401)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 1157540566511796298) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227422780) (lf 8560172033800502018062) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52228882915343) (lf 9372080982320913285148) (lf 52228882915343) (lf 52228882915343)) (node (lf 954875284611965060) (lf 1157503178686709768) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1827037) (lf 738665108095549448) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 909808493555761172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294115631236) (lf 3440993) (lf 1108013059601661974) (lf 900812294115631236)) (node (lf 1548461) (lf 9150566937645734903848) (lf 1548461) (lf 1548461)) (node (lf 16040714443) (lf 141297176690708) (lf 16040714443) (lf 16040714443)) (node (lf 139654084812974) (lf 7453151215494289850380) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 114910844559497) (lf 6641584550441164013584) (lf 7748515306650433257508) (lf 114910844559497)) (node (lf 65424633258007) (lf 8043735278220454035508) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 909817295487451172) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050661371822262) (lf 693632409685639182) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 50031738724379) (lf 9371657643955939688476) (lf 1099009158747635762) (lf 50031738724379)) (node (lf 8523341855) (lf 9298276015816687157320) (lf 8523341855) (lf 8523341855)) (node (lf 9224362949183415074970) (lf 1157560359734657128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099197104318) (lf 9224416950041839468558) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270361) (lf 7527091324072197799966) (lf 270361) (lf 270361)) (node (lf 14027399365) (lf 1071945231127920648) (lf 14027399365) (lf 14027399365)) (node (lf 1982692) (lf 8559982879317617229832) (lf 1982692) (lf 1982692)) (node (lf 3424553) (lf 8781596016378737475604) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42334217707533) (lf 3285391) (lf 84665751093274) (lf 42334217707533)) (node (lf 3288702993) (lf 9150566939844758159404) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 10804838422) (lf 14027448525) (lf 14027448525)) (node (lf 16846332147) (lf 8559982881516640485388) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243039680132513813) (lf 9372026932528314974224) (lf 9224443983734231646244) (lf 1243039680132513813)) (node (lf 12416639157) (lf 9150485880549023481910) (lf 12416639157) (lf 12416639157)) (node (lf 16577716439) (lf 141300800765990) (lf 16577716439) (lf 16577716439)) (node (lf 9445854496202495295672) (lf 7748326143371455447054) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073868947) (lf 9371756723147742019612) (lf 8781596046065551425610) (lf 120409073868947)) (node (lf 1056817) (lf 8855419056655101018196) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 7748263089678137262088) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 1098959680723664916) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284316102788) (lf 8043708244528061857822) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 50033081294923) (lf 738678858970333196) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098088) (lf 945830694041731080) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391803) (lf 1125984577425457174) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 13221798021) (lf 3490121) (lf 107756703334422) (lf 13221798021)) (node (lf 128105521160357) (lf 7379508369780556333096) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 1157515273717448718) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174915757) (lf 8560199052099731406856) (lf 16174915757) (lf 16174915757))) (node (node (lf 7527046286980976582788) (lf 3473785) (lf 9076680874462378754074) (lf 7527046286980976582788)) (node (lf 31339638579237) (lf 9150512897748741242926) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953375891) (lf 141303753916438) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641074869) (lf 945832893065084940) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7822230220957683957892) (lf 9297969744653746339864) (lf 1098989367538040870) (lf 7822230220957683957892)) (node (lf 4094124085) (lf 9372080996614564446262) (lf 4094124085) (lf 4094124085)) (node (lf 51133398278219) (lf 141304022384690) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578660539) (lf 1071934784022036494) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 121506572230797) (lf 8043708243428550230044) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463857270853) (lf 9372081032898448162936) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 6051198663690790535176) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 9076536755975767752724) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134926016521) (lf 3277139) (lf 1044946171204288534) (lf 40134926016521)) (node (lf 12483657866) (lf 9297996775047603634216) (lf 12483657866) (lf 12483657866)) (node (lf 8117504253868195217548) (lf 1157555955648282638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 5460875833932270125068) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927837191354310794) (lf 3383707) (lf 882795691481808932) (lf 927837191354310794)) (node (lf 846777897163456660) (lf 7896026217641687826484) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 102762974726248130400518164) (lf 1071945232335880218) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684412239320891446) (lf 666610811652964366) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 84628054252200188107210760) (lf 6641539521041959993372) (lf 1126034055449444390) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 9298239979323086733370) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 1157559258209747018) (lf 138003676356819) (lf 138003676356819)) (node (lf 16980598973) (lf 7748542316153569624078) (lf 16980598973) (lf 16980598973))) (node (node (lf 86440483642843358226989070) (lf 6715389548831227346974) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 14430101705) (lf 725164211529007112) (lf 14430101705) (lf 14430101705)) (node (lf 1810649) (lf 909801896485765128) (lf 1810649) (lf 1810649)) (node (lf 3440927) (lf 1098959680723894292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10403029131) (lf 3539297) (lf 1108019656671526934) (lf 10403029131)) (node (lf 11611185293) (lf 9298239969427482083368) (lf 11611185293) (lf 11611185293)) (node (lf 14966972559) (lf 945844442366623764) (lf 14966972559) (lf 14966972559)) (node (lf 62129856913457) (lf 738667307118805004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7674638256168252833928) (lf 7822230214356251344912) (lf 9076680879959936892964) (lf 7674638256168252833928)) (node (lf 135252682408119) (lf 8855419039062914973748) (lf 135252682408119) (lf 135252682408119)) (node (lf 9002984002601856041108) (lf 1157552658589745188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 882783596853772302) (lf 2039929) (lf 2039929))) (node (node (lf 1270064576834289691) (lf 9297915703657241051164) (lf 9002920942854914785348) (lf 1270064576834289691)) (node (lf 17114325179) (lf 9371900864724097204300) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 1157562559160598638) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 9076897040647423164430) (lf 1056893) (lf 1056893))) (node (node (lf 1319065) (lf 7379535385880762466334) (lf 1319065) (lf 1319065)) (node (lf 15638077641) (lf 1107974028146950152) (lf 15638077641) (lf 15638077641)) (node (lf 15638241445) (lf 9224065665972369047560) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 9224443974938138624020) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95117487743115) (lf 3457393) (lf 1044919782924927002) (lf 95117487743115)) (node (lf 7583703057) (lf 9372080991117006307372) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 17247387670) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 738667308058443788) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516339626131) (lf 6198808653873847435288) (lf 115454224252966) (lf 99516339626131)) (node (lf 12416622745) (lf 8043735279319965663286) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 141303216980006) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 9224065669270903930894) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043618172539944263818) (lf 8855256896282189807644) (lf 9224416983027188301898) (lf 8043618172539944263818)) (node (lf 1564849) (lf 9372026969911710318676) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 9224002615577585745928) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 693635709025861652) (lf 3514795) (lf 3514795))) (node (node (lf 3154452519) (lf 8043744273325080887326) (lf 3154452519) (lf 3154452519)) (node (lf 1486246156383649867) (lf 141296639819788) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136905372803273) (lf 1107960283042988040) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 909817289648668694) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1204363) (lf 3522881) (lf 1107975676205760534) (lf 1204363)) (node (lf 31338833174565) (lf 9372026940224896368670) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410282221707) (lf 1098966829160628236) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621449384) (lf 1071931485487251464) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 95117487743109) (lf 3277173) (lf 882790193923768346) (lf 95117487743109)) (node (lf 11879686313) (lf 7896026214343152943150) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 141301337702422) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 9224110704167666089996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516071190661) (lf 6862900447727854010392) (lf 137447141163046) (lf 99516071190661)) (node (lf 1531963) (lf 9150548930943806783542) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 107762944606258) (lf 8120901657) (lf 8120901657)) (node (lf 69827243630651) (lf 7748371179367729233934) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 33537051025429) (lf 7527109337371195686940) (lf 9076870056433054236754) (lf 33537051025429)) (node (lf 1548449) (lf 9372026971011221946454) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 639585917232857096) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 9002704743684521541652) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188431) (lf 3260747) (lf 134148203626518) (lf 188431)) (node (lf 1044931881915941000) (lf 9297969753449839362088) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027432139) (lf 882794047180668942) (lf 14027432139) (lf 14027432139)) (node (lf 138554573095116) (lf 8781596009781667708936) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 43433863553039) (lf 3244411) (lf 8781596019677272358938) (lf 43433863553039)) (node (lf 33538661720085) (lf 9371900848231422787630) (lf 33538661720085) (lf 33538661720085)) (node (lf 1089990970819895442) (lf 88521021112346) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298276040563618382004) (lf 1125976880844259340) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3691192343) (lf 7822338305145354944536) (lf 1098993765584617510) (lf 3691192343)) (node (lf 4094074909) (lf 9371846811632964010042) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 1071964474259128388) (lf 50033349713947) (lf 50033349713947)) (node (lf 1135045111048782010) (lf 945833992576712718) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8117414157133615939732) (lf 9150566931048665137180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840344261) (lf 141302814277665) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 7748299118475156291592) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 945837291111497748) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261111941) (lf 3539285) (lf 1044950569250865174) (lf 110512261111941)) (node (lf 11879686309) (lf 9298077839840896450600) (lf 11879686309) (lf 11879686309)) (node (lf 12322848423588720623630) (lf 1157562552718147598) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13503521126143666798638) (lf 639588116256112652) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 44531361882121) (lf 6715317483540607893520) (lf 1098968476816818212) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 8043618184630142189620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 1157560354500165658) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672215) (lf 7453151216593801478158) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972865490711117960) (lf 7600770212876601507868) (lf 945866977925742642) (lf 972865490711117960)) (node (lf 4228341807) (lf 8855392028460266979400) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 1098993768604794962) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243729007) (lf 9224281842053018107918) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 999887088878043278) (lf 8043564129339985739806) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1646665) (lf 141296371286024) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 1107960283042856968) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 9224254823753788719124) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624270987) (lf 3309923) (lf 7231862351899992031258) (lf 13624270987)) (node (lf 12819226767) (lf 6863008545114027376684) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 1157559254585868308) (lf 5436465169) (lf 5436465169)) (node (lf 16175194321) (lf 1044912086343401484) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 9150404794865009737744) (lf 9076707901557701165092) (lf 1220629)) (node (lf 8120639543) (lf 9298276004821570879540) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 1125990077601628196) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 1098956382188781582) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120407060603027) (lf 9297933718055750565916) (lf 9224317900536851087428) (lf 120407060603027)) (node (lf 516157) (lf 9298140911126400680014) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 5239505895649074839560) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 81366410772500) (lf 2105593) (lf 2105593))) (node (node (lf 160532187643941) (lf 8043618172535514284062) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107132035269) (lf 1157503178955145228) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 7748371176069194350600) (lf 16443547813) (lf 16443547813)) (node (lf 3195187) (lf 882790193923571734) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 11074084997) (lf 3227973) (lf 111055640772630) (lf 11074084997)) (node (lf 57727649128485) (lf 9297933724652820332584) (lf 57727649128485) (lf 57727649128485)) (node (lf 113263389532298) (lf 1157562552583929868) (lf 113263389532298) (lf 113263389532298)) (node (lf 8255299691) (lf 7748515291257270468616) (lf 8255299691) (lf 8255299691))) (node (node (lf 112711552835717) (lf 3211639) (lf 1071941381091901466) (lf 112711552835717)) (node (lf 16174686377) (lf 9371765740242601426990) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 141303216979990) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675405039931916340) (lf 945832893064986636) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 117108525670533) (lf 6641584554839210524696) (lf 1071964470836232230) (lf 117108525670533)) (node (lf 67623924949019) (lf 9298140897932261146678) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 115459526115378) (lf 14564384921) (lf 14564384921)) (node (lf 13946306041455445753914) (lf 9076536752677232869390) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 85835946946058649289785356) (lf 8855274910680699322396) (lf 9224471046013926146158) (lf 85835946946058649289785356)) (node (lf 2105529) (lf 9372026973210245202010) (lf 2105529) (lf 2105529)) (node (lf 105785658223678075989245982) (lf 8559928836122088685576) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457297) (lf 738671706104954900) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677860873) (lf 3457357) (lf 945863679390810134) (lf 1677860873)) (node (lf 12550791341) (lf 8855256902879259574312) (lf 12550791341) (lf 12550791341)) (node (lf 14832738507) (lf 909805198712061966) (lf 14832738507) (lf 14832738507)) (node (lf 138553767592108) (lf 8781695088973470040072) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 96217938927759) (lf 3391869) (lf 9003083049351756234778) (lf 96217938927759)) (node (lf 93091568025198314593222676) (lf 9150566940944269787182) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995625029) (lf 1157532866709061658) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 8560199054298754662412) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 9298239960631389061144) (lf 1099005860212703270) (lf 47832447049751)) (node (lf 8389107741) (lf 9150539925943575281722) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 1157560357318737988) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 1125977980355887118) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 34636696870935) (lf 9372026939125384740892) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747289221) (lf 725156514947497992) (lf 117111747289221) (lf 117111747289221)) (node (lf 1056849) (lf 9076464691784659927048) (lf 1056849) (lf 1056849)) (node (lf 3293467) (lf 1107966880112754708) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 1126015363751493654) (lf 110512261243017)) (node (lf 11611185293) (lf 9150539916047970631720) (lf 11611185293) (lf 11611185293)) (node (lf 16040730831) (lf 1157515274120101908) (lf 16040730831) (lf 16040730831)) (node (lf 132507191861423) (lf 6051198665889813790732) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907429036952849072136) (lf 6715326490739862650896) (lf 945846087204618276) (lf 82209907429036952849072136)) (node (lf 65425170161715) (lf 9371864822732938641460) (lf 65425170161715) (lf 65425170161715)) (node (lf 119311307415701) (lf 141298250432548) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805995245751) (lf 9002677718788222386190) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 8855148809891132719132) (lf 1098993765584617522) (lf 1269787)) (node (lf 8523341879) (lf 9371927884122838220872) (lf 8523341879) (lf 8523341879)) (node (lf 8191345281055680184474) (lf 1157562557281550418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186097745982) (lf 9076743918260092289038) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1318945) (lf 7896017198347805163550) (lf 1318945) (lf 1318945)) (node (lf 12101532535098593321028) (lf 945844441561317384) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9445732885817342951584) (lf 693629112761401352) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 9002920916466635718676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155085) (lf 3309929) (lf 8781388854094412939290) (lf 1155085)) (node (lf 3288719377) (lf 8043618180232095678508) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 90170758299670) (lf 7583965257) (lf 7583965257)) (node (lf 16175145137) (lf 6051225687487578062860) (lf 16175145137) (lf 16175145137))) (node (node (lf 46732801187861) (lf 8043708236831480463376) (lf 9002956954059747770404) (lf 46732801187861)) (node (lf 3825541145) (lf 9297996782744185028662) (lf 3825541145) (lf 3825541145)) (node (lf 16577667287) (lf 107762944606246) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812360920) (lf 693632410490978318) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102815008776339) (lf 7822230220953321111580) (lf 9224444001326417690692) (lf 102815008776339)) (node (lf 499761) (lf 9372026966613175435342) (lf 499761) (lf 499761)) (node (lf 16980353243) (lf 630578717172793352) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 945837291111366676) (lf 3252619) (lf 3252619))) (node (node (lf 125906229502117) (lf 9371783745845017919518) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906121) (lf 141296639590412) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 74770146443272) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 1071941381091704854) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 13221601413) (lf 3408201) (lf 134148203528214) (lf 13221601413)) (node (lf 97318121808009) (lf 9150368779262130241576) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921925) (lf 725164211931660302) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112365) (lf 9076680864566774104072) (lf 16175112365) (lf 16175112365))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 8560172040397571784730) (lf 7527046280383705464964)) (node (lf 168229171789875) (lf 9298059828740921819182) (lf 168229171789875) (lf 168229171789875)) (node (lf 118211795902611) (lf 135247849332758) (lf 118211795902611) (lf 118211795902611)) (node (lf 134706483601589) (lf 1107962482066243596) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7822122132367603810436) (lf 6862999526919656341528) (lf 945866977925742630) (lf 7822122132367603810436)) (node (lf 16845889723) (lf 9372026953419035902006) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 141303216980018) (lf 16711885001) (lf 16711885001)) (node (lf 139105067229371) (lf 909805195020779534) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 85837127663781805736230924) (lf 8043681221830785957916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 9298276037806919712880) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 9224011622776840503304) (lf 14967070879) (lf 14967070879)) (node (lf 3277077) (lf 8560027921910960783380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899282953) (lf 3162451) (lf 1107993268392067094) (lf 4899282953)) (node (lf 102266259734666) (lf 8043618178033072422952) (lf 102266259734666) (lf 102266259734666)) (node (lf 14027432077) (lf 1044923633766301710) (lf 14027432077) (lf 14027432077)) (node (lf 62129856929839) (lf 9224443968341068857352) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 927828394321764490) (lf 3506557) (lf 9224470999834437779482) (lf 927828394321764490)) (node (lf 103915996881045) (lf 9298276001523035996206) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045637) (lf 1157540563290570778) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975031351) (lf 9224317869750525509644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13745439023113) (lf 6198817663272125448220) (lf 1108016358136594470) (lf 13745439023113)) (node (lf 16980091067) (lf 9298140900131284402234) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 1044946175029739594) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498824769596) (lf 9002893891570336563214) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52231030431771) (lf 6862945487022662680606) (lf 52231030431771) (lf 52231030431771)) (node (lf 1026932878649892996) (lf 1157506477221642248) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1827025) (lf 74769341005832) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 945837291111596052) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900812294652502148) (lf 3473761) (lf 1099009158747635734) (lf 900812294652502148)) (node (lf 1417357) (lf 9298140890235679752232) (lf 1417357) (lf 1417357)) (node (lf 13893197967) (lf 882794047583322132) (lf 13893197967) (lf 13893197967)) (node (lf 131957436039342) (lf 7748299120674179547148) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7674566190327676371080) (lf 8043537100045640073232) (lf 8560172045895129923620) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 9150539922645040398388) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 1157536165915082788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117028513516011702) (lf 738668406630432782) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50031738740763) (lf 6641584557038233780252) (lf 1126030756914511922) (lf 50031738740763)) (node (lf 12819325111) (lf 9372062992111659581512) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 1157562558757945448) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881518900173848766) (lf 9003083042754686468110) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 270353) (lf 8043600158137004769310) (lf 270353) (lf 270353)) (node (lf 14564270277) (lf 1157555955245629448) (lf 14564270277) (lf 14564270277)) (node (lf 1908965) (lf 8781343808202534502408) (lf 1908965) (lf 1908965)) (node (lf 3457321) (lf 9224317874148572020756) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42334217805837) (lf 3342703) (lf 882790193923670042) (lf 42334217805837)) (node (lf 7583703085) (lf 9298239971626505338924) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 8657354774) (lf 14027448521) (lf 14027448521)) (node (lf 16443662547) (lf 9076491715581447454732) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 9372062961325334003728) (lf 9224471005331995918372) (lf 86321931657363)) (node (lf 12416639145) (lf 9371846809433940754486) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101266) (lf 115459526115366) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056315) (lf 8781343811501069385742) (lf 2056315) (lf 2056315))) (node (node (lf 6862900449933387776138) (lf 6863008536317934354460) (lf 9002956974950468698186) (lf 6862900449933387776138)) (node (lf 96718788214909369626001440) (lf 9150566961834990714964) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 8781280757807751200776) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 1107966880112623636) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682362613892) (lf 8855364983772758523934) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 58829174317131) (lf 1157515273583230988) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621357445551554600) (lf 1044909887320277000) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506491) (lf 90162503909398) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 7231862348606289805445) (lf 3539273) (lf 111055640870934) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 7527082322370501181480) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 88520215805966) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980418765) (lf 8781559980984648679432) (lf 16980418765) (lf 16980418765))) (node (node (lf 1171471) (lf 3506553) (lf 7748542322750639390746) (lf 1171471)) (node (lf 64325255864371) (lf 9298086850338686091310) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605092909203) (lf 137449758998550) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 1044912086343630860) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230220957885309060) (lf 7527091320773662916632) (lf 1107996566926999590) (lf 7822230220957885309060)) (node (lf 4094124077) (lf 8043681238323460374586) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 909834887673495620) (lf 52232909905995) (lf 52232909905995)) (node (lf 138005018534075) (lf 1098956382188912654) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 103914386137229) (lf 9371873816738053865500) (lf 103914386137229) (lf 103914386137229)) (node (lf 178125984563269) (lf 88519813898248) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587343) (lf 666607514191822856) (lf 17114587343) (lf 17114587343)) (node (lf 3375385) (lf 9224110708565712601108) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3293523) (lf 1071967769371164694) (lf 40134926082057)) (node (lf 12483674250) (lf 9371783751342576058408) (lf 12483674250) (lf 12483674250)) (node (lf 1695823) (lf 1098966829294845966) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 639588114377064460) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 3408255) (lf 909817289648685092) (lf 1187857)) (node (lf 1098981675520925860) (lf 8855256909476329340980) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311307530437) (lf 1157555956453589018) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537855774774) (lf 6051198666989325418510) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84628054252200188107194376) (lf 6715326497336932417564) (lf 1126035154961088550) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 9372026955618059157562) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 1157560357721391178) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549853) (lf 8560199055398266290190) (lf 16980549853) (lf 16980549853))) (node (node (lf 86441664234464075638292494) (lf 6862963501421172195358) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14362984648) (lf 1157509775756574728) (lf 14362984648) (lf 14362984648)) (node (lf 1810641) (lf 945830694041600008) (lf 1810641) (lf 1810641)) (node (lf 3473695) (lf 1125981278890770452) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1155211) (lf 3162467) (lf 1126034055449444374) (lf 1155211)) (node (lf 1433647) (lf 9372026945722454507560) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 1157540562887917588) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323012656) (lf 76968364261388) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10403094675) (lf 8855247882485865283600) (lf 9224254832549881741348) (lf 10403094675)) (node (lf 16510288055) (lf 9150566944242804670516) (lf 16510288055) (lf 16510288055)) (node (lf 9003002017000365523092) (lf 1071946882073083940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440393833) (lf 909805195020648462) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87421711769747) (lf 9371702679952213475356) (lf 9224281871739832057924) (lf 87421711769747)) (node (lf 12819292319) (lf 9372026965513663807564) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 1157560360539963508) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 9224470993237368012814) (lf 1056889) (lf 1056889))) (node (node (lf 1319057) (lf 7527109338470707314718) (lf 1319057) (lf 1319057)) (node (lf 14027399305) (lf 1157560353292206088) (lf 14027399305) (lf 14027399305)) (node (lf 2007269) (lf 738665108229881864) (lf 2007269) (lf 2007269)) (node (lf 3457325) (lf 9224470996535902896148) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112709673787531) (lf 3482023) (lf 1071941381091803162) (lf 112709673787531)) (node (lf 11879702701) (lf 7822230230848925761582) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 107762944606230) (lf 16174948557) (lf 16174948557)) (node (lf 1126035163149394130) (lf 7453223273088327909388) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 117110136283283) (lf 6715317487938654404632) (lf 127550328553510) (lf 117110136283283)) (node (lf 16711622837) (lf 8855392018564662329398) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 141303619682342) (lf 8120901717) (lf 8120901717)) (node (lf 68727732002907) (lf 738668406764765198) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8043618171440365453450) (lf 9150404801462079504412) (lf 9224444004624952574026) (lf 8043618171440365453450)) (node (lf 1564833) (lf 9298276022413756923988) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 5460875831733246869512) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 7453178241490100633620) (lf 3547567) (lf 3547567))) (node (node (lf 3691323431) (lf 8855419026968287068190) (lf 3691323431) (lf 3691323431)) (node (lf 1486246157188956235) (lf 909815644810723340) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905372803241) (lf 1125974681820905480) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 945846087204503574) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 9799024772) (lf 3547567) (lf 1125990074983677974) (lf 9799024772)) (node (lf 22542605918217) (lf 9298275992726942973982) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 1157559254048997388) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992018976014504) (lf 1098953083654127624) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112710479126669) (lf 3309941) (lf 909811792090644506) (lf 112710479126669)) (node (lf 11879686289) (lf 8855256906177794457646) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 127554154201110) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 76969169698828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 7526983234382605828120) (lf 909834881834975270) (lf 117108257235077)) (node (lf 67624059232283) (lf 9371909859828724056118) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384981) (lf 141300398063666) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 8560027918612425900046) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237069845) (lf 7600896313666168111132) (lf 9224444009022999085138) (lf 51129237069845)) (node (lf 2105533) (lf 9372081014206750490710) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 7231763262812585050120) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 9076491719979493965844) (lf 3375377) (lf 3375377)))) (node (node (node (lf 319503) (lf 3293515) (lf 135247849472022) (lf 319503)) (node (lf 1044936279962452104) (lf 7379517376979811090472) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121509793849541) (lf 1157532865903755278) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554573095084) (lf 9002956938666584981512) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 3154370575) (lf 3277179) (lf 9002956948562189631514) (lf 3154370575)) (node (lf 64325524299813) (lf 9150548926545760272430) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089990970954113170) (lf 88521021210650) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9150688575524852891828) (lf 7453367388276404027404) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47832447000599) (lf 9371873814539030609944) (lf 1108000964973576230) (lf 47832447000599)) (node (lf 8389107765) (lf 8043699252721969889338) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 1157555959272161348) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052310303523002) (lf 1044913185855258638) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8117414157133615939724) (lf 9298140883638609985564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112713432342661) (lf 141303619682337) (lf 112713432342661) (lf 112713432342661)) (node (lf 761937) (lf 8559955857719852957704) (lf 761937) (lf 761937)) (node (lf 3522841) (lf 1044916484390043668) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 1071972167417741334) (lf 92919001391241)) (node (lf 11879686285) (lf 9371864816135868874792) (lf 11879686285) (lf 11879686285)) (node (lf 12322920488879407095822) (lf 88520618328084) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 13503584176538449985582) (lf 8559928838321111941132) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 44533509398537) (lf 6862891436130552741904) (lf 1107975676205776932) (lf 44533509398537)) (node (lf 1499191) (lf 8855337974269622157364) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1125988427864424474) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672183) (lf 7748299121773691174926) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454292) (lf 7822131141761518780444) (lf 1098989367538040882) (lf 972878685320454292)) (node (lf 4228341791) (lf 9150539933640156676168) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 1157559258746617938) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975227999) (lf 8560235084195285319694) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 999903581619609754) (lf 6715425577628246376478) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 57729796874309) (lf 1157532865501102088) (lf 57729796874309) (lf 57729796874309)) (node (lf 1777825) (lf 1125974681820774408) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 7748542319452104507412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1269899) (lf 3342691) (lf 7453223280784909303834) (lf 1269899)) (node (lf 16040583343) (lf 8043600165833586163756) (lf 16040583343) (lf 16040583343)) (node (lf 5436448841) (lf 1125988427461771284) (lf 5436448841) (lf 5436448841)) (node (lf 16175194289) (lf 1098955282677153804) (lf 16175194289) (lf 16175194289))) (node (node (lf 29139004497941) (lf 9371765723749927010320) (lf 9224281854147646013476) (lf 29139004497941)) (node (lf 3825639465) (lf 9372062981116543303732) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907479) (lf 1157562554194542628) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775554793) (lf 1107963581577740302) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102814874558603) (lf 6862972507520915324956) (lf 9224416979728653418564) (lf 102814874558603)) (node (lf 516153) (lf 9371927887421373104206) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 5460866824533992112136) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 81367216078868) (lf 2105585) (lf 2105585))) (node (node (lf 160532187676709) (lf 8855274911780210950174) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502109321) (lf 725160913262510092) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 8781388844198808289288) (lf 15369543845) (lf 15369543845)) (node (lf 3227955) (lf 909811792090447894) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 13221568645) (lf 3260741) (lf 115454224154646) (lf 13221568645)) (node (lf 57727112224777) (lf 7379481348182792060968) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860459298954) (lf 725160913396727822) (lf 119860459298954) (lf 119860459298954)) (node (lf 7449960523) (lf 8560172030501967134728) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552966797) (lf 3252619) (lf 1098962979258777626) (lf 112711552966797)) (node (lf 16174686353) (lf 8043618181331607306286) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 134151224066070) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407238955171892) (lf 1044912086343532556) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 117110136348821) (lf 8043537104443686584344) (lf 1098986069003108390) (lf 117110136348821)) (node (lf 11585104751533025091610) (lf 9371927874227233570870) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368585) (lf 141301337702450) (lf 14564368585) (lf 14564368585)) (node (lf 13946297033705294348346) (lf 9224110705267177717774) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 85837127537679366701088780) (lf 9150422815860589019164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1450145) (lf 9298276025712291807322) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 8781289765007005958152) (lf 14967070935) (lf 14967070935)) (node (lf 3490065) (lf 7231862348601457147924) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2751602697) (lf 3490125) (lf 1044942872669356054) (lf 2751602697)) (node (lf 11745468555) (lf 9150404808059149271080) (lf 11745468555) (lf 11745468555)) (node (lf 13758980237) (lf 1157536164438687758) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 9224416946743304585224) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 3416479) (lf 9076870025646728658970) (lf 113811198713999)) (node (lf 101716973625493) (lf 9371927869829187059758) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158341) (lf 909815645750247450) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 9002920912068589207564) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5838921751) (lf 9372026936926361485336) (lf 1108013059601661990) (lf 5838921751)) (node (lf 12685107381) (lf 9298113878533520130106) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 1157562556342026308) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619388) (lf 7453367389375915655182) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 52228882915351) (lf 9298275991627431346204) (lf 52228882915351) (lf 52228882915351)) (node (lf 125908377182341) (lf 1157502079175065608) (lf 125908377182341) (lf 125908377182341)) (node (lf 663585) (lf 9224038644374604775432) (lf 663585) (lf 663585)) (node (lf 3326235) (lf 1125981278890672148) (lf 3326235) (lf 3326235)))) (node (node (node (lf 756688309946753156) (lf 3375457) (lf 1071984262045827094) (lf 756688309946753156)) (node (lf 1417381) (lf 9298113868637915480104) (lf 1417381) (lf 1417381)) (node (lf 14027448463) (lf 88520618459156) (lf 14027448463) (lf 14027448463)) (node (lf 140203773255855) (lf 666609713215078412) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82209907429036952849055752) (lf 6862900443329807499280) (lf 1071946878650040356) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 8855364995867386429492) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 882795697723179044) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 9076464695083194810382) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 9150296715071022415900) (lf 1126015363751493682) (lf 32437673631771)) (node (lf 4228243487) (lf 9298239987019668127816) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675162) (lf 1157555961688080488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578889967) (lf 9224317870850037137422) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 270367) (lf 8043591150937750011934) (lf 270367) (lf 270367)) (node (lf 12101532535098593320968) (lf 1157540562082611208) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2900074) (lf 7231817306008113594376) (lf 2900074) (lf 2900074)) (node (lf 3260711) (lf 9076707892761608142868) (lf 3260711) (lf 3260711)))) (node (node (node (lf 24740957921293) (lf 3211631) (lf 9002749782979330211866) (lf 24740957921293)) (node (lf 7583703087) (lf 8043708252224643252268) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 141298250317846) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464106941382832) (lf 693631310979350540) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1243022086335823893) (lf 9371873810140984098832) (lf 9224317882944665042980) (lf 1243022086335823893)) (node (lf 8120639529) (lf 9371783759039157452854) (lf 8120639529) (lf 8120639529)) (node (lf 14967038163) (lf 141300398063654) (lf 14967038163) (lf 14967038163)) (node (lf 9445854497302812229816) (lf 693632411296284686) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407194820755) (lf 8043591149838238384156) (lf 9224480030123436720196) (lf 120407194820755)) (node (lf 466993) (lf 9372062995410194464846) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 630578717978099720) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 1044916484389912596) (lf 3285391) (lf 3285391))) (node (node (lf 125905692565637) (lf 8043681222930297585694) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262142083443753096) (lf 725164211797442572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 882780298319020040) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391797) (lf 1098962979258581014) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 11074183301) (lf 3424585) (lf 135247849373718) (lf 11074183301)) (node (lf 128104984289445) (lf 9371729708147047514152) (lf 128104984289445) (lf 128104984289445)) (node (lf 51132458688581) (lf 1157509776159227918) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980517069) (lf 9224254817156718952456) (lf 16980517069) (lf 16980517069))) (node (node (lf 7527046286980976582794) (lf 3424633) (lf 8781532969282489057306) (lf 7527046286980976582794)) (node (lf 168229171806259) (lf 9371846805035894243374) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410819158163) (lf 135250735710230) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028053) (lf 1125976880844161036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7822230220957885309074) (lf 7822230218754297856024) (lf 1044946171204288550) (lf 7822230220957885309074)) (node (lf 16845856923) (lf 9298276005921082507318) (lf 16845856923) (lf 16845856923)) (node (lf 16711884953) (lf 141303619682354) (lf 16711884953) (lf 16711884953)) (node (lf 139105067032763) (lf 945833992576614414) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86322065875085) (lf 7822338307344378200092) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 9372063014101892137072) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 666607513118081032) (lf 14967038159) (lf 14967038159)) (node (lf 3293461) (lf 8781388850795878055956) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666230281) (lf 3195219) (lf 1126007667169984534) (lf 22541666230281)) (node (lf 12483674284) (lf 8855274917277769089064) (lf 12483674284) (lf 12483674284)) (node (lf 14832738501) (lf 1157552657113350158) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574799) (lf 9076897037348888281096) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837190414786698) (lf 3539325) (lf 9224480007033692536858) (lf 927837190414786698)) (node (lf 134702859460773) (lf 9372062977818008420398) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 1044923634571608090) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684415537923154006) (lf 9003083041655174840332) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 84626873552489231146975240) (lf 6346391615862070296604) (lf 1126030756914511910) (lf 84626873552489231146975240)) (node (lf 12685058221) (lf 9371927876426256826426) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139035) (lf 1157552661139882058) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599029) (lf 9076680867865308987406) (lf 16980599029) (lf 16980599029))) (node (node (lf 34636696838159) (lf 8043537107742221467678) (lf 34636696838159) (lf 34636696838159)) (node (lf 1026937276696404100) (lf 88519813021704) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105567) (lf 74770146312200) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 1044916484390141972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294652559497) (lf 3490145) (lf 1108016358136594454) (lf 900812294652559497)) (node (lf 11879686309) (lf 9371927866530652176424) (lf 11879686309) (lf 11879686309)) (node (lf 131405532717199) (lf 909815645347594260) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654017433774) (lf 9002677717688710758412) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 7674638256168252850316) (lf 9150341744470226436112) (lf 8781532974780047196196) (lf 7674638256168252850316)) (node (lf 12752191671) (lf 9298113875234985246772) (lf 12752191671) (lf 12752191671)) (node (lf 8117540287063797563540) (lf 945846092506480676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050661371592886) (lf 78067875889166) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1270064574955225115) (lf 6862945485923151052828) (lf 7748542345840383574084) (lf 1270064574955225115)) (node (lf 12819325103) (lf 9372081006510169096264) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 1157559260625666158) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 9076870019049658892302) (lf 2105473) (lf 2105473))) (node (node (lf 1319071) (lf 9150404802561591132190) (lf 1319071) (lf 1319071)) (node (lf 15638012101) (lf 1098966828892192776) (lf 15638012101) (lf 15638012101)) (node (lf 16443580645) (lf 9002704737087451774984) (lf 16443580645) (lf 16443580645)) (node (lf 3506473) (lf 9003056024455457079316) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1207006484530069517) (lf 3408241) (lf 909811792090546202) (lf 1207006484530069517)) (node (lf 3288670225) (lf 9372026947921477763116) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 17247289366) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 9224065668171392303116) (lf 16846348531) (lf 16846348531))) (node (node (lf 99516071190675) (lf 9372080975723843518480) (lf 107756703334438) (lf 99516071190675)) (node (lf 16711622839) (lf 8043699250522946633782) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 141301337702438) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979499) (lf 9002704740385986658318) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8043492070650799079562) (lf 7527091322972686172188) (lf 9076743951245441122378) (lf 8043492070650799079562)) (node (lf 1564861) (lf 9150666041026793046100) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 9002641686692668473352) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 1125981278890541076) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682631049348) (lf 9371873817837565493278) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979623499) (lf 88520081588236) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598065704) (lf 1071931485487153160) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522875) (lf 90163309215766) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 122889) (lf 3162443) (lf 115454224252950) (lf 122889)) (node (lf 128105521160329) (lf 7822230227550390878248) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052440094493458444) (lf 141296773939214) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980418733) (lf 9002920909869565952008) (lf 16980418733) (lf 16980418733))) (node (node (lf 2080514063) (lf 3539321) (lf 8781559990880253329434) (lf 2080514063)) (node (lf 29140480991253) (lf 9371873826633658515502) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970954121427) (lf 141304022384662) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664330421) (lf 1071933684510507020) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080579607) (lf 9150404799263056248856) (lf 1126010965704917030) (lf 2080579607)) (node (lf 4094124061) (lf 8855337977568157040698) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 1157536168062566468) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144052860663513306) (lf 1107963581577871374) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 121506572181645) (lf 8043735265026314502172) (lf 121506572181645) (lf 121506572181645)) (node (lf 178126521434181) (lf 88520082333708) (lf 178126521434181) (lf 178126521434181)) (node (lf 778333) (lf 666607514997129224) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 81367216209940) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205152083657228297) (lf 3342675) (lf 1098989367538040854) (lf 9740205152083657228297)) (node (lf 1417261) (lf 9150485872852442087464) (lf 1417261) (lf 1417261)) (node (lf 52232104534031) (lf 1157559254183215118) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826438324271) (lf 5682236762817187397644) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9346855575561) (lf 3539327) (lf 945846087204519972) (lf 9346855575561)) (node (lf 1098981675520925844) (lf 9150404814656219037748) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785989) (lf 1098966830100152346) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672243) (lf 666610812726706190) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 101715094446217) (lf 6862900449926877265948) (lf 945863679390810162) (lf 101715094446217)) (node (lf 16980091053) (lf 9298276008120105762874) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 1157562556744679498) (lf 138003676356811) (lf 138003676356811)) (node (lf 16980549821) (lf 8781559984283183562766) (lf 16980549821) (lf 16980549821))) (node (node (lf 86441664369572614550798350) (lf 8043555122140730982430) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1687752) (lf 738678858701897736) (lf 1687752) (lf 1687752)) (node (lf 2105565) (lf 1044909887320145928) (lf 2105565) (lf 2105565)) (node (lf 3490079) (lf 7453367392674450538516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624254603) (lf 3195235) (lf 1126035154961088534) (lf 13624254603)) (node (lf 61026049777679) (lf 9298275998224501112872) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 1157552657516003348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 76969169567756) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161191059) (lf 6863008529720864587792) (lf 7748542328248197529636) (lf 14161191059)) (node (lf 135252682408119) (lf 9150666023434607001652) (lf 135252682408119) (lf 135252682408119)) (node (lf 9003002018649834291348) (lf 1157555957124677668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528440393817) (lf 945833992576483342) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 102815008792731) (lf 6715389547731715719196) (lf 8781596042767016542276) (lf 102815008792731)) (node (lf 17114325175) (lf 9372062994310682837068) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 1157562559563251828) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 9224480000436622770190) (lf 1056881) (lf 1056881))) (node (node (lf 1351717) (lf 7600896314765679738910) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 1125988426656464904) (lf 15638143177) (lf 15638143177)) (node (lf 1876165) (lf 738665109035188232) (lf 1876165) (lf 1876165)) (node (lf 3506477) (lf 738675003700232214) (lf 3506477) (lf 3506477)))) (node (node (node (lf 95118293049483) (lf 3506545) (lf 1098962979258679322) (lf 95118293049483)) (node (lf 11879702697) (lf 7379517380278345973806) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 111061479538710) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 7748371178268217606156) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 6862891440528599253016) (lf 130849266090022) (lf 86321931657349)) (node (lf 12416524441) (lf 9150539923744552026166) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 141303753916454) (lf 5973385241) (lf 5973385241)) (node (lf 68727732002875) (lf 738668407570071566) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 8043618172539877081226) (lf 9297978754052024352796) (lf 9224471026222716846154) (lf 8043618172539877081226)) (node (lf 2105535) (lf 9372062998708729348180) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 639585915353808904) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 7748326146669990330388) (lf 3293449) (lf 3293449))) (node (node (lf 1324087980348211239) (lf 9150566932148176764958) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486246157188972619) (lf 1157540562351046668) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132506789159081) (lf 882780298319118344) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440961) (lf 1044925280483049494) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p38970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174a910c3a307dd31463db83750ef6200a627cc4f18a20e5290fc1db029148762038838a4370cb490c47f18e9e1b6220ec8bb0fe10fce1f9841ca4331d6c2b38375032a1ff490bc8af0f61484e1ba887b10fa2002907c4c70949482e41c91e7911e22928efc5e50ba520c645d8830a3b70ae40fb485f90be173a51bc7670ec61d845b8863916d505be2db839306fe05bc0e347098b920e4c1c8808901ad1c0e3b187610e061bfc3828709172528ce3b38765147228cc2f58a36998b19e452247038ec61d843818b370dfa2d0a381c7030dee2cd23e5d1d10f9531ee21e91aa8ee71dcc40947d18ee61f420fdc1fb0ece1d84329826923bd293600780069047005c00347cf8ece1d942f785f116211dc633d85d28ed71d9c3b08650880f223c41141fb8ece1d8c3b085c50b7e0e341bf84070e461c7c2e886730cee19ec16c876b09aa1f3c68b8d0f1a0e12bc31286270ede104c11f822d199a0e8440887710f8e078c0fd81fd15051f3e1828a4d060a1d9c3b287630c4a189c3b78413047e1f3c63d8ce10fc61da43e081e3040218148d647cfa3aa338c3e791d9101222843f147cf8f9e33423b5c3050ed6343c526cd471a9247643f187690f821d9c3b186270ede08fc66c876d8542079a3b5c305149a1dac41c883d0eda1dc441187eb18f633148ec87670ec618949058413241e342c30783fc998b34648e5876f19c531ee8ed8d168ed71dac515d1e71a320b5463d476b860a29341bf838d05b23314515848f0916482c907876b1a761494660520f9a161494654476b8ece1d8c14b87e50ed6223435e86bb0d022fec3188b12998b1d943b18d191aba33149058d3d0a4a2c2c8fb8b0c9457482c5154cb1838e2762515c30514552bfe1168626945713841e083d707b228ac6588ca90c1e470a515c38d072208a457f8d3b1aa22f64292820b14552bfe3b387650ec22bfc5858b111632149431891c31a152bfe3b086dd0d5e34dc2928b0e949b0dfc1c682d91a2a350c6ab8d5905a20a5c3f287eb0ed61dc4446883d148629346ac87670eca1aec36e91e91a9d29362728c8c9487350c6ab87650ec217142df84d51a4e12bc2458aff0d5e2c02203ca43080e483c5269212a42b12bc8ce4a4f8ee61f22526c5dd1a1e341c3b287630b8a16fc1c8838d070e135468b84af0bc2175466682bd1a22088c1048a1f149e1a0c5265213a41e101c52185190ece1d8c2e986731a1e345c68384af091a20d43b488090c4a484620983a0a41f16fc2db8a430a9a48362ef920b8ece1d8c59752098ed21f040f35207895e48162469203874248068d18834a3ff0064003476f8ece1d8c3b751fd81fa001a3c9c8a10f2547ee0c18158a3f3138424751f78d061a048fac29523e212328f5c84d1079218e43185cea33b173c246886390c620ee439883a8edf093c3134407948616fc2db854d233a19cc33b871d0ede351c6a1837f072247ac203845504d608f28f5cd4905a20dfc1c682d9077e47ac36e8d4107c6008c5e751eb8ece1d943b08b19162218dc57c51e987ae180a3b7c5d10b7e16dc2a685190ece1d8c3b78625082610042148d2b162f464c24788350ed220241ce87e9878a0efa3b7c5bf0b6e15348f3837f071a0b643b747cf895e0e823b7c5190fd21dbc40787cf0ba21d9c3b2876300d608ec11e825d03fe08043028b17091a20f43b887eb05260a84312824f082610a41d08cd0962f1d9c3b1838d070e18941278429057a47a23f4c7650ec61fa441d8293162e1232597c4290c492cb63b28763165a1a0c597519d948614643b287630ec21c8418285d323d60b1c16886d31a92467424685dd0bc220f46ae8ce30ee21fac8e551f3891e0a5c8f8c83d109a1faa8f5c7650ec20a5c3f187eb0ed21dc43e0883d23e2123c8f584e10da147c62ee85e10baa351c66c8d4123df0a848f6c20903c947ae14b87eb0ee220f4246848f06fe0e3416c919d0eca1d841c8838d070e17742ef85e10baa0af411191e9235a28bc3578a30a3d30e341c88223095e33448d982a1143146762ee85df1aba12bc6964a438ec61d8433d85430e420c145228a43233a00a48e18c9aa3cf0b448ee519da33a183c0148c8ca3870b445fdc5cf23860a5a521c5d30a323454685860f148529163b28761071a0dfc16b86d29487342c3b3876307220e341c385dd0bbe17842ea8d17057a333468882230412290c12a91bd0c55290e6838d0b0eca1d8c2e485bf08762fec20c8a4514861a0c50e4b178d0a1a1c58b51e581d631928f1c5c50b7e005c00d84dea3c3060c07951df804e00a460951dd859e326a8edcd5d23b30b4414b51d790c6173a8eac2a12396474e0f387e323a322843e051cfa39647368e185cea3970a8414a478191421e028e4d1911045471e3b2876309921a828e2c5cf052a470e43191c190e61fa28dfc4b7157146f620991b0a3771ad455b51aba3560ffa8dcc3fd236f46941ce4827909a209a8daccd5041234da8d9ccd10412348a8d8d1ab07f946be00a9198a35b33841048d5094b31d9c3b2876114c2296431c8a14a357465c41151a987fa469e1d091a5903e468e4508808a3431d943b084f10da1467e02c80d1016d46760148c80a33700248ccc059000d465e3b6919590c2173a8c9c4e10785464644788608f9b228c3e64adf8ece1d942f885ef15bd463e1c8838d0445) (ReplayFast.packedGroup 6 0x1d9458c85c507260e34282814712411f4e2d780e50ec61d843b28b1916360e341c3867f0d060afc56045af8ec21d9458c816314620bbc24387670ec61894313807f16361d5c2e28393071a4a2c5809289251e4a443728683158216bc3e987d511ce00dc490810902951f562e4839307224a323e9c7670eca18145e845af8ec21d9c58a82790eca2c64177807f0eae00ac10987d30faa1ddc3bc88790f4619842d7846d08e204f457a88e700922482948c7570ec61d8458d8765163201fc243816314620bbc9458b0109f22c1c24985d2a51f1d843b38b1504f21d9458c82ef0ec61894313807f0eae17241c98391112e226c3bb877910f21f54330821308e200ac473928d8112036a945c68109fa157c37284b9247a2252944c1630ece1d8c31284130c4e08fc03f87610eca2c6458d8b01250e317c26484c71aa2348c341881190220e82943c7650ece1812904c5cf24122172912c3991023204c52781e68f931f1c3b9c84d10210c263e487730741058e3b387630c4e1d843b28b1916360e34271922515821a0c3b387630c4e09540b1407f861201fc577c5dd09c719d42e9407f8ec21d9c58a8765163217b451885e907220e3411487610eca2c643b18b1b0ece2c542f68a31071a138c313922515821a0c68b83090bd62bd4022804d0ede1d843b28b190ec62c6c560868319c20a7c63280df0226001c03f816289c70c243b08767162a1d9458c85eb15ea17b451885e90ec62c6c2e485c50b7e0e4c1c683870bbe17841f782bd0056012c022804d1582239c490868305d6075413d84710a0a345c670829f18ca04f406f87a102261ddc93b878b034e01b4067430986121d843b38b150eca2c642f58af50bda28c42f4876316361d5c2e485c50b7e0e341c384e30bbe178426a83ef057a2c04015804d15821a0427e855f12420c9c1758ba70e6a03ac45b813d11171df43d344e386121d843b38b150eca2c642f58af50bda28c43b18b1b0eae16fc1c9838d070e189c312922515821a0c19384e3072e10e41d18b0109fa157c39a88b10eee210c25d80e501da21060d4898089c71d843b28b190ec62c6c56086831a8e1d9c58a85eb15ea17b451885e90b9217142df84d51a560fbc58084b1008a0134632811d0232023c4ec43098ece1d8c2ee86270c4a104c94385d30ec21d9458c8767162a17ac57a85ed146217242f485c507de0134490850505e2012c473847104f60754015867f0ec62c6c3ab85bf07260e1c271869509ae2b040728327027a1e7c3d087750eee1fbc456878b0ffe0aac39a872f019e0dd42b3855b00da0c244c08b0f15de05ac0d344e38ec21d9458c850505e21d9c58a847103aa19fc2f68a310bd61d8c58d8757071a0e1c3558b0103d2157c15d80e5027a1e7c3d087a50eea1ddc3bd884110a6227425d84b90b621b841ce84e30d7a2024450888aa50f1d9c3b185dd0c4a189c3b08b150eca2c642f58af50bda28c42f48391071a0e8c35581e9250b0f64115528385761a8a940c439012549fe6aa8d370a46350293ec387071a0afa93ac68319c249fc6325271873a32c62e78809151b228442e4a6b8d060af456049d98b7e0e4c1c38a6a82c71d842df8393070e27640b1898114d706a406e81a682c71d842db839306fe058c5778a6b1982053c6584a6b8ec217141c9838d070e037415f814718ca2b04073892082c7058c9398cfc93b3301c3b085c90b7e0e4c1c8838724ea33040d3898124e2001c0318c3f0392035c4ec88e7029e01bc0508aef14d608b454652758ec216fc1c9838d070e49d463281a91302019c003927d19c20b14560927f853e345a93ec7610b8a0e4c1c691e3001a2c040a580e9124149d60a687610ec62c6c5d3875701ca49d44c08567065a49ee0c892798f6e1dec45a8734a4eb1d840cb927701fe49d4490527780ce001a93ac7610b920e4c1c8838d0016005c5ec80db11ce00dc1108a3082c71d842e285bf07260e340b180e101ba26040a384d918ca24840748b00a4e70e1c1bf81fb063149c63b085c50b7e0e4c1c6838724e2003400b91e30026052c63281a9160224840748980a4e333f468b876107220e341c38ce1057a2b0414f8c6500162f641108207146149ae33d926aa4df01840bf51b9883246e2936c5c90b8a005400483eea4d71d8c3b0871f0a8e07ea934c0e124cf018400352658552079a931c7670ec618920b4c56f02d2069a930c5fd0de525969308321063a2592930c9610656264292fcc510329497635986af13022bbc0a98b0e83930dfc2db81c882cf059c0b18006a4b7016c04a52598672076407d81650349495e2ed81f4a4ab19cc2e9525380b6001a0bdc50f09b105e60bd800502f149162c8924b2489494628783b8a49f19dc16d524d874615c421d524b8ad215ac1dc524981ba044a923c7fd06e9491623a83d50b99490e0f4822aa4831df442d523f8eee225a628c5b10f6222bc428418d98a206323edc8af0fb548f6457884090af1dec42b85b0a4770cac91cc563048610843ef882f90b220ba91bc7dd10fa22ca45cc8bb11711e6e451879aa46b43bc29290e6a46722bc3f7523182b648be41c87a9911e1ea2667ccd1199e0e52916c5d9076d48ae26982bc97eb18043794bf397ea2fcc1ca4ce599ca339c1ca522983b6487c2e28394a44f19dc2e9522583d20cdc15e52238baa)) (q (ReplayFast.packedGroup 6 0x33f4670820717b14bbe3b08767010224bc3b18b990eca2e5c2e285bf07220e341c380130022002400a8221254e49b430285d709be0b148f2cb7b23ca2b8a975cbb90ec21d9c040892f0b6e0e4c1c6837f013a072c609ca0502420b5c03f4bb998ee2ee40138c1298df17643014bb98ec21d943b38b97010224bc178850503a601b41c8838d013a2ee4015800901a204ec479804f00a21e841f1877704461e2c12680c904e629da5dccc6f1772176c3b74bb9977231dc3b3876107220e34644822925d54bb63b387610ca54bae1058a5c98df2ee463b87670ec20e441c6822118de081c52e52e983a604f40678c518f4222643c5410f96f6043c5714ba7970a049c03f43278bba471a07ac7630ec21d9c5cc8765172e1a043418b7b02122b8a040c391071a0e1c1bf9229001201b402e800707260e342e2814701ca1d8c3b0876717321d945cb87570b7e16dc1bf80dd01be03e407b80f5038e2dec57186a5135a28142af8681064e2e9c96c8cc10f6e05443bd8b8d116a153c37a873080fb1d8c3b0876717321d5c2df85b707260e441c6840300da020c040805900b601f402f8a77135a0724479832b04e607442b38a0508de31445c685510dea1ccc31388ad0bc21dd4973c22b0f1200ac0674c5183a205442c18c510325100e3b387610b9216fc1c98391070e10ec202806500d2100c5c680d7034e07245b688f3135a28140518151182d4b9617886e1027a4b8e44e92e190b21e9296fc5e10c4d4b760328006a5b7037493352d9865a065296bc0df09454a36341928ca53f345c67e838d06fe324c16b929ea5ab1d9c3b192af8bba189a520c7670ec229042f592ae94831d9c3b08a4116a1490e1c8838d24854a6e2f6929a96331d9c3b28b18a5a74b3442752d18b624b3e3d0889910a51de63bc878ca59b22ec3dc52cb81be0c642a6871ea59300641dc52c7827a4a3c0ca52c58fca2236451888ca5871da43e081e2a5831d943b187610ce21b4436986a309c20b1c14c92bf89164af68f88292a5770b4c03f52b988be0f0a95bc05b03914ad61c6837f05ad4ace1698c80a563036c47952af8be22972520c5ed1481040e3b287630206040435252ad8ec61d843b28b9b0ece2e642e485c507de2d5c2f5803917a14aae3598b84a5531d943b1876117361acc5c352a78ece1d943058761172e24bc52e8b510be200f45e851dd9a32477467f52a5871a0dfc16d51e58d064792915c38d070e48ac15d52a387d20ed2950c3a10f931f240f2529f859e01fa3bec77d0f214a6e01b8bd0a51706ac61b52258eca1d8c2e285bf0d461a9433a84d6a39317241c983910136026402c80d8a34317241c983910096036a5afc2d100fd2d7665883a096b721742e74acd8b9e47241fd4a478ece1d8c9458acd05321d8c3b3862b047e1d843b28b5f16c22d742e285bf148e1a045ad929b24c617442ea85df09aa4a7c36e85eb234234b49128ce2a53f336c4088d22a5371d8c56687670c5607b43124a47959a1d8c3b3862b0ec21d945af8b5d253607a40f68a470bda18146a84acd8ec61d9c3b0876516be2d845ae8acd252a1a0c94d85e124c54a7607084d8a5371d8c3b3862b047e338493185d50bbe354469585eb0bda4a661ce92978f92078a94ac7670ec64a2a949c38d070e0af2947c7b1115e1e7a945c5dd0c4921ee3bc887a80f701ec00352898ece1d94302804d0c05226e3b287610da51aae37283d1113621f440c46a58d5617443524b198baa180a58ac013000d2c3e0048006960f0e441c6822304522c06006800695eb01740034ac1872e29ae07284de8fb31df43ec4a318b8a0e4c1c6814693031d9c3b285d70c0524860f482c4902b037c00880068fab023400344f980be001a1e6c069000d058e13d8471019d01fe3b0876516321d8c58d838d070e01fc0b185e10baa17745358d5082c71d843b28b190ece1d8c2e285bf0b6e18940b183cd09f213f42808505160e2c0457a89210746135426b81090d4619c427a43cd82c61d9c3b1862500fe1d843b28b1916361d5c2e285bf0b6e4a2407287d50cfe1a043418b0115821354084810f072e10a41d1892113022bd40e98567065a0f343ba87b1115a0644399814d0a9a2c3c29385291a650f363b08767162a11b440a83cc8fab4a24072807f0ec21d9458c8767162a1d8c58d87570b920e4c1c887d5130207442b3832d10821cd41b782ef05e222b445a8a3112421dd43bd88770f6e19840ca846d08e201b457a88e7009a036a3ead28901ca1d9c3b186250c4e01fc3b0876516322c543ab928b0dca225444b889d0eea1ddc3bd88ad10f21e94947892103a604f401587d511ce4a4613d84710cc14a3e3b1876116361d5c081810116022b042af928d864e1cd2945c2f105d624840808ac0a513058c3b387630c4a189c3b085bf07260e1c944928b1302023c0d4528b80fe1d843b28b190ece2c543b18b1b0eae17141c9838d0ace0cb439a8841115a0dbc17782f10eea28c4490887702961984026846d15e94a263b0876516321d8c58d85c50b7e19fc34084d91601210619685670dca1cd43e9c8950b5f22bc45641638ece1d8c312862700fe1d843b28b19162a2c6c3ab85bf07260e1c0b18a3105de09e42d780e50fa64a243728895112e1dd43bb88ad10f219842d384710e6a239c196808910814a262d780e50ec2) (q (ReplayFast.packedGroup 6 0x1d843b38b99065a159c0e880810eca2e5c3ab85c907260e4434084fd0e6222b445888b50eea1ddc3bd879f10a2210c3db85b109764b6420d8a4708022db4232846111e62d4406d91a1009200ac52e892f05de04f2063c7610ece0dfc2db80470726071c50281af035a07443b18b990eca2e5c3ab85c5071a2ed41d78b7b0d0213f4063814705ca24bc015812101d24b94979807e818f1d843b28767172e13f43b18b99065a159c0e880810eae17241c98391071a0e1c1bf80e50016036c91491c711e624bc3ba82f10f3e1ff4428813d06ea031c2d843af8ec21d9c1bf85b70726071c50287650ec617142df83af020e044400c892f02462e14248854f09ea135433b85dd0d450ebe3b0876706fe16dc1c981c7140a1d943b185c50b7e0e341c38147125e048c5c284910a9e135c27a84d90cee0ebc9414bb5808e1d9c3b085c50b7e0e4c1c68017001a006c0a3892f02462e141728b7b0922135a172c7610eca1d9c5cb8393071a17140a3892f05e217241c8808101b623cc3b18b99065a07443ab91c705ca1dd45f48bb50ffa030c1ba42ad8ece1d8400c800f074e0eb45a88b7b05ca48e203ec7670ec618aa023c7630ec21d9c5cc8567008e1dd403e87570eca2e5c456928d15c60cb439a867f252501f63b187670bc218943b387610ec62e643b28b97065a011c3ba88ad0ace1d5c39a868116f619fc9468ae3055a01f400680810b8a16fc1d1840323fa137a583c06b000d26060318006855b011c3ba88ad0ec61d843b38b99065a159c3b28b970eae0ab45f68b7a8fdf179c1db42ad8ec21d9c15687ef15c6039c4978393071a03942e281468fdf0ab407280470eea22b43b187610ece2e6419685670eae49f433f8734855b01f400681df008e1dd43f787b10ec61d843b38b99065a159c0e880810eca2e5c2e4839307224b641568ae3130223cc06b9221043a312407e8063160d48863b3876500aa2904305810918bd26063b38761017a01bc4c08a76855b1a0c17582ac930300340f4805280fb011c3ba87b10ec61d843b38b990ace07440408765172e17241c9839101b623cc8e38b7b255619fc3418ae313024b640378a7703d201f45a892a7021248e203ec0810ec21d9c2e483910726036c47987631732159c0e880470eea1ec4955867f13024b640388a47238e2dec2e2807d244126063b38761238e2dec2e483910726020406d88f310561ec43b18b990ace17142df80e51302137c1cb83a3148e01c42358420a5571d9c3b080470eea22b43b18b99065a159c3ab873493031d843b38393071a1714072814b125e039c57185c90722020406d88f316a24a9c4c081e900de29da91cc7610ece17241c883930102036c47985c5071a052c5da8039125d471e3b08767115a1d8c5cc832d0ace1d945cb875717db1a0439a42e58ece1d842e28393071a039407482e493031d843b385c907220e4c04080db11e61d8c5cc832d0ace07442e2838d032a2ebc072803905cb052c497407d8bb61d843b385c907220e4c04080db11e6011c3ba88ad0ec62e642b38765172e1d5c3028bed00de29dc0f4928d15c5011e3b187610ece2e6419681d101021d945cb87570b9217142df839307221e7c44a92f915c6011c497850505e204ec09c802b01ca03a406d8b7b11e600dc01c8a5d16a20b940ef81e914ee01bc4c083ef00fa137a4c0c273072e0e8c523846b24710b963ab8391071a0e1c162822b00fb19fc2f486e4808f1d843b392f915c622543b28b970ec617141c98391071a0e1c1bf8147245203dc07a800b0212324c5bd929509fa011c17782e514ba01fc02682db16a22604003867100fa178c350404787260e342e2814701ea324c94a808117da0e441bf838724521d843b28767172e1d5c37286e1008e1ab447982db00de01fc53b92ab0cea18848e34047808e012452052f98ec21d943b38b970f3e4be449785c507260e340a387630ec21d9c5cc8765172e1a0c14c808107220e341c3837f2452324c00586a5252a134c07c8403000d4be617581d10a0a039c09c52f783a6159c07392d8a58f074c96352ab8ec21d943b38b970b8a16dc64d84f525554bd63b28763098a19d435052f38d5a0b6a3ffc37502761ffc977c8990f414bae15d9224a56f004492ec0dd000d47963b187610ece2e643b28b970b8a16fc1c68387057e13648f24c138ffe0dd25dccc9317b204d46324ba78726016495b4a458b6e0e4c1bf81c682bb16fc1c9838702ba06921d4c3191679020697787610ece0204497838d070e2ee402e800718260ea452282bf0ece1d943b187610b8a16dc1c6837f0bca2e9c16b86a100fe049c5c28495113613d2522c7670eca1d8c3b08ae3148a17945d386a2948b1d8c3b0876717321d945cb8683253d0ea63b08767010224bc5dc805d25de001c609876317321d945cb92f315c61a0c94f808117721d843b3892f25d60174977800718264bcc1d48765172e1d8c2e285bf07260e441c6838706fe1a945d386a30bae178c11184d7009e125c0708495148a034438f81a506322e1416b8c1724ba31021d4c7630ec21d9c5cc8765172e2b8c341892f0b9217141c8838d0442297495392f10d4a2e9c35185d707520fba5d3c7670ec217142db838d06fe19c433a82df09ea2e9a979c38d070e0aea609c7670ec216dc1c9838d06fe03740e38c12a5e3) (ReplayFast.packedGroup 6 0x26b40d389d903522f6401c80bf125e30fc07f926680fb1d843b385c907220e4c04080db11e601f41c385bf008e26b40d49295034e27643b18b990eca2e5c2e280f515c61a0c5ec8c07017e30fc03080070032031c1f7404781021d8c3b0876717321d945cb85c907260e441c6838706fe03f406d922911e624bc0238a4700e22ebc01c803716a2297494a8c070d062b8c31580f5a486031e2fc9262808f1d843b28767172e0e441bf8387071a03f4914892f05e214142e483930102036c47980c70ec62e6419685670222011c340868316f62b8c07a924d16a24a9c01c8baf02de01bc072892114ed011e08885c90102031c2df843b055a1d843b28767172e0e441bf8387071a011c07e9229125e0bc4282839301b623cc0c0876317321d5c5ec8841180e04d401c80370bd201bc6328b5114ba29dc9269243023904462e48081018e16fc21d85df0ec21d943b38b9707220dfc1c3838d008e03f4914892f05e214141c980db11e61d8c5cc832d0ace07443ab85c50b6e19fc97a8735115a1dd442888950dc21ab427a8b8509ca139c5ff8bcf018a16c207ec7610ece1d8c5cc8567065a00ac0888b7b01fa24bc3b28b970a0a0bc4172867f008e1d5c1c6837f0e6a22b43ba88950dc21ab416d807f05a60b5467542e58ec61d843b38b990ace0cb4015811116f603d407e892f0eca2e5c28282f102de039c57180e524f905be0e8841a81fb03d43b187610ece2e64196856703a21d5c2e2839301f903d606380810ece1d842e485c50b7e16dc1c9838d06fe05340e38a05029e054459e8b8d0aa2153438e82e5125e051c07a8327098e301c6958d3b087610645234111818e1d8c3b0876717320cb42b38765172e1d5c2e285bf0b6e0e4c1c6837f0d0213f4088814d038e28140a88b8d0aa2153437a84870e6222c43bb88430972039407483a882231d843b28767172e1d8c5cc8681065a159c0e887570b8a0e4c1c68461125e051c072927a818f1d8c3b0876717320cb42b38765172e17141c9838d018e0534088802b02de2dec230892f028e03741d7446189fa074417880e9083704f49478190875f044406380690757002c003416f8222031c3b38761075e2e342a28069029a011c3b18b99065a159c0e887570b8a16fc0b78a4d09ae1354072867f24f505be2a287670ec217142df8393071a0dfc06e816f028e135c26c8a05075624ba088c0c70ece1d841d78b8d0a8a053402385c50b7e0e441c6838706fe48a4497841b16f6044406e816f23ca135c50283ab8bc60484091807f170a0b6c36685d282231d9c3b080c7029a106c5bd839106fe0e1c1c69229075e2e342a280690eca17142df81110ba20eac9538603000e08ac00b801b09ad0eae3b38761018e053420d8b7b0b920e441c9808101b623cc1d78b8d0a8a01a41e28461175e2f3c038848d000e20d41d58769178e20241cd44618ece1d84063814d08362dec0888765172e0e441bf8387071a011c914892f05e214141d78b8d0a8a1524034876317320cb42b381d10eae04d40c887b10eea225423085e90dca1b8c33f86ad0cf911862e485c507de0eac003441b8ec21d943b38b9707220dfc1c3838d245224bc17885050b920e4c04080db11e61d8c5cc832d0ace07443ab85c50d0203a48e381910eea1ecc3cf88950eee04f43728843007217a425d8b51072e0fba088c0c700d2001c25487610ece0e441bf8387071a48a449785c90726020406d88f3018e0ebc5c6854502222d4401c8baf179e01c42468a47106a0ab43b48bc710120e82088c7650ec617242e285bf07560fbc26b84d50222175c35143af8ece1d841d785b70afe2db41bf83930b06118450243af8a32031c034814d030216dc1c9837f08220ebc20d80dd02ee118622a81ca883702043b387610b8a0e4c1c6814717d2106c49743af8ece1d842e28393071a0e1c0728147125e039c0748ae316f60aec15f85e50d2a174a1d4c147125d031e02387670ec61d842db8393071a0dfc0e38a05018e2e340a883af125e048403f83a91992493c38f43a98ec61d843b38b99070e0dfc37a87010751106e3b087650ece2e5c17885050ec62e64196856703a202043ab85c907260e440c887b10eea1e7c428813d0b6200ac06292b0875f1d843b3837f0b6e0e4c0e38a0502a21d8c5cc832d0ace07443ab85c501fb0e341d740c78ec61d843b38b99065a159c0e887570b8a0e4c1c680c701fa24bc1d7c14701ca03d493d40fd818e1d843b3837f0b6e011c1c981c7140a1d8c5cc8765172e17142df812302422e1403f80fd075e2dec248854f09ea1b3439043af85e21414196856703a21d5c1c6837f0d0203a40c887b1075e0b6a07ec0470ec21d9c1bf85b70726071c502812102461d945cb8505018e14643b18b99065a159c0e8830505ca2dec34080e903221ecc654877723e6210c25c40c781fa01ac063800685cb1d843b3837f0b6e011c1c981c7140a1d8c5cc8765172e1d5c2e285bf0a0a0bc40918121170a01fc24884f50a9e1ab436686f50ba60b9433f868309aa2b8c2f3922a85cb0cb42b387310fa61b8207ec7610ece0dfc2db80470726071c502814f167a06bc3b18b99065a159c3b28b970eae17141c383190dea150c07180e505ca2dec07e80f915c624bc34182eb0a0a048c3988b85115a13d41d7c7750d5a225437042e58ec6)))) (q (q (ReplayFast.packedGroup 6 0x7a453d82750cc11b863b0876307260e3404185c5029624cc3b286e08eef1d943b086d08dc31b8433886d08dc31d8c3b0838d06fe1da2355c76507e617743b3860287e7020c3b187610eca2e6c02383930b8a0e34355814b12661dec3b187610eca2e6c1c9838d01061714355814b1266141417883870b7e1ddc0d4806d034a016c2ee867f008e1d5c2e483ef24da0e5c156800702ba05945048b9309221ab433886e10d421b4444a83a3077622bc5b08b71105611a42ac83f28d570e1c04185bf07261ddc0d481a500b6177433f87630ec21d945cd80470eae17141c6802b0012001c070815d1412051c24889330ce20bc435084d7072e1aac1ec8b568f1b23dc94d8a628eef1d843b180830eca2e6c02383930b9217141c687b10eee052c1f789330ef72d5c2f587d28eef1d843b1877b15d226cc0e880830cfe1d945cd80470eae0e341bf802b10120bc428287770bd617b45ab8a63008a012c06388f700da09ec23880cf0f1e1e3442c887d113a1e8c370813b0d5a21740038ba71412048416f8b1a90bb0e341c38005012207a415d47778ec61d843b28b9b10121414178802b0f6226cc0e880830cfe1d5c1c985b706fe317c3bb86e501d222745c088590f4a04ec06380091086001c0708497038e32e45c981511411210e3b18761174e016c02c8a09251632e2404c7630ec2020c3fec3930b8a0e3440447778ec61d842e285bf09ae1ddc5c047b18ec21d8c041867f0eca2e6c0238757072617141c683970f622d5c3fe802b0d560bc4404c14712651ff602387630ec21d945cd85eb18be0e4c2e2838d02962f443dbc7b712651ec63b087630ef62ba44d980830eca2e6c02383930b8a0e341ec814b1266031c00a87b12392490c53185ed0fa7317c5e887b7826a32223d8c2ad0bba020c3b287630ec216fc2db83a308562e0435080e90ce631746348c590a96148c5c9477b8ec61d844d985dd010619fc3b28b9b008e1d5c1c985c5071a0a6417592250d4a0e5c3d88933029600ac3bd86ab88da17ac28086aa8f6317743b287630532020c91286a50ec22e6c02380e718be17ac3bdcb5707464a523b4c2db0ed11dde62f8d2309623502041c08325a91dd62a5854f080a49723b4c1691635020e04180c689fb03dc082800681074a542178082831f19c407fc5d70ba5020e3b08763252a022447b808f1366020c008806d04b64adc0c780070bae1d8c3b08765072616fc2db837f01be15340e38b93141205442488cb501fe32a20c7c04708e209ec0ea80e50ec61d843b28b9b072616fc2db8391071a0dfc00380df0a9a071c5c98a090aba05440c78cb90f6217b445792e714c5139e2f291da89770744196846089231d8c3b08765173617142db838d06fe13d416d8b8700fe1acc0968c9a88c3159c93c92d8864f003c1ec83b4818f031c96a42ad8bc64bd20b4c7630ec24aa41568b8681ff19c496084a90d4103d606e8822818f17740b480f50b9216fc07f929501ba001c0638019064e10ea20dc1d305e2141409c92e30dc9100e45a83af90b21eda193c5c50b6e0c9c2088545078613d41d4c6710ba50c9e2db839306fe115420081cb02ed03fe12780fe85cb0f6402a42ad824e326a07fc3870bba1d943b185c50b6e0e3494a85d30cea19c415d86a5244a0e8c07f4169870e0dfc0b48319039319cc040416f8bc6174a0b4c5bf070e0e4c0d380f50ec205a40b780810ba208ec11f926308262914085824f0391042e08589a9132605544a941c98ece1d946648ca3039232e4302860304020f141eb92991959072638180470eca1d8c3b085cf10ba1da43e081e3040217b40878b9b0e022e42085c10b13da054459b416f8bba16fc2db84e30a9d05a63b187610ce61c8207ac06301e904463b187610e4503d607a92d48207484c33040f580ce0e4c2e4839101ae16fc1c381a70002011c3b287630ec216dc1c6806b045e08c4976845f049e4a542ee843b02064bd4111854d0e46058407a8169022226c42f6895c82d3011c3b2876111ea17b446c416187b2014a088c5bf0b6e15341c981c90ec203d4087810b17e2305c05f8bbc821f011c3b28761168217b451e410b82a6053c5014103877e0f5c2e485bf08764a5207fc4f5078103d62db85bf0a9617241c8839301ae1d846008d3717a230dc6a08d55017e148c47840818bba174a03eccf91aa60b4468840478ece1d842e485bf07260e441c38081008e26b40d489d9034e01f400580f502064a5400380610806035c07ec3d900a103d61c380810b7e0e4c3b08767008e26b40d4807d001603d40d389d90ec62e64003816702d22cf45c687010e46357a03ec0f5010203f403e8c0681fb1d843b38047135a0e1c04085bf072606a406381a713b249da063c7650ec6042c08686a480fb01f43b087670b920e441c9808101b623cc07a85bf070e011c4d681a703522f6405f8c3f00c2031c00c843b08aa10440b080b4818f1d843b38393010216fc1c38047135a069c03089d9000d01f63b087670b920e441c9808101b623cc07a85bf070e011c4d681a713b206a494a8bd9180e02fc61f807d00c2297401b892f01fe001a03ec0810ec21d9c94a80f5180e01f40638b5081eb0e1c04085bf07261d843b38047135a06a43b18b990eca2e5c3408683021d031e3b087670b920e441c9808101b623cc2df8387008e) (ReplayFast.packedGroup 6 0xbc428284910d5a1aac5ab83ef0bd2106a355c7630ec21d945cd850505e2074c0238757071a0dfc2f5841b8dc6227442c87a510ba04e20aec087009a016404e87630ec2011c1c985bf070e106c01580d1000e23dc15381d504f611c406689b30f0e06940b3815d02ca22ec0a68b4314122e4c3dc83470b0606fa20dc083071a0e1c3b087630b8a03d42df84df17021d945cd88ad0ec21d8c1c9838d0b8a052c49980831771021e07a80090026004404344058cee1c82153c0f501061d8c3b085c50b7e137c5c081b701d21ff20dbc7630ec2020c2e280f50b7e137c5c0876517360e341c388ad18c903d608380f48203177c1db40f5808e1d8c3b08765173604045ab85eb010617142df81b7054e006c3f78007080a03d494e4405808e1d8c3b0876517362d5c2f5840524e633e2202ccb91a221d8c3b08b43061a35540fd8cf882031d8c3b087651736011c1ec81010bda298c1c68391045104265c080e9136504061ec8101071a04243b18761072617142db837f054e03d40e38c8911ea1d8c3b08a09071a0dfc42e42a780c60132084cbd10ec61d841c985c5071a317c0a587b682031d8c3b087651736011c1c8838d0456298c2f681b6809b1d8c3b087651736011c1c8838d0ede01340808107186e17ac2f68b57250a298a083c7670eca0f5c6374101809a020c3b187610eca2e6c1c985c90722042466288f3020223dc06c83e3163104060268ba1008e1d5c2f482a7020e040403686ab02c5041e254876f009a306c6138083187e1dec3b1876100160044083810d17662f9449989b3007200dc0379297073d0a9e041804d187e1dbc3b187610eca2e6c1c6838717021a1415e8ae8821301346138083187e1d8c3b085c50b7e23c461941018ec61d84041804d187e1dbc3bd889514121d9c3b283930b8a16fc1c685d50c060f8c080800701be4a4c0a484d5101104060268be50ec61d841c985c90b7e0e1c03381a7182e26cc0a8807117262d84202843a809b0e4c2e2838d020201341f18149021106e60088af48213040402683d70ede020c2e285bf071a0e1c0dc84d5057a04220dcc7630ec224cc3b087630b920e441c98101009a0f8c06c88f70b6e0e341bf81cb1412028c5b883bb0eee1da2084c7610ec62ba4499876f020201341f183d7010e03942e483910726036447b85e901061d945cd87570b6e0dfc5c0868517b2106c05f8c0703960044504811903560374660408781061d8c3b083930b8a16fc1c68387058a052c3bd84df15d224cc0848c64809b04043b780830ec61d843b28b9b008e17142df8391071a0e1c04382c50f622ba42f68a6304560f6402687d309be24cc084c0eb1701021e3b787630ec21d945cd8047010e17b48c78a62810f039408087630ec20e4c2e2838d010e24cc0848148810f1d8c3b087651736141404341b78106354466d87630ec20e341c382bd1a220a8457441098ec61d841c985b706fe002c0e58c89141206ac65c80dd24ed021e0db802b07b2021c08441b78ede1d8c3b087651736011c1c985c907220e3406c822b0f1904263b187610eca2e6c1788ba5008e1d5c5e8813d0f1e1e9442c887f0cc104063b787630ec21d945cd804716ae11b42f5850112420f3c40c887d0f462c645d287b101ca040449982f1027904063b08763036e2ba43b780470eca2e6c5ab85eb12422c643d88ba508da14041e788171132214c3ab83930b6e0dfc0848101039632245c089b3141206e42b085b0836f248402387630ec21d945cd8b570bd62c645e8876f0f62002c0728ba50106354466d846d0a020f3c40c887d0f46206c42c88030eae0e4c2e485b707220dfc1758685054e04f45c0893301f2001c0e58c89108628240db80d706ea09ec47b47b18106354466d87630ec20e341c387b092431d8c3b08b57072617242e28391071a00ac06c88f7007223d60a4893291e730fc61b86dd18811dde33c877691e313542578b808edf17843b748d9857e07da456c685057e2ba2215c42b00be024a3c8c791103b201c40e4895872616dc1bf81ca90bb048416b8b1a901304644ec811c8fa7020c3b18761071a0e1c63282c5189a2ba41508c528b53020c3b18761072616fc1c6838701ca06a416289b301ce2ba2234c7670eca1754302446381d2158496340878056020c3b187610eca2e6c02383930b9217142df83910b52169c238846911ee2d8406b804b00920224043806d14c624cc53d89b305de0ca496380e908c51ec662f82c505522ba23c7c0470ec61d8413c827b14c6012c47b477b81061d8c3b08765173617142df838d070e0b1426f86e195d21a145c046ab8f1e216443f929088c7039426f8b8087e721643c7416384f611c4065408387e617a42ee867f0ec61d843b28b9b0ece1d5c3558163010624cc17885050dca225c44c887908c6468430244638bd2011c3b187610eae4a4447b408387e6020c2ee928882c70fcc04185dd0ec61d840b192891265058e036808300560fcc2f4867f0ec61d843b28b9b008e1d5c0e982f10a0a1b9444b88990f16118c0b188f688c71d9404183f30d5617743b3804b0c0909d643c929081071aac3b187610eca2e6c33f8393071a020c2e2814b12660bc41f985e90eae14143728897113221e42ee83d7250e1b841dd8b71008e118c2ee8083244a0fcc2f487630ec21d5c1c683870576)) (q (ReplayFast.packedGroup 6 0x214c2d8484b90a216c2401c84f0b611636425858c86eb200c1ba480190020dd20dec1cf037906fe0e781be8377073c0dd40cd83aa03320e0c1cf03810436045810c88371d8c20d46ab83ba1aaa215c0150855020e0ed80828fdf006c3f744e7802e139a0b1c1d502c505762ae815c95db1d7c9484ae988f6493251bc641146d036e0ee80da81ab077406a40d983ba03620d2c1d90349035e0ee80d6834707640d141a183b206820d3c1d9034d072e0eb81ca838f075c0e3466f8ece19ba0a5c1db029505160ed8144828f076c0a346f38eca1bca3aac7610ea91bc63b286f08ddf1d9437746ed8eca1bb20e2c1d703891d4e3b087528ea31d843a847418ec61d02546c05d1519197e0ee865e95c715bc92c4aa980d61042402c3750b62490440247fb8ff60dd2452c375100e20120bfc0dd02fd223e0148ffc90c301640688094907b11741e146b58b9e2fec4328861109a223c41e88a50d6a123a553c52307fe2a9690e848e90e3173c8c888709527327c0128c449523183c1fd48198c1a206231ec7c103c518ce31e8633008d24ce499841090df1d943b086d3058e21ba546c2550475285650a81fa90df173c4328bfb109a1e944374a858bde28ca44bc60d0c2234e2381c7670ec6225c3814a7b83f629de18b84058ec61d842024a6380c602ea50ac7630ec20c5c50a872294c3009464d495392a6340a4fbc9f7014223ba1c9c3930b920e4406c800901ad275e57c89d70146239252ec6dd0d75296e2a2841094af1a045524a498ec61d842a1871e912321cc44848a790e6229a523c7670eca284454d85ed153129160138cf894831d943b0864104be33e467f8d030e8a011c5b785ed149128562a481fa941f0b443e748bb871a0e1c15d87670eca1d8c5b48b6b24ea2b3a456c765115921763b3876510b922b645688bb142a17ac5074993872617141c6800b028e015a3e0c5cf151a1f02404c37f071a0b6447b89930f9e202251ec00b09bd28c63b28761008e2e442f68a56945b16fc2db855101c2152a44ec89d18891e9e3d387a50ec601fc3d386fb161928ae3b38763008e2e2c37d8b309453146424748f1908623c43e74a27911e21c2504c60d0e8a270a388c7450e21281665e8c6323f6300a4faccc918d247ec60649d98c2214a41ff49c38e22465c45249b3860a2fea4d8c52710cd26b63b3876516922e242f88a50915b1d9c3b288ac935333ec68a82cf1919264e6818d5512a61f3a4aec20903c5254e68d82cf193d24ce0b880ba925f2dbc54d863916d124863b3876517061ac458148f7945631dc8ee82d319d523d6421807c91e7210c3b387650f621bec5198b390be22c7a3d8c7670eca1d8c3d848f18ece1d8c0fc863914b61be452848438eca1d840238a41108617bc5aa48bb8bda17bc54948ad9562284c2f88a90913b0dfc1c682d91876307c6208c230e8a2d7a404c8091aa5225e20086248e0b1bfc382804c90cf218c24747cf8ece1d9443387cf15e217b4579486f907a123a433c7670eca28b451785eb144d21765818a290bda2c12421c7650ec22904530481d859e2fea40cc7450c8d1a163b287610d0920266a78c891a221d1495d46858d0a202435886af150920263b087650d0a01fc3598aa88ffb00a464d47d39042191c3dcc8a310dd01f61c6837f05b201f403f47b790ce173a35ac6b50e211ec65ca8a5b0be22d3a3d3c76300fe2bac37c8aec8f4b1c1c380804c8f43104c56646418c8218ec023479d814602944e2478f8ece1d844fb89f50c72270a3c6c5290ef718448d847778b7e171426f838d070e0b143b28c591a6e34f468f8cd51a760aa425b86dd15a91da60e880e905da04f2370c13d079e20743d3469d807209cc03792e88d231a4434e85d2821b043419e81a88d570a1c06b4685951246ec553465f890a0a3c06c45a988f615ac2e644918ebe197a20dc69f0ae61d0216fc76305fa1a6437741a983b206a2153c32d0e6509d6966879c823b003c2ec92a2822f0474001811683d7177c1da41b78bbe0ee20c8c5090b2e11d42e641698b624b4c0e0415d83a20c7c0a981908293005c92b410983aa01c42b2819481f30744194806f032903d633a80df09921292043c2f10a0a16c49678138810714340a3404d8ec21d8c07a893314621d843b180f512660134043806301061d945cd800b09fa001c57480f917021a1494f40f5809a021c0158063013a1d8c3b087651736011c3ab83930b6e0dfc0e982f10a0a03d409e87a50f42216444c889d0f1606dc005800701be03740e38a0909221ab437185eb0bda2d5c531878f009623dc23880cc81eb03d404187630ec20e4c2e285bf070e039426f815d03520422043c7610ec60e4c1c685c5029224cc13a88990f4217241c8808701b623dc07a92ad0eca2e6c28282f103aa1d9c0b48a630c0a00dc2ed85a9027905a63b087630b920e441c9808701b623dc07a838d0b8a052449992ad009a1d945cd87570a0a0bc42f482751132225c37186ad0dca018c2db837f083607ac16f8007163627640b489b309ea037c153441b87220e3411041eb81061d8c3b08765173607ac8f186e084eb1d843b185c907220e4c04380db11ee03d495685e9008e1d5c13a4087809a018c07a87630ec21d945cd8757072617242e285b7071a0dfc043815d01ca4adc00380df0292071c4998a0903a6) (q (ReplayFast.packedGroup 6 0x2a8e3b3876507220e34111822107c6180a550caa115461a0c53e53099a921d146a6530789ea0f0a95cc4f525714c161cb85d10ec61d9c31285c90b7e10ec12a8626a603183c56652ff872e1d9c3b185d10c4e18942e485bf133a17443b187670c4a10bc1cb876f00d64bfc975c38d070e4baa97fc0c70ce60dfc1c3823d063219c41cb80bd01ba001c00588f7148717242e28391071a4ad4110846907de1f3c6aa87451aa526a631885ce817b4bb42e887630ece189431380bd1a72483469389a91a2a08fc209838d06fe4c146ac82d91486350c33a8d570ece1d8c2e88627047e2d5c3b78cde9487349c3b28763148612a425784b11aae318c35282b905324c02521c4871a4e0e8497f880f1ab620ec3398a42a60b331433b86711a86356c6ab9303895e4bfa980cb5119bd4bfe1d08813101e1fb441d82970f4a12328fbc4691a9d26a697689a896df1bec8fb40bd8ba21d8c3b3862704aa4bb41f887670ec61744313823f0c4a104c2e485bf180610ec3b781071a9e33ec1c8838d19be088c97c81e30f8e1e0c03b8023017a05845ea499d84aa10ea493c6811abd23be0138cfa83ab1d943b087570b7e0e1c0238b6f11de249c0ea8471019a0bc4282878b07e64bbc1ba813d065a03940d4899ca5fb1a0c3578d5ca5f719043b387650ec22ac431b8ab6a5f3082467d52f580be10bc20652f3a5e62f441048bc4a5e7081c1078cf8a35b077c8d68cfca5cf1d9c3b1862b045e1032972c413083234ac2ef9262a5c7193c3aa433985ee1bc20d1c1a3034e0ce408c52d98ad21542969c01b0769309e2878507077930966128c270b994b3e0148db8a58319ec2a380e1094917ce36e85f2a57f02ec05a92bb8502036a95bc6db0d754ac66f792ad8042402a955c02920894aa61e283c0990f32246438394a54f16bc92352a389521464252529f9e36007c0128dc0a53b0094805529b85a60a5a94bc1c7017509f619b827d07294a46011928d805236f2945c3bf0a1213d265accb519660e52944c6dd0bed4a1e16881fea50712bc347527d85a20a4a93dc6dd0d1549e61ec8228a4eb12bc7d5526d8a26051a933c0231c05498617c8228a4bf13841de52598a4a46542e7840723d62e1292bcb391241493e28c848ca49b3ea406e907ca4873eac06e907ea483004c8cc523989c2122a916c5db043a48ae1f18606a453122c5ffc3c509c20f021f4c3e917fd2da65b483fea44b104c1fe52218ee60e8290dc0251e01026e04d8001012d14ee33d84a5094613ac29d5219889a3132909c2f70ddd0de622683db077d0b861ec83c085bb0b841bc82dca3fb0c148ec51e585a62fea8f1c6dd05aa1aea6f3c0231bcd477e0148ff8a3bb00a472d51db81be130c25251d38bc613141dc51c98cf6037c26392d7094a0ecc27583d30a752cde1e28b36a38f465c252453b8a5e14ec2e651bb804237ba8d2c0150769468626284a3232f000c1dc51918cf6129a664c48b107220d420391a307f62dac1cc4bed87ae2fc41df843d159a1764270841317da0ec265ec3ff197348742464ca98966122a07fc67301fd328e14f91c10529326e1698bb8991b0ee4254848c98ef008c6f04c6f801e0f641db4c5385e22012626c3d3077d30ce1eb83be980f081c0f14bff801e48b25fac7bf06e92c7e58f889297e30f5c1e04bed89522e9a5f4c41309520ee25ecc50b0ddd2f1e00f8dee977b17642e94bb985420a4a5dac2d51fbd2ece0688052975f1b743464ba7963e173a5d2c7eb05252e8629291b0973710f45664b9985460a4a58dc5e716350ad615a81f6972f1c4c2e94b93a3460e625c8c8550fc52e3614c86a6966f2cdc1df4b87841e078a5c2c92107fe2ce62708b38970714941df83c1087a13841ff921d12412e068f587c696f711741df4b71853e2d425b6c4b305464afa5b5c3c516d310f41df4b6189622be25abc2a116a3474c1494b4f8ce605ba5a4c6dd1687217c44686ba968312bc2454b3d8bce0ee259cc43d07852cde21e83fa963f47ac2454b1b803607da582c2d320212be6901848a95e719cc8ef4af1804a3c6252dc3fb234a0e62499c52507fd2486292848e915f1974451c87b10a1228626985e325911dd62b587748dc3140c370489983a2497a0c6c1d10319221603489328d3b11bc34e408783a6021a230c1d108c121063ad88409107074490c446389fe118a43ec1d1243521ce0348a5a8ed313fc3b4486b9242011a172c00f05c905860078160854f1d6c15348698eba4a3242cc05b256d21363b2926090370bd416b48078eca2fd2372c75d0dc91b8e3ae86e2832707440c9419583a206523a5c7590e951d363ac874c8e931d643a440c983aa0322397c75b0e5d033e0ea80ce8197075406546618ebe198209ec1d3027904e60e98138826f074c09b413b83a604ea398c75b0e611cd63ad87348e5b1d6c39647338eb61cca32ec75f0cb91fde40387f68fc3201c3f047f990b2206a3dfc8590f7d1fb63fc87ec8f5f1fe43d747998ff21e623c2c7f90f091eb642687ac8f2f21343cb4783909a1e0a3bfc84d0efd20ce43e8832905b21f441647dd90fa1f72423c899108d205e44c8816909322bc424482b915e20aa3f9c8af0fe5219643988848f5721cc3d5479590e61e5242dc8a310d52156450888290a7228443445cf90ca173a2d8c85b0b61214642a85b0909f) (ReplayFast.packedGroup 6 0x34842918d2e92bb018c1c8838d0446254c00592730b8a16fc26f8391071a0e1c1bf8cef19f233f462784b70e39254e3b187610b7e16dc1c6838706fe001c02a92cb010522b603185c90b8a16dc1bf83ef0776298c4a980b68c63010c2e985dd0bbe17543b792ed0b9216dc1c8837f0c62018c11e8239047e0954456843d14c602dc1df80db12a70104003816d038d22b61c8838d044622b469b8d2312a63002456c7650ec222b452383c507761b444c9895d1a7a33cc69d86dd041229624aeca1123a227dc4ae8cee9423183c5ad49f7a3a2468c0f1839d041210645fc499387220e341c3837f199e33545f989538c1e24be20c8acc8c630e441c682230b9216dc22f83bf078a18c466a8c1b19b611045234631925e1e843b387630ec2254c5238a9f153a2a646918d510c621a04442495392a608246798441183d254e69b8441186d24be3b38761142e284c31b8a108f1f1e3c68149278bc2174a478d2ed04024be48fb48978b5e212a442ccb1073d21ae47b807e8ffb2ffc2fb47a1a5f61d9c3b28761125d1b36291848e8523148c43341f98dba1d1405ec6b91122475a03ed1cd0525013615082908087013402180bd0ece1d8c2e886270c4a17242e285bf0b6e0e1c1bf807d19de095412f843b184a28540358455047a221418c407d8ba21d8c3b38625085202f4026864108264bb403e8677092607e45668cf28927183c44b8d3e83f3041c2e887630ece189421481f90ece1d8c2e88627047e093c5ad91b52586335203ec5d10ec61d9c31281070852124c05e804d0c82104c3b2838d06fe0b6403e86390c7e1b343d08d0b19e634dc16886dd16211e8605e85d10ec61d9c3128413009a124c214810700fa190431f8acc83f317443b187670c4a02f402686410f4101f61c6837f05b21904023807d00fe18d40fc86cd959a34f20fcc6dd0b9e475c42f88271122216c35b84e107820f142fb81f907f633ca249c043017a1b34249810710d5124e33884930ffa34b2435c6cd256a19c433a8673009a02f43b387630ba2189c31284290872031c2df85b70a961d9c3b185c50c724c244788b1316121be427a8d63193e139443548f18c721d9c1c8838d0d0a1d1467f8d3d03f2148c528824f04451b362e887630ece18940218d2b085234ec05e804d0c82104c98044938ce619c469787451a59013602185d10ec61d9c31287650ec217142df8493009a2adc3668953198a19c447887610b7e16dc21481070a962abc93f81070eca1d8455b804707220e3449349538eca1d842498ab7008e010c1c8838d12a634b408389271aa5254e3b2876109262adc023804307220e343fe810700fa249e2f685eb142e49e454b48f19a56135452b47fd99de0e341bf82d916be341a366c49300860e341bf86770ffa0b646778d0716be34b2249c043017a1d9c3b287630b8a16fc1c6837f092619cc33d867705b21ff46778d071a5a135469582d10d9a2a243408a8a8ffb17443b187670c4a041c21486770ce602f420987fd11e233f23fec8f119fe33e43fe8cf291e307ec45dc067062e08f23fec60f0dba4bec5664493871a0dfc16b84928f1f008c5f046859a06358c1688d1a8927010c05e85d10ec61d9c31287650ec216fc2db8493198a19c436b86851176254c3fe8ab315621be43c78aab1a0e10a42a547fd92a613843b387650ec618dc3fe8ab5153a0eec3018a950bd633e464482cf1a211ff631b87650b7e16dc37c87fd155a2a6c200854a9177345c64982cf19f91ff637c86810f1e343c24487a7a3d626a23c7c6f916de32141678cf68d0b1d9c3b2876315122a1c545863715020eec3018a7f0bd635546a08d511a221be45b744938ece1d943b185c50b6e23dc5448a8b0f1e1d143428d2f09ea124c15689270d991e3e3fe8cfe8e3b1d9c3b288430c722ddc52585f116891b3657e86391505010e3b7804288d309bc6a384b118c909be25784b718b9075647b87a68087010c2e887630ece189498292ff072e02f420992ed0eca1d841c3837f00d608f418281d5154611a413783190d9a1b5c38e88ad078a0eec523863324e11c7667c8d551a223224306881c8d9b19f42a280e110e6001c40485c90b8a16fc1dd83ef147a1282137c06b047a19dc50a871d19fe33e45548685077622b20eac2c7260a17443b187670c4e4bfc11f86cd07861154137802703a91b3636692a48087010c3b387630ba2189c1278aa2808702f4320930525fe1d9c3b185d10c4e11a4021867b0cee1e3c50a85bf072e171426a876519f233fc67e8cf7183e1b74257845516c51e3e2df83970b8a13543b2838d070e097c1278ceb199633e467f8cfd19ee0af4384c2a10dba12bc56a404388d217443b187670c4a4c1421792ff072e02f4313823f08261d943b08391071a0e1c1bf8ae7198a1dbc035823d0632010c20084550e121e3c00380dd05ae1b5c27083bb1176097c67b8b61189d1e3e3b287610f1e0b1c36b83bb132622ec12f801f178922ee6228c1f11e230da3c7c1d504be09be6118c1b16ae30fa0eacceb19962d5c67e404380d608f432087610b9217141df8a37155222141f7817102e61c24015878f000e0d3c021800b117618e413789f703a92b9e05e92ed0cfa1dbc3b28761071a0e1c1bf82bd00d608f418c887308aa227412f8ceb199633e46818cff19fa0a8436e874515cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1438285d30baa348c36e885f0f72223440c8b390d6d1c16063920d19a21d9c3b185d10c4e341c11f82a1241118ce0268633018e483466887630ec2475c5ad91c123a21c142e88721060a472c6834705818e483466887670ec61c0e313823f0eda341a319c0c7241a0134668817f1a4e19fc3b38761071a0e1c3198641022214642008543057a341c1e18d21054213842478acf0f4e2b42026c0c70e06178403588ef009a0efc1e1840d15520f1427084130c4214641ce823b1026203c18287ed1076202444e8cd8809b16fc90685c5018e19fc47784d50e061784035804302fe013411f8621045a190420785190e12257425787a10f8e1c1466f860d19cd1c262e78b5b0f424744478470583ce0a8459687051a3501360bf804308aa16fc90685c5018e19fc47784d50e0617842e8806b0baa1d9c3b1862b0476104c2008305022210f412e87650ec21c2436982c7135a01343068a92809b475c2e791c10ee60e842578cd9009a343a4d6cd431ab64c0c68a4709935a289c1c6867f070e0af43b28a05142628446a78d431ab21c2468a4a138eca35346aa8d630e12346a508c8190c1a28446a449ad901a46541d084af12bb350c3068d4c91df1c0c2e8804304ba26b422a8a4902fe2574513919515261834477495d88aa10f45248cc502fe2574549881911dd281666f8ce31032339a4fac5c50b7e000c00584df094526b638185d1149201ac2ea817f241a17242e292f5077e0f0c2068aa910e60f141f7849b0826188428c839d000e08ec406877300160c143d489f5140a22b630685ce8e071dbc06388ad0e061d9c3b18627047e189420989ad14260e741d083c5095e0efc6a684010221284e50980c70ec61d9c31284130c4e08fc38188ad135a204c4078a4f1076079c1508d1b1a1e12bc92781109427031c3b187670c4a104c313823f0e0622b41c38391135a0e341bf8cd919ca12bc08883a10802203c1e1883b247126b630689ac942312bc5ae49ad8b9e2d6c3b991d1074212bc478ccd90eda343a456c04302fe0e441bf85d310de1154135486f8786126455447038ece1d8c313823f0c4a104c063804302fe21bc3b78cdf045a174c33d8d5b1a2a0a840f387c723a21dcc5ad839d0e061fa2437c17f0ec61d9c3128413018e350c25783a1101e20ec0bf8d43091613841e1845511dd18fe24582a1257911a622a92f482ff1d9c3b088f0818f483431f80c71a56010c1bf89ad08a611540358d570c1a10f412e87670ec616dc8eb91951076289c40c8d5d198a345c6a388ad078a0f04270886f0916123c0e585d108d214642938627198208b40bf48ad8c7e031c4d684530ede33846ab860d16b647442e787730ece1d8c456862b0c4a08fc2ea91ad03c526b631f80c70ed6355c306920d1a56010c4d692e693ef08fc0f149ad88260efc1e29270818f031c04086710cea17142db9306818f1d8c3b385dd0c4a10bc040867108a6115406388ef0e8a25765308c4091df23bc61d477598061d14604463f8c7e1d8c3b385dd0c4a072404086750ce248342db838d06fe1dbc975895d15521dac6ad82d90d0a01fc3ba800b1485257622a8a928c7f18fc6af48f188a61942456d20d1a56226e209839c8c83010c3b387630ec218ac312822d0ba21c82088c0430ece1d8c3b0871f0222174457f463f942a33f231ac86f1a0d057e2578ba68087057c02187650ec21dbc03585d3047a08e41828621081e146432086350c7e338c662889b0da2336416384e123e6333231fc51900d608f4182863f1412339a31fca15199518d60af806b0086174c11c8621081a020431a8455187e009464946358b92057c03580430ba608e4310840d08aa48342e285bf0b6e18d4612802719dd18e68d98cee8c6b057c03580430ba608e4310840f047a0e1c1bf86390c82057c03580430ba608e4310840f0baa020490685c50b7e135428c8239047e22b425787a10f8e079c14c88f10b9e18fc31a804691e31d943b18aa0915b350411c823f115a078c1048cf68f4347ac3b987a0915b1f148e0823d060a22768e58d0e901312bc244464182be01ac02185d3047218842078519047e08f4040876f241a4bb46938cdf1aae23c40f187c70ee647ac3208d430f4312bc38ec39f17fe1222320c38706fe18e62a185450631057e02192ed0ece1d8c2e485bf0b6e1dbc2e985d50bbe1774318843b0c5608fc0af8c031a72349c66f8d4f1aae106447881e30f8e1dcc1ce83a1078a0f2c25b84af17aa318c6a1800b01be0efc4c0845e82bf057c318c25500ba08e20afc6310c821dbc02185d30baa0e441c682230bba177c97687670ec617242e285bf0b6e10ec315823f02be117c3d08a370c721c7412f81fb188a30bc6128c1717ca1544294841916b11c766798ccb19fa183c34192088c730e341bf88bb0c720b5c44d4639948222720afc7670eca1d8c3b0838d070e0dfc0af86d1057a0b6447b807f0c722c0c5898abd25fa2c420afc063047a0e442e485b706fe22b438e80db0166071c03183910b92036c059823d071a088c2e285bf070e22ec0b6815f057a2024003921f09aa045c00e471d80c608f445684e107220e34111895d1176202438e89938016497238ec71d1a6e348c6008d4118be10645b0471d8b8a16fc26f88430e3a18e44c94809998a20224c9c5bf0b6e152c23489ad1a3e) (ReplayFast.packedGroup 6 0x4443b785e902ca012468d807f07b21e3a0b2c76f231d05860a58a8d009a011408781110ede17a42e485bf07220e340b0843b0bbe174c3388d5f02fe4a1402441618bd24a546af918f0091052e0268045021e04441c3837f063201143b087650ece1d8c021822d0c4e174436884e1009a18ac2e485bf0bbe10ec96a8413198a21640a58d0f1a0e345c1378af8829701340228cc5008608b496a87610eca1d9c3b186270ba21b4427086d3058e18ac2e485bf0bbe10ec42c814b0bd2104c182810f02220a5c3f587e30ee647440b086330e0a34aa0b0c1611a4209bc1cd4161a3e62db42918c688297342c69d8d3316da3162087ccc50b7e16dc2a58a770a9901fe3b38765071a0e1c15e8ce705422b2450d85ed158d011602187630ec20114117804503aa121c2f4804d0b7e16dc1c8838d0ede1904088818d0872153418b810f04461d9c3b185df0c4e08fc2df8487009a16dc2a680670ede17242e28391071a052c0b0807f000e036c06e814705c9058603380430b7e0e1c001827900320efc0d480b102e9052e02685c90b8a16dc95c410f8ece1d8c02281d5090e06342ef8627047e16fc02685b702221534033838d0ede0e1c15e8641087217a402187650b920e441bf826904460b6406b816100fe09e41d687cf11ea043c3588b53147e2b245a3868725e1043e620801f17b901fe1c6837f05b217a41c88223070e0af424385c50b6e001c0b080dd02ca052c27a88f710ba01fc6ae8ce316ae346203fc07f0eca1abc272897d123e2afc0738c48808b043c02282e7808609a4549410f808a358c0878d5f0dba01346ad84930ede339c42f885b0bee0824681410f809a01146ad8493021e17242df85dd0ede4b549318ce7047e0954209843b159a482421e8299018e0efa0eac04503aa35341738aef1abd0b9e02281d50ede339c6b186dd0bd21d941c8838d06fe340c342822305b2082451741d58bd21d941c8838d070e07546a482e71a8e1b743b7818d19b20af468782a115920f645e7822b041e288a173c0430ec61d84117c67325aa08b439041d5821e19ec935808103aa33f20fcc60f2361075633d926b0ec21d8c38f85190e420c1449386410ba6104c2ef87670ec246c430781d50ca210f467791b707f1075666f8d271a2a0e7440987ed2395043e026810f008a34fc0ea8d3324d633ca0eac487031b01342e485bf0b6e1904088843b0a9a059e18b8a8c821f01140268d3f1a7a1d9c3b185df0c4e08fc0e48d3b1a161dbc66a92b316ad031e3b28763252a0e8c35240498c72043a022c0c70dea17a402680430ece1d8c2e485c50b7e16dc3b7804902ce2a340ea822f000e09e41f7843b0016011431285d1031a4a543bb86390c2214642a5919513ea101c1dd876b0eea23dc1fe841925ca34b40fc8d26831b0e341bf818c84f3177c1d39262821f043c3d28a3083ab01343b387630b9216fc3158627074a10ea0b3c04d00861d9c3b185c90b8a16fc119822d0c56189c1d283ef161e10ea024c76f018e1bd42f4804d00861d9c3b185c90b8a16fc1c6837f000a000c51681d5045a18ac96a8627074a4a4c1f7843b02ce024406888950092063616d886a82cf000c1c3837f02ce0c62024c06d00561d9c3b287630eae024402580490e061be41758a5f15ca29e45ca89af140e24c413c832305ce05441a980e703190bae3b1870905de256c4888a250aba0ca417542ef8ece1d8c2f682ef15c224b44d583230a0a039c2ae92c68e131d9c3b18a0d0bda29d2381c7670e061e9c3848a710bda282a3d3c7670ec62e2c2f68a548e130cac3d389591442243c2b382eb85d61c223d3c5ed05de268c4948adb0ace1c2628280e7258d1c0e3b387650ec62e245c78a5313fe2694539892b15ba09e41a9832905d2039c44141d5809a1bd451681d48c731d9c3b287630c721e9437c8b3b167e17b451d46398ec628ac31c85ed14aa1bec51a46398eca1d8c5c786fb166507561c6837f05b2075231ac87110310e663088acc818f05fc063804d00861d9c3b287630ec20e6468f8d3d0dba2d4c5aa86fb0dee2c842e7822d0ee6226c315439982fe031c2f48611073234b43b786dd10be216c31c85f687331844063867f00861d9c3b287630ec20e341c3876f0c6a1b745a98b550b9e1bec3b98b21045a18ac15e841315921a1c1cc46358ece1d8c2e78773073a104c20c862b04aa30220bfc5df00861d9c3b186350c4e08b40bf46358bbe1bd402680430ece1d8c2df85b70ba6189c11686350a9612641e040c78bd201343818d3b0c2218cc3db919516b6293c20391a3018e1c1469585df244a498a382c7670ec60e7420991ad13ee18aa063c04d1a76010c3b387630a3205fc2918529045a351c660862b0c4e038420985d10bbe12940638d2a8e072bbc1e085c50b6e13d20bfc7a50ec61d840bf46b78bba1bd402680430ec61d842df85b725aa174c11686750a9618d43d2817e8c6b1d8c3b08b1d169a1bec5a546338ede33820bfcb250df22c8a063c4a9073101363b7920d009a05fc69386331a5e18340638cd10ece1d8c3db8a4f0c6a17443814635a41a05fc0268d270c6634bc30686b71a42010c12e87650ec21c143a28d2d0da2138431a470590be1ee42e791eb02fe349c323843d078613845148aa88d6f48340bf804d1a4e18cc697860d018e010c12e8cc51a5a)) (q (ReplayFast.packedGroup 6 0x1e9e3138629067615dc3a047a588ee1934141866e88fb11f433747918a0e165c1ca478f8e9e1b423c0c543081d16561ac859502e2071a3bbc05901a200241738093067a0692119c0db01aa0a04119477585ee484c37986c324451dbe28586f08edb0c04403476b8fb609023b3c4290819145e28b81468bf317e42e941bfa51e04e2060c7bf10ae03040df4765921a287c07489548ec710e48d2476180ba08e41ab823a8eaf198c32a47098ad615c4252427d8cc618a2017c02f04f91c1601791c88a7700bc29d45a9805e16a20c8c02f032117360179244872b00bc2e642c3805e0e52160c2c307020b02381c66f05061ade12482388d0f010c3454685895246721bfc37f1401190656b891b01d225c231cc151132118ce347848d0bdf47ac44345c9970212322e2c7c9073d16fe28c91f88b6f12cc8ce44fd895e2be224cc2a300f9124e4cc89f1029e2c9a236c937137e054c4de440581a201421d3c31704750e962728ba68737006c0f94393a32a173c2038391a3d60ffc21e91f907850e362708c7b07850e1e167829286ff2cd40a789a685df037c90742eb80ba0252173c00910c10ab63c883ce84f347440f2426f8d061f040f2423380c608e2117c525091907ee257839e83c3470414941978022065c06e811a83ab1394433418d80d21514207417f93c62744093890482cb468c1d041618df227b20a5c06b04750446035823c821f1dcc1cf4107849a004c0f9410584ba4a1a063c2d316850136356874a80930a8403e404780320ed2021c85516b500be3b387630086013401783c5018e012469b81071a7e011c313822d02ca210c0a588f30df62a12023c049009a041c69f80c71a6e00bc3b287630ec217142df85df0bba347c69d81051a661354257810f008e17ac5be86f916fd011e3b38763008e1be45bc410f809201342ef8d1f0bba34ec0828d33095e16fc2e284d5020e16dc2a580c71a6e00bc3b3876516ea17ac5b94105805e013402480c71a6e177c68f83cb17961dbc2ee8cc50eee320406f800b13020412083c76f0092031c02680430ec61d842e485bf0b6e1904088810f020e1c842e98233062e177c2ee854d087620543bb4107809a0124088810f1a7a342c3b78cd5018e34dc0178765071a0e1c3398d3b057a1b74150816515be288a082c025185d01fe33b84f48093041c024807f0bbe1d9c3b18627047e0414209876f018e0e441c6822302c210f401783c502fe0754566861105ce06345a791d119d61db467e41d5805e0f14083843d02c21dbc02480c707220e341118105082601fc02185df02fe1d9c3b18627045a052c421862f04122b34519861106420d2417381fb029a0c3c20e87f3115622f4399859f0e9905fe1c6837f19962b343088ce714f60b646668a0f19c501fe08284130ede031c1c8838d04460584083843d005e0f1402687670ec617242df838706fe10ec12a805d151a189c2e8807f199e0f2c5e08acd001218441e0800719ce254c0b9811080ff0414209807e820b00bc0b0876f018e0e441c680490446052c1e2884300861d9c3b287630c56190411682e711e61bec2f785eb147101fe083843d159a18440c6817f020a33bc03f8d2e82ff05fc67e807f1abd0636083804908ba10f440f818d07f2311428c8110820b468c1d091d1005e05843b780c707220e3402482230296041c22e83c50b920e1c1bf8105096e1a1c06b80d90726079402e805504122b7c27e8c4e831b041c21e881f07f2146408880271a05041601781610ede031c1c8838d0446052c1e2838706fe47448d183a1096e1a1c0f2820925e62b7c6278053020a015a0b0c107009211740638a45186d012608380490bbe498c2098b9b0092177c01783c500860f042db87670ec61d842e2860f0c22189c6ad822d02221014390849909e90126024860f0c22356c67d807fa4d60632024c107087a012403f9195195a33bc20381fb07fe14a46974049805e0f143b780c707220e342e48107009a16dc22f804304460124421814d015e02c404e843d04ba1d9403f91950f6e349c6778a270fa246cc32281ff08da17ac32d834d004626e446b858b037e03343bc87bc80ff041c0638049005e1dbc1c8838d0446052c1e28843087a1d9c3b19195080e0fec1ff841308321be4315864104aa3032024c107087a031c691804900fe2b320a5c3c50eca1d8c3d885ef0bd6297a083c7e9005d031e01783c51631011615481e4805f052c0838045029605841568d41009a34dc2ef876f24c64b545a78cdb082610e411f8d5518021adc308852307b2031c1fe8bd10532207c3c091d100ee00bc0f04161808a354402680451a6e052c2ef87670ec61dbc3138cdb047e07543b58d4f0c1e1f040b041d5808a1dbc66d814b0bbe498c3b387630c4e08fc209843d03aa207c8e8816083ab013469b83fb07f2184428c81111aa905860f382a11a21052e02687670ec617242df814b0baa0584313417f809a1d9c3b185c90b7e177496a8161933a18920a5c0451a4601fc1ce91a300922d6a03fc04d1a6e1d9c3b18413083218ac12a8c008093013469b86111aaa06349358cf8808b01343b387650ec61d842e485bf0bd201143b78cc5021e04440a58a8d02c201fc21d86250ba21b44270918f009234fc6a68d2f181a12bc20c839d2402122a03fc1610cfe052c0268045021e) (q (ReplayFast.packedGroup 6 0x75c0ec8179195632842e3838b070a17041c7837d14ee174c65f8679196a135465382bd095e0a84569464783ae07640bc8cbb0b720df43a98b2311da10f4663860d164209741ff8821104e1ee4323864593521912476c1d703b205e45468bef198e07745548caf11da29be2208adc91db07740ec88ed16ce2ca44cd86fb00de01c45b28a6f0c462d62591c5b906fa1d4c0eb81d902f2331c1c58385071e2c8c60a8b25195e148c65a867907160df427882d70db12c9622a8aa896470df4590838f013a09aa590c1d703b205e411e8063163330540128c6a962729dc3a846538cc6194a588c67909e2129a584c45708212c0e13d865c915f09ec23888ae95fb14146294ae78e8a1af2572c05f085e103a570c2bb053e25aa56fc21d03e52b7660a806301692b6e2eb86e70c052a9655283fc95af0b4403e40c1868e030236fc347063e1b7c060c0c10fea0c3a501c523236105761d7815c82c3058438086fb140505860b089e495a316bc3994aaf91161df45574acf83ae0eec22989db0bd634d24d3c9a708e209ec4028375030e062c1f992e102c606ac09c49a784f6269a564c27b0a0a0bc41968ac9134f06d40d981af06ea0fcc97089a695930cb42b3847104f6141417888050b6206c40d6877d02c6060c0434ab383ae27940ec83530696042c3638aea95634b841f9850315612ab62e381d705da0ba44db89cf0d361db2542c5c70716075c45f88b70e961ab4377867f0d2e2aca362c5c70b720e2c1be86c50de22a143774a2383ae07641a1834913aa1d1e363810a8e630bb413b803706ea288c1f98aac8923075c0ec814f0d8e042c0ee88d108e20c7c2e3838b039a0b7c37892131536280439185e90cfe358439888b3116a21ec42b874709211b1e2e385b907160df436386f1150a484a563c38b06fa0b6255ec5b906fa2ade3aa8753156b19dc3924ab38e622802558c03908de2abe09e8aad8306033a511c03704ee288c09e4aab8d36267a551c1d703b205540a9870112a12a860ee81d7119e09ec4f34a9f83ae07644f48151131d18e60eb81d90c712a760ee81d7119e11c423289e70c92277a47fc1d703b2076c47f81511209269e0b18183027126960ee81cd03b2076c4c589a7134a232c48089a3060e0c2c3ad82f104f611c445288810cb927fe4d2814f13fd2a6e0a785671401242e0eb81d903b6242c0a78900953304841718bf503812a5e0eb81d90e0e1bec1bf49eb83ae076437c86398c7227aa54ac5b90b96018c035845e952700142a18781093e15c4545c9f5072903b607683a093730efc1e183c509c226e2544ca891f3212c486c4a89895e12cc7c74a878ade069a542c0ff0ea12a0e2cd81c695030bf434d86f2850f0a1c06d44cf8996133c1ca4a7f8852103a53dc269047929e61e08475078529de338808094eb19dc3934a73881e11cc2084a718ce61cdc3924a61801e0eca52fc4770cdd296633a892694af12bc5d74a55801a2602529c26504c20b0a528c29f1497079c524c295047e0c1411d479187aa0eda384c4730cf61c2433d91910f221292523c4b10919291627883c294871e543e24a418c22148c246920b0e1d28fe3b38591081d28f61eb85d90c0d28ee0018092947312c48fa4809895e26bc4044a3789ca47ca519c4b1240928c616791f2945f07740eb80b4945b07740eb8a2b88aa02d2514c2072531289e5db820718d9289637386a294474bbc60941bf86ca0d9c0df8194944308fc0f34a1b83ba076c100803700ae2eb250bc43d0169285607480e70b89284e217805f0c561c5c20740af88f202ba019c7970ee603c4019839e9423004c12d81f6835315bc0d44a0f87c60efa506c055009e14242418394892309ec238849094170bc4282813b18a20332503c415082e213a17ac2f504fe08a2502c527091927d62878507078127b627783c2937f16cc2de845e84b3096412b82c2937b12bc4dcc48b135f48041cf492d889e116c496839507aa0f0220dc33b083521b63b9886c935b019422a840c925b0eec49692d30ae21fba4d5c3bf078614241f749918f32204a4b8c57b034922762f381f4849b093444e495d8f4a093c11c495b849e1784314495585ee0b0a4a9c5e50751227611c823b0ec22272057c281015e035a38dc5930e361d4249bc363103d24c600d85e700d623bc0fb81f304760cbc47a492d8322165c3f78507072924ae00d85e7167a103c969850f0b2215a423a839492532184554891f877e0f0c3f9c58f0fe5246e20c839c91e3093c2f0862c913b004c1268107113a23c40fb49118a4632f2487c523091923de12e823891e708ec11c81f303ee23bc19788f291e30cbc47848f5829608e4479c35711e309fc16148ef83ee0be40f948d7801a08640f945ef891a17bc5d748bd87960e7244ec24d0026041c17c81f6912b120433748838ae20e52438c1f3066e07d2435c24b07060ddc433c2370476018c135486180d6103242ec47308bd16762ce875290870ccc048481f8b3a4b8a40cc54323210cc611e83310471201e29683948fe714242d4433988820ffa175c2f706721bcc361808084a7094c0b5c3130475025e12a8a8d012e0bac199816b002206923f4c42707aa0e523e7c23d0f9e08e20e5c35903951f3e142833105851f262468799107d1ef6900848c8f63171c0ee85c103b6013c007800b09ad) (ReplayFast.packedGroup 6 0xb1426f81df0746090c58e8ab10fbd0c9633f81dd11d206545368273064a2cc43ad818903b6248c06085c7071607343798ab3109a17ec51a8b1d05da2ac41ba41b58cfe0774474819514da09cc1928b3100de076c49185c707160764593809b036a191c379884d0bf6286c51a41b583ba23a4235819514da01bc139867f0312076c49181d713ca03042e3838b070a170434186810a0a0bc45628b2b036a039416284df03be0e5c91d41b58ace1d6c43e81b51131065633f818903ba23a40ed892303ae279406085c707160e140b1837f0eb6159c084836f04ee09ec51a8b31109a186c3238b270d0614142358071158a07a416280e5032a22643d981af25de04e2084c16306fe159c0ee88e903ae27942dc85cb064a2cc430d8b2708d601c40848779105a032c20f809d0142028c1f88a8f16520dae326845e82130774474816306fe0c94598861b164e01c40c481db12460e2c1c287b502124bdc07282bf15890c962b3875b0312077447481db1246075c4f280c10b8e0e2c0e681d9159211c432386f3156617a4576887f110221ec1f988a511c20b8c51a81790eda1b1c58e810b0a06162c42841638312077447481db124618643118b31164e01c42b281630f6a0654072832501ce2b12192c38b070a0afa0b1c1dd11d211c413d85b90b961de4416887b02c6107c32e809d08820fc4317845f16510626060836b06da0ca40c48325030a0cb45368ac5166a186459888e503ba23a423881db1246171c06792e907e613fc282887f1656191c33085e9150123960ee88e903b600b449148d58e6a11ac44b410384f611c408148a383b20774465898b018209cc13d89630c322332422c5b906fa0ea43a8482b8c2e27aa396c47111462bb225cc46b00e2212c415841e818b075c0ec80c114e2238c0758151118a042c2c0875903ba233c2ae88ff0cfe07340ed86970d32045c4f089c909fe03a417480c481d7030447188ff14e219fc0ee81d7039a07640ed88c7127e23142c1810b0eb21cb434b8699022e26244b5855709fe0ba407580c598ce14a42938c5709722b94422923d17ce222c42580c502791cb60eb81d9127e0d4c2c181dd118e23fc2e3838b03b618e44f5855b0e5a22ac45988b910f61d2c3a686ad0c5e1bc42f48aed131a17f42fd88d512ad238e538867f0182171c1c581dd03ae07640ed815302aa230c47c88c502161c1c2c0834911c62544190872f115622cc45c887b0e961d34356862f0de217a4576894d0bfa17ec46a893491c7075c0ed81d911f21a5c34c8117128e24ec0758c668557075c0ec80c114e22314085894b068e242c33f81cd060e2a5c18686970d32267c4b782e901d6491c91982aa919b075c0ec89a3029e27f201ec1d703b203042dc837d0ea2042c2e3838b0de2242c0ee81db0cc617f42fd805711c6233401b803d11d5238e0eb81d912b2053c4db48df8752237a470c03705da033c0c488a491bf171c1c586f103ba23a40ed89230cc617f42fd8a3511ab015c01b88cd97be2f6c3a28bd2918b16e41be8b128c8f03043238b3286ff03040eb81d906fd219e2e3838b070a170407280e901ce0afc26c8ac28dbf0e3c1be8866846f093c11b464783ae07644ff41798182075c0ec8aeb13a205444ba40c183ae07640bc80c1151a2fba30ec05f081d14762098af88a3718745cb41f98e4a1c8c33b881e8183191c0608aa900d604440a5840f0c461c8c0aec64f157904762ea86632446194c38986248183075c0ec8179195e32943238a71197e171c1c581dd06fa030420984191956177c08e8cb70de6057411d82370c52018c3d28c15244e330c36e8ca705b20b444eb415d83ae07640bc8ca5023a32dc1c581dd071e08fc1278ca1044608240f191d116b60fdc4ac807111a9047620c8cab194a104c08e8023177503060eb81d902f232bc32380c114ea1d3c65d860f159a07740eb843d14dd03061c585c70c8e29c437781d703b205e466181f9195e32940368cbf174616e40e6837d03b6329c16c82d101821d54317815d0a3623f44be893d0a0a1b742c18cb70cc6488c4bd8713115e156c4bf451b86fa1bd41c581d7070a0e3c037855d0a36160c28e89bb13a632d431087708a37329c1c585c70dde330c36f8cbe82bb07742e585c111c2239421d86dd0bbe32dc33191e881830e2c2e3864714e21bbc0eb81d902f2330c65f86f503ba0e141c7837d0e4e1c8c33d8cb50a36147406088df119a231447288e7063e0d1c357830f16da05743fa40c19746075c0e681d903b61b7c47e897d12ee24f44ba85050c46030418e895e8dbf2e8c03786df049e2d5c65046df80de075c0e68a6913761b7c53241f983ae07640bc8ca50c8e0e2c0ee837d03f21c8c53a8cc3194e0b6416888e315ee25e4311806f14cd07e60eb81d902f232bc32381f911da0e2c2e3864714e21bbc0eb81d902f2330c6528cbf06fa329c16c82d11616488c36e8cb691db075c0ec81791986329432386f50e262b1c65382d1161a2bac4ea8979065a159c1a3830f054e1fde3fb88b683f31d3c0fc8cba8c8f075c0ec8179194a075c0ec817903ba009c60a8063142e075c0ec817900c6331c3238cc314f632ec11e825d0c6b183431a464783ae07640bc8b210c8e09a458c464783ae07640bc85b906fa32ec3a98b2311da2a5411d824f0c8e32bc2078a7f0c42)))) (q (q (ReplayFast.packedGroup 6 0xba44bc864712de1b1c085858b0e96215c35684ff15561bba084c1d9007a262c0eb894b068e076c48081dd119603042e381cd0b5a169c235847108ca124c466899b0c36185c1bf896501f21ccc45b88a505da0b8c178895912f2191c2fe82ea81f303042dc81d703b20df437a86fb0193042c3248752807b03040ee81d70212242c0a788d101f2062401e83670616288c323850503160dfc54d82a7116222cc9778779032a04f409d8183004a03220cac0c10212053c0eb81dd11a2242c07c8189007a0d9c185818b15360dfc15388b5156227bc459887b068a27141a189d5005600dc4db82f50bd217fc57688cc83170304084890b029e03e40c4803d1446191c28281d703b20d240858345138a0d0c4ea81dd11a20c7c2dc81cd0b9606544668471036a11b4311861f13e201c42b2818b10fe0fcc41788570196107c21f809d07e227cc327845e831707740eb88d108e216e41be8b030c5e062a0dac47100de09043ef87db07e621dc0678661005600dc2f482f5136d06562dc837d0c26192c0c5c753244e1d520c4c1dd03ae0304084814f11a207643af875b119a280430b861913e2026c0388b9e81f307740eb80c10212053c46885b903b20df4139826d04f611b44e288cd0c3203e43258ab681f307740eb80c10212053c468827b119a0764139846d0c3627c4038861906fe1c8c0b08a8d181500f60eb80c10212053c18f890b039a07641c285c1007a16842d284fb09fe141428189fb13f2191c4f786c5155a042c4528a850dea2a5c34b8740807b075c0608109029e242c0ec80f905c60bc417489d50c8e273c363810b030e0dfc54d8723152e0a9c45a88ab117206242c289fb0d9200f424888cc831307740eb80c10212053c46881cd10ae11c43a588cd0d5a00f20c3c5c7070a170416f869914ea1d0207cc1dd03ae0304084814f11a20c7c48585c7039a07642e58801114a491c1ba87dd105a21ec45b921725c22ac44f781890e62062c07c8805153615940c38561092604f44fc861700560e8c46683ef0bd2040a07cc0c10212053c0eb89b713de0774468831f0b960e3c2cf81950cba23342ff866f01f20dfc39981610c92192c3ce89f281f307740eb80c10212053c468831f1216076430c861708da27c4037824301f2285421041958b3e02740eb80c10212053c0ee88d10b7207642e5837d0c5e110c4f9845f07e20eec4fd858502161d4c3aa86770e4a146c4f88071083d062e0e68109063e491c0c488a5116e200443d877903ba075c060814f11a216e40ec837d0316032c2cf806f00e211b424986230c360dfc466873316061bd40b0862f0ea506260ee81d7018204240a788d1063e076423584710926233430d846d00de1daa084c0c1071607740eb81cd03b20df40ed89e5124623a40c48195036a0c94323875d0a0a04242ee8a71108a042c1a9858b134e2cc41b885e906962ca43d28a8f14ee09b40508a9905b205e21a5c1cd0182075c4f281dd11d2076c49183250c8e1d7428281b50312076408485dd14e221140858353134e2cc42c5819508ca028c0c5827314da18641bf856710ae22d439a418b900220143bc818b019504260ed8923064a191c282875d036a06240ee88e903ae279406081cd03b20e142e0810916622b2413d8471134e2cd41a981b1035a0d3c1a587410216282c54781790e2600ac01b8039146a2c742fc82f48213075c4f280c10b7207642e5838f06fa04241a9834f02162a3c325866f08c31d4c3aa81638cee488a084c1db12460c9432385050eba06d40ca818903ba23a40e681d90b960e3c1b885e90cde058c4528109116e29b40378c050136185c1bf85670e69058e0ed8923064a191c282875d032a06240ee88e903ae279406081cd03b209cc1368a6d151e058c30d864b06fe2c9c08585670e6a11ac2c5889686e31d7442086e5166a227c30c88a504e629b2192c1b5032a06240ee88e903b6248c06085c707160734559832517521bcc2f48103166221342fd8a3500ae00dc5eb432581822acc0da81950312077447481db1246075c4f281cd03b21774538884502161d641928b3104f6269c45285a509fe22dc59587350d2e2cd2192c1d703b203042ee8a71108a237c08541b5832a06240ee88e903b6248c0eb89e5018207340ec837105c60bc417481790c8e2b14363810b0b1606d434c869b06fe2cac2b384ff01d21cd423088b500de01c442b8a6d092611c430d8b30836b076c49182f10c8e0b8c0bc85c70ee906560ed89230b8e19fc0ca82e305e205e43ba8646832b0e142e0867f036a2cd43a081db1246171c0ca80e501d22cac26f84d9037f177c3b8419583ba23a40ca8a6d04e606240ed8923018207340df85ab0b4a141407c8647075e2acc1ba41bf870a170433f81b5166a1d040ee88e9032a29b4037827303b6248c06085c703ae07642e5869d163a06fc2d385650ac24ba42498b2b005600dc1d18a3507de135433d85f8837f077447481db12460654536869d163a01bc139867f0312075c4f280c10b8e073407c92c70f660ebc01b92ef146a04e43b681ad0c8e1d741ba41b583ba23a40ca8a6d00de09cc0ed892303ae27940608567064a191c28282f1036a039443e81ad037d06d619286470d022cac3418ac503b6248c17881b503ba23a40ca8a6d00de09cc33f81890182171c1c583850b82) (q (ReplayFast.packedGroup 6 0x5e2062c0eb007a0304026815103ae054c4f4855d03b2172c1c7867f0bba29c442280c5021618e42c089eb065a1cd445588b901f20da4550874d0bfa18bc33740f98cfe0134060803d02a605440eb89e9018a18e4196855d0e6a22cc43d88ab117207642ee8a71108a042c4f5858101d6077446785c7071603e41b3874b0d5a1bc42f485fd014619844f340f98cfe0134060803d02a605440eb89e9018a18e4196855d0e6a22dc45a81d90bba29c4422810b0eb203ac0e688a501f20d340bc40f983ae076c48281dd119e171c55889db0c020baa075c03d018201340a881d702a627a40ed890503ba233c2ae81d9136a00dc075867f0bba29c442280c5021618e44f5832d0e6a2f7c45892ef0ed2278434d89c901ce319c07a87b081d7030401e804d02a6076c0eb8151120a0774467803704ee27a42e3838b03b21bbc37980a301d6033c037807108da277431192230c721afc36186c10cee05840bf8c9c81d7075c0ee88cf0716171c37980a30bd2076c482803704ee0bb42e0878b07e64bbc40b887f0ed219844f089e70bf6276c28183d1158204f2051c47108de279c2fd89da809b00f406085c7071607740ec80a301d61bcc02680f911fe231c09b810908e211bc4c685fb130504260ee81d9118e255c01b82770212033209bc1dd03b2231c4ab803704ee0bb40eb893f0716171c37985e9039a0e140d581b102ba26343af8aed020621fc44092e10fb204dc10980e503be0a94162896a82bb07740ed85fb00ae2eda084c1dd03b2231c4ab803704ee0bb40eb893f0b060e2c2e386f30bd207342e081db0f160fcc3be92ef102e21fc330898d0bf6015c4c18b9d0a060f442d8813d072e155c07284df131103e61c585c7007a03ac37985e9018207740eb81d9070a076c0aa88c311f224d41768277006e04244a685fb0cc6015c4a08bd317ae140c23780f90fae084c10881df02ba03343c592ef027a039415482c5127505760eb81d9071e0df404e825f04d624e207cc1d903ba075c461846f03b623e428180f88213075c0ed81d9018200f40aa88f903ba230c01b827705da11c4576887f11020fcc3ec80cd004e0842026c0c1007a028c1c585c701d61bcc2f4804d0eda04240ee81d703b223fc463893f131a260c13d847115da00e443f83f3013e0332084c38b0b8e00f407586f30bd203040ee81d703b2076c0aa88c311f225344a0847115da140c01c887f01f31fe41e740a383ae076454f8155129d013601e85c707160764026898f01d62132026c03d0182171c1c581d703b205544a788e3109900f606085c7071607740ec803d1316232c026827304ee09ec4b18959119a18540518647109a17f41d486f0814700f402680c103b2262c0ee88cb04f62334051827712b20dbc0eb894b03b624041be850501f204ec090881b12f103e601e804d11460dfc0ec81dd119609cc4b180c1131609ec466861b1332158c235836d06e6075c4a581cd0f3e4bbc2d7884f0e66162407c899a817306ac0d992d10275028e0ec81dd119609dc4ac81db12020e2c1c7802b007226542ff82288143141417887fe809b07640ee803d1196075c4a5809f009a04240ec803d131603040eb894b068e076c48081dd119607341c285c101421bd418387410bba211408587590b160aac32382f10ff6200496687790382008406640a183b200f40ed890103ba232c016804d0212076401e898b03ae252c1a381dd1196171c1c581cd019a0fcc05180b90c8e1bbc05082df14e225bc5d5831b06e902e60ec81dd007a232c08481d71296076c480838b06fa282c09082db12f1028e0ec81dd007a232c08480cd0f0e22e41f9898b03ae252c1a381db1202030435680a30c8e282c0908123035e25e44d0874b0d9e042a051c04d03b200f44c581d712960d1c0e680a101460dd418e831b12c625bc30f81870d7e174a051c1d9007a262c06081d70ebe1d645d588cd02161c4c30985d28143076c0ec803d12020b8c174897912de1b1c0c3404d8212076401e898b0182075c4a5834703ba232c0c4859f0172028408580a3031603343c3815d117201320c5c1db03b224040ee802d119505760c480b903b200f44c5837f06421d6c0eb894b068e076c48085c7071607343c483f30b5e0dd439782f10cfe1bbc32340a381421c8c0eb81d90182062405c803d129606ac64e40a183b2075c01e894b03ba232c051899b031602840ae8968831700f40ec80a313360dfc0c481d70b3e262c190875b0212252c1a381db1202077446581cd153225e4363864705e220041ba87790f7e03340e08039024626541dd89a08147076401e837f0312157c4cf81d70182158c249859f13160c843ad810912960d1c0ed890103ba232c0e680a3153225e4363864705e220043bc8833019a032c01c806d132a2ba41f8844481730dfc0eb81d9007a252c0ee88cb131603042dc837d0dea1bec39580f90216266c3a98751014629dc61e8269017106260ec803d13160dfc190875b0212075c4a5834703b624040ee88cb018207340c486fb021603e44cd80a30b122a6457e89790d8e191a07cc6f50b720df40eb81d901820dfc01e898b0df6042c3a887530c5e171c1c580f914ee269437986bf244506260ec803d13160c843ad810903ae252c1a381db120203042e3838b039a1ccc45588b5116e22e445282e305e2) (ReplayFast.packedGroup 6 0x294064c55b0ab225443118942814b03040ec81d7007a01bc0aa81cd009a1d740a981dd1186076c47c82f1017211b4051810b0a0a16e41be80a512a2031630c861f129a22bc3178b970ea502e618e82731149029602680c1007a01bc0a981d703b607640aa88f905e214140ee88c30eba07341908733114a22d413d827310ae2534236846b0c36250a051c04d018200f4037815303ae076c0ec815511f20bc428281dd11861d740e687070b020d2405189510ab60c8439988b5116e215c452846b08e209cc4a1894d0c3611b2051c06f069200f42c08707009a03040a981d703b607640aa88f905e20774461875d039a028c2ac89430c2e188c4a6846d04f60c7408188a50bd622fc4a0874d0e9618dc357894507762522051c0c1007a01bc0a98155010e0d242c08707009a075c0ed81d911f214143ae838b039a0df440188b90e961ab435882db12790286016813a810f07640ee81d7118611ac23889430c2e2532037c03d03ae076406080870bba29c40508151108a042c2c081dd119e157402688ff0a0a1d740e6806f097214a429284e31a9501be01e80c1014205440eb81d9010e17745388845021616040ee88cf0aba013447f82f10a0a1d744ee80a3014a186c236832900de4b1c07389c908c6174c34a89e0814b075c0ee88cf039a279c55084710149028e0eb81dd005a233a050c0c1007a23fc0ee81d9118e00b40eb81d90182021c2ee8a71108a042c01e893f0b060774463867f009a23fc17885050eba073405080b9131a028c1b6827312c2186c30c898511aa18e2051c1d9039a23fc0ee88c703ae24fc2c180b9131a0d4c075846b014620ac4c240b984f611c407540a183ae076449f80c1010e1774538884502160d4c01e81dd118e23fc026875d039a156c2ac8557021218e44c28989131a188c34f827b12c225ac191811f0141021e01e80c1010e054447f80cf018200f405c808702a207642ac89850aae26240ee88c7018a263402688ff013e0322067c1d903ba00b446340c983ba0764463847104f60bc428285c70b8203343c583f325de21fc09e8aed01ca17ac26f83a3130502e60ee81d9007a03040438151118e03144c6847104f6160c02688ff05e214143ae81cd0b621df401680b9019903160ee81d9007a03040438151118e160c02688ff05e214143ae85b903ae07341be81090192255c06285b110a2215c3be888b105a22d408e896104e6033c4c2861701f218e44b286f50df22014085834f0ea6192c4b3411d821207740ec88c711fe0bc4282838b070a0e3c30c863910d225ac0f482c501ca04f40158039045617fc4c140cf83ba076446385c70b9609cc03980cf084200ac01c8397130617fc1f740f98212076430d861712ca1ccc31c40c5807a0304043815103b203244ab81dd118e013447f82f10eba075c235846508de26144c389830c3617fc4b080c504e6042c1a9811d01450326060803d02a204240ee81d9118e160c02688ff05e214143ae85b903ae07341be80f908d611944c289870c2e18e409b86f50df2032209bc15103b2077446381cd11fe160c08480f908d6261430b86390c36259401b827701461ccc0d688b125de04ea084c1d90ab6156431c8617130903e601b827701d702e42d8877d0199028e0ee81d9118e07342d3846b130a186c30b89650c72229445b8732810f0134060803d11fe0bc428285c703ba075c0ec85c1119e24fc2ae80a3136a00dc075810b010e0474235847113ba279c30d861708da1c8c194806f1816118c963843914d62782075c1d7014626d40ee88cf009a00f406085b906fa03ac2358471153a27744f387550ea6185c55a40eb91fe075c0ee88cf006e09dc0ec893f0aba0bc4282875d039a0e142e08aaf116e22042d885210afe0a9c4ef86390e821c4c07589e724460312075c5ed15d9028e0eb81dd119e03040ec85cb071e028c550827304da11b44e0861b13ba11ac04380eb0c9619ba051c03d03ae076449f855d03ba233c02680c111fe0bc4282875d039a028c08585810212276c07c811d010e11ac238846513ba279c4ef861b0c2e1e94236863913820ca43998351254d021e060803d03ae0764085811d0b0224fc2ae804d11fe14143ae85c70b720e2c0e683850b820df40ed8857116a0a9c31c874114ea1c9c33d8867010e0b6c27a817e823b0e142e086f50e8227aa07cc1d703ba233c0e685e90bfe03e2084c03908de029655785b0814700f40eb81d9127e15740ee88cf009a030447f82f10a0a1d740e680a3014a17a407580f98e5a279a075c5b906fa198c23040a583ae076449f81dd119e07342e5838f01d6279c33780c50c5e2a7432589df1006270441880a5088d03ae2dc838b039a0e3c1be8471115e16c43178aaf0eaa1d4c0158677124e08aa051c1d7018200f402685b907160e3c1be851f0afe15f44ef89e3014603144f38acf0eaa1b2c4938222818b172c1c786490cdd028e0eb857d13c6168c2dc837d0bd2028c33089e70cc61d543659222814717a40eb857f13be14840ec893f0aba23fc17885050b720e142e0837d10ee21e42d7923f054e1b8c31c86ad0e82146c40f811d0ea9013601e80c10b8e0e2c0ee81d7039a07640ed804d02a215740a988cf120a27a407580c50eda1bcc42689db0bd2028c4f38aa10a061d7c576887f1562215c17185810e8e))) (q (ReplayFast.packedGroup 6 0x15a42b8840e86373c6c3068f2102072a3412a8631062a284c141826a810f021c18d810306da0e1c18d85d1010e1084081846307de12a425b80290696128c27784eb1d76004408d819f072a0de477086dd0889118e223836c88c3008c6c84447895e0a9221fc0231b15040e1f784a90ba23c7425784b71e2e3afc00880df25ae046c25284ef09d6067c1ca844d0cca19440818a8c86370e1c0438421087e0db40438387048e0c6c210843f0052175477086dd088a175477082090c620d9c12e8ed910161f34943444589d61bb476c82dd05a20a8455f4443827e015221fced71e3a175478c86dd1e220b7415082d3157e2ae428886ec86d3475c8e08c9b1e210c6e21f8443088a0c6c7a584e51dc90c6e270831b0baa3d1c10483c1078a3c9415085c4863713842728edd06d218447748a8d04aa042c1828ed306363b62222cf1709ca3b5a221c43f09c23d347a183690c223d7c5468367062e203c77c883b045d10fe210843f08863d2c7a08ba70c223d745468305062e3bdc795852505a247ca221c2a50052175477082090dba122c41b883510b6468c42a85f307421a2412a865908261ca4315443f9e3a3c5c245883510aa175478c8a5705423c42210cf1f00523b9a1f7c4a9187a12dc1814373854249f21b8c3c510110d2e06f8eba84a308fc47b42118b9e1dcc1d3836682f3247c208416b8a861e043848410810f1744123838706e205e41b98251095217542e8805d04222a34318830504ce0d2c10483ef084230f47a5816b25ae3cac7ae80870c221f02210c05d042212a42e884b7060605ac21086111e9e4b5c7684421a39e0f421a5c4a91e8e3d4427884b725ae3b22128c4a91e3a12dc1a5417986e209440bc44058ad20e521d1c81306cd09462ea863106a2099c12e85d1074608241f7836710161f340ff82c704a20f0a1f7c4f105490e8e02e82111e8e30d4278816b06ce0e8c7a9417986e23c5478b84f106ce1dcc60e805d042218c4133816b02f23c821d3c4e1174d0dc6546863104ce0dc41a983a706da0c1402e821107de0d9c409880f0fda20ec8e5848d1842148c0b58f2c87df1384245883f0fda472c1e8c0291db10f3e0148ee0874f01741088c1d1e3a0e9c0b58f210a461ef41b343a7860a1384245883f0fda472c788436986d2173a1d1c77302f318442e7416b80ba05e40b5895502c10e1e1ba8efc86ff0f8c1e0437580523b521a5cf1706963afa1b9c4a91e823cec25b84f125ae3b121b8c4af06df3c741b6c0291dc90da63b98367a5520e7a1b2c2a1070d0d760148ff286a73c541a8c0291db90d3e26e85bb09b50d2e27892d6869332e41fe4347862e1c9a1a2cf4723de3c92194c2cf00f90c9606f81b8863f3c547888eed06370a8429291f4861721943e243078a4618448ce430383b6076408b8c0e85eb0c148e742eda3a2470452542e989c20b1c36d86d485c712a425b92d71d790b7e40a8ebe85b7484420742518c9e1b620b5c25102d50b66186852723e50b162a7803c85570a84153c30d0a4e47d2152c0291dbd09ee2298273877e0f0c20687f3082109b676384b71e95091e22992f48487103420884130a324812119c4af09623b32115c54315c9089e8ce8b5d044b1464209840e842703cc9328181047e0262108c24704c608e20f4c5e7125907360e986e0838301ac47a409780ba025a0dac3d30fd106ce495840c83630064382407388e601ca0d7c429147d06b61438232832b0024202418b8bc64682052c5df014906262f1801909a60eda0c3c227071208920bfc065145505e633b87f082c319dc3c7415d8ace0a9a083c5e1020d054e1ae8a82828f018c53d413d80ca28b209bc5e11421047628a876c821b177c3b1410b80ce0e9a084c3030a2d040e1ad871a81f3179c96940eb8aea0432067c3cb073d0326003805101ba031617f8146818311e406b40b980d6103a052c429064d028e2f282b703e1021e0f282a1053e3b32039c5bd0b8611d41da83b30bc61362037c5550b66154a026c56d0e8100f62dc81d703b20df4060803d00de054c0aa80a302160294026859f0b4615fc4a2807312a20c8439988b310f62adc0ec81dd03ae230c317864916062532039c1d703b20304051810b007a01bc0aa8153014a013428f81dd1186021c389851b0ba6250c30f846d013601cc0a58bfc810f0e142e08086814b0e142e086f51546021e4628740809b075c0ec80c10146042c026803d00de054c0ed815511f214140ee88c30eba16e40e6837d014a0d941a28939019e021c4a88733116a215c2388465129a251432581f90ea5021e026875d018200f4037815302aa075c0ed81d911f2141405283650146042c06780c90fc20da40ee88c30b7207341be808710a221ec05c894301d6031423640eb80e6090205cc08703ae076430b862301722532067c1d703b20e142e0855b0ab2155c4a88943128e146c34887408173197431786de814b075c0ec80c10146042c026803d00de054c0ed815511f214140ee88c30eba16e41be80a5110202e4236831d04e603242d3855b0ab225444a18617129a1974317851b0ea5032645b81d7039a07642d88733010e254205cc1d903ba075c46181cd017216c423584711286186c4a640b983ae076406440a5809a030401e806f02a6075c0ed81d902aa23e417881dd11861d740e680b908da) (q (ReplayFast.packedGroup 6 0x1a0e2ea8ffe8d03060c4b6466583420ccc19ec33d047519862ee90148cbf17747f7465d8bba4142325c5dd1f55192614f8e568c8f0534071410f821e16ba16dc087032e204c16d8a468c73056c3d687ea8c6f12dc4424503800600142ea842f25ea095454686310f4a140a30fca4f0c2d16be15085ae8c3b15242084619804a406a30bc29f03c916be3e387eb0b5d184e3db860b853e17e2043ca4f010d18065b682d121b517ee3f587c714a117e652787ed0b5d17ce100804e8bdb014402783c504024a622d8c12923e516be0028a4a8b5b0c348e745ab853e01f22d3ca4301e116163f688a88abb2e040224553949e011228fc0d100060654062c0c500a5122615484b701e20fbe4c883a0879f12dc5ae43618a4e18348ce431b800a0c6a109c003000a0aa4109431f8826488218dc0d1233e02d40e3c361038d0b7e12a82e6848f3b6c0148f128123024404a85790349040e3b98827166e0e7207dc77323d60156914839e809b01342c28054810701745874055809a175414c805505be167c18d820903ca1f148e0851f06d20a5202ac04d0206175414c8247063e01742ea829900aa16942e292a103ca1f1c8e8877323d62d6c04183f701f60f2c38e8d8a81f717542468f4681073cf41e58d8880ab175414c8009161e015407d83cf01060fdc3f192a1041207f41498f26879f3d0479d8f3d04120d9c2e28835245103ee14c80830fc620d42468a8d060a0a547924083853247448d181e7074208fc209809901f60b0202acb0f00120a645ad8b5d23a2468c20981e703ca0e7c11f8201078a026402a83c101f60bec041431f9e3a3c5c78a8f1906ce2d6c308831f1e41091e02681031dfa3c1478180231b02017458783cf0a4a091c77543cf8532123441f87ed151a0c142ae431b9e8e12bc7a8424781ba0b02081c5d50532017c123842f02060b7c136859f079e00445ad91d103ce079411f85a5013203ec58741038baa091c57285190532040c18d85530b4a17140f283c50f8e47448f58b5b07822b9428c84e109120fba2d2c209040e36322a9cae50a32017c2ea8b0f0aa620d45ad848d07dd0c6e78e8f1906361582081cf05020646722d1c65f01b20f6c30545a1882210342c7856b0a9d167e78e84af1e2d162e00183e300a9162617d850d243d160e1e58582819f32c406745858aae06e41604583841e17122c0c1d903ba02422bfc40d0b22153a2b0c36716b5157e2928348866f0cdc197814a8abb0a5477f455781be0b0218fc255151a042c182831e8aab47c424545538006017c14c91d12346079c1d0823f08261874290cae30131147e79284af1e55146e22889ec84db08cc13644ff8ba213fa28bc3e1078113ee38b84fa8a0718ac04c833512e113fe27589f5094513ee19a874089bb22245d741278526049c07842eb8ba21944309871e82472aec4e38123122504b636c82eb0da1048609689cd02422462096c12d024e240a25cc4a30972129a26dc1db03b2044a1b6c36d1d9a0a7c79544b98ad2137a249c021176111e60f281e183c21f12238c1810131118e3a186d287df30c402f827b25ea3d24224860d07de3d3a223c23f086b0c140a543ef84aa2a343818a1286db0a841548ec086d30c145464367a3a2468c42a81e5073e17c434642e397221a3a108c52507f9065e41a883f23a2021e3f68a50809b021c108804d032e0b8c1b783ef095212dc1b3836906da3cfc76586110022037c7ac853b00ba095431884350ec20254140826a86d30d9c25b83ef095217448ca91d7080e470423884ef09d60da400880df094a046c28c819f072a008c0148d7f1dba0f745b4436980523aea1b3c4b707de12a42e88f1b1e2a3afc307801101be4b5c252811b09de13ac28c819f1dae0e5401091ab1b0610f4194c3dd077d0b8e0cb804d0ba23bf47848f0b1e060b8c30784e123ae22442ea8f0709e23c348f18ed4832f0134254836906523d2c7a082330c1e475c2e781971076209c77b852517090ca625784471e2d0b7e78584af1e090136254836705be118c23c8329009a12dc7aa860d09710136115804c8653124c1948ecc897308ac7ae44938952174425b8ecb23ae4704448847109c213c47678ebb05aa2b9c1158ed088f3017c40a404d80be124c3068ed10baa10bc97a801104aa013423c809489271744765801101be046c252819f0baa10bc97a804d08f2025a194cf2b1dca0a7c1944471a5ae128c1a583651d81118e23182de879f0da43068471095e0f3c7ae44719e9e0f3e2ea842f25ea2b9402684790a66025a1b4cf55095e3d2216fc05f1e3a12bc25b82df1e2d0d9e02f8f0b095e12dc78288151d7908461088471070e124c1b3836906db183c1a8436989260844238838706ce0db41088471070e124c1b387b7149e0da410481e505420f421b4c21108e20e1c24983670baa0f3a1b3cf1d1e2a183c2e7877306ce13c478f83691dad124e043844589223c6a1a2c4eb07810846043844508e20dd41088f491e963cec30787b7149e17541a2421180521244108860f1db90e9e1d383c0892300a47714471810e175497a8449009911ae3e381e4809b2b94217805f151a095431887030ec209ac3158a130706013216dc51905b5040e784860d02063c3a222cf1b1e2e1114235446d8db61a32235cf1508cb183c10844459e2e017c18d82268843) (ReplayFast.packedGroup 6 0x384026906100520d642f0831b01be01342cf867f096e0a8c16083ef10fa054a2cfc0290bc201342b7c5dd2189147e0138eea89370cbc15f43a3804e3bda18dc0290635054e14a80e10fd61fb43cb83a301e2125408f81251396054c55c448989360f021acc5e1009a42f43ee87e082db05b41ac431b809a167c2f090be82f30aa425b83ee809b00a401286f101be1a640a6804d1102077c2e88003000a05e43af82a9096e00841f788091d0e37b4068848908261ddc04985b30b7615bc2ba831b0a3e0eec24f43ef88320fba244c4b70552000c24492a1026617ca404c67f10111d7e37880df009a3e7a0bcc025009a05e487c46f18052167c02690fa8d3300a42cf804d0ebd158625b827985521582109c20104f1013601488810d3222c406f8025029a16bc3cb8833102620ac026835904263e8c45b8fa8809b0a8433f81df1d7e12dc2ea91e1009a1bc2415c0df004a16bc3cb883310261f741098ebe900b12dc8f046f1854219fc0ef88051c8e12dc378882a9163167c4408699004a053441988b1222a3c5c1ac9123116f183c3db48b18fba3c5a34cc029110216bc3cb88331026167c34c88b101c2084c7bd48b1910216bc3cb88331026167c7d28213896e0e8420982a1096e03c407985d5105604943f18b5723a20d9c03a82129147429406e8fd2910300a444085dd2201220601488811146009406f814d0c9622bc3ee835910361774899860f0c2522be2ee8f1c914b083c30b480789e213b4403849e88e3104c23848a38052167c43f489f88b6113c1ca489989e6116c1e148978206173a440c0291101224e1e18a790ba21144549488b8a922b92440c8810bba41fa440c59f01c221fe2ee91248f3b0094776478b804a3c5a36fd06101ba3e2a2cfc78b095e167c01285e10f3a00a485c8efd0dbe26e4830845d10a2430a3c5c59f0bba17843c542139d1e084c7d3459f8b3e12bc01285d50f3a00a443f822f23d6220443b88431e2243fc22e89b8910316bc87e487f8b3e12bc012879d10fe21dc8398f111372037422e8f9f109a43fa43bc4af05420d9c3f1883510ed21fe2cf84af0baa43f483d82a101ba1ecc4408fa68b3f00942ee879d111621fc0148f1d0b3e26e4428845d2265167e3ce888b10fe053401285dd090e167c4288359226521462928850911700a425885dd22021ecc14f88818f321fb4415487f8bba00a4921487d860a2a3473c487b88320e8243cc56d0a9921de245812f0525214630788508c7318e414b46df8bba178406e839715121ecc01080250fda1e644dc85d50f3a21dc2098419106203740a68003000a312c36f8ebd1b3639343fb80d1089e116c7cd809309da066c1ca48778bba17841cb8a890f661fb457c812f05260a8c7c540c98192014a434c60f088246aa433c39d16d62b32428c84323d6495c8d5484fa43a291a426c60f074d211627984590785210e30785ce8f3b17843ce481f8a92103a175c5d10e9e0bac38f8459089a1ce41ca479d804a207c3ce8025103e177436584af0f6620cc4054841895e1ecc419c2a10bf1207e40f87dd00523bf2418c2a3105703c40928292903f207c3ee882b105f00a4788482b8bba1ec43ee85af00523c7240fc7dd090e1774014859e9037177488d481783b60e140ec838b057a045a1a3c9370a920d1a40ac0291e291f7600287dc82f3001467481791e21202e01490f8901301347224805809a38ea401c0251e55200666484e107820f0c1e2843d14b51ffe5c1802107c637e20b6c14704d211740b68a628ff30f8c5c1412796c20e8440987990fda049a3fbc4e505a62c7c52e47f3a3d6224a3c7c0292231145e014878e89db13b428b47f180523c6a3f4c1ab246212323f0c0251df91f7609e81788fb7037477b47d98f7e1f5e22a813d12511efe01487bd804a3c723dac0251ea91ece41f881300a91c1625880fa874f12c41d387048f6300143b991eb044b0e84112848c8f3b00a485e43a7878a0e9a3c7c0251e291e267848cdd0f110d66002845d028e20f413480bb06b22a0a3c5c02921891e2622a89288b2b165453147878d760e7411f85f103c51db6002876c8efb1b541af859c8ef30f7c3bac4ed07811db62108a8a8ed7001421089f509ad05e64d6845502f11d8e3b18f668ed312cc246476381ba3f8a17bc2f70de51d7e83980e121f51d3680f80e11fc51d2e80f80df1ecd1d1e84380dd1f651d0e7fe80e11fbd1cd62ef85e121a11cc681680df1ed11a7634e900e8e5f0394071472d8c3e1eda395cf650e3b03747f0471b8bba443a389c6991f4a03847bd47098bc2177487146838bc21a0a383d04901be3dca382c4b111091be682280e11fd51bc61b387e283a740e40708fe681df07440e980ee8d8f17742ea912c8d371b1c06f869a8ddf3dac06f90388ddb1bb406f80dd21391bb67e380e11ef9024642180908dcb3dbc06e8fea8dc73dac06e8fe68dc33d8c06f8ffc8dbf3e5406e906a8da717842ee90028d9f4124070865e821f12dc08746cb8052446a364c7f7061d1b1e7b0814d01c21a6a32ec5d50cb91b162ee903e8d87175481d422f895e08ba1f7c3ef23c11b0601491148d7f17842ef90648d6317742ef90d88d5f0c140a3469f896e0d9a03cc0ed00f11a7606f8f648d373db406e8fe88d33037c06e90788d2f17847fc46958bba40ca348c4af2049)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed24b3c0271dd10c6e3eb831a92cb40fc3399042918f001446348e98fae23a24b1c117188d25860138ee692bf009478f46eb87be1bac30149599e42255e012901892ab009480a49518fae08aa119c025046523f67f980dd1eed235646a845d11f9253e7ee80dd2169253685880dd1fb51df63be86d09297420c06e8fae8fb73e8c06e9076846712bc3ed82329293001411349479fe203747ba49459f7203748464943891e0f1492f49418db62e3249fd08101ba3eb249ec52704e503be28c80ee9277475c4488ae6927300846c14935803e37da3fbc4af0fed248e491892d804200946c1492b803e3b5a15acdf70042404a125c24b0569248e76b891f803e36d248ccf1b12270094809490b920a03743ce4905804a3afa480c299054d23fe7cf80dd20e523f676280dd1de115562728555253523e618c803c91ef008470f48f5a25e489c89848ed8042388a475c4b1137123a647480dd004e3b4a474c0271d751a9e37386a680ff114c13d83c30ba616842dc85c700fd239e774816d20b123960138edc91c745f422e8f4491c33ef406e909091bf3cb40b6915491bb428406e8fcc91ab3f2c06e909e91a30b3c1ac87ed1731054e0028152918f16841e1414981ba316a07bc21d07c603dc463858a81ef08740a480f70b15233e13d813d004a30c2466cdf31197007c78b48c782121822462c0211bed127624e85d29187117450748bf804636da458c455141d226e01080291be10d7e1af82d6910300a4389482f86b61d52415c02718612026014874c8edf43ec0138f2485fb1aa435082fd0edd1fd678b8025201d1e8e01382a48f3f00a485f476d805240e23b5cffd0e870094782472f829a1cba378c421093d18de1e286368d9f009441746c3861a470a341c0292191193e186881c8c2b00a488145b39fe20b3c84042798e5209e22b2c3c5113509e614c86a884e70c345044235847e08d2115cf5d004a41720e2cfd501ba42a20b0d0e7244e4392061c7e310aa2eba04fc4b10a4a46a2026c04d0186027c3b180c3009a058480e87dd0bd50586061804d013e1d2c2ee869113722144811845d0bd502be0139008813f030c02680af013e030c0268161203a1d342b280051fc631e413d85dd204640941d383590c1a293c8149265047e042a0b0c0c3009a027c3a684b10aca177481282a906ce1c144218835110e408c523848b175e1a3429184e1204e1b6c0b09028815f175481040a7949e0d6204fc14d01ca15940ef80c3009a001463c80e30bba409416084b7055209e480e87dd04f63b64811801f1b6e09cc21e8451089207143b689cb0b66029c04f902714fa236c31a80af045640a213cc0c3009a177481285d5204209e4305c60f204605b42f5d0090b5f009c76c4279896e09e42b2c04d018615922cec4191cb515962f08ff6875f007c6dd4185804e4032061c04d030a030c34d83af0baa17743728503095e0a843d98a4f03ca082439545039fde03747b943af809a061406185e1021f3d8c06e8fde8187030c08781ed8c160d62087c1ed018612dc14f8185009a175437c83670fc6472c18281df01ca19fc1608003000a043c2d7860b08e208f411d83c507961e5c3b988890c2a0efc07980f107421a3405781330bd6014446e80711ad107b60c2804d0bba1b3a077c4130171030e002804d030a039428184b11372159433f82a30e0a221c9418487072e0d3c1ac879901e603c407787ed052a1a341788b9906861414182856706421d6c11e823b03da030c18786f50df62b641b1864f0b39030e3fa841d25c20ebc3fd813b0326030c03680af11b507b60f682c08cc300140a98ffa8a07061402685e10e8512267f680e1208d0616281866110821984281818509120134419869d004e1edc307877702da1bc2330c503091201343308525095e1e844dc88430ba21a0c01389271fe91a0e493900108ba3b52330c185009a17843704503830a12242818851009a19842ee905502da3b92281c04d0d05105e27883c0830b140c25b86c3053e1224026810f0bf216bc1e28829102622243cb8033077e0e84347868d01e203cc21e84170a0a0bc409d818513b22b443cf46d38412185a281c04d0bba1224369860f20aa05b428146d38c261b0e2e88927091201342b284b705460fbc72d8471800600145468255060a0a543f587970ee603cc23883a08acb013436944898912159442085d1124e1b0c3ee804d1daa009c7fa46c38912159402685d1124e21047fd45038a063b92244c489009a1bbc3ee86f1004e1a72341c5dd0e0d159602686c50fba1e8a281c0272029122624480e5090e191a244c6c301ca05340268809096e140c3418833102612240714503854612dc33f80e5029a174400283970aca249c28182c10cca20ac3b586811cfd20ae02684891cb626448f048098d861f7402687a38f46198601386608f47177477246c3809a1b0c36285650bc23fea2b2c2a3096e013430585af021e204c4448797078e0f241e583a10d1a478407880f30aca0bc409d841f105a1e8a403c83f1026089235ac30d0d691dde82380df1ee11d7e0138ed48de30d2c76f4699804e17ce0b68edc8b671744403448987420e7c20983c5091202e22cfc0271e810d6625887b28637009c772415398da09ec800404d8052178418d80df009a3e2c01485e1009a42e401485e10636) (ReplayFast.packedGroup 6 0x103c2b6862d0c4a08fc12a82490e0603041f18053040218f43a145ad9bca38ac2d68e268f1301343c448178b82135440b454f8b3a23542e0854e8293052465947bf8356056a38ec22b02c2054c02692270f6a1c740028305061a43bc894823b059e29dc11f8b5723111c76026922702a600a485f9129222a29dc89282a1239617e43f587e311524744510871c8f6b01340a98789805233d42ce43dd8fda11c2119c029225108ae0b0888102a5058611983dd000a01340a9814d02c201fc3ee85d30cee08ac25787b3004a1ed430682ab187216743c447b59886167447c8f0e8457054c11983dd009a174c33b8671000a05340b0807f12a218343da4161809a0f742e986710cee054c119814d01c61ab4037814d009a08ac25789b90f6610f401281610fda1ebc3088525045e20e42388407060a0fe420c8833029a013446a8a8d1d0908ae3df917f0c1e46340b6822a82c3259c47188d521c218340b047bf8c221b2a2dfc029223d0f761ee81530b7e1f7402685d30ce21efa47cc2a1088d23760108df887bb08cc0a983dd11b923562ce837d0006167412588f887bb01342e9867707ba12bc33087b312ce00a4327ccf10b3a42f21eec04d0ba619c433b83dd2236193c8bf43dd809a174c338800517060f141f183dd0052009446a841308322654381862904aa3a4a4cac16d1e39237602685d30ce223724b3c7ed05560d9488f48e388ba18bc02688e318560aac2ce8f02920342f488f8e8b120204da4a7c7ed0f65237646e889a922300846f848dd80522e0c01083c5135e37e246ad1b7042111c614b812902b50256001800504b6041c0258094846711c406e804d0ba619c433b8153000a08cc46a87dd00fe009477d860d1de9235646e84af137200944a6891108ba23543088efa929b183c30690a292232534308909e8467054c2388911009a174c33887dd04662522488c04d0ba619dc06e8029129e12bc4dc843d12ce24443ed494f809a174c338924291bb253c30888dc92bb001429a83bf0786104420684f30b51241625787b288e3054c071800502b22414238860d0c2226543ee895d1b52318449484ed0a692576002899a88e301342e9867708e114d62248451072a10b429a840e920b054c02685d30cee11c44ae87dd1209266e13d8025181d26462918991137124160148904932b00a43ed49678052420a1c8c8270721257601482910fb511c60148fae82b300840a94055895e01520a9c15902a601340029227209a29dc82482a108e2053418691cb0fd61f8c3f391d123ce079c11f871d207201fc823860d239d1c76308852902061c3c20987290c5911c60ac847120721f7476f8027201d11c60ac815314ee412434d84b7054217e4238881310f6398a0acc71d029a01342e986710cee054c00280e301ca26544ae82ab02b21f7403f90550c1a259a4aec9950e3a01342e986710cee054c82e899b12ba410a4cdc2a1133608ba4cac71d009a174c338867702a6406480a82ab895e0aaa38ec04d0ba619c433b81530e3a26544cf88e913430a7c2238358932b3fcc06e8994933f07b437185030a4612bc150848d133717e441f49959eee0a7c1ac8a4f0fda185c0fe82928e3b1c740f68f648523148c1c68290931f009c768498d804e3bea0a9c1531ffa23ce0268c830b3b000c002824f11e5054e4d0804d131e16740a680e301ca174c33881590fba054a4b3c5270d31054e002804d029a01fc071800312ce149c34c860d02a6322c125824f03e623bc0e04699804e48547724159931a0c340ac86110d3226620acc5270f6e465490a87af080e479c81f8c9102b208424c6d04320ba14943d08843004e239a330c9af078a2e0a2cec98f134201342e986710cc216743ee896711d20394071898d0c1a23ac224845108a6413c64589b50ef20e524c6c98d11d116764cf89c101ca0d6407187ed0b3a00147fd903f0546266a2cec4b10a46291c41a91a3132a400c15183a108e216724cac0e5009a000c002824f047607dc4778311057d19860268003000a17a433089c511d20e9c475860d0892114c4ca9000938b17a4330895d8fba259a330c04d000600144cf89c1074e23ac306861112ba19824e0c6e30a0626ee30885232429267e00290071fe6417406e899f1eed26de00f8dfc935f12bc4d7822e858b0df42e0838506320b124dac42d0a6a02e24d4c525223d269e7d786111f4526864d0898f009a000c7fa900f203229dc80a84af054e0a644d2c24f03ed268e39486268977210c29287a082b31c3c20c84bb02b1268602685d30ce20014807872b1fea40544cfc35905461fb44cdc295060a093c11d4995849e1c0c4ca499993321844306903c9333410c307905892bb257412789958f4e07da4c8c43d1979263e02692268a23144426b45a78b4e0792128c25103c526362588948931743fc4c4c0271e51261e25880ef891a03bc1d04985949e1fb45254983810e0d622d9c2d30b65111e52787ed03ce111c14a497f859e0b4c89341e183c2185a4bec29f000600143cc8a4f0fda03cc0f38293030208fc16780991d1525ee0128f2c92f33eec06e908e8b7f12bc4a4440b8b7e102a4bbc7d70f1525d6014912280930b4c02441c5838a037c0708f889147228c06f80e11f0525c622a83c292df009c7a74707a09a19cc3834969a096037c7ba47b58fae)) (q (ReplayFast.packedGroup 6 0x1a4429046a38c1e18448aa406f809a489c03a86a300de05cc383c029004a43e43eb8f1082e723ac03a9029203a114c39f902280df013453b80750d4603940ac922700de17cc4bd809d109a237a037c3f101ca0b041cb834f096201d40029029204a3fdc29187a105521f1c0f38ad3047e01bc0b9823a8d47013453b922711c225e425789b90a421d1c22989450c1a25222f9c611074d153e307854e8a4318444c844e995ca10bc12d8521026d036614580d889130b542744213842620d2128c525107e20a45c241d38a46291a0a9c02911fd049e0118d84821f218c5234075849200a41248153021e013400281270d4601d4168825116e208041038209047e08ec11c8357004e074c1f887d70e0e09ac6c5866d2455074e0878153024e0a7c2fc87b70d46039432384890c1e074a03ac12702a60a7c03a810f0bf21a8c12491850f6e183c8bb87d70be51a8e093804d00ea043c124816d0d46094410082070412009c6c58f4707c61e1e33186068d4705b42f9c0271e9909260a980e50d46038c03a810f04920a7c2f9912312fe17e45b887b7047e183408591288be717cc351472b896e1a0238bc6110f6d049e08781271ff91c1e7a387dd22e1144639b85108ddb104c08146e1896e2eba351c10f201d058612a8a8d15ca10bc38b862c82a7054c014810f02a605842f991230c1e25dc88a45f3821e05b43c54161849205840268075021e054c4bf807d17f60a84186912524aa44a2124c04d021e33d42ce90be82c3043c3894153821e049c370807512d201342e9869d004e3b7c0b6877702a61f5c30786ee82a70b4434d91c300fa0c341508706824f23cc087c1270052043c093807504920a7c0a9816124f9054e14f84b10bf220fc4098a470916261c1d0839f09ee15f40a990408493043c093824900ea401416883590fda2e641d3804d0be6400c80092550c1a401a2f9c8eb08ba1d7a128c00504a24764182823b047a08fc12e850383c61f2c94342518fca1f8c3e691d104a24a1a18dc7d1250d043e08781270d4600a4281872b1082009c18d893d0be640f43eb8ee28be71bb42f9431b804e01342e989650fae0c6c92a8ee88e57013442881ed1082009c395816d20aa495482c472b9dca49544734503809a2104281925511fa0a4447486e28523184414846a3824e01d40878029009a251c420905b24aa417c0f690410fae25820f6c61124b1043e09382490052043c7fd87dd0ebd043e0878851200205b43af4127849201d435184b103da1cac14f81270bf220fc4098a470916261c27287b707ee4472395c4b1218e0b4c272848b16da20dc862888d0392432457390c302da1f820f6c6a303da09247fa46df8a4a183c8ce46b5a42218b2354c88d23a2468c3c346a38d46092403a804d0d521ad416984e50ef21b7c3de92550e560b643c4c0251e411cae351807504921aa435a82d309ca1de448586df8fae05b436f872b05b244dc428911e8e571f6c92684e912951b7e0b687d7009a174c33987892486214489946b5927e257c3eb816d223a214489a46a9809a1b7c86382d309ca0b642e990c90ce64314257848b107e1fb494d887d004a26e457c8efd08aa106485e46a3849201d435a45118d521a8c21085108d6b3fd43959017009a210480a92550d6a404c49e90188d6b1bb4806872b0a4a405c35a90188e231834388473f8c1a0e9a0a0c14100a11a9639f86a48f13495488d4779895e253c64d471d8c1a24ea376c00508a61044206851908262c5a360c85120251ad630886b48c9f48bc8fd45ad896216b4206463d896211544d685ad8822104c28c85ac8c270f841de4249829201d43eb8249009a00142ce824f06fa0e3c13582388493001413d84530b72171c9834149809a174c1cb8003000a05242ce824f01ba09222d6d203148d15863f689048a9f14940ea44e98a462b9c3f9848e849317042e585b90b0208ec21d854f04671c543164149809a0e5c00180050b3a093c0a4815882a713a44238c951932281a0a4c5d30b82172c0fb858108761a4c316407f86fa0e1418c823a80eb054c0a4807f009a489c03a860d046501d60a98075029209244ba407f82a601fc03a81490b5a0394071839714ee0d3c16085610ef225741be838b19ae33d46a282d7053e0b3c8df4561829201d40a9807f0ac216b6026807f01ca16b22b0ca770fba00947828f470ac23d2a124c005119d05260268075244e01fc0a98005029223ac1ac85d308a6293c3f686710492294431e860d21862344878424981ca01340ac407582a601d4360807502a6013412486110ba619dc1194249849201d40a9807f0c261e7a2d6c5d30ce20562124c0750f690566001815880eb01fc0a9804d0292174c33b86710b5a193c03a82492179193e1ac87ed149e00143088a510c7b43d446890c88b5b01340ef80290c9e00a402686111a02167203ac4b1053e0d640938799149e104c07981e700ea25f2124c8d121c508ae14f829302c31fb41ac41598b3a093c1c2838b11b105261d3807f82b201fc306822a80ff01340ac85d30cee058400281530292053438e807f12e908ae02685d30cee05841198152838b171c40b4149800a07140a4860d0c22228c13d86ec82b305840a9804d072e000c002871d244e29dc3ee822b029a038c03f88c7089211443c481590b5a13b440b8395085a) (q (ReplayFast.packedGroup 6 0x7360e6830d0b7d07362df8a770a4e01bc36584af05561e8424687eb106a0a5c8d182cf0742240423690bc82571494095815b0f521f9c41c8297025e2482095c12b0b6105860b0802903990936010800d1bf507363eb81cd00d601bc01280211dfa0a7400341cd849a01ac03780250042001c6c1800b00123afc0e68e42849b11545548519135a104c035863d01de01bc1268021054e139416985a3091e0c1441b88350d52052a153cfad075637ea126cfa7075600846fa4161849a1f5c01481610bc21f8214ec00d1b050936014814d0fae174c91386710f7a12bc231802508a61c9c1b08f1a8427093c273416182c200a43eb81550bba1ef20e6c4b1053e19848f0416187521f640aac4af06e104c602e824c81df04c407785d724aa055427282d305b200940148f210fae447c292854f0b461abc89b41558bae4954014913d004a3c7c3eb8161223904c615384af01de0b742f484870426139416987790aaa2db42458af9004a0c1441b8835107e1e6c8d187ed00520e7c1498467053a0f741e2814d00420f041df81cd0b2e04c427a81550b76141c2a68afa88db106478a8a5511350f763eb814b049e3bf2109c06f042600a4012835f8042431c78f8a551bf50bce0148f1e842712bc15083710052447411788350042175442a8dfb08da084a153c2a7004a00840148df911623c72153c029054e446a0b2c41902c903be0b180ee854f00a401280211e3a37e450783e308ba2e0c307913282c31494186861104a21ebc1ee40ef81de1b9c292816105e6175c33882a7095212c4353835f00523ebc15c90c882c314941f884af045e26bc41c883f078a00a401287a90fda2e0c2388611060a05840a38f208dcf149438782f30bae19c437382a709521a9c1af82990052084c304c0211bf9084e1bf83e309c218241098920854f175c1f882a7005200940108f211bfa283c22e81608e1f0fc403784af055608bc4d78835107e00a41e2802500421e4c3f68b831e4237f441889a70e1b002c4c042f385e6184401487fe86bf18442eb830d06bd03be0b180ee8d6b12bc3d986838542293c3f6802503ce0d948e5823f1e2a1686182851d80c608ea174c4af05421a3424582e90525111e1498b510fd608fc3b986b486e301ac1508447100d03be1b880ef0b7e063c3878453029a118e243806b155221842d0851908260ef424683c5172620d21b8c5d501de14741d48370854f1b9c338830d0a4e28141538839107e0a648f387ed0d760a5c39482c708c61c321b8c371095e446c16782d909c20dfc47b4371861a149c5028683107e1fb414b82cf22363c5422e883d077e13841b8473f859e42f228ec3a908a6283c243814d0a3a1cfc2578747059e1ef23a3c45323260b6239fc30d140a1a0c41f87ed052e0b3c49c470f895e0bca077c5d501de1c3c8be80251eb2008422a8a0f1c691c3e077878f061a149c38784af0ba61f5c3388f55226606ac16786388e1f0c34502883f0fda0a5c16786831e36115450788c48d070c3429387e881df03bc2df814d090e1474012860580523c8228ec06508aa16844b842f3805244ea077c2f301dd0d7e33886a70c0a0a6439482950b0a1c3a179c30d0c1a2074254851d09c21a0c33886e70d4e1b5436882f306bd1a0e257837f11b9147630689b081df03bc1b0851d09c21a0c03580250b5a00a4393c4551e411c1e22a83be8d070dfc47640ef81de0d842df40ef86c201bc035818f01de1f5c01288231da103be341883f102603ba341c7d70d061b7e86486cf804e3c3a341c447004a0a847ae451d891647ac2e7860d0b7e122c8f585cf0c1a1a0c0a6851c8d07063c341848b107e2be422382a1004a104c4d68f5c8a3b093c035823b04720d5c18c83350a3a18b235dc67114491a8639b862c8d33198c30144e9800600142744691849e1cdc31346618f2a1e5c3e287eb14a11936394864c844b12bc112464d847e18b2288c6730a21191e96286ba8c771074187436985a60da230ac63b0be9182e7ac860f1e89181633886e70d4109e68e088a7052a09e438745eba38211c22d1c2d3146d0d561aa831880ff00142ce824f00fd01be243806e8b17441430690fe8a43009c77f4347868e22ea244c9370e4d0da6272871c86b300846f64173a1ce183487041618a4a1b7c8ce89990c2200a489b4159929a1844858415386d22822078c4e5091102fe52383f7074101be03a815301ca01bc07180bf09621c1c0148521220902fe072804d24aa042c0ac823f06b2293c014910124ca42e2037c15301ca191c0a985eb02e601d42f5901d0fae01bc813815309620394026839724aa05841a78159204a3fdc16082a906b21ec43cc8a4f110e03c4022926514ae1a340998201047e408436d858b0c0a042c33685a31b9a3bbc73880bf11b517ae03a815307e205247fb85eb0be640a22f5c359149e23ac02685d3000a49548129265047e08ec11c810b0e2a189c326884d2119054e2f5815300ea1c1a2f5c07502a640743eb85ea82a7054c03780750c16198430a80290a9e43fa330c16d0d9d182e026860b24aa07b4814460ba04a182c330415380ea054c3b1406f80de29dc03a873f0e0e0134913902920121a4480e852713721f5c229898b0c1a1a6239fc06f009a29dc91380750e7e1d1c3078611220a009c46f47478cc200a4880473fa052) (ReplayFast.packedGroup 6 0x77446d81d7139618743f7811d15aa028628282f1054612cc050883f0fda2e6414a802d068604ec13a81ba81431414178848b091a15f40de87bb25de028225cc1d903b6006408b84db2492131c00282c5060602cc60842bb8b8e07642e081db022e004426a80df09b509261278698829300a467640b382921dc433d84f50d9628bc0ee85c707160e3c0ed80fd01661de4001800d001612e2059c13d03b61b2c0ee80fd02921dc427a838b070a172c2e0838f06fa02cc6398c7f190e31f40268a550756466c11182bb18da311c21d8beb04120a7c20c8a1c81670e2c0ee81d7027a076c36580fd02921dc433d84f5016609a451785c7071e092452a83ab0973088c02b83bb0bba12e2124c38b03ba0e3c0ed800301be01340278c551a3a349467682230c1e0b3c57984991a5105260ee81d70d9602cc13481db029203f409e8249005231fc6458c7d190601d4428803918d509266398ced19ea092407780391949052627a86cb03ba0e2c1c781db01fa04f43c1804f1302088c0a48d048f0704f40ee81d7016609a400180391a12344c65388511a191de64c0804d1a0913d60b184f48ecb0a8423c44f58b8e1b2c1bf85b909ea1d8e33d92228d971b2c3a3802118e51d1e01186ca8e7f081c0f2472780de3432049c1dd03b20024049470f8882183c499440183ae076420046e78bbe18b2046c1dd03b21604046809283c30a7c0f046bb83ae0764033817683d710a40f543ad875a1292110c38b03b20e3c0ed820704421d920a8c1d703b225b44e58151029e47d22a5c067058b16e416244938cee249a200c06102ed08c60ee81d708ba02d2116c67b124d03b60ee81d9000a28ea01cc5b903ae07642e0817702ea0c5c2a540318826093c1188031047e08b401c813d080100e61c7838b044207741c286bb01be0aec2498bb718e6289c63c8c47145203b414f803911a5124e09e849281db07640ed8207180e23ec48687c70ee603b235dc06f0dcd16b600f8c108927009424944018ec62efa116c00303ba076c028804f07160e3c1f18222806308c40358031007a08b40ee81d701660c263938303804e1cfa0e2d265096e0c22018c23100d6001c018823108020e2c1c2838f06fa002c310861b0e1e01ac51785d300d616e41c2838f06fa071443985430cf20c643a8823d0ca209aa0e2c06b0b5a1aea018c231049e08fc0e2851908021d1c01883970b9626ac2099223077e0f141ce83c3101e21bc270883b091e2f32018c06b08261de43c1830300621f1c5c3878f2446007c4378c308f1f007c61a478380d628ba3bcc06b03ba075c00f80b518311d8e00f8c18860716b412184a900621f1c0f38299003e0c0a018c7830ee60e7400f803100ee2f8a3a3c23100d61f52118c3970b9617044ce41c5807a08c43ea81c48e7f009463941c5807a08c4127862103ae07640bb803d072e0e141be8b07003a071418c4727982200a460e41c58ba619cc33d81c48e1f313c013813d181d1b9e03a8d0c811b096c04646cb978600a45db46bb905633d22f6ccf50052320a046c08d0d76104c21786210c3617b235dc5c10b960e5c1f8899c8bdb08fc66986bb03ba076c2f646bb9792334c1c5838f044233c451483c50796181c69a46b5899a13441ca4285850a08a2357c855250517c62b884d88a03165c27a42ad8bb62b7a066c5070ae60e5201dc501007617c415680cc8d5311cc353c43b0aee189a295c84b109214aa34cc5e103e513062f381f2890b0a0411c428f890a0a3a195c245042a07ca185c4c10aa909c625987c923c10466259804524ca4784079868f04e20cac120923702b9044e08981190aea069a091c06302da001a090c1210245099e022830b0d19058613381608d071a0c292852722b91a0e8b2852922ad1986330907120d2148c8334661a46a14a429390de8c3b006c44e45d78bae44a483c85292229175e2eb85270a4641da2ebc9a9210516fe2b584010aa116c60358238867b019c19e81748b471674884910f09663e822cec59d24ea3e922cec4b709624492147c28f01ad155633a84a48a9f175434c433f8c52189419f854d8ae61d0229ac675098a128a039c0731899083610681e48a2315a4283858f072912ee20c83fc88e3198c328446d876e0ed42838882868f0d1c14e44638bba14421eec455053901fe2f0807e86e301a429a4361912620620acc3f102b10d7e2eb86ba8497005c12542d98bc2167207ec00f01f9062e33a818a854f01a440f429d80d218720f7c00917650736014879c82c3098c16140ef82c203ba095c74f108a29d443c872081df00940e681ef005204ac186830500de03bc14e82a70fee21dc1af42a7854e3c7433988af0ba50a9e03182d90a4a01bc307854f233a008425882a685b3051c0e49132853b44f4790854f028e44da077c02902560c14077912f1e32051c2a7912a83df073401480250d5a0a74095830d060a0b6433b85d303de22bc43b89271df907be33b85d30d5a0a74095830500de018c0a38851000e08ec0f78a77218621dc89942d99e42051c4289136853b04ac186830501de23d45788147225612ec36341cd839a03bc0149117223a139416987f705b2446c0e4911e839b00940e686770ba60a74182881500de018c003823b03de00a485e86b510350a760e6867714ee1b2c49384af0f661fb4341873f052d)))) (q (q (ReplayFast.packedGroup 6 0xeb61048d9c87370b3c1688f74872b11340a7438f804637121c5ca8921a643b425b8f92870b0aa4728437d9f0a0a7c84743719f9a0a7c8a3436186c20a7c154915086c33f5c1508fb68693008c178434186b2402219ec60f23ad0c261c18389057d0c0e188833c85f309d458341a58af60d040d242f185d6377c6f482a31b350bae1758e070552367a175c2a1053e36aa16cc06300ba359216bc47307ca0ed203dc597076a11cc16140599cee016477d4039801200e42ed821d01ee01ec162c3e300a5044e1c082f90225058629191aa805b00b40b042c3805a11b215dc02d0d69033601680cc855b00b42884297805a2a2a13dc02d06e109d601682d8826300b40984267805a227a12cc02d05d5095e016836082d700b40b54231805a09ea110c02d099d07a601681e883bb00b412c41db805a28320ecc02d14a5075e01687ce838300b40e041bd805a24c20dac02d036906ee0168928836700b40d9402f805a00ba0d8c02d03610646016853a830700b42d4416f805a06420a8c02d0b99053e0168394829300b4161413d895e0d2209dc02d0786164453c84a309fe101209bc02d00ca0ef42888410824b00b421485df036e0ec400083d707aa0f4c0d7827b14fe0e542b686250c5a0a2444a411f88aa1d9a08ec6110a462a9208bc06516110226044828681fb095c14684c081db01940d740e98012494a073c0d70d561212059c60f174102862f3839a8127177c214876700020ed2036c00f25b900b60ed802d03ba01b203fc52307f901b607e86ca807b000c1d6402d80fe00b201cc00d055900b601686ca8063148c519402d8b82172c016843b0126017401840378bba1a82016c02d01660c22016c1d703b200f40338093005a0c140ba80e100ea00da016c03d014200e4036802d005233c201cc0e9007a024c05080e70a3200b42f68039005233a201cc067007200b401480ed005a00841e6800b178503b601680290b8e0e2c1c285c1071e0df426b8c4f005a075c0ed8a47096220fc3f68297024a04a448440e9807a024c01680e100de00a467a40e780ce075c0ec80b902ee03840378d308143039c01680a100522fda050c1dd03b20282073c09308320e2c1be82d7005a075c0ed80e7024a04a448340e7805a075c0ed89d3023e2472049c149005902363088aa6807b0df41c283190b72170401e855100ff00b4012802d005204f460e40378e4e3412016c07f011a000c01b8413005a323c06f8c8300de31f42f184d3077101fe6238037082602340768beb000600140168c8f071607641c2837d18f2024c63580e30306474c63e841918fe1e0464e831900fe0c345708c6c812702340708c8300de31f40ee81db18e603f43a3408d811a024c074408d811a31fc01b841303ba076463e841917d6028612a809a812702cc031802d191e178c073808d812600b4647816f0119024e046802d191e19d4339854b04ea001a046c02d191e024c04686750ce6152a049c0370826024c5f58c7d081e14640508453011a322c0168c8f03ae076433886750ce6325c1628c9d02ea0c14504408d805a0204647406d81c201b201bc037011a04da049c1dd03b210ac02f8c7d0062045c5db4031801200c40494117827a16b2073c5d30cea00e4162408d811a327408b80e72361045e28c85290a4631ac64180e10d75039e3088c9d011b00b40e48c8e805b0e141be83031822023407380b3022e0c641818c11011a039c059811700c600b433f838b070a037401c82bd002e06f208bc5b90b8200f42a880dd04cd039e181813d1821028620c840d18fd023633f8385005a0e2c15f406d83ae076409d402d805a00de1818c10805b0234016867f0b8e172c2e0803700da045c62384df0142039c09e843a81cf07640ed8acb132e039c49240a18cfe00b40468037022e311c2e385c109be02840ec807102a225b208bcc7d0b8e07740eb81d90b82076c08b84d501be136c00080b5087a047420c8137827a31fa08ec3a1101a101c09e823118fe2a44645408d805a31f40ec81db095212dc4b14037805a31f433f8beb05760164623808d18da0aa401b403180621602046c013011900de016867f0576311c2e385c109be04dc636805904aa31cc2c0800904422eda016c1dd03b20474608802d17d6005402c9280805b0474608802d006e320c2dc85c1029e06ec01e849704ce02cc2a8426783ae076413341bb823a304401b82f11905053e0dd84b9188e047460880371906053c635818305e2076401e896b0a8631e41868c9c829f03842a28400805b00b4074c11d182100b60168037190612e4623867f03ae07640ed8c7905460bc427a80e91206053c48a44f58b7207641c285c106fa076c4b580b3028e32743a087530c821bec4b942f1837a09d6007874718e500b601b8c830972311c0ed80a1023a30440dd891704ea06f4016800f176d09d60eb89cb03b225b4561814f829e31ac070826780c205d20dec38506fa49a418c80b380c602ca0ddc4b9188e05461518c78823b076c0ee811c827715140348176806f07740ed8037023b007c07e8bb6814307740ec81db11b6232407388c0806f31e42e084b90cfe171c24384d9188e12cc1c581dd03ae076c15189cb11b6245c0a8811d18da028456a82670de600dc1f48bb6823b12e462384b30b8219fc2e3848709b2076c151891702a2) (ReplayFast.packedGroup 6 0x15742ff804d000617e409188b7221915763ce855d009a1a5c3c187670f411a5e3a98697041217fc0268029053e185c3e28a4f238222dc14a8305028e40c234bc029009a1a5a34ac0291fc9157635881df090e17fc02686bf0ea617a410485dd0052406c3b480dd0d2a19243c1834f05820a841838553008a157450f9037206a293c28c8187116e13b412c90308ed301347f246bf8ea617fc358820924b217fc292804d0c1e1d9c3d4855d8aba1da2358c5ff009a1ac42f0885102da435a358c04d0bfe1afc06e87830f3e1ac416786968d631784358849916da183c270883d21ad17fe3ee804d0bfd1eee40e902a8f6300a48154767809a1d9c3ee85ff8bfe40aa3b3c767009a21443d887b582da40c23d8c76710a20134014816d22191ea60b685dd22d11d9e3c180df009a1d9c39847a181ba037c8494247809a091a30cc6191e451e7e026879b21ed1e76026879b8052406a3c7c5250ed104ae2e8812a8f0f0b4410487648f0701347d0804d0f0300a47b440918006001404847538baa1d4a3bec0251e6d1de60128f128ecf00a48844761805240ba3a9c04d205e00a48854751804a3cca393c4d504750d561aa811a8a5b14b40a74701854211ba364c6dd0ffa29722e0c7010d921cca237c20f03c9076e33f81da807711bc01d45b38b661c9a2dfc4410b8116e625980c288a71844501413788aa04da20dc41b1635095e22982568a970f642a543e7801e0f9a06cc5e701b1130e06e84c2899f131426745478bc2151a197c67b065d159e2ec85668b23177c597411f80ca047a07ec01b01f916262c885be8657003419540f78bb603da27dc6790b71120e2b58588889b15b427d40d9821a10e412d8107089a18a2025c48300960362375c275000d106e00d85e7036e106c31646cb801a2c1a350c01b0d4203e2283c00305ad02ee0018005017602d428387512575141e0028507257d0a06140876104d5187601290088b33165c2cc86568bd71cdc36540d581aa01422aad1cb054218743f144118dd6363a06ac14f0a1a03520edc5eb096612dc89f40d581ae035414581da870b39a41678ea284ef10442aa83851cf500ee13b803a8ea311fc1da4747a0960b4480f47279fc20b447f8463b8c761fea37dd0810de300a47f846eb840e3c6a374c541029d1b2e1b183570e411a1e2cc882e87cb1c942c98720875b0eb434383e4887716ec2e1843a85130a24337464f9dda3c4476b80ef1e2519361058e0f041237ba299c5910a6611240a742e385c60a5229ec4a50a7a053a1f3c3e70fde144c02844c38a62130c250435586aa128a2e5c4290bbe49440f540478bbe10a43b381af008d10462aa82a30542393212bc06b0cf213c42e982570efa104429686f0882313c42288411078101563b991eb00a91726293864f140911d62e5864d0b91011e964804708ea0aea2e4c5c924c915a60358131889629fc0d785690249025604a800d15e9025604a900b009a04c204ac10d08720252274c05f002613a400346bb8bc204c235ac02d047a1adc355c31502911a86124844d12b51a661eb85d90c061bac37483008a2b11442248019057614540da83b885af0f5c16b468b8e6e4aba0e3c0b5038e02da075c06701d6001a343c207041e3e9a324c6491ee640cc25890488c9319247b684b720590d8610783608ca3400c7fb82a31ec5192625984af1ed1082e6f090d5041642ea1d6cda7075a366a320c1f303e2005c184463385421a1a30ec8550d1517fe01491068bdb00a476d45eb9f6a3eec2578fb08aab3a0c3248ea08a131424285c50b0a9d154e1548baf0412154c44444238846053a253c4c50aa9112e2248c4c81db03b4032822108961d9a14bc45108920a5a252c4a7094a173627784bf029d010e0218bae8b9712cc15486328b8f0c34294855187fe20943d585ea8a0f11d424180b485af17641e083bf05ae17642834501878214041df403d8bc6131433a83b1007a0eda22cc545094105863088160872b11641ca454b85c2152c1df41a58b1e154204dc09b0c5a496c0d24217842e07ca2e0c60f0fa60ce630783388b73000c2d6c4f10b53129c25183c314f216442b4c569052d16262c88473029d075e13f838906f6075a283c59705850fa62ec800f06fe0fa41938a0f0a0e15c42cb82d7029d105e1eb84168b0312bc4de82a1073e1ecc40787ed10ca0a4c359868c81870a8c061927c8af720e42038b688acf2fc461983d70a97165c28a454780ce093c124823b047207dc477827f053914ee01682388a2b00641da83b708e60aea288c06b02d5072e0bb81cb02f9141632a84c10ca103ae03392c10a8e042c18b80eb02f912262e888bb062e122227ac317028d137e20c886689b7010c34641a3898e4b0208ac1a302290d562c481148277174409d84a6865f150c252432d865e0d520c9c567065a064a26ac31906ae08e2267c5e30cea471a260c3630ea112e614f82a320dd125e25f83b30776125a1d9c3b30762000c2e884a4892f127c25085d1232d0c062ec91e9147a0c045ec8bf0890b14240a74335866a0522236c67509924b5a226c28d0bfe2252044c47f01110a761978357029105463b385df14fe05440f541f9853a22ec2a4831703f110ae2ea87868823145423a814e880b37b46fc82a11bb910061508dc287fb409c80282a120b50f967c5820b1f29)) (q (ReplayFast.packedGroup 6 0xb12329c6630baa194a1d1c14707451c56830906d0cc6175439286538e321c5457f86528e4b051c28f44838c1e120c84c906520ea475c8e083732109142625784648907488c2ea860f0a12475c8e0872520e641fc150848317711c9630791d7238201bc39284af16ba104c20c823306e639c2119c25504662a32392c60f23ae4704847927d004e0df477b806307561bfe0118dd68a131b1c83744db8df603fc31684db0ec641e485280231ba20dfc1f185090a01136e26d87632125136e30784da8d670a8439f44f380523f7a26dc76320f2429c8eb908923820b44013807517323bcc0118f7f00c60eac6e8449b8d2a41d2235c0231b990b161e2842a85870f8c215421d895e0a8407d846a80e7003c1ec83c100e613cc16140ab85421bfa01cc00d043a283c01c922d058a02ac14741d189ca0b540e841fb83f621b4944448382be1acc26d40f9886203e20c5c49b03160d1424183c288e713c427784eb0bc6131417e8473029d030e25b80c28dab1b541df426784ce0ef238fc01b05ad1bfe10382cf08f118b631690768db719e42d64329829e0e5419446d99dd600947ef40c5818a0142287c5130a1e01422c7c67b25ad12162c784848dab13ac13346d1a016009c76d468d8f3e4032343c0291fd118b60148fe68c57093c28e44db895e136a2dec25b04f9106e127841a85ef1b4417b86d88adb18b42b6862a8aef0e0c13542798a3209e2049c4770902024a2b6c5d50f4905be2f184c5031605bc1d844cf861a0a5219fc5df067d125e26784968ad7297c049405f802a017c0a844ff800601341da44cf897a0f5429984ff0761125e225856d0a5a114424b449f8ad615c4250449b898a19d424f43bb963623bc24d43b3899e13bc275842308920eec2e6852d0765133e62684ef09d6108c267456d8896133e2968408893b013424e42fd8bc619d417e85770ada133a080c00f07b2040226cc5bd0b861364239465d8e4a1a1c38f447387a611cc1d8464d87a62984239c473189914ce001804d076d00f61eb803c884f071c06d92bb06f64a5a211c42708450ab610481e08173218429980b883d70494214844b055a29fc2048001077607aa24bc497029d17de20984528be3093c58d441d8bbe174a1e4ca7907920f021fac3d9031108c611883f5160d082e326820b083a083c88545cb804a40da0e6c1cd1da5171601280271fc1163601390188ac73d3c01391288aa713bc275842c8a5b14e4296442d885a0d86212814e85d70d841754231800a08c220fcbc71e251076103820a842f085c0a44403804e39e21fbd109004e3cc21fac00104610f261ef814e83270f5c5bd40ed80ca10a42e58a7f0772492c07684d882bb05742018192878f0edc2f883b4870b00340f9412d8ba204b21a1c0231bfd0c3e889852322110ba6210850f029d00be1308265005e0a7428e42c78052009c71e41298252397c0148e8684df12dc2a9413b809a04ea0e8cb410fe62972094c1290bbe3a240148e60825304a42ee8e930052399a097c00b25b504a63ad85d503a20a840948209025e2ee43f287e3111a0d9c34f84a9095e17447278e8d25ae1a242708a5d1d2904be2ea81d10eb604a410482a10ba204bc1b3869f095212bc727875d25ae3a32097c5d503a21d6c09482090ba21f8c41a812f05a63a543448e8d02af015444382e8825f17540e8875b0252082472e41298eb60a842ea81d1009a11e40f287c70f8a474452787ad0ee6470443291cb06860b1c1e483c70bee12a432e83a1175e1a3434785c5064209bc37f85630e6622ac45988b511721074416841f116e0fd41fb830f0e92055c42b8129070a04ea094c12f025216322fbc75b054211e42e8804d0bee121c3ae84a28bef17540e8875b058e0f1415084790b8a12bc3ae83c08b8b17540e8875b058e0f1c150847903ca1f148e091cb06860c1443287c723d61dcc52783a1175e1a34347832104de1bfc2b18733115622cc20e882d083e0fc445b83f7061e12340a68eb31d6a04ac75842c7854207943e387730f86216c23c85c503f612a4163804d0ba21d742518e8d05a217dc36d86d48ebb1d7416782d31d1a13c474a475d9cc60e1672e82d109e20e1236ac04d0ba21b542518eb28eb7174449391dd1cf11a2602686888d8f01542e741d183a200a4732468989e204ea0e8c5d51d1d055e0e781d102ad19763ad875d0d1113e636380290cb9029e05386168013002427c47e989621494902433586ae0cd213ec5d504f902f636e80bc8fcf29cc207842d029d0d161ea83448fc343240118dea809b177c02647dd804e3bba3edc027220902be01280ae8fb31e7c87c43938c220e4a3eac0291ecd1f4e30e8f108f9f3c443e6c01f1bd91f2e0138f2a8f931f24014892c8f931ef476b80231afd1ef601387a9804a247a3d0c02520211e7e01488e48f3b01145c08ca88f07255478e477587aa1dd23b4c3d11e211d9e1528f168ecb1d948a7852922891d9629285272291191e36e84e505a6191c64d4753804636fa0f0c2d103c11afe00f8f188d630b443b245ff8a6e09622aec0251ff1091e0118e14809b157412380270aba091c026929c8bf31494434455d8bf2157402685e1217517e63cf855d009a000c091910d0bf217fc0028851116e41d452787ed01ba29443c14697840207822fcc55d009a442406f8783053e) (q (ReplayFast.packedGroup 6 0x10fa2d9c511004e1f5c15245118ee201342884491804e12422c9c06304d208e2161c4a90585162625885608aaf138425492d68a6b0c7431d44c5898a31ba24dc64d03210b9e21c82e68753198c31342fd841e1cb217bc44102c106de026922682af14bc8ed4135829e0f6c1d140598c5a016417e8157075204d41ae908320fe148c30885b708a63dec20980190d0a06da09ac2fd00b20ea4830815720f2105c24d8fe120fe41ec27882f705c21c4c06f85571b96061c1a282a9041e04d40a2890c893701641d4841703150ea631682fd02ae420c308805920ea126c2918a770751126e83c849b20fe420c83c90750c5a184436d84f10e2618dc1e0449b8cf202021d4d21520fd074604387b682af01641c981d105fa0ea402c8a7720fe41d425790610cee41cc15083670fc620d40ab41d185fa074483c43a985fa126c83d435d8bc60ea217ec2fd08e60d72279c7c10e010116022841d949e22da17bc18b09e219e458884a3097a4b642c982f6872719dc20e435d8d2a13cc1c9862d06ba148c308806f0046173c41384bb0052009c36a451f854212bc8fa4207840e0872279c68709a6016226dc6792445134e33c86db097301342e943938d2a126c02c839309e619dc2e984b90ca60824014821d1fc512e6014865e894f00448cc449b82c601621c9c68703a301640acc689244d0166316815900b241e40e890830bae0e4a161d1bd077107460ac908100b241e40e4907f03a241ec83090730c8e3f8202cc15903a2418402c81bf031641fc16184731b950b0e316907b21061c5c527870120e507460ac805903a20fa46e541d182b200847f041598de2074402c84f30586121c0ac867d083905663168159093511ae2f184d308d5126e2f1862d00f6008c6e98ddb1b9a08243088523233a1cb42548d9908d717dc964415987d20f5c0c4851f004637346cc829f24fa1fac8f58158888f114c5f4830685fb008c38a42c389e6074402c862d0586111c316846b05fa11ce2ef807a88d7008c38a8101898e0402161c0590bc60b0c011807b1ba10b0e0e8805909e6062c161862c888f42a4853908906e718441b942c387d20b0c2b382fd85fa18440118dcd1bae3664168849885fb42446ed8f8905a212e4103847885870fa4161803d87ae1764262803d186616241d841a5898a14d425382fd0349074637880590bbe13cc0e881c900f6136c10486ff0d6211aa03dc00f05c20f6403d83be8587008c6e841d180b207441f485b283a30164279862d01fe0fa41eb86ff0046373416886b10542080403e842b0c1e37520c5c4730315016624d81d10c5a0b0c02c90b70a461844840806f23ae173c41d8827148e12ec7c38e750022466422345b38046376202cc1d1058618b402c829121050df60b0843d23261b3202cc37d03a20b0c316805906ba184429185cf104e12ec8eb883b148e2d6c42991a323a201bc0ac83c5073a104c2d98f81037239ca2d9c20903c600a42fa823f0cb216cc2ee862882b305641e045b383f63fba0a9c41902050166316815300b1056627086cc82a7184429185cf104e12ec0b0845302a610f42098a0f04fa008c12a8d6a82a7184429185cf104e12ec0b0843d141e008c6b581531ba90166316805902b226342b2c45d04d21d5a02cc06f0c5a1edc3f6909124fa008c14f8ddb1f12283c1d5843d125e009c02c451f8046376a1bec1d10586121c31690610cc241c4308806f23ae173c41d8827148e12ec7bc8e6d0022466428f42c38df6074431682c3210641e438b87ed20c241cc1be867520fe326c7f0437d8ba617742d98bb920fd0b56215856504f90b0e0e882c30d0e13cc31686af004e194c16a820900521d340f0869a85ab0b54011865300520df436a87198cea120a38ac0291b611abe308835c8587074416186868ac310645ae4365887a24ba161c6af0c5a15843088159244619d41b290b521221f8c15091d1004607946ed820105851b567698e59233636c22b0c2d50baa174c33a87b70fda15821b2c675212242d41b28ff28d5f41a43169071176a18442ea85d30cea41bc83184991ef2147c06f80630756008c6e4456180523fbc5dc8fe28a9f19d491142d585a20b547f1437d8412217c3db885b111a293c01180270d9247b46eb8ef70e1a0df226dc0231ba5120e20c91b125462d721d1c6d507810dce1508ad683a30e8c24186fb03a241ec830907520e60dcc0e4907e86e712bc1508a5701f6221a0e8c1d1212a419410490850d62072484c41d18a9e0dcc10481c903a20b4423c82a109b5074684781d11fc50dce0e490ab0ac2422c1b990aa8a9f41ac2a781c920dd153e0e88fde89071bec1d184830392153c83d907920fe19ec2e98fe120e616cc64d87e5111a2974270813a8a9f072424184db0a9e0b4415084790412194e0148fea8a9f00a47f144db80523fba241c4f320c10e8e31680ff09b60e8c840909b2166142485792230ca6051c223c0271df10e8e26d80ff0c5a120c1d1909920ca41d484b908505a20dcc01187e51b9e22341bf83e309c24adc2a743a38c5a03fc26d848324460e8c38a42c58b020b1410e43a3a44618b41d1907d20fe194c2578147151a3bb4737841915f2007c270837f1b950e8e91185d5074612bc38c82d105420dcc22387e30e521aba38cd08d0ca6051c3ee43a3a15a194c1d142c58402) (ReplayFast.packedGroup 6 0x1cc00a82071186283c1f1837f04e2457c30780ff227e4584178c2a103c909de11f91d4840f002402c823300e6005403188c3141e0f8c1bf919b01fe0eac21e844f040e0bc41d8860f125e09dc0f243b19d62460c0bc8fd285e3453474d81791f6908ce004836d00e60054004823322ae230c50783e306fe09c6227820684670054031850300e6002402c88c3141e0f8c1bf919b01fe0eac22782c10cca081c7559175069e3f1c150872a840f19ec1d184f1032214bc2b9865c82330a7c5b88293047e1fac28e87970f5a0c148f092a323f501ce039800900b2081c11981c90046176400a86f500c6489c52691ff05e209c441a883f0f26474442a87ed24fa38dc08c8dac84e324842708bf08467081c039800901fe17641f48bf10ace138491380231c3e38846d182d116d9081e10380730012016400a856501fe018c11982710046214470842718a4a0ec41508271087f183c0f24271805610fc1d582711f850ec61d89168846715f42f585ed0bd202cc0118413083213e46bb82330ba517b60118e308bd7018c1d885588afb1494150822f0a3e20d42bdc30523a2288428e455987562c3c7ec8eb7053e12c41f7454b835a02da103c0730012081c2a580231c15152e07f84110a6b008c70f44118542087402a81fd1749081e03984870012016400a802b040e10448cd806301fe0eac8ad864505820d3c33282a109661a02103c01500e600248cd85350bd2194c2578063040e03ec2fd8e528a6b01cc0048059002a03fc38683718d0e03ec3d987eb0f320dc410e81fd177114ae0118e04891712c47dc4461894e35e21e8c0231b710db60118460854b008c6d140738012016400a807309ee0a94031848a854b018c29280ff07a101ce0048059002a140c039836d0fa901ce15280728a07002427bc0292039122e8ff83ab06850f461d581b90046381c6b7839f8832481a1b6c6f501fe0db43c782a9106a1e4c8e8885502310db68a183d70a962dec3079152854b14942ea84b1240a106420985d3148e20d48d1839f078a2dec2bd860f04663a7a101c0231c0101ce0118d9f0aca1fe43078fb8802b002400a80590406038401383d1054a013406e80e100de00a476d87c900e60db21e8c0270012005402c820301c20a94101806f004e1a22101c0270406002400a805907a2019c0118007001e0e4c6c943d187a2122c01382030012005402c82d11176042c12e823f16ae13dc5a78f5089ef0824281448b8012080c00a805907ae176445d922724aa0c041df83c10b2e19ac1b54467961e35f20f2c7b703ca01f2102c29f0e5a07f403e4203804e080c2f68009002a016410280eb05490816004801500b2059c1e88009002a0164033820507561f22102c10b047e00a475d8423083238f20f2ca4f03fa0792101c02707a2002400a80590dea30a46168f2f00ce03ac79d82031d8a008c1d58d8884070a7c25884670f8e1fac30b81e7040a080c27b44678ee647ac1d0839f0916119c24644f785260a54165853488cf15f42ac84f708ce14aa103c6530756081c6b845bf896221ea1f2c7370ce60c5c45d83e50e421d5433985ea802b005432f8027009a489c92a85be8d37013481d92270412410492a86b1207d197e3b18015004e197c344c5070bd9197e037802700ea3c92322c3e91f7d10ce03780752289005601380150cf610cc0e485ad0b7f00a476c8ee11dce1e1c772426f9d763b84773826f1dc910ce3b180148363131c0d88433032116962d690348937131c24d41578cf6055a230c0291b7510fe75480831c21104675380831c150ec630787f886a3104c646425f8a4a1c3c12f84410c1e208441385bf0f721912163c5df0761049e2ec83b0802b1e8c0138127001201745468305058e149458780230372001c6c28d7d002a0a7c51c8d86858f2c3c0118d88824f0b1c093802707263d340e48f4b06a23d1c10486b11e490d461f4843e824f0b1c2ef8009004e0e4c1a881c90822118403d85a5024e008c6c941278d62049a230c07b08c110461f483010cc6152c3078f291eae3d5420886b08a970f5c5c140738a9601ca1dbc65f076d0b1e33082c70d1210643d18525240e009c01481c91dc91a26004879e84e30aa41384687896212bc7e643719f9a0dc48f046539d5a03fc75745b380523fda2a4c04d0ee10d8e21482a683f3152415383171176042c31181f906c61c8a1e8c02707a1108e258829f102109b601381268447094c0a481d90d6d075e1f08182817318dc05c418f83920e2a004c7d7001200a43af40b9884602e20a1c0271b010146713818f1c5100263eb87c900a200242d940518fae014202bc023004e361a028c0510f91014e72280ef1c7901463eb86370b6609b402880b908461982028c5b304da01ac2e183e101ce015c028800f0cc1014602880530286075c111405787c203fc1bf83e909c214340288057001608040138ec30f3a3cd2136c63704da194c342c42d0171194e035806f075613b41b6c029004e3b8475d8ee7055a3b62136c06b00de0eac07f837f141e138422480e706da02e42098027090e09b457c436d87c60dfc03783ab0a1a015c1008027090e0db4136865303c90026004805f00de198601385ec8cbf0f1494440ed80ca011c0764653949e201a326c00f02a118ee25785828c6f114429f8aa88aa7154c40c45f7804e))))) (q (q (q (ReplayFast.packedGroup 6 0x34409f804f005200540a686f901d6411200ac0290046034409f804f002a4aac0318549000e01cc0058dbe80e70054027813f00e60344014800900b24aac2a4867b1ede00a40118dbf0b5a466c8298e6505a20462068c1670cf604140688029041201cc00a80230b5a05b413282d108f20a8438683e484cb1c346e2416d84120e6c23c82a106bd059e08280d1005204fc00a8f6d00461c346de410581a200a4082816700e60ab400a80092082018c27d800682cf00a40b3810580e60ab40688029002a0024082802302da03ac02c416d8cf6018c00384fb1b8a466c5268e690b4a05e40e4905a820b01cc10486170f8e0344014813f002a0024082805900c20c5c01181471b7a411c8cd8a4d0c1e398c0a9902c820b082430b87c70f2e0ab414f802300c603948258dbd0cee466c52685d31cc647842ee864881a300a409f800901a21bbc014813f01a2000c002820900e6005409181b70eee25a430791c30f6e0c143e881050479034603982ad005204fc00480d100b203840db904a81a31524397409181a202420b3c13f001240e2039c029027e01cc0268771203d01ce004807300b203ac0b64073802a059c00a807304ca3d9c03180231b6e293480d817903924092132c063075622fa0f0c2df1b4905b680f813f80520f24132813f000a013c00a800902da016406e83171176051c12e83eb04120c6c0e881e1036e183c82b431b9ee206dc45b831b128d0fae00286e50266413a0b6c015009e04fc13283c907d60824037804d07da008c3da816d00f637021f6c52500de0134001860f108622dc1618b5b235647ac3e88853087a123c27081b7077a40d41e28615250d0fae1f5816d209d0fae037902f0a4a0134001860f05850f260048015009e04fc132902104120fac02c810b02da408c11f83c887d7005409f82650a4a01bc026800307d60b0c80d43eb8c1e05b481143b18a4a0b0e161919c84cb099409f804f001200a434d4265801204fc011802900de40ac026807b1c0104fe1328209027e00540458063149a088c01183b1053e08140f086170c1e1f148e08295060a051c1c98e3287630054031808b23fe00a40118a4d1b2d099600a804f0446022c09f83b100c6293401191af1b4e09940998e2c8763018c8ff42c7847e168209fc0150116088c0278009027e08240318a4d004647fc6d181e10726388209fc063149a04fa045c2c70116005403182230762008c01483eb075636e21f5c0290412018c7b4808703c222dc81a90310e9e09a422e865687630b1c0278760858f088c04582c70052008c104801500c600241d883ab07d6016418b810b028e08fc1e48dc087d715f41f2c1c91b850ec6111808b058e00540318029041202fc00483b100b20c5c0858147047e3dc41e4c41d03c50ec603180bf0afa0d7e0e48f728607018c2be81c90ab10b1e00a8063058e0eac02780290ea50b1e111808b002a018c05f804f00523dba05fc4b1040a17ec3b991eb017d022e00487b1002a018c1118009004600a44c1808b005200247b542b3853e12c42c142238052088a138c1290ba5088e00a822300c6293445f426580c609a422e92190a95088e00a8167002a018c0278009203a406c81084190412008c6db83ab1ece12c490283a10a4a204c02c8a4f13ee042a0bac0231add059e72f8023233636da09fc0231c3502b692c805881170eac6dd407380124072027c04f0a0e02b4027808b00e6005409f829f087e059c026816d0ee2457a0b3c08b009e01343b88074827f00a4398876300e902b602785070116013c037804d244e01cc0028015001205b4056805901ba042c11f8781026645ac07f82d116ae45a2056c023005202b2099c60f03a102b603780ad0c1e1ed2056c06f0ff236e2045c08b00e6013c00a802901fe1d2c3a68507203640941548179096e1d8c0118e5f1c060f8c099408b8052013c0458507009d022e037901a80e7013c283804f001201cc3b1843322ad01ce03787b0809f0054039808b00c247fc0ba813f002a01cc045804f015a0c5c0a380eb02ce008c1384167815a05d409f801500e6022c027810b047e0c5c0a381670046088c150826507923842132c2a1095e20440f284190c1e35d2111ce131aee38c4101c41903df183c44b4175802a01cc045804f00120db209fc01500e60acc045404f9176099418b8061009e088a056c01500e6022c03091ff002a01cc04581ef021608fc18b814701d60024101926706062d6c8e88c07076237fa027c00b00c2087c09f82c7009e0fb41f580ad02ea49bc0cc86e8858f002c10f8442856722ec1328317028e018439b822307ca0acc1af408b80e6042c04585d9244e03ac07f83d70602140430d89f5058d0f6e2578daa879310740f343038c1e14aa0bbc48b2295022e039810b1176005418b80610606001c00e808b02ee05f40ba853701620f241df83db09090c0e0398015062e22ec0d4c061141e466c058830302ea06a4937413589de04d226bc0291ad10ec607f86c71c0d0bc601180291b2d05de0308541038605da0f7c061075506562b884d6826706540f781330402169a16fd19b1ca9081e014902c80e71d8c004801500e6081c16f8063149a0bc216fc063149a0db2119c41308320b7c74d42078ec60054103823300e60bc62b280ff0046380c138ce251c4e183c17842078466) (ReplayFast.packedGroup 6 0x21841de8c27030505665838158872b18348f24159819a03dc0ac80df0fb21a340128f151e8a3c0c79f8ec5059e18342d5438d853e3e8a0acc0f70fb2033407b83751e2a3d1479f860d0db6001c7a1806702b10dd61ba802706f303dc806437581ee145a197c0271e5d03362a483750cf6150c1978819162213bc32e80cd0aa61124204437581ee0dcc012834486e73c540b78f02868b3fec0b7900c85df00941d741a39ec605bc7b241358cf6037c0ab81a3098e0bbc2c78135022a13ac5438381243d06c606f81b085930a8c86242799f160a847d5420d871a2d220acc6c300b103de1a282c90bc20b5407b8279041a0b242f087710ba619d435d8ed91dce3b6c7748ee51c7a0b44308841909321e3475d81591da50a160fa828503ed0d9e00d824f0d42092496f828d08f90d1633c892705910c7620c8e5e85ff093c35d86a912b500f633a803d03150b2607b82c902de09e41ba42cd87e20b32058c0211fed00f601e834501610b2657782c885eb183c30890f28593134c16442e1861a3ce2166c6110c150b2607b820d0b5e083407b82791dce3b9476a83731dd109e601380f6841b00a407b40b1a43202c20c8c419112d05e62368fa082b3005c2a340d38ee24864026813b05be0642060c34505c201ec00783d9020213bc02683bf018a020c22f80d30181042620c88bc81ef042411681791e223c8407b84f11dae1b6c1e180e1087a0bfc77640f782f2042407b820d1e2503de0bc80f71e3a296408440f782f23c44790861101ee3c6442f888d10b6042478f81590f920b4c00686c9040209220bcc109045a04240128179201608363e481818bce01ea0bcc02502b2184480c41598b9e1dcc3e4809509be3972084c18102b205e41068f13021206643e44109830205e41068f1301ee3c6478f8f1d0dba3c4477e8f1d05423c7c16e87c91dae0bd416982c108f22afc100810905c908360c08179004a06fc8054179830203dc0bc8f111dfa3c6478f81c90cf63c7476b82a105a6326c3f287e3111a0c041b38a5d0aae3afa0bcc30b02f207240c041798fa609e40c0867b07e2083430782c909d613bc4aa80250f92404c02785d30652016424e815701063d940bc8128859319ec09d85d2841b1bd41bc84e1004a405c6388c75202a1b7415091cf00862d243db863324120c7425a82c9059a293c399820d254d0de633d8487004a16a434e9017202a0a7c25b804284f303dc3d0418189a609e40c0900b06d7177c16ac07b0f9109e616a81811fea402480c90170c22475c43287c904f23d9414f86e115de405213cd1c101be0eac1b591cb202a19d407a84c90bba09e21b5c30d00ce3f820c0c36b09c606021b5c5dd03031f4c4af878905a61c5c3f680251dfa2ee478e40f783021f2401cc0f7001a00e400341818ec606021b2c5e707750d562ad85c0867f10a419f412d8baa04b2180c2a90d3d02ee02680ba85ff18442e3411385fe044a17ac0df093503b62ef80ec85bf12f42e64277912a15aa0e7c47706d5066e2ee86908333178c262417d88521b9a0b7c1df002905a62598474828b073c0b4413581be0d52058c0e106c9007616a801d20324324031804107d602c426d913c81630b4c03e829f00423ebc0398dfc803b0b541f88611003a0164294830d008202c42788679148a16a421e80df07fe15447b2882519463fd2058c30d0a5202c480981219412405a058c30d0a5218442a8843d141e00846fb8a091bf50076070801d0cea05bc2d4804989d604d200ec04124d213ec308801d1fea430c86390c505a61c7424c84e11f160f0c1e08a7905bd00760208611003a40541508b5b0af6473a00ed26909f60b740708611060202c427581350a62051400e919b141e10f402491111d2a3eb420c84b7234e0fea00ec061003a066c09041458a620384030819902430bd40be40b185420384030837f07860f0453c845b07be053c29884c309420b040a28575024205f4058830504ee08e2180d26909f644e489982d30e3a01f4270829f07860f0453c8fab05bf116c1ef84c3029d0b5616f818187920602143c507082e1a64180803d0cea0de41b2418187ca060478983ed1e223bf42a78f1d05423b5c78f82d319362d5c23c87eb047e08043b982d48303255c1f6861107ca0fc430e818100b20c340128ff52016153c80a91d5239608fc3f586ed04f9060694e830b050e13bc1ca84ef0a9e019c07083e90396060401290151eca0a8425b80f30f921e54074880f10f639721cac53109d60e521f4c0e109d613bc0e58199072b0e540a786690a090f961f883e900b20f947888f211e360c342948a0907da3c7a1f2c3e507db13c414343e981c21b6c1f443eb8c22183c89b43e987ca3c4476b8f211dfa3c7c78d861105a61c7403e84e1053e0a8475f846d1e390f964ab929d004a184480b9013088218d4497825d0c6239721e4c3e90f910e6e3bc900a86cb14f429884a486bf26dc790431b8cc60c02185c0251fe905be070816e85bf2bc4808428786fe1f220b7c5310615048e77f80251fed02de1b28a0e810b2fc461984ef137e217422f847702de0c02020c12308ba2dec03182690caa02dc11c8481008202141434265889e31320b6c0291ff5059e00a888e827f1fb48ec4119809a01ea082c0150b6503ae01180d1805236ca039c0df0755013e07080ea802b)) (q (ReplayFast.packedGroup 6 0x28620e3c3ad093201f4175900283573dbc0398dbe82f31f445278209250e078c12e823482e740bc7fc8db9055a01cc7b44111805201e205ec2f502e501e601e804f0082018c03c9013202240643068101201a02f47fa86bb0dd63974006801b1b6a402c1e5841924e102f601e80412026018c42187b70ee6293c3f680bd201604447b2829f052a0b1c9044111807a018c06f8073037236d40848e5c817b066409a8db5114a3d9203cc03d009e010403182d30202022405e8079136618aa05ec03d00c6040405e81c702f2441a080c03d08aa21cc088408987d6085203cc03d05a6018c5fd807d060a2a3428e823f00f2022404280c7871a42f2044c7b70fda01cc06380892236326c85e40798b9e1dcc3db878505a601f45fd84870356040433a8079053e072c7d7830d0e2501e67c58e79083201e20e5c29f0906393a0d5c2d300fa01cc0d580c78cea177423684c909c20b4c03e8941018d071e01e82d3009e010405e81cb038e073408f8215a232183488f41cda226183488641c7807a018c0808135038e2fec21a91068397062c0429106838f01cc09a9107011300f422a8873135a146c04481c6817b0b4c027803d0082018c1f580bd031604d4080817980361baa09ac0df23fd02f61f582d300c6444c8858135221a02f4887817921761bac00691ba82f30b4c03e871d053e13840bc4127860a4792080c18d00f9013e01e80630a220404014812703960d1407b8a59009d072e01e8101008200a403181cb0c561bac182800d23b2008c8e0833d1b81072e01e8101008200a40b782d100c64004307807d004636cc0e480730ca1049e0b7803d00c6049c0e586eb00360f420e5c16f004636ca093c03d00c606640da8ff8820300f428880410202049c8099011201a183c4218b5b0ee6072c6da88bd0832072472e90150d7613cc7fa41cb807a018c0398f65039606d47fa41cb860206c60e49014824f144416981271222144401e806300e63e8c0d881b5217906c688b829f05261f8c180881b0ee1049e169803d0082049c462803d0cf6010403180731f5206c486181b5801a1baa0d8d12b053e0a4c3f18301010244ca093c2d3007a183c8f2807d060a049c0e4862b035700842024127807a183c8f2830505a601f40318073039218ac0c64101807a144402080630202404c808900d2016183c5ad91d10332049c6da8f65114a3fd42f38770833329340268198820300f4288804100c606ac08085df0332226a080c03d0082018c08085df03322312080c2d30201066601e83d9149a31bc25f84bd092a099a080c60f00fa0a6408081270be207240c64101853204040cc85f1031906ae883910d0c1e0b4c45b8bfb0fda0c1428e824f039242ec64d910e81eb03d480b41a58eae130423840af815e00f20c6c279053e0b22057c265015d060e88c8745223d04d688687452225049e00c81b1026904462068b2525ea109429c852d084e13ac30940f781be208a07ac0211bf5030610a8384815f0f5c5f883a305be10dc09340858fae00f604280f5018200f405781cc818300f43b4803d010a08c4222803d01820c3430680f71dce470c76b40f7861a0e5417940c1807a03dc0608ee881ef00f40608604807b00f405785c481eb19e425c8182807b00f404282310182053412780c380d616c40a583570aee1352060c511010902be0428545031a03840578873093e0a5c25040af810a01a4070818d0a8a13ac27781cb0af20d82042c37501ee0d4a027d03b207e030c7b5403d815e013c07b8353004e02bc02780f5015e013c01e80f709a6044201ec0af007a013e1d9849707820f0c22881b4807b1ab405780c1009e00f40428663050d00f6060804f015e03dc13990f92232447c88b803d201a446c16982a10dba326c03e87e50fc6223442a86b90dee49ea069c4f32235030605783c90182013416a40c180b21ab405780f70182069487c911f222e403488d830d03560b4c36e91cf0c721bf42aa40c1815e034c06042738c5e030605780f701820bba137c06b07550616012900c8223009482040af815e044411880f71e2a03dc0acc2310f3d0446057802501ee08c40c240cd88da446a057c0af0ed2009c0129009015f02bc0668ee3019a02bc3f840cd804e244c057c0cd070e0334057811102b23b5c27d8ee705a209cc38e802309c213ec00185a91db635fc33a800b06fe09ba139c003000205ac774415981ee3b72088c0290222033405784fb1e3e0b4c0ac860d0e3a01f45fd84e105420c34001800107820f0c2d48a7908a219d417484591ded0566001800102d63c82088c0cd015e13ec07b8f4305a60dcc78a8f450c1a008c03e8d89053e002c76240cd819a056207ac02501ee3fea066c027015e009406684fb202e0d2c30691d716b647048e880f504ba18d421e887315523f8428c827281eb04442d88305047e28248e581e70a32405414f80f51ec90d2e001800102d64062066c02506f102be0668769015e0336066830b870e0566013830a819b03342228027122503360668159009a03841d783ed0c1a0eec3db87ed00520d2c769829f099d0eee3068ed71dda0c348f283bb1e3d0fb679083e980523ba21d7c159019a0ebc013860d01c2037c0128f651fc20a7c1f2c30d23890eee33c85d2875f009c4ac4257805240da0c1c4f10cf22c4412b84a30a72) (q (ReplayFast.packedGroup 6 0x1862091c123024f014c09d8525025603bc093849324b218444a986bb20ba0e7c735412780a6003409580a9053204ec292925902e6049c35d802703061fac93e8f5b073e39220c1c0ef00aa3b92093c5e1001a02a40c185d30532149415882b70d260cac01688f1029208dc209835b060a195c14a843d024e1faa0c1c60f053214940c186bb033249f43f5802723d608bc7aa4199a3160e7c75c41838392009c1664173853203bc292803902b61aec80a84af073e3a542f78e8e82c312bc2f7415b8c220a6457982b91f5e1aec25883ef1d2d04ae09d805302c2124c09580530276058401384930a4a3c4c8898611061a09443d7815a82c300e4006816102e63cdc79982d10306184479c8249039202a41008f35053249f43f2885b111a1b220c1c16102e63cdc16880391e66149410682511e6a1fb457982e123b105ce01381618bc2149401c800d003a3c4c88591110bf2443492c861122260924579832b0152086488782990bde168c1258149005a0c5411b415b8f7e402a09dc053001a007409d849301520a640ad8f4f0c220f920adc00d01520a642498027029a007489485d7061a133c3f587ad0f7e403a0abc6110c1e461a09dc053001a007401c80a9053204ec78b8f4d1e8e0b4403e82930c221f947a7885b111a092457982010d923d2a09dc053001a007405482990072056c308815701520a6414987e510b62234013801d2242449c89481c9049204ec892415b803a055c03e40a98bc22692029c0530152048c0a2c1ed026b1f6c7964123803a1dba054c053024604d40b9830d0c2203bc29280a902c20c1c22991d713862fec25684ab082a1eac3ac8587069a05140ad40a9861a184429280a882e7048c029813501de3ba409a80ef0b1904d609a830d003a1d9c29486110151055e4bf8747201d04d600e85628153475c8d587ab0152056a091c053024504b62ae8f00824704d4091812b83da3ce2091d2590c22172a029c05302ae05cc0958677024603bc037852514ee400c041839f04e104ae0b981570a4a014c276814d003a42ec8658f0104be435c913812b060a1d3c913812d09c228c47fc417382de1f4c0b9815702de1494029814d003a03bc0c1922702560c1428f818b94ee40520c1c0ef02de1b020b9c16f0735059620c9204824f209c1fc4053803a014c1bf8a0f07c614042e185970a16117a029c1c9024e055c0b2806f0a4a014c812920701060c72029c06f0a4a200c9038419004a020c029416581de01bc2928173200612bc1178083106a059472d417382de05cc25782a1202217bc80b417382de40520abc01d02ae3ff40b7900e82af00743a1801d02de1e2a093c1c90c32055c093817324361d44323877c82e7009479a4157803a044209dc2010d9104d600e83f6824f402c0b78ff8822344240b790d2820338743068e2281ef3f44156917a81c3008c71a40df8c22183c8b640cd9f8a45bc8b382ad21b9031e88b8df1217a441c0638582815f13dc87c401d89a6007204ecdf100424032048c0290046371a042c609203101de01090188093377401ec0211fe900ee0b791de803b00ec00e8049008a00f4039c0630369012601e8063201206d41ac403b8076012400e8045805222fa01dc049003a16cc01e8063033200ec0398101009200740208045141e10f427b816f0d4600a480d892f1cbd011627b816f090e1a8c01490232042406c72f8f672052082420c80450f1a40943a68718807700f40318073151a095401d4049803a402400e803d00c6040402483591d0e00f4031819921ee010487f820321f1012600e8a8d04aa0c941ac803b807a466c0708090803b00f4031803b003a012401486eb001a0e3a024c01d007600f40208063020201dc3b1854f009240144cc83fd00f32d6c17691d680ef00f40318101008200a482b900520a6410410488b7149e008c30b8dc500e63dd2024c029003b00ec01e8063003a405c12686ea803b012404280af0bd200ec88e87630039012601d803d00c6040489790c7007a010489a8063223a183c0248199026a37ec17e8fac8093447489790c7222200f402091350c1e018c45b87ed009244e433a804f053e3eb406f81b909063a52027ca49241101265ad84f3060237ec0398fac807700ec024804f00f2021401e80410bb61dc44cc807680f3013c024803b0ec62bbc042803d00822664168806300fa008c03c8073013a0a7c328407980f236ca04ec03d0082018c1bf807309c23dc438e8f7680f3008c200404f809200f4020803b015e018c02785db007203dc3b88db51eca402c809901915de405415184b7006622b2027c03b010a012405785e90ec600748064049805200ec0428049007a013c093862a809300ec0428049009f00f4020876301110126169803b00fa1edc8eb8891015e00ec02487ed007a010416980850bd200740c190bd018e1af464d84e10199012601e867b0ba6153c09d818d02ae012201dc04f00f2044401d809d007a01040e3409d807a01de3db87ed23fa18aa01dc11100f20b4401e804105ba013c03181011332062c01e804100c604044cc82d1013a1edc2e791d70f0a1f443b9889100462fec03e8173060a2a3411e851d04ba08fc0ff81ab200e40047fd8e5b0e8a106403b86b900760e720d5c209053e06aa0e3c7d71331062e0cc818b026a061c16081c70692) (ReplayFast.packedGroup 6 0xe4081804f019a00ec06f80671326007408890dd060e29dc1c540cd809e040c01c85e9026a1844066818580ce264a09ac067132600a47fc8111841200a43968f6881bf007486991650412019c30889930f6e187c7e0403b8c22037c02080271e7100e6081804f007604d408880390ec104460b7801d02224354033837f01fe264c91384e121b218047c74135826a05960068546826b05bc00e816700ce264c7c7922702de436c2dc925521b100ee0278103009a00ec091c00d24ed040e02780150d290356005801d06fe0f8c50785970a02170c06a404f803a04d403a8123009e0594074810300ce489c4c981c28207007403a80e91d1a019c91384191326001c8948fa5001a184485f81030bf5059600e8075002a41e49138083210604bc737404f803a04d403a8123030a03a4027818f032e019c003800d033205941bf8a0f09c210f40d58419011a2d847d741659f4e44c474784b10a4605920ccc01d00ea019c003800d01d2042c45d8317047e06641bf83e3141e03fc0d48597039e180c303821f17b106667d38e8f218210642114197803a01d40cb418f803a01d40748e8d2242019c20c8039141e264c21e8fa5031e0e64894418f803a42fc7468419031d013e00e807501d2013c0cb819900ce070e003800d035604bc7d78983219106ae0e38e788333013c00e807500ce042c003823f001a007492a859d031a1ecc07d8a4f110e079c8638a572189065e03383aa809f007403a80e91d1a019c20c8993000e3e9400690bf031e44a430887170fda013a0c7c01d021608fc0e481c52249061600e813500ea048c00a9081010639bc20c818f20f601640068184831f00e402c4185803a41e4229908300b2007483c9255015241fc14c818380aa063a09ac123002a41d409a806713263e8491391130c220074187910914ee16dc8874135802a41d40918067026a06d485d413580ce264c7d09111003a442409a910b06fe283c270843d030602348894183a4aa443c0adc197195104d67d08135222618440e841359f420a7c00e9255221e168c0ad413389623e72097c611023b148c20c91b917fe0472091c0150246060c0268185233604d4030812f000e003409981c30c1e06ac0f64133809a072c7d0813303c10616276804d026a03a4094839b0332184430781ab030a0e7c0338519000e00348648259218506ae307861109da01340d588450652019c4c183ab0bfe3eba0d5c06713060eac7d44199809a03a40948419100212bc45780250315060e091804d002a06ac0c1860f026a0184003800d03c206640f6c04121850786020910c839741d485d80611601071e4c18e4e838704a420c8801095e12c432541ab8246013400a81830c220e6c0cc8185026a03a40948419073e13f428c84e10786019c2448007001a43220ccc611009a077c02c80e90252106403383ab1306192c7d784af0542042c11f8810831f221c52b41838246005409a804d01d204a40c88182830b17842b74183a2221c6c2f085d5217605de88581738c8e402a021c2a30085058600e87f4816b018400e83c3016a070c94541238246178400e90be826b178402c4123809a00540ef805901d2048c0948611003a17440339109225221fc1d584190102042c150834f058216743108aca824701340748135087a048c1df4135809a03a400e8129125e442206ac50d0b760352091c3c5003a173c3b981291236442205ec1851e29005623980bd002a02ba05ec015017a04d4091816102e6060c05e80ef002a05da0c1d2270ba619c40779043055640fa0b9c161024602f40778015208205cc0c1834500e61e7a0c1c999008223920b9c015017a03bc0b9817782ee3fea0b9c16f0d86410a0b0c123002a1ec20adc08709b90516258830d0b9104d600a80bd009a048c09a814502b603bc0b9816102ef01cc4724161895e020c73e87b30f32009c0b082a3100905ce00a870882b7005405e8123026a0514026815b21a105160a28411009a020c2ee8eaf06e2002c4c0859e828b05bc8ae860d22b201041974135824602f400a81450d8e04d20b0cf910e1a3c0a09ac123002a02f409a8145828a1cd20adca55065d05160b7915d061a1eea091c015024602f209ac0ef0d89048e88380ef201902f600a801d222a014e00e876c802b11cc029804100a601cc05e801500a604d4091413b8c1e1a8c867822321fd04d603780630756466c292801d10a23a7c0bb81648247007400a914b0c1e02f4866805321f605bc3b28233236102f600a91410c1e007492c913e802b00540398052802b014c02081230a4a014c00e801500ea466c03183ab24b218443078135011602f4740818f02c9022e04580bf1fb504d630783eb0606430a00ac12324b2183c06f910d002a435a091c05300e6048a095c01d040d048e029804100a6048c00e812b0c1e055c0b391228257007403a80630756466c01581270832173c3c68773074204ac0c790ee82571edc3f6804f02de079414f8fd4809f3e9414f804e824f007473f8e8d040a0782091c01d21a6457c30781110d06459418691cf22c200745048a7722c5014e029800d024e048c09580a9026a124c0a24135853200e492c8611027604d43e58525095e08bc1cf883510aa056c5d786bb1d39056e35d8ea2826b2bcc09a413b8532149487e910302b60584880412b824e)))) (q (q (ReplayFast.packedGroup 6 0x38bc15692591b5e03346ed407782de0fc401c82911b2900fe01f83f1007203d201fc033015a2fc4619843d09c200fc06f80b7011a01da056c03f01be02b400f80c5053e1cb403e820f160902b601f8033022202b4062c3f10c2202240208f20815b02dc2e791eb06fa0fc47908faf00324b6c056403f807e037c019810f016e032c0628bf109c2056a065c01f0196183c05b80f71e32010489540cb8e5a083c00f8f1900c6074201fc10f0542037c01980b7007e159c065860f003e3ea40c98ebe807f037c01f8fa709e6007c3078ebf00823ea201fc0df006602dc1f88019007e183c08880cd00b2149401081190082404a08cc2a11e32083c38085ef0bbe1f0c254885b076d044600f80de807f00fc05b410f81be00840d840f18c2237f206fc0df016e0fc401c82911bf9037e01980df01e2183c01980b707e200e46fb81c91bf203dc18d8df481ef12cc14f83f10bde2ebc292888900b2019c04340f1816e0fc401c8d9d0ace07246fa8df90c8e36d206fc3f10072037c14f807d05a636d206fc033016e0fc401c8d9d007f0fc406680ac806700cc05b803f01be008c00e807502de0fc401c8e390c22148c10285cf1b5a209c01384bb08c2364a06fc02305a202dc11580270522007403a816f07e200e46d78d95094e35ec20c804103de38d201fc033007e0fc401c8246807f00cc011803302de02dc1f880391c2e015c0208e1101e236e2019c03f07e200e401980df0c220fac6fe8041003e3c8206fc01d00ea02dc2e791eb01f612c406f81b902a63a5c2918e9503aa397206fcfad1f5e1b342728f64806b04746b64033807e0fc401c8033016e03fc06f860f01ee007c08780351e3e010489a410fa266010478e40f79bf637e41628df681bf03fc00e8075016e0fc401c85cf24b21edc065877300aa01645278405031a042c0dc823f1d26037c0f140cb87e249643db8059149e28840854035843a00d42c0403f87e200e4958403381ee043c05b803300821afc00e8075041e0acc10e801f1d7e22bc78e81b924aa390c0978f208067007403a80b7007e44ac30785cf00663e9c0dc81531d1d00fe10783cb056600fc89a8fa903f606e48998e910832114c0e49136807f0f2c159820f0c1e210c45b885f110a1dfc3b9801f149e216c25588bd12362e1c23785f5082a0c8c14d865b04821f7c1f992e1019600fc0108138821f4ab407b4105803e3c4a07bc3f1007237d46f78dfb07e200e405b80f70c2237f40e48df9080a060a07bc3f10072173c07b8d6d0832158422984af1bfa040e0e48df881ef007403a81b90e0a367206fc035123500ce14f84b1006502de06f80b6818b000416b40b7816e0312074c6630d4e09f206fc023003a0fc401c928c819b019c064c0dd23fd03161f88039003a37ca05bc01d015f00848074073803a389c0e48e2a80a7014c057801580e6060400a811900e50056039801500b2003c93b4073814e014c00a80730f3601bc4044073816e00340038067014e014c00a80730fb902de0538053016e0314037879a818b005402980b71012029a05bc053014e005402c80c5016e1e6c20c845300ce0eac0828fbd0962009c796804102761582062c0b701d23a6473d816f00ce3a941d586110a46043c72840b7803a44fc074801d219a05bc8a7861103223a6a053c47300a6029c05f80b7001a001c029801500ce41ca05bc0a700a602dc05fc06f21ed02de00a8059014e014c05f804100c2264c07480b6817f014c3e940b7a1ee04ec74385891f3d029e029808b803a43ea029c053030200e400e808b014e005401c862d00a6022c006800700c21e7a053c0750f61010e2598042811700e402980150c5a022c006800700c202f2045c01d00ea441a029c4730116014c01c816c80a700e400a862d0116014c05b8185017e029c062806713063f241bf84e11ed60b3c53b86870c7e3f32053c209018a08740538a771f9903167e78067130502fe0c2816f05a202fc062837f045613847e8871d1f96230c0138ec4818b0b441158fc8817f05bc2f482ad01ee019c0138ec500823f2c30691c30f6e0c140bc40b780721ec4045c08b002a00e431680671326441c85e89831f45022e01c801d2229013e28780c88077003c1ec83f50996031423f80d707120a2c93682e4807311cc00e803900ea033409180b7003a00e403a80cd0076013c033899301be1844307808b0c220bd402086ce811702fc0458041131d037e0338993003a01d407485cf0ee647ac06f81030832114c09983a0820739340e98e8481bf173c102802902a6392a05bc01d007201d40668123003a00e403a80cd01d200ec02780df00ce264c05b861102ae4604461896e816f009c00e810321d202dc73f4103803a173c081801d00ea00ac0a981268207081476340df803a00e403a80cd01d200ec02780671326037c3088157008225ba06fc01d0b9e1edc3b98a4f09be39fc3698e54819b00ec01c804f002a033402c801d00ea020c52a80271df604bc71f40cd803a00540138ef300e6016201dc01d007201d401d800d000e019c00a804f007200ec00e8075004e00a452a8ed28077013c01c801500b205bc01d860f0052009c80080411da900ee00e816700ea03a40b785cf0ee6061401481a30b7e396a01cc10302ca00e4027803b02561d841bf8a0f09c210f404682568077) (q (ReplayFast.packedGroup 6 0xf6c2b041498166035c0a440d98166007406b805301b1028612785e100a6006c38f85f1030602820a1c32b001a16c40a588d7053a07da06bc0d7022b08c42f0824f0fae16c40a5835704d609fc3204107896e03ce15180f281af1aec06b811501ae04fc3d884b7020e0a8c07983050c561e7a083c0d709ed03ce17182950e521fac18f88f081af04fc06b801d004e008c0a180f3020e12c420c8b5d0c1e014c6c880411c61041e00a8e1281e700546bb40d7827e0074079824f02ea009c011818f020e183c06b80151b0e010470840d789660a8c20c839f07de0e84409880f0fda219406b8b98831f008c00a85f71c1a010420c8e250c1e0f3a0bac01d0166076c0868307004605741cf8525002a38240858dcc82bb00546ff410d80460432083c4b30546475c2db84992382219429280d681e7007408382a3004e008c0ae80f30c1e05d4375800d1aca01046ba41758046009c02982d881e712cc18391d70b6e1e54432852501e5057600a8d728287005471340d78596035c14a413f8bce006c059824f0be209240a188ef06120afc435833b0c4e198c0298228821b00547014107802a05d206bc13f0d1d012e06b85e70026041c12d843900960432079c68f02ba03ca0c1c17d24c1035e12d82e701ad060603a919882fb0e24184828482f7009c0118d7c82f3008c6b3416b876a05ec1dc41498046368206cc0231b4903062f0814903ba030206bc01301ae03620a7c455164a26b428c853f03ae497c2474135885206ca091c001000605aa076c0271b09039621d81948167007407680e5016609d409640b3802e02cc09185f6818708c4061412380de04b400b89810f91044e00b82af022607d208ac0530a6903f6014802301eb014c6dd40ed802e02ca072c05f0cc102ae3eb87c880bf02ac072816f0012017a072c0ab0bce03b405c80e481db0064266879081cb0064059815a81b3179c21c825b020e23bc31480fd0451035e06c84390b7902ee0ee821681630e0408a81a705f6046a055c01d0156084c0558019016202ce03186ea816302ac2b385e704960064124813b0a8e17c413a86bb049e106c21881130e821e9c1b380fd051e00b40a48229046e0f9c196835b0de6053c058867d124d02c62cc86d6815702ac0358046815702c405583f506d902c606b80ab0162228420980bb01e902c61fa80b11142104c0598134816311ac07040ab8156035c076801901ca00a44cc9043203a40fc4728981239e0c3437140ab81da035c05580b100a62d6c8e88029209236f4359901e815703b406b8053003202ac308919523ae101c41d87c900c6001c06e812300b102ae055860f16b64744014905d20521acc6e340aba31a455471a80ab20b1035e06b80530082059a06bc0532522014c01180d70052371a0b6c8990eea09940a74167804605960138d8882b7014c3e44153804e0fa20a8c02702a103b600c830b01da017a0a8c0231b2902ee3c6813480bf014c075403d8032115496e806d00be00f405d859b12e100f600c92db007903d600e80f4807b112c01e40a9800202a20a2c01d09b1050e00d8364827f0c841aa40df803a037a027c01d009d00ce0ef8032814f0fc40534075803a01d209dc5df086e134496440d78bbe184429180d6812708c409281eb067e2fc413b809307061532088c00f2001024e2c880930221026e3b991eb130d012e025809a80d301a44c941398c1a183c71141378a2a06ea08cd1d1023104d606680588267003c7cb412d84de014a095ccb11179049e00790e08247013400182110a4a0d4208cc1e305d6079a088c17d05121642087c00f21d503de00790d681eb45e405b914e81af006416140b182ae45e43069172809f037c866403d88aa0194036805f084d003e00e800f007a014c004804f217242ec85f81f920c203bc7fa404f88e600f2007c01d0162014c00790cd1f1a42e40358473219618f4290400f8162014c007804f01ae01ac065876b01ea03dc2ae8075028a020c20140f79e0201d40a280831c81035e02786de80f71614388404f809e02c2036c07b009a01b2007c0b1001e013c36c40cb8c9a014a058c0d701621f5c06580df816e437a065c7d70fc20a44065400f807a013c3b5803d01be013c029860d00ce003c8eb85cf10761dcc07a8987025903d67c580271d79013e3eb8052801f003c02783d90896001c09b853281bf00f4029806721de3e7405290dd0c7a1b7a06bc0d7003e008c77e40d78286377200ac3f10029013e034844b001e0f6402f80070a6613fc026804f0076035c1e3828b0a260b92058c0b11bbd023622a88ea807b0234011803c812f2b9412a842f0c620a0404b40cb9bc6008c85e40c58a461dec5f4919c815b01ac1bb838304d60cc2046c0d11bb901de001800502a100e601c8a8c807f4bd4318842f04aa15b201cd2f5085e18c45728255089a15b201ac0351bf900ce1f88039007e05bc019808d0c2202b2019c03300ee0f5c01f816f07e200e400e82d1011a18443078bbd0cfa06240118e351b5e1a5c215408d816e00cc5f68077807e023403b40ad804638e2046c60f0c22008c0b783f1007238d402080271b2901de03b803f016e008c0b783f100720a4471c4077807e008c1f880b7007e00cc04680ad00b2009c03b80290072081403080c91b2d02b6186813f04a102360b783f10072) (ReplayFast.packedGroup 6 0x43ec01c8ded010243dc03890f914ee0e4c2ef9101220a007c2918f1102da10dc09d81691f3d020601a807121f200fc53b9101003a43ec257846521fd01c601a803f010200e602987d7015a00e42b490f68073014c00e90fb03be01bc041812d1f3e29dc88082c1055201c201ac03f14ee00d489980d3003a448c2b48155221900d601f803900a600d404387c914ee0e4c0444087807e29dc01a80390136014c04e808702c6030a043c0870135027653b801d0b46077c0c68063013a058c05180c6813b29dc044c1df00c606340448078806b00e404d8053007e00d41c985df003204ec044816d0166027400f80c51e4100d601c809b007e29dc01a81630172030e06a80c30542007c789863b1e310356029809b1bde37c42848df8817300fc01a922702c606dc01c8053013629dc03184a70252035405c860f220e446c88b820f043902e605c8191221e13cc88540d583be37c420280a38c1e01e201ac03900a6026c01f8a77011200d4043c087018604141af809b13760272043cdef1be237f44dd8df8806b29dc01a92ad00c6026c03a84a7010e0a844c28904810f446c89d811d1d2500d604d8def00ea129c01a403983be007401f8a7700d61f5c01c8569015a021c0c682c10b4601c4466841f05b6028a038ca77003a15a42d1834f0fae01ac27681bb0892114413d80e70fce10b40d088db0a322b2c4b680711c9e3a3409481691d25021e01f85690fae007453b8087119a035420f87d714ee055406140d59bde05546fc4087805604b404380750ef1034e02982b48173034c88b40b39be2360c17b8dfc806b00d46f8409b803a02dc88a403f807e026c058c0530681026e01f809a813b007c78a409b8066025e029809c807f011c0588047007e43dc04b8f9f003a43ec04d85ce812f011c00e90fb00de04b4040cded0fae0202043d00b1b6a01d40964047807e01ac043801d012e442402381d11f49025e00e806b00ea01e414f8fa5025a37cc3eb88ca810f021c01f809700d6074475f80251ec9025e0358455135a2c9408f84130a3207442e78fa123d6250c9384087807200fc0358047010e02cc2e181c9012e039c05c800b07c2050205cc41f02aa035a04bc5c30c6e07e403584550b9e47ac0a78426810f01ac023803f010e11544d68b25082614642e791eb091e13841de83c524e2444c886911106d2402a043c06b008e021c78d910d00ea04b449a408780d6011c04387c9025a264c03a9074810f053432789570a4e00941868120807f01ac01f858b010e025c058c7d7014a1f3a04bcf9f003a43ec87b863d0fa5021e00e90fb00d6011c0e490f7220201bc257812d048637b422a8081803e3c4201fc03f00ff1f5c0b0403f80fe00e601c8469012e1cf401f407f80d6077c03f80870c6e0d1c0408bbd0fae112c05c80ad0e0616ec1ea80b10bbe029453f81250852146425484cb0c52123411f8119106902c60d3818900320aec299811b01620af2040c07f010e0204911910b222207240b9910e816718dc342408180fe021c1a389a101023dec0778f64810301fc040408780d6021c0e680938896024c0d782210249021e03a89a101aa04b40434081a4461f5c04080b2810f1f5c06c407f8fae01fc04381cd00ea268406a812d01b30d7c306929e81ab3ea43068fae810f01fc2e8925503f2021c83a815520fd021e00e807f0ba249540fc80870fae02cc3eb801d00fe174492a81f9010e035420f815501de4052059c0b300ea055409680d79bf2030e00f8f1c8167443c0bb9110810f077c035818d0b46028c2fd80870f2e201c74491e120e9028e7d581551f4101fe3eb85d105a9004e00984e90026035c2f280b3049e050c577806d013e01fc0bd8013049e16c4118814b06ae035c0598aef00da027c03f826b0506256c20985e5028606f4013802300ae17dc6c78d95096218345ae409f8462093c2d8814b06ae17943eb807b0376030c056826b038209ec33683df0c0d01fe2f2824f0286052c59289ad00fe05c421281ad02fd01b612781bd029616c4035819b08c60a0c158829c80770c9c637806d007501fe03585b10e4e0984074402f849e01ec2f2862b00c608e413081d9005e0cd405188f10c4e03942fe86a480e7184403f401380a6004c05982f080a3006c38f8148802703f402980d70026072435d871f01b2035c127807b14ee1c7c086805100e6072435d8027004604fc71a8d951af6183c031862b083208e404f81d90622376a09fc4b10c22148c4878839080e12ec26b407b8bca0ac410d81f080e7035c0e480270046015c0ba807a80a3043406b81c9003a19fc0ab8051004601ca028c0d7049e179402880230bee3894031862b0e8a08e4182825d23b21fb40ae405181ae19fc0118050821b035c0e4801d0e3e1a8c08683a7027d05d6182862a82bb21d445486430e1619644d1413f8046057203dc01d1c1a361c70b8e150082148c8ec807b1c21004e0598175009604fc011801300a64b3c0c087c882eb014c00e80d70bca052400d92550052008c6de8dc71b7204bc6b44149849e1794124854703ee498414682b706f609fc3458319046d04fe029804481d30e0411480a281b3093c2f2866304fa03a417f85b508f62b6c0d240d7822a1aec05980d700a60a9405980d700a604fc06c814902f205d430780231b5201040bd41758046))) (q (ReplayFast.packedGroup 6 0x2ac87b8061000e2c0400b8ded010e033a055c0bf21f502060008081015629dc06c80b1030a07e404b809b007637bc257809e8163020405586770ba604a400e849314ee058c0008087069e0b040c681f9012e014c0c381010416287a055c0810156000405a8053012e007404380b0816b007400080ab010e0a9c20980e50fae011c000929c8157061405581850392036400e80970066031c05c804f016a37ca063c001030a37bc85d80b5802e031a058c03b013f37bc0808d6c8103222c04b809f00660074040800110b2021c016809b017642ea04fc00110b2222c029801d010e124c0b18a770136061c160834f031a287c05d820a8103222c029800100ea4ac2025ce1f01fa35da000c3630726020404b800100660d8c04080b0800302041c981bf009642e418590bf218e01840648f8b0122072418d80d900024302040c04b06c6017c0b7800f013e13d402d404b845a012c00d801325b6011c1b180530f51012e02583d301f1012e08b849306c6014c025801b0026177c0e4871f010205f4477866f01b604543128437124607a405a411795e6006c249831b06c6014c2ef817d0096051406d87c908ba02d208ac5df0e72188c0b541139f521c447d6410d89620402082c4af0201010e25780e48077008401d40018002010a081c0010761033e00080ce820300042b040fd8002064207dc00103c903ce000813c81e300041c840eb80024962074c0010abd039e000821081cb00045ae407d800201f2070c00123ad036680a80d9012e005446e40d98fae1e0a06bc00103a1031e96d80c681ab010402340d380020e92063c01f008d00960128046818b004c5808df2818700940148046818308c402940ad800249c2023c15b00d6011c05681351e25011e1858f11018208c402340c186160304789806b015903060358f1100f20a841ae836e80f3000403c40bd80022d6a05dc0fb016502e602a80b2815b00042e780ad003a3c5c05c8a7706dd02e68f58773044902b6000801d1e2e02b475f84b1044d02ce00085ce815b3c7c0568001003a3c5c78883971b0608c401d8f1b0c9e13940af836f01663c64095836908260a9c79040b3803a3c5c11880ff1e360da479040ad803a3c5c03783aa81530004102405b802605bc185402d80b62c52000c001005a028e01d900880030084000408d811a03da043c1c90b450206142817d057e08a4438402d8046000600080ad015206d405180870c220204000802d014618444ac40a3805a02cc05180bc816700b4051879e815302a401680a302ce02a401680010c220542056c0ad0166184400080a900c60542059c0ad0152028c0318166815b028c02940a9814600040788df08147028c05480011bfa18341188df68147028c00682f88153004c051c231010f00b418580a3006a021c306802d0921028e05180870c1a00b44c440a3810e18340168918810f00b400089590002054c016c7d70082014c00081390202184471a4001800200b4036c013001100b6000802d010e01b2048c00f2185021e28880a5010e0274185408780d6014401c90bb217e430c03783ab001d01b6000802d013a3772016c00100d60be412781350246003400b814b1bde37cc0368d9d060a37b425880f31bf1000601680870002003410c8248800300b40438013049e09d435d85e10216044c4778d9d0002006c11d8def03920c146f681071bf100b604380910146014c059824f0bc208dc00081f304c600b4114873b0751028e043801300a6028a048c08700260c4c18a80910182028a048c08706260c54060808706260284122809100020c5418280131bda178405480bb0cce489c14c8df502924b7c6fd82951bf21ca43f1885524f5024629d809081430c4c3554091802606d405140878122021c05080392179028630780a12185024604880ac8167094c35a40ad80a637746f680ad0b2608fc0a3830523aa040a056c7bd1b05021e029816f010e378a051cdf10c1e37da050c16f0071025600980ea810f021c307801302de0fc404a809f80a6379a04ac013012305bc044c0410615021e307861107e2014c0708611010308c4029809080e308240b78027004600a405b801500e247440f1823f0102173c8f5837d1b8d020630885931b2901c641a837d00823652028c269028e115c2ca8116807700ec7fa8051013a4032028c03b1fea029c6da8081007100ee043803b201a014c0288071014100ee08a803b010e047c3e44087803a403c805806f0112028c043806b0d96025480a84af048611543e44095a03208c4809860d003a403c03786cb1b6a02547b284b1019e027c808408781464064044900b003a403c80686110a46021c35d824f202a397427384bb109e3d92051c0892016007480780a3201a1aec1278e5d021610647f08525240e06c2051c01d2016028c036811481470074807806f00d6208a04ac01705f102268058ff50112025480c4089803a403c044901304624034043818b0065025604a8053013b08c401c4095803a403c6da8089202608c40e4900d202a00cc25782a102c6160c80840898c5e00e201dc01d201e179404a800d0076402c0378b06810f021c4dd900a810f148c30885b71eca01c61f880531b6a01c430790130103010449540718bbe0fc4029801d201e00641d88fe125b61f2201fc57f081d00e601f8035003a) (q (ReplayFast.packedGroup 6 0xe1b580090006000402f800700a6011400040038002017c02080a90005002600080130616018c00480010026001403880010026001401a8c768013032c04a40078462001a002c01d000a000400b8009003e003c7018e050166209c0058e010be604bc29180031ade0ce400880371b09002e000801f01da007400f80151c0500260028001002600241858063001600bc00680528017000400280950013000400b8019017a47440048011000601f40fe86168013005c00c805d072e002400b8001003205bc01080230166209c009885900160094013803702c9009e073802c804b007402c8e2b0f1a3862005c01910b200040b7841304aa017404c800b0475008e00e80bd23a20174000816f000e21640088023004e0094254842101ca104c01f4027800205bc14c833703ce08fc3934023803a216402e819d033e1c9c047803e8043008400cc0170032006c00e8001016e38643eb85f68033005c00c801b000202cc013802b0052008a015c00102de38740158e2100aa29dc70f402b9c460da46dd4023802a35fa00fc0170037014c01a8006803302cc1f8803300a6015453b804a802f000400c816f0036007c00b8027008203046b2812f1b29005e00b80b70035007e00d8017016e0064000805d01ae0fc4013804101d600c442c802c803701040ac8000803300040098088802f000402080c104d90056070883b00ca115438383c5015a104c2058970801f004c6ef816f1c110036028800680170ccc3934009800e014c00e80010012008c70c80b71c05002600380530006002400580d706860002005c003000e014c000816f0962035c0118e01060e3822004c0070002004c093800f002a379a003c0030002004c036806b000e0c2c00e8093011a043a003c7d700060004035806d003a024c003861901661dcc8f589870edd001e03580d700050016011800080070004009813302de00a400e80e11076009c0118ebb0fae014c6d28daf06fa368a000c003002e025c004804f0012000c000830b0016010406680908003005c0298067000e002404b8001001a148c00280390082011c00f80f11bda17ec6ce4005803200ac00b8005012e0024097801700a635b400f80d50071002600b8009012d000e00b81df0006002c00d8037008e014c3de4003802e007401d804700c602bc001403b803e014c6f940038006031201bc003130100d6001812c8063000c233402f80060eaa015c00303710096001811a802f01fc001801703be2c1c00d800a802f02741858051012200f4005400d801a014c042400d803a44a40129113001a12c47d7802f002e00aa017c00325ba0d7c00e9129004a444c00684b11f5e01a4017402b80624322012c025014a37f2012c02b023e0092018d105013a014c01d8dfc801b0074006402fa10644140779018804b0d7c02d81508043000c041400d817644a2003c003000d002e00680210016012401a80031302005c9208a55004a000c4c08017248200bc72784b10062104c478862b0e520c145208e97006e3a1c08380d880631fa4737810b00623a5a017c0031302005c0208063003a106428e8239060a0984026802f021602840218f7b010e03a2021c41909621fa4067907b008601ec06c402f800610641f88981002e490400e8faf0962033c0219131005e0362026c52300e603cc41280d91076229c4a98a470225012600680210092025c00189810082024400880fd1cf101263eb802080170084127800a806b1f5c04b400b80062604020809100160122010c30b049e0082012cd6d021a3672010c30b008e008400f8003006a025c36580bb096212bc012403587e2014c6b6809f020a12c4012c0d909ce3672010c0030616017458a400d800a1f5c1cd400580ee402a001c07900c2009403a806100de01e400180a72375000e00280030dd6018400680410185003603c804d012e008403a8035012203740069060809b01e40108231009a00d40484025812e1f5c012407780a646ea026c04d026d008603a8487004201e405540218042018400281311015008603c80a7004237b203ac01d00c201dc040807900ea026c884803d018501de045807900ee3e92045c2750102022c087402180420182045c23101bd01de03b8081a1f601e6014806080ef0a7c002807880e30c2c02080f680c3018403b808b00a636e401180a280c3028c038805f002604440b78077009a000c040901d2052111c030408180e2017c009811100ee008c058808101e902c615080fa8103008c038805f0026044403b803300a629dc6e140718146010413a801d0b5e141c02f80e3029a0c2c03b879f00e202a4372407d853e01f203bc0770102022e037807500c102063eb86d080c3007480f404f81d60162016c01300b1003602680030205002600e80b721f500060048081000243dc00680ff01b200b42ea9227220612bc0699008805b0024040808a8013004c0b78009009e004c004816f004600b400680ff00a602e46f4402d804605bc00980090002434400a8de0801b018401683dd02de003402980d10046018601683dd00a60074000808121f643dc87e8ded019e12bc0e49100805b016c04087d2801b00740008013010243dc87e80ab00c2011c006802d1d0d003605e91a3002600341e68053012e04246f6400d802600343e640618026020487e801d0002) (ReplayFast.packedGroup 0 0x1000a000c00380410182015a003c001003600a4000800507a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38970 : (runProg 6 (evenMask 217) (s38970,get4 s38970 0) p38970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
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
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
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
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h75 h83 h85 h89 h99 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38970 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7316 u75 75),(R u65 Z20 65)⟩,⟨Z989,Z5305,Z989,Z989⟩,⟨Z1899,Z6080,Z1899,Z1899⟩,⟨Z2674,(R Z6831 u89 89),Z2674,Z2674⟩⟩,⟨⟨Z282,Z3832,(R Z7421 u83 83),Z282⟩,⟨(R u96 Z1235 96),Z5524,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R Z6264 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,Z6955,Z2958,Z2958⟩⟩,⟨⟨Z497,Z4916,(R (R Z7585 u83 83) u89 89),Z497⟩,⟨(R u96 Z1457 96),Z5692,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R Z6446 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3115,Z7085,Z3115,Z3115⟩⟩,⟨⟨Z671,Z5137,Z7822,Z671⟩,⟨(R u96 Z1648 96),Z5852,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),Z6734,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,Z7196,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3663,(R (R Z7347 u75 75) u89 89),(R u3 (R u1 Z90 1) 3)⟩,⟨(R Z1036 u83 83),Z5347,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1950 u54 54),(R Z6126 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2779 118),Z6861,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z308,Z3866,Z7465,Z308⟩,⟨Z1316,Z5569,Z1316,Z1316⟩,⟨(R Z2131 u97 97),Z6294,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2993,(R Z6989 u89 89),Z2993,Z2993⟩⟩,⟨⟨Z518,Z5001,(R Z7612 u83 83),Z518⟩,⟨(R u32 Z1523 32),Z5714,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,Z6544,Z2311,Z2311⟩,⟨(R Z3153 u117 117),(R Z7106 u83 83),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z718,Z5178,Z718,Z718⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5882,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6754,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3434,(R Z7217 u83 83),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z180,Z3708,(R Z7375 u75 75),Z180⟩,⟨(R (R Z1119 u21 21) u54 54),Z5381,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1993,Z6164,Z1993,Z1993⟩,⟨Z2807,Z6887,Z2807,Z2807⟩⟩,⟨⟨Z357,Z4744,(R Z7495 u83 83),Z357⟩,⟨(R Z1357 u89 89),Z5597,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2168,Z6340,Z2168,Z2168⟩,⟨Z3028,(R Z7042 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z606,Z5063,(R Z7693 u89 89),Z606⟩,⟨(R u96 Z1561 96),Z5751,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2337,Z6632,Z2337,Z2337⟩,⟨Z3207,Z7149,Z3207,Z3207⟩⟩,⟨⟨Z749,Z5224,Z749,Z749⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5976,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2480 112),(R Z6775 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3488,Z7250,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3769,(R Z7398 u83 83),(R u65 Z231 65)⟩,⟨(R u85 Z1177 85),Z5416,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2035 48),Z6218,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2866 u54 54),(R Z6922 u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4840,Z7542,(R u65 Z450 65)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5648,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨Z3075,(R Z7062 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z648,Z5091,Z7751,Z648⟩,⟨(R u96 Z1606 96),Z5816,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),Z6710,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7173 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5261,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u99 Z1853 99),Z6028,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6796,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3534,(R (R Z7294 u75 75) u83 83),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3632,(R (R (R Z7321 u75 75) u83 83) u89 89),(R u65 Z62 65)⟩,⟨Z993,Z5312,Z993,Z993⟩,⟨(R (R Z1918 u97 97) u117 117),Z6096,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2678 u115 115),(R Z6838 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z289,Z3849,(R Z7437 u89 89),Z289⟩,⟨(R u96 Z1242 96),Z5529,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6272 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6961 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z501,Z4930,(R Z7590 u83 83),Z501⟩,⟨Z1479,Z5698,Z1479,Z1479⟩,⟨(R u112 Z2273 112),(R Z6502 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3125,Z7091,Z3125,Z3125⟩⟩,⟨⟨Z679,Z5141,Z7831,Z679⟩,⟨(R u96 Z1652 96),Z5863,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6740,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,Z7201,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3670,(R (R Z7352 u75 75) u89 89),(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1040 u83 83),Z5357,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u118 Z1956 118),Z6137,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6867,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u3 Z318 3),Z3872,Z7473,(R u3 Z318 3)⟩,⟨Z1327,Z5576,Z1327,Z1327⟩,⟨Z2136,(R Z6308 u89 89),Z2136,Z2136⟩,⟨Z2997,Z6997,Z2997,Z2997⟩⟩,⟨⟨(R u3 Z529 3),Z5047,(R Z7617 u83 83),(R u3 Z529 3)⟩,⟨(R u32 Z1533 32),Z5727,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,Z6558,Z2315,Z2315⟩,⟨Z3158,(R Z7124 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z723,Z5186,Z723,Z723⟩,⟨Z1752,Z5943,Z1752,Z1752⟩,⟨(R u48 Z2465 48),Z6760,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3445,(R Z7223 u83 83),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z185,Z3735,(R Z7380 u75 75),Z185⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5396,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u99 Z2004 99),(R Z6172 u75 75),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2821,Z6899,Z2821,Z2821⟩⟩,⟨⟨Z374,Z4761,(R Z7500 u83 83),Z374⟩,⟨Z1364,Z5614,Z1364,Z1364⟩,⟨Z2172,Z6348,Z2172,Z2172⟩,⟨Z3035,Z7047,Z3035,Z3035⟩⟩,⟨⟨(R Z616 u75 75),Z5067,(R Z7711 u89 89),(R Z616 u75 75)⟩,⟨(R u32 Z1576 32),Z5779,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,Z6648,Z2341,Z2341⟩,⟨Z3233,Z7154,Z3233,Z3233⟩⟩,⟨⟨Z774,Z5236,Z774,Z774⟩,⟨Z1832,Z5998,Z1832,Z1832⟩,⟨(R u112 Z2484 112),Z6779,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,Z7266,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3793,Z7404,(R u65 Z238 65)⟩,⟨(R u85 Z1190 85),Z5451,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u48 Z2044 48),Z6232,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2872,(R Z6930 u75 75),Z2872,Z2872⟩⟩,⟨⟨Z472,Z4854,Z7546,Z472⟩,⟨(R u32 Z1425 32),Z5652,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2214 u35 35),(R (R Z6406 u83 83) u89 89),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3086,(R Z7067 u75 75),Z3086,Z3086⟩⟩,⟨⟨Z653,Z5110,Z7763,Z653⟩,⟨(R u32 Z1629 32),Z5832,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),(R Z6715 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7178 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z920,Z5265,Z920,Z920⟩,⟨Z1860,Z6036,Z1860,Z1860⟩,⟨Z2628,Z6803,Z2628,Z2628⟩,⟨Z3559,(R Z7300 u75 75),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3639,(R (R Z7326 u75 75) u83 83),(R u65 Z66 65)⟩,⟨Z1014,Z5332,Z1014,Z1014⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6106 u75 75),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2698 49),Z6844,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z294,Z3855,(R Z7443 u89 89),Z294⟩,⟨(R (R Z1275 u9 9) u17 17),Z5547,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2110,(R Z6283 u75 75),Z2110,Z2110⟩,⟨Z2978,(R Z6967 u83 83),Z2978,Z2978⟩⟩,⟨⟨Z505,Z4950,(R Z7595 u83 83),Z505⟩,⟨(R u85 Z1500 85),Z5702,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2280 112),(R Z6512 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3131 u57 57),(R (R Z7096 u83 83) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z694,Z5146,Z694,Z694⟩,⟨(R u96 Z1656 96),Z5867,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6745,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3399,Z7207,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3680,(R Z7358 u75 75),(R u3 Z148 3)⟩,⟨(R u85 Z1076 85),Z5362,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R u118 Z1962 118),Z6142,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2789,Z6878,Z2789,Z2789⟩⟩,⟨⟨Z346,Z3876,Z7485,Z346⟩,⟨Z1348,Z5581,Z1348,Z1348⟩,⟨Z2145,Z6320,Z2145,Z2145⟩,⟨Z3006,Z7018,Z3006,Z3006⟩⟩,⟨⟨(R Z535 u9 9),Z5054,(R Z7622 u83 83),(R Z535 u9 9)⟩,⟨(R u96 Z1547 96),Z5743,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,Z6602,Z2328,Z2328⟩,⟨Z3181,Z7130,Z3181,Z3181⟩⟩,⟨⟨Z738,Z5191,Z738,Z738⟩,⟨(R Z1759 u97 97),Z5958,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2471 48),(R Z6764 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3452,(R Z7238 u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3759,(R Z7385 u75 75),(R Z189 u67 67)⟩,⟨(R u85 Z1129 85),Z5408,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u99 Z2014 99),(R Z6184 u83 83),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6906 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z380,Z4779,Z7523,Z380⟩,⟨Z1375,Z5631,Z1375,Z1375⟩,⟨Z2180,Z6364,Z2180,Z2180⟩,⟨(R Z3046 u115 115),Z7052,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z622,Z5071,(R Z7720 u89 89),Z622⟩,⟨(R u32 Z1581 32),Z5785,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2345,Z6664,Z2345,Z2345⟩,⟨Z3260,Z7160,Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5247,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1844,Z6008,Z1844,Z1844⟩,⟨(R u113 Z2508 113),Z6786,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7271,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z262,Z3821,Z7410,Z262⟩,⟨(R u32 Z1212 32),Z5499,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R (R Z6241 u75 75) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2921 113),(R Z6935 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4897,Z7561,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5668,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2229 99),(R Z6418 u83 83),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3103,Z7074,Z3103,Z3103⟩⟩,⟨⟨Z660,Z5125,Z7797,Z660⟩,⟨(R u32 Z1638 32),Z5837,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2385 112),Z6723,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R Z7184 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R Z931 u81 81),Z5280,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1871,Z6044,Z1871,Z1871⟩,⟨Z2648,(R Z6810 u83 83),Z2648,Z2648⟩,⟨Z3589,(R Z7305 u75 75),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3656,(R (R Z7331 u75 75) u83 83),(R u65 Z70 65)⟩,⟨Z1029,Z5340,Z1029,Z1029⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨(R u118 Z2775 118),Z6856,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z298,Z3861,Z7450,Z298⟩,⟨Z1307,Z5562,Z1307,Z1307⟩,⟨Z2121,(R Z6287 u75 75),Z2121,Z2121⟩,⟨Z2985,(R Z6982 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z509,Z4985,(R Z7608 u83 83),Z509⟩,⟨(R Z1515 u89 89),Z5706,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2295,(R Z6528 u89 89),Z2295,Z2295⟩,⟨Z3144,(R Z7101 u83 83),Z3144,Z3144⟩⟩,⟨⟨Z704,Z5160,Z704,Z704⟩,⟨(R (R Z1733 u33 33) u50 50),Z5871,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6749,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3420,Z7212,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z159,Z3701,(R Z7370 u75 75),Z159⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5370,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R u118 Z1969 118),Z6154,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2796,Z6883,Z2796,Z2796⟩⟩,⟨⟨(R Z351 u67 67),Z3880,(R (R Z7490 u83 83) u89 89),(R Z351 u67 67)⟩,⟨Z1353,Z5591,Z1353,Z1353⟩,⟨Z2159,Z6328,Z2159,Z2159⟩,⟨(R (R Z3021 u51 51) u57 57),Z7032,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z588,Z5059,(R Z7630 u83 83),Z588⟩,⟨(R u96 Z1557 96),Z5747,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,Z6616,Z2332,Z2332⟩,⟨(R u118 Z3192 118),Z7136,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z742,Z5205,Z742,Z742⟩,⟨(R Z1763 u97 97),(R Z5968 u75 75),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2476 112),(R Z6769 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3460,(R Z7244 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3763,(R Z7394 u75 75),(R u65 Z221 65)⟩,⟨(R u118 Z1139 118),Z5412,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u99 Z2020 99),Z6204,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2840,(R Z6917 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z404,Z4798,Z7528,Z404⟩,⟨(R (R Z1408 u83 83) u89 89),Z5637,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2185,Z6376,Z2185,Z2185⟩,⟨(R Z3051 u115 115),(R (R Z7057 u75 75) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5083,Z7744,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5791,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z6696,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7169,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5257,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 Z1848 99),Z6020,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2551 113),Z6791,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3515,Z7287,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3828,(R Z7416 u83 83),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5506,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R (R Z6250 u75 75) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),(R Z6946 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z489,Z4904,(R (R Z7580 u83 83) u89 89),Z489⟩,⟨(R u96 Z1450 96),Z5684,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),(R Z6428 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,Z7080,Z3108,Z3108⟩⟩,⟨⟨Z667,Z5133,Z7802,Z667⟩,⟨(R u96 Z1644 96),Z5848,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z6729,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,Z7188,Z3335,Z3335⟩⟩,⟨⟨Z941,Z5293,Z941,Z941⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6052 u83 83),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2670,(R Z6815 u83 83),Z2670,Z2670⟩,⟨Z3613,(R Z7310 u75 75),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7317 u75 75),(R u65 Z21 65)⟩,⟨Z990,Z5306,Z990,Z990⟩,⟨Z1901,Z6088,Z1901,Z1901⟩,⟨(R Z2675 u115 115),(R Z6832 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z283,Z3842,(R Z7422 u83 83),Z283⟩,⟨(R u96 Z1236 96),Z5525,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R Z6266 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,Z6956,Z2959,Z2959⟩⟩,⟨⟨Z498,Z4924,(R (R Z7586 u83 83) u89 89),Z498⟩,⟨(R u96 Z1458 96),Z5694,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z6448 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3119,Z7087,Z3119,Z3119⟩⟩,⟨⟨Z676,Z5138,Z7827,Z676⟩,⟨(R u96 Z1649 96),Z5857,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),(R Z6735 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,Z7198,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3665,(R (R Z7349 u75 75) u89 89),(R u3 (R u1 Z91 1) 3)⟩,⟨(R Z1037 u83 83),Z5349,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1951,(R Z6128 u89 89),Z1951,Z1951⟩,⟨(R u118 Z2780 118),Z6862,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z309,Z3868,Z7467,Z309⟩,⟨Z1317,Z5570,Z1317,Z1317⟩,⟨(R Z2133 u97 97),Z6296,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2994,(R Z6990 u89 89),Z2994,Z2994⟩⟩,⟨⟨Z519,Z5007,(R Z7614 u83 83),Z519⟩,⟨(R u32 Z1530 32),Z5715,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,Z6548,Z2312,Z2312⟩,⟨(R Z3155 u117 117),(R Z7118 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z719,Z5183,Z719,Z719⟩,⟨Z1749,Z5895,Z1749,Z1749⟩,⟨(R u48 Z2458 48),Z6756,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3436,(R Z7219 u83 83),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z182,Z3710,(R Z7376 u75 75),Z182⟩,⟨(R Z1121 u54 54),Z5387,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1997,Z6166,Z1997,Z1997⟩,⟨(R Z2809 u51 51),(R Z6888 u83 83),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z365,Z4751,(R Z7497 u83 83),Z365⟩,⟨(R Z1358 u89 89),Z5601,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2169,Z6342,Z2169,Z2169⟩,⟨Z3029,Z7043,Z3029,Z3029⟩⟩,⟨⟨Z611,Z5064,(R Z7694 u89 89),Z611⟩,⟨(R u32 Z1573 32),Z5752,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,Z6640,Z2338,Z2338⟩,⟨Z3211,Z7150,Z3211,Z3211⟩⟩,⟨⟨Z765,Z5227,Z765,Z765⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z5978 u83 83),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2481 112),(R Z6776 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3489,Z7253,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3771,(R Z7400 u89 89),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1178 85),Z5417,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2038 48),Z6220,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2867 118),(R Z6925 u75 75),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4844,Z7543,(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1419 32),Z5649,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2201,Z6396,Z2201,Z2201⟩,⟨Z3077,(R Z7064 u75 75),Z3077,Z3077⟩⟩,⟨⟨Z650,Z5097,Z7752,Z650⟩,⟨(R u96 Z1607 96),Z5820,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),Z6712,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7174 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5262,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1854 99),Z6030,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2556 113),Z6798,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3553,(R (R Z7296 u75 75) u89 89),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7322 u75 75) u83 83),(R u65 Z63 65)⟩,⟨Z999,Z5322,Z999,Z999⟩,⟨(R Z1919 u97 97),Z6098,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2679 u115 115),Z6840,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z290,Z3850,(R Z7438 u89 89),Z290⟩,⟨(R u96 Z1244 96),Z5530,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6278 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6963 u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z502,Z4932,(R Z7591 u83 83),Z502⟩,⟨Z1482,Z5699,Z1482,Z1482⟩,⟨(R u112 Z2274 112),(R Z6504 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3127 u57 57),Z7092,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z680,Z5143,Z7849,Z680⟩,⟨(R u96 Z1653 96),Z5864,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6741,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,(R Z7202 u83 83),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7354 u75 75),Z141⟩,⟨Z1041,Z5358,Z1041,Z1041⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6868,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z330,Z3873,Z7476,Z330⟩,⟨Z1330,Z5577,Z1330,Z1330⟩,⟨Z2138,Z6310,Z2138,Z2138⟩,⟨Z2998,Z7009,Z2998,Z2998⟩⟩,⟨⟨(R u3 Z530 3),Z5048,(R Z7619 u83 83),(R u3 Z530 3)⟩,⟨(R u32 Z1534 32),Z5733,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2319,Z6560,Z2319,Z2319⟩,⟨Z3164,(R Z7125 u89 89),Z3164,Z3164⟩⟩,⟨⟨Z735,Z5188,Z735,Z735⟩,⟨Z1753,Z5951,Z1753,Z1753⟩,⟨(R u48 Z2466 48),Z6761,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3446,(R Z7224 u83 83),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z186,Z3750,(R Z7381 u75 75),Z186⟩,⟨(R u85 Z1126 85),Z5399,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2007,Z6178,Z2007,Z2007⟩,⟨Z2822,(R Z6901 u75 75),Z2822,Z2822⟩⟩,⟨⟨Z377,Z4763,(R Z7512 u89 89),Z377⟩,⟨Z1371,Z5618,Z1371,Z1371⟩,⟨Z2176,(R Z6352 u83 83),Z2176,Z2176⟩,⟨Z3037,Z7049,Z3037,Z3037⟩⟩,⟨⟨Z617,Z5068,(R Z7714 u89 89),Z617⟩,⟨(R u32 Z1578 32),Z5781,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2342,Z6650,Z2342,Z2342⟩,⟨Z3234,Z7155,Z3234,Z3234⟩⟩,⟨⟨(R Z775 u75 75),Z5240,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1834,Z6000,Z1834,Z1834⟩,⟨(R u112 Z2485 112),(R Z6780 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,Z7268,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3794,Z7405,(R u85 (R u65 Z239 65) 85)⟩,⟨(R Z1199 u83 83),Z5453,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2045 48),(R Z6234 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2878 118),(R Z6931 u75 75),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z475,Z4863,Z7548,Z475⟩,⟨(R u32 Z1426 32),Z5658,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u99 Z2217 99),(R (R Z6408 u83 83) u89 89),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3092,Z7068,Z3092,Z3092⟩⟩,⟨⟨Z654,Z5116,Z7764,Z654⟩,⟨(R u32 Z1632 32),Z5833,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2376 112),Z6716,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R Z7180 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z923,Z5266,Z923,Z923⟩,⟨Z1863,(R Z6038 u75 75),Z1863,Z1863⟩,⟨Z2645,Z6805,Z2645,Z2645⟩,⟨Z3560,(R Z7301 u75 75),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3641,(R (R Z7328 u75 75) u83 83),(R u65 Z67 65)⟩,⟨Z1015,Z5336,Z1015,Z1015⟩,⟨Z1924,(R Z6108 u75 75),Z1924,Z1924⟩,⟨(R u118 Z2771 118),Z6845,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z295,Z3856,Z7446,Z295⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5548,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2112,(R Z6284 u75 75),Z2112,Z2112⟩,⟨Z2979,(R Z6968 u83 83),Z2979,Z2979⟩⟩,⟨⟨Z506,Z4979,(R Z7596 u83 83),Z506⟩,⟨(R u85 Z1501 85),Z5703,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2281 112),(R Z6518 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3132,(R Z7097 u83 83),Z3132,Z3132⟩⟩,⟨⟨Z695,Z5147,Z695,Z695⟩,⟨(R u96 Z1657 96),Z5868,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z6746,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3412,Z7208,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3684,(R Z7359 u75 75),(R u3 Z150 3)⟩,⟨(R u85 Z1082 85),Z5363,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1963,Z6144,Z1963,Z1963⟩,⟨Z2790,Z6879,Z2790,Z2790⟩⟩,⟨⟨(R Z347 u67 67),Z3877,Z7486,(R Z347 u67 67)⟩,⟨Z1349,Z5582,Z1349,Z1349⟩,⟨Z2146,Z6322,Z2146,Z2146⟩,⟨Z3009,Z7020,Z3009,Z3009⟩⟩,⟨⟨Z565,Z5056,(R Z7627 u83 83),Z565⟩,⟨(R u96 Z1548 96),Z5744,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z6604,Z2329,Z2329⟩,⟨(R Z3182 u54 54),Z7131,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z739,Z5192,Z739,Z739⟩,⟨(R Z1760 u97 97),Z5960,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2472 112),(R Z6765 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3454,(R Z7240 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3760,(R Z7386 u75 75),(R Z190 u67 67)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5409,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u99 Z2015 99),(R Z6192 u89 89),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6909,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z398,Z4786,Z7524,Z398⟩,⟨Z1376,Z5633,Z1376,Z1376⟩,⟨Z2182,Z6370,Z2182,Z2182⟩,⟨(R Z3047 u115 115),(R Z7053 u75 75),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z628,Z5072,(R Z7727 u89 89),Z628⟩,⟨(R u32 Z1582 32),Z5786,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2346,Z6668,Z2346,Z2346⟩,⟨Z3261,Z7162,Z3261,Z3261⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5249,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1845 99),Z6014,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6787,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3510,Z7274,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z263,Z3823,(R (R Z7412 u83 83) u89 89),Z263⟩,⟨(R u32 Z1215 32),Z5500,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R (R Z6242 u75 75) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2924 113),Z6940,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4900,Z7563,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5669,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2232 99),(R Z6420 u83 83),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3104,Z7075,Z3104,Z3104⟩⟩,⟨⟨Z663,Z5126,Z7799,Z663⟩,⟨(R u32 Z1640 32),Z5843,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),Z6724,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,(R Z7185 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R Z932 u81 81),Z5287,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1873,Z6046,Z1873,Z1873⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6811 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3591,(R Z7306 u75 75),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3658,(R (R Z7343 u75 75) u89 89),(R u65 Z71 65)⟩,⟨Z1030,Z5342,Z1030,Z1030⟩,⟨Z1937,Z6116,Z1937,Z1937⟩,⟨(R u118 Z2776 118),Z6857,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z299,Z3862,Z7451,Z299⟩,⟨Z1309,Z5563,Z1309,Z1309⟩,⟨Z2122,(R Z6288 u75 75),Z2122,Z2122⟩,⟨Z2988,(R Z6985 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z510,Z4989,(R Z7609 u83 83),Z510⟩,⟨(R u32 Z1520 32),Z5707,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2300,(R Z6532 u89 89),Z2300,Z2300⟩,⟨Z3147,(R Z7103 u83 83),Z3147,Z3147⟩⟩,⟨⟨Z706,Z5167,Z706,Z706⟩,⟨(R (R Z1734 u2 2) u33 33),Z5872,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),Z6750,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,Z7213,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z160,Z3703,(R Z7371 u75 75),Z160⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5371,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1972,Z6156,Z1972,Z1972⟩,⟨Z2797,Z6884,Z2797,Z2797⟩⟩,⟨⟨(R Z352 u67 67),Z3881,(R Z7491 u83 83),(R Z352 u67 67)⟩,⟨(R Z1354 u89 89),Z5592,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2162,Z6334,Z2162,Z2162⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7037 u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z5060,(R Z7631 u83 83),Z590⟩,⟨(R u96 Z1558 96),Z5748,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,Z6620,Z2333,Z2333⟩,⟨(R u118 Z3193 118),Z7145,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z745,Z5210,Z745,Z745⟩,⟨(R u99 Z1796 99),Z5970,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2477 112),(R Z6771 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3463,(R Z7245 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3764,(R Z7395 u75 75),(R u65 Z225 65)⟩,⟨(R u118 Z1140 118),Z5413,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u99 Z2021 99),Z6206,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2847,(R Z6918 u75 75),Z2847,Z2847⟩⟩,⟨⟨Z405,Z4831,Z7529,Z405⟩,⟨(R (R Z1409 u75 75) u89 89),Z5643,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2186,Z6380,Z2186,Z2186⟩,⟨Z3052,(R Z7058 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5086,Z7745,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z5801,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z6700,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7170,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5258,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 Z1850 99),Z6022,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2552 113),Z6792,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,Z7289,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z276,Z3829,(R Z7417 u83 83),Z276⟩,⟨(R u32 Z1221 32),Z5508,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R (R Z6252 u75 75) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),(R Z6948 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z491,Z4905,(R (R Z7581 u83 83) u89 89),Z491⟩,⟨(R u96 Z1451 96),Z5688,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),(R Z6436 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,Z7081,Z3109,Z3109⟩⟩,⟨⟨Z668,Z5134,Z7807,Z668⟩,⟨(R u96 Z1645 96),Z5849,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z6730,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,(R Z7189 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u3 Z942 3),Z5298,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6060 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2671,(R Z6816 u83 83),Z2671,Z2671⟩,⟨Z3614,(R Z7312 u75 75),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7318 u75 75),(R u65 Z28 65)⟩,⟨Z991,Z5309,Z991,Z991⟩,⟨Z1906,Z6090,Z1906,Z1906⟩,⟨(R Z2676 u115 115),(R Z6835 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z285,Z3847,(R Z7434 u89 89),Z285⟩,⟨(R u96 Z1238 96),Z5526,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z6268 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,Z6958,Z2962,Z2962⟩⟩,⟨⟨Z499,Z4926,(R (R Z7587 u83 83) u89 89),Z499⟩,⟨Z1466,Z5695,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z6494 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3120,Z7088,Z3120,Z3120⟩⟩,⟨⟨Z677,Z5139,Z7828,Z677⟩,⟨(R u96 Z1650 96),Z5859,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),(R Z6737 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3380,Z7199,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3666,(R (R Z7350 u75 75) u89 89),(R u3 (R u1 Z99 1) 3)⟩,⟨(R Z1038 u83 83),Z5350,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u118 Z1953 118),Z6130,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6865,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z310,Z3869,Z7470,Z310⟩,⟨Z1324,Z5571,Z1324,Z1324⟩,⟨(R Z2134 u97 97),(R Z6298 u83 83),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2995,(R Z6991 u89 89),Z2995,Z2995⟩⟩,⟨⟨(R u3 Z520 3),Z5022,(R Z7615 u83 83),(R u3 Z520 3)⟩,⟨(R u32 Z1531 32),Z5716,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,Z6554,Z2313,Z2313⟩,⟨(R Z3156 u117 117),(R Z7121 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z720,Z5184,Z720,Z720⟩,⟨Z1750,Z5930,Z1750,Z1750⟩,⟨(R u48 Z2461 48),Z6757,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R Z7220 u83 83),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z183,Z3715,(R Z7377 u75 75),Z183⟩,⟨(R u85 Z1122 85),Z5388,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1999 u35 35),Z6168,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R Z2810 u51 51),(R Z6890 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z366,Z4756,(R Z7498 u83 83),Z366⟩,⟨Z1359,Z5603,Z1359,Z1359⟩,⟨Z2170,Z6344,Z2170,Z2170⟩,⟨Z3031,Z7045,Z3031,Z3031⟩⟩,⟨⟨(R Z613 u75 75),Z5065,(R Z7705 u89 89),(R Z613 u75 75)⟩,⟨(R u32 Z1574 32),Z5770,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2339,Z6642,Z2339,Z2339⟩,⟨Z3222,Z7151,Z3222,Z3222⟩⟩,⟨⟨(R Z772 u75 75),Z5230,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1818,(R Z5980 u83 83),Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R Z6777 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,Z7256,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3773,Z7401,(R u65 Z233 65)⟩,⟨(R u85 Z1188 85),Z5443,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),Z6224,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2869 118),(R Z6926 u75 75),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z459,Z4846,Z7544,Z459⟩,⟨(R u32 Z1420 32),Z5650,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,Z6398,Z2205,Z2205⟩,⟨Z3078,(R Z7065 u75 75),Z3078,Z3078⟩⟩,⟨⟨Z651,Z5100,Z7753,Z651⟩,⟨(R u32 Z1627 32),Z5830,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z6713,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7175 u75 75) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5263,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1856,Z6032,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6799,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3555,(R Z7297 u75 75),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3635,(R (R Z7324 u75 75) u83 83),(R u65 Z64 65)⟩,⟨Z1002,Z5325,Z1002,Z1002⟩,⟨(R (R Z1920 u97 97) u117 117),Z6100,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u49 Z2692 49),Z6841,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z292,Z3852,(R Z7440 u89 89),Z292⟩,⟨(R u96 Z1245 96),Z5531,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6280 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6964 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z503,Z4939,(R Z7593 u83 83),Z503⟩,⟨Z1485,Z5700,Z1485,Z1485⟩,⟨(R u112 Z2275 112),(R Z6506 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3128 u57 57),Z7093,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z692,Z5144,Z7850,Z692⟩,⟨(R u96 Z1654 96),Z5865,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2427,Z6742,Z2427,Z2427⟩,⟨Z3395,(R Z7204 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3675,(R Z7355 u75 75),(R u3 Z146 3)⟩,⟨(R u85 Z1070 85),Z5359,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u118 Z1958 118),Z6139,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6870,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z334,Z3874,Z7483,Z334⟩,⟨Z1333,Z5578,Z1333,Z1333⟩,⟨Z2141,Z6312,Z2141,Z2141⟩,⟨Z2999,Z7010,Z2999,Z2999⟩⟩,⟨⟨Z531,Z5052,(R Z7620 u83 83),Z531⟩,⟨(R u32 Z1535 32),Z5735,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z6564,Z2326,Z2326⟩,⟨(R Z3179 u54 54),(R Z7127 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z736,Z5189,Z736,Z736⟩,⟨Z1756,Z5954,Z1756,Z1756⟩,⟨(R u48 Z2468 48),Z6762,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3447,(R Z7225 u83 83),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z187,Z3756,(R Z7382 u75 75),Z187⟩,⟨(R u85 Z1127 85),Z5400,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u99 Z2009 99),Z6180,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2823,Z6903,Z2823,Z2823⟩⟩,⟨⟨Z378,Z4772,(R Z7515 u89 89),Z378⟩,⟨Z1373,Z5624,Z1373,Z1373⟩,⟨Z2177,(R Z6360 u89 89),Z2177,Z2177⟩,⟨Z3041,Z7050,Z3041,Z3041⟩⟩,⟨⟨Z618,Z5069,(R Z7715 u89 89),Z618⟩,⟨(R u32 Z1579 32),Z5782,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2343,Z6652,Z2343,Z2343⟩,⟨Z3235,Z7156,Z3235,Z3235⟩⟩,⟨⟨Z777,Z5241,Z777,Z777⟩,⟨(R Z1839 u35 35),Z6002,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2487 112),(R Z6782 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,Z7269,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z247,Z3799,Z7407,Z247⟩,⟨(R u32 Z1209 32),Z5459,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),(R Z6238 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2879 118),Z6932,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z478,Z4878,Z7549,Z478⟩,⟨(R u32 Z1430 32),Z5661,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u99 Z2223 99),(R Z6410 u83 83),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3099,(R Z7069 u83 83),Z3099,Z3099⟩⟩,⟨⟨Z656,Z5120,Z7765,Z656⟩,⟨(R u32 Z1633 32),Z5834,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2377 112),(R Z6718 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R Z7181 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z927,Z5267,Z927,Z927⟩,⟨Z1864,(R Z6040 u75 75),Z1864,Z1864⟩,⟨Z2646,(R (R Z6807 u83 83) u89 89),Z2646,Z2646⟩,⟨Z3561,(R Z7303 u75 75),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3653,(R (R Z7329 u75 75) u83 83),(R u65 Z68 65)⟩,⟨Z1027,Z5337,Z1027,Z1027⟩,⟨Z1925,Z6110,Z1925,Z1925⟩,⟨(R u118 Z2773 118),Z6846,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z296,Z3859,Z7447,Z296⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5549,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2113,(R Z6285 u75 75),Z2113,Z2113⟩,⟨Z2982,(R Z6969 u83 83),Z2982,Z2982⟩⟩,⟨⟨Z507,Z4980,(R Z7605 u83 83),Z507⟩,⟨(R u85 Z1507 85),Z5704,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2285 112),(R Z6520 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3138,(R Z7099 u83 83),Z3138,Z3138⟩⟩,⟨⟨Z697,Z5152,Z697,Z697⟩,⟨(R u96 Z1658 96),Z5869,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6747,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3417,Z7209,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3697,(R Z7360 u75 75),(R u3 Z151 3)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5368,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u118 Z1966 118),Z6146,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2791,Z6880,Z2791,Z2791⟩⟩,⟨⟨(R Z348 u67 67),Z3878,Z7487,(R Z348 u67 67)⟩,⟨Z1350,Z5584,Z1350,Z1350⟩,⟨Z2153,Z6324,Z2153,Z2153⟩,⟨Z3018,Z7021,Z3018,Z3018⟩⟩,⟨⟨Z567,Z5057,(R Z7628 u83 83),Z567⟩,⟨(R u96 Z1549 96),Z5745,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,Z6606,Z2330,Z2330⟩,⟨(R Z3184 u54 54),Z7134,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z740,Z5197,Z740,Z740⟩,⟨(R Z1761 u97 97),Z5964,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2474 112),(R (R Z6766 u75 75) u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,(R Z7241 u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3761,(R Z7392 u75 75),(R Z191 u67 67)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5410,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u99 Z2016 99),Z6194,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6910,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z401,Z4794,Z7525,Z401⟩,⟨Z1380,Z5635,Z1380,Z1380⟩,⟨Z2183,Z6372,Z2183,Z2183⟩,⟨(R Z3049 u115 115),(R Z7054 u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z634,Z5075,(R Z7729 u89 89),Z634⟩,⟨(R u96 Z1599 96),Z5787,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2347,Z6672,Z2347,Z2347⟩,⟨Z3262,Z7167,Z3262,Z3262⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5253,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 Z1846 99),Z6016,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6789,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3512,Z7277,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z267,Z3825,(R Z7413 u83 83),Z267⟩,⟨(R u32 Z1216 32),Z5504,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R (R Z6243 u75 75) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2927 113),Z6944,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z486,Z4902,Z7565,Z486⟩,⟨(R u96 Z1444 96),Z5671,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2238 u75 75),(R Z6422 u83 83),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3105,Z7078,Z3105,Z3105⟩⟩,⟨⟨Z665,Z5127,Z7800,Z665⟩,⟨(R u32 Z1642 32),Z5844,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z6727,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,(R Z7186 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R Z933 u81 81),Z5288,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1874,Z6048,Z1874,Z1874⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6812 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3595,(R (R Z7307 u75 75) u83 83),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3660,(R (R Z7345 u75 75) u89 89),Z87⟩,⟨Z1031,Z5343,Z1031,Z1031⟩,⟨Z1946,(R Z6118 u83 83),Z1946,Z1946⟩,⟨(R u118 Z2777 118),Z6859,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z300,Z3863,Z7461,Z300⟩,⟨Z1311,Z5564,Z1311,Z1311⟩,⟨Z2125,(R Z6290 u75 75),Z2125,Z2125⟩,⟨Z2989,(R Z6986 u89 89),Z2989,Z2989⟩⟩,⟨⟨Z511,Z4993,(R Z7610 u83 83),Z511⟩,⟨(R u32 Z1521 32),Z5712,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,Z6538,Z2306,Z2306⟩,⟨Z3150,(R Z7104 u83 83),Z3150,Z3150⟩⟩,⟨⟨Z714,Z5171,Z714,Z714⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5875,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R Z6751 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3432,Z7214,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3704,(R Z7373 u75 75),Z161⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5372,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1977,Z6158,Z1977,Z1977⟩,⟨Z2801,(R Z6885 u75 75),Z2801,Z2801⟩⟩,⟨⟨Z353,Z3882,(R Z7493 u83 83),Z353⟩,⟨(R Z1355 u89 89),Z5594,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2164,Z6336,Z2164,Z2164⟩,⟨(R (R Z3025 u51 51) u57 57),Z7039,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z591,Z5061,(R Z7632 u83 83),Z591⟩,⟨(R u96 Z1559 96),Z5749,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,Z6624,Z2334,Z2334⟩,⟨(R u118 Z3201 118),Z7146,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z746,Z5211,Z746,Z746⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5972,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2478 112),(R Z6772 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3464,(R Z7247 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3765,(R Z7396 u75 75),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1148,Z5414,Z1148,Z1148⟩,⟨(R u99 Z2022 99),Z6208,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R Z2864 u54 54),(R (R Z6919 u75 75) u83 83),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),Z4834,Z7530,(R u65 Z437 65)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5644,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2187,Z6386,Z2187,Z2187⟩,⟨Z3054,(R Z7060 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z645,Z5087,Z7747,Z645⟩,⟨(R u96 Z1604 96),Z5813,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z6704,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7171,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5259,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z1851 99),Z6024,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6793 u83 83),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3531,Z7291,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z277,Z3830,(R Z7419 u83 83),Z277⟩,⟨(R u96 Z1229 96),Z5514,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6254 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2942 u89 89),Z6951,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z495,Z4909,(R (R Z7582 u83 83) u89 89),Z495⟩,⟨(R u96 Z1452 96),Z5689,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6440 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3113,(R Z7082 u83 83),Z3113,Z3113⟩⟩,⟨⟨Z669,Z5135,Z7814,Z669⟩,⟨(R u96 Z1646 96),Z5850,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z6731,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,Z7194,Z3339,Z3339⟩⟩,⟨⟨(R u3 Z944 3),Z5303,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6070,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2672,(R Z6817 u83 83),Z2672,Z2672⟩,⟨Z3615,(R Z7313 u75 75),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3620,(R Z7319 u75 75),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z992,Z5310,Z992,Z992⟩,⟨Z1912,Z6092,Z1912,Z1912⟩,⟨(R Z2677 u115 115),(R Z6836 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z288,Z3848,(R Z7436 u89 89),Z288⟩,⟨(R u96 Z1241 96),Z5528,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R Z6270 u75 75),Z2083,Z2083⟩,⟨Z2965,(R (R Z6960 u83 83) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z500,Z4928,(R Z7589 u83 83),Z500⟩,⟨Z1476,Z5697,Z1476,Z1476⟩,⟨(R u112 Z2269 112),(R Z6496 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,Z7089,Z3121,Z3121⟩⟩,⟨⟨Z678,Z5140,Z7829,Z678⟩,⟨(R u96 Z1651 96),Z5862,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z6738,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3392,Z7200,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3668,(R (R Z7351 u75 75) u89 89),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1039 u83 83),Z5353,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1955,Z6132,Z1955,Z1955⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6866,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u3 Z317 3),Z3870,Z7471,(R u3 Z317 3)⟩,⟨Z1325,Z5574,Z1325,Z1325⟩,⟨(R Z2135 u97 97),(R Z6306 u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2996,Z6993,Z2996,Z2996⟩⟩,⟨⟨Z522,Z5035,(R Z7616 u83 83),Z522⟩,⟨(R u32 Z1532 32),Z5720,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,Z6556,Z2314,Z2314⟩,⟨(R Z3157 u117 117),(R Z7122 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z721,Z5185,Z721,Z721⟩,⟨Z1751,Z5942,Z1751,Z1751⟩,⟨(R u48 Z2462 48),Z6758,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3439,(R Z7221 u83 83),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z184,Z3719,(R Z7379 u75 75),Z184⟩,⟨(R u85 Z1124 85),Z5389,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2002 u35 35),(R Z6170 u75 75),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R Z2813 u51 51),Z6895,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z372,Z4757,(R Z7499 u83 83),Z372⟩,⟨Z1360,Z5613,Z1360,Z1360⟩,⟨Z2171,Z6346,Z2171,Z2171⟩,⟨Z3032,Z7046,Z3032,Z3032⟩⟩,⟨⟨(R Z614 u75 75),Z5066,(R Z7709 u89 89),(R Z614 u75 75)⟩,⟨(R u32 Z1575 32),Z5771,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,Z6644,Z2340,Z2340⟩,⟨Z3228,Z7152,Z3228,Z3228⟩⟩,⟨⟨(R Z773 u75 75),Z5235,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1830,Z5992,Z1830,Z1830⟩,⟨(R u112 Z2483 112),(R Z6778 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,Z7265,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3774,Z7403,(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1189 85),Z5449,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2041 48),Z6230,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2870 118),(R Z6929 u75 75),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z471,Z4848,Z7545,Z471⟩,⟨(R u32 Z1424 32),Z5651,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2208,Z6400,Z2208,Z2208⟩,⟨Z3080,(R Z7066 u75 75),Z3080,Z3080⟩⟩,⟨⟨Z652,Z5104,Z7758,Z652⟩,⟨(R u32 Z1628 32),Z5831,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z6714,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7177 u75 75) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5264,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1859,Z6034,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6802,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3557,(R Z7299 u75 75),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3637,(R (R Z7325 u75 75) u83 83),(R u65 Z65 65)⟩,⟨Z1005,Z5330,Z1005,Z1005⟩,⟨(R (R Z1922 u97 97) u117 117),Z6102,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2693 49),Z6842,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z293,Z3854,(R Z7441 u89 89),Z293⟩,⟨(R u96 Z1247 96),Z5537,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6282 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6965 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z504,Z4947,(R Z7594 u83 83),Z504⟩,⟨(R Z1490 u21 21),Z5701,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2279 112),(R Z6508 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3130 u57 57),Z7094,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z693,Z5145,Z693,Z693⟩,⟨(R u96 Z1655 96),Z5866,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6744,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3397,Z7205,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3677,(R Z7356 u75 75),(R u3 Z147 3)⟩,⟨(R u85 Z1071 85),Z5360,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R u118 Z1960 118),Z6140,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2787,Z6873,Z2787,Z2787⟩⟩,⟨⟨Z336,Z3875,Z7484,Z336⟩,⟨Z1347,Z5580,Z1347,Z1347⟩,⟨Z2144,Z6318,Z2144,Z2144⟩,⟨Z3005,Z7013,Z3005,Z3005⟩⟩,⟨⟨(R u3 Z532 3),Z5053,(R Z7621 u83 83),(R u3 Z532 3)⟩,⟨(R u96 Z1546 96),Z5736,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z6568,Z2327,Z2327⟩,⟨(R Z3180 u54 54),Z7129,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z737,Z5190,Z737,Z737⟩,⟨Z1758,Z5956,Z1758,Z1758⟩,⟨(R u48 Z2469 48),Z6763,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3449,(R Z7226 u83 83),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3758,(R Z7384 u75 75),(R Z188 u67 67)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5401,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u99 Z2010 99),(R Z6182 u83 83),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2833,(R Z6904 u83 83),Z2833,Z2833⟩⟩,⟨⟨Z379,Z4773,(R Z7518 u89 89),Z379⟩,⟨Z1374,Z5628,Z1374,Z1374⟩,⟨Z2179,Z6362,Z2179,Z2179⟩,⟨Z3044,Z7051,Z3044,Z3044⟩⟩,⟨⟨Z621,Z5070,(R Z7717 u89 89),Z621⟩,⟨(R u32 Z1580 32),Z5784,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2344,Z6660,Z2344,Z2344⟩,⟨Z3248,Z7157,Z3248,Z3248⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5242,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1843 u35 35),Z6004,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6783,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3503,Z7270,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z261,Z3820,Z7408,Z261⟩,⟨(R u32 Z1210 32),Z5483,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),(R Z6240 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2891,(R Z6933 u83 83),Z2891,Z2891⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4882,Z7551,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5662,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2226 99),(R Z6412 u83 83),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3101,(R Z7071 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z657,Z5122,Z7768,Z657⟩,⟨(R u32 Z1636 32),Z5836,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),(R Z6720 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R Z7182 u75 75),Z3324,Z3324⟩⟩,⟨⟨Z928,Z5272,Z928,Z928⟩,⟨Z1870,Z6042,Z1870,Z1870⟩,⟨Z2647,(R Z6808 u83 83),Z2647,Z2647⟩,⟨Z3564,(R Z7304 u75 75),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3654,(R (R Z7330 u75 75) u83 83),(R u65 Z69 65)⟩,⟨Z1028,Z5339,Z1028,Z1028⟩,⟨Z1929,Z6112,Z1929,Z1929⟩,⟨(R u118 Z2774 118),Z6847,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z297,Z3860,Z7449,Z297⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5550,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2116,(R Z6286 u75 75),Z2116,Z2116⟩,⟨Z2984,(R Z6970 u83 83),Z2984,Z2984⟩⟩,⟨⟨Z508,Z4984,(R Z7606 u83 83),Z508⟩,⟨(R u85 Z1512 85),Z5705,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2287 112),(R Z6524 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3141,(R Z7100 u83 83),Z3141,Z3141⟩⟩,⟨⟨Z702,Z5158,Z702,Z702⟩,⟨Z1712,Z5870,Z1712,Z1712⟩,⟨(R u112 Z2432 112),(R Z6748 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3418,Z7211,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z158,Z3699,(R Z7361 u75 75),Z158⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5369,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u118 Z1967 118),Z6148,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2795,Z6881,Z2795,Z2795⟩⟩,⟨⟨(R Z349 u67 67),Z3879,Z7488,(R Z349 u67 67)⟩,⟨Z1351,Z5585,Z1351,Z1351⟩,⟨Z2156,Z6326,Z2156,Z2156⟩,⟨(R (R Z3020 u51 51) u57 57),Z7031,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z586,Z5058,(R Z7629 u83 83),Z586⟩,⟨(R u96 Z1556 96),Z5746,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2331,Z6608,Z2331,Z2331⟩,⟨(R u118 Z3189 118),Z7135,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z741,Z5203,Z741,Z741⟩,⟨(R Z1762 u97 97),(R Z5966 u75 75),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2475 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,(R Z7242 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3762,(R Z7393 u75 75),(R Z192 u67 67)⟩,⟨(R u118 Z1134 118),Z5411,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2019,Z6202,Z2019,Z2019⟩,⟨(R (R Z2839 u115 115) u117 117),Z6914,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z403,Z4796,Z7527,Z403⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5636,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2184,Z6374,Z2184,Z2184⟩,⟨(R Z3050 u115 115),(R (R Z7055 u75 75) u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5077,Z7741,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5788,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),Z6692,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7168,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5255,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 Z1847 99),Z6018,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2550 113),Z6790,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3514,Z7280,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3827,(R Z7415 u83 83),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5505,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R (R Z6244 u75 75) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),Z6945,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z488,Z4903,(R (R Z7578 u83 83) u89 89),Z488⟩,⟨(R u96 Z1446 96),Z5675,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),(R Z6424 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3107,Z7079,Z3107,Z3107⟩⟩,⟨⟨Z666,Z5129,Z7801,Z666⟩,⟨(R u96 Z1643 96),Z5847,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z6728,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,(R Z7187 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R Z934 u81 81),Z5291,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1879,(R Z6050 u83 83),Z1879,Z1879⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6814 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3596,(R (R Z7309 u75 75) u89 89),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3661,(R (R Z7346 u75 75) u89 89),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1035,Z5345,Z1035,Z1035⟩,⟨(R Z1948 u54 54),(R Z6120 u83 83),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2778 118),Z6860,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u3 Z305 3),Z3864,Z7464,(R u3 Z305 3)⟩,⟨Z1315,Z5565,Z1315,Z1315⟩,⟨(R Z2130 u97 97),(R Z6292 u75 75),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2991,(R Z6988 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u3 Z517 3),Z4999,(R Z7611 u83 83),(R u3 Z517 3)⟩,⟨(R u32 Z1522 32),Z5713,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2310,Z6540,Z2310,Z2310⟩,⟨(R Z3152 u117 117),(R Z7105 u83 83),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z715,Z5173,Z715,Z715⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5879,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6753 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3433,(R (R Z7216 u83 83) u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3706,(R Z7374 u75 75),(R Z167 u2 2)⟩,⟨Z1095,Z5379,Z1095,Z1095⟩,⟨Z1992,Z6160,Z1992,Z1992⟩,⟨Z2802,Z6886,Z2802,Z2802⟩⟩,⟨⟨Z354,Z3886,(R Z7494 u83 83),Z354⟩,⟨(R Z1356 u89 89),Z5595,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2167,Z6338,Z2167,Z2167⟩,⟨Z3026,(R Z7040 u83 83),Z3026,Z3026⟩⟩,⟨⟨Z605,Z5062,(R Z7690 u89 89),Z605⟩,⟨(R u96 Z1560 96),Z5750,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z6628,Z2335,Z2335⟩,⟨(R u118 Z3202 118),Z7148,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z748,Z5217,Z748,Z748⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5974,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2479 112),(R Z6773 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3465,Z7249,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3767,(R Z7397 u75 75),(R u65 Z227 65)⟩,⟨Z1167,Z5415,Z1167,Z1167⟩,⟨Z2027,Z6212,Z2027,Z2027⟩,⟨Z2865,(R (R Z6921 u75 75) u89 89),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z441 65),Z4838,Z7539,(R u65 Z441 65)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5647,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2188,Z6388,Z2188,Z2188⟩,⟨Z3055,(R Z7061 u75 75),Z3055,Z3055⟩⟩,⟨⟨Z647,Z5090,Z7750,Z647⟩,⟨(R u96 Z1605 96),Z5815,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z6708,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7172,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z883,Z5260,Z883,Z883⟩,⟨(R u99 Z1852 99),Z6026,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6795 u89 89),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3533,(R Z7293 u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z281,Z3831,(R Z7420 u83 83),Z281⟩,⟨(R u96 Z1232 96),Z5522,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z6262 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨Z496,Z4910,(R (R Z7584 u83 83) u89 89),Z496⟩,⟨(R u96 Z1456 96),Z5690,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R Z6444 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3114,(R Z7084 u89 89),Z3114,Z3114⟩⟩,⟨⟨Z670,Z5136,Z7816,Z670⟩,⟨(R u96 Z1647 96),Z5851,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),(R Z6732 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,Z7195,Z3357,Z3357⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5304,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6076,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2673,(R Z6829 u89 89),Z2673,Z2673⟩,⟨Z3616,(R Z7314 u75 75),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38970 ok38970)
