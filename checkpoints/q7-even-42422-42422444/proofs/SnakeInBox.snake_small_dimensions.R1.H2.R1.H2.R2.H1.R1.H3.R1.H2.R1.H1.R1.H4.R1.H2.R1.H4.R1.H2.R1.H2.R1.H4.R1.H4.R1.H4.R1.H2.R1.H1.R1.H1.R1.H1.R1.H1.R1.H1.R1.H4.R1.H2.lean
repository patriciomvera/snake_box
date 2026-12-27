import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31468 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3309929) (lf 134153707094086) (lf 141841429446666)) (node (lf 12282405043) (lf 9371927861033094037534) (lf 12282405043) (lf 12282405043)) (node (lf 122609439662223) (lf 1125988427595989014) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023603) (lf 9224047654872394416142) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1134992876326379548) (lf 9076843034835289964626) (lf 1187857)) (node (lf 1531963) (lf 9371909855430677545006) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 1157559256599134258) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114833147) (lf 11945787412) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230797) (lf 6862900443329807499280) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056817) (lf 8043744296414825070664) (lf 1056817) (lf 1056817)) (node (lf 9224371956382669815962) (lf 115457848393748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 8560199059796312801302) (lf 3244303) (lf 3244303))) (node (node (lf 92919941079177) (lf 7896026204447548293148) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 135250735857782) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 1108013060809736296) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522875) (lf 108862657576996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490135177) (lf 3211639) (lf 135255500439656) (lf 13490135177)) (node (lf 101716973740197) (lf 9371783751342576058408) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 1098968479837356068) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 115458251046926) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1243039680132513813) (lf 1116985074618228776) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1126004373065261210) (lf 9298140896832749518900) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076770979996205891734) (lf 1157560357452955718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980599029) (lf 909835981346619412) (lf 16980599029) (lf 16980599029))) (node (node (lf 122606218076311) (lf 5829873772398985314328) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105505) (lf 9150548947436481200212) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 891797397742075930) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 9076545766473557393434) (lf 3408153) (lf 3408153))) (node (node (lf 1351112876781576204) (lf 8855419025868775440412) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 99739700883462732043010058) (lf 1125988426924900364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255299691) (lf 84671790792716) (lf 8255299691) (lf 8255299691)) (node (lf 3211591) (lf 9002920925262728740900) (lf 3211591) (lf 3211591)))) (node (node (node (lf 24740957921293) (lf 3375485) (lf 8781560004074392862770) (lf 24740957921293)) (node (lf 65424633258007) (lf 9372026947921477763116) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430150867) (lf 17248583748) (lf 14430150867) (lf 14430150867)) (node (lf 140204444672215) (lf 8781559984283183562766) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972865490711134344) (lf 1144014369366499382) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685058221) (lf 9150666024534118629430) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 1157559260223012968) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 7305604289999667413014) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 319523) (lf 8855256894083166552088) (lf 319523) (lf 319523)) (node (lf 14228717765) (lf 9372081028500401651824) (lf 14228717765) (lf 14228717765)) (node (lf 14967038159) (lf 945847190340386854) (lf 14967038159) (lf 14967038159)) (node (lf 3260709) (lf 9224173762259030786074) (lf 3260709) (lf 3260709))) (node (node (lf 131403384938639) (lf 9371729702649489375262) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 1157552657113350158) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 137448349712396) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457357) (lf 137450094542886) (lf 3457357) (lf 3457357)))) (node (node (node (lf 25840603750411) (lf 963849490866397200) (lf 7748542346939895201862) (lf 25840603750411)) (node (lf 3825655833) (lf 8855337970971087274030) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 15973228654) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812360888) (lf 801725399422943252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102265185861787) (lf 1117010363385823299) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325103) (lf 8855419042361449857082) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961242) (lf 675618018558132238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 108861718052886) (lf 3252619) (lf 3252619))) (node (node (lf 100617059377319) (lf 7895918118056491204636) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 1114145) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 1098976174741028914) (lf 2105567) (lf 2105567)) (node (lf 3522861) (lf 9003056027753991962650) (lf 3522861) (lf 3522861))) (node (node (lf 7583703057) (lf 8043618172535514284062) (lf 7583703057) (lf 7583703057)) (node (lf 52232104534031) (lf 127554154201108) (lf 52232104534031) (lf 52232104534031)) (node (lf 139654017433774) (lf 693632409685622798) (lf 139654017433774) (lf 139654017433774)) (node (lf 3318163) (lf 130853829984306) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1630345) (lf 3342703) (lf 127556905664586) (lf 1630345)) (node (lf 1482805) (lf 7379481348182792060968) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 17248239642) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090458612408332) (lf 819741998096760862) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 34638576115739) (lf 9150666020136072118318) (lf 34638576115739) (lf 34638576115739)) (node (lf 65427317907479) (lf 909834887673495620) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578660539) (lf 14093533204) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1302559) (lf 9371702673355143708688) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 9372026963314640552008) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 693636815114158102) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 9224281846451064619030) (lf 3457297) (lf 3457297))) (node (node (lf 128105521160357) (lf 7527109337371195686940) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769480) (lf 88520081440780) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 639588114242846732) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440961) (lf 130852890460196) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261243017) (lf 3342711) (lf 137454926381166) (lf 110512261243017)) (node (lf 9002857885867424759972) (lf 8855364989270316662824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948557) (lf 1157532867514368038) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 135249460641806) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 1080959575597277230) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 9372080995515052818484) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 1157559258209747018) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 945866977925742612) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 8043483061248158040088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 614467) (lf 9372062998708729348180) (lf 614467) (lf 614467)) (node (lf 6376087639) (lf 1071941382837223450) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 111061009776666) (lf 3522841) (lf 3522841))) (node (node (lf 103915460010125) (lf 9372026939125384740892) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 1157516373229092878) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980517037) (lf 91268860657676) (lf 16980517037) (lf 16980517037)) (node (lf 3342663) (lf 9224416962136467374116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112710479126669) (lf 3473789) (lf 9224443991430813040690) (lf 112710479126669)) (node (lf 101717107957927) (lf 7379517380278345973806) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 17248600134) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 9002956941965119864846) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 963872580610580538) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 8043681238323460374586) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 1157560360539963508) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 9076491721079005593622) (lf 1056893) (lf 1056893))) (node (node (lf 1315075283132653602) (lf 9372026936926361485336) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 12027664488512367419458) (lf 134151224172660) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9371950412022486253726) (lf 13154451524) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211559) (lf 9002893898167406329882) (lf 3211559) (lf 3211559))) (node (node (lf 1071961176731410574) (lf 7896017198347805163550) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 112713566560397) (lf 1157560353694859278) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 9002812825677532119052) (lf 69826438094895) (lf 69826438094895)) (node (lf 3162451) (lf 8560090982201348735014) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9961593097067841052682) (lf 819738699561877528) (lf 8560235114981610897478) (lf 9961593097067841052682)) (node (lf 8120639541) (lf 7822347324439237607470) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 17248977012) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 1044919782924828692) (lf 2056315) (lf 2056315))) (node (node (lf 119859250970779) (lf 1117012562409111587) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819292319) (lf 9298239979323086733370) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 801718808124735502) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 130851950936086) (lf 3318163) (lf 3318163))) (node (node (lf 100067236446375) (lf 9297870667660967264284) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614661) (lf 97867340513330) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105565) (lf 1107993269600436292) (lf 2105565) (lf 2105565)) (node (lf 3195187) (lf 9076897047244492931098) (lf 3195187) (lf 3195187))) (node (node (lf 11879686313) (lf 9371783745845017919518) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644899552838074382) (lf 137449758998548) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577380161131920359472) (lf 909805195020632078) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3473761) (lf 108864805060676) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1368215) (lf 3457393) (lf 137452510462026) (lf 1368215)) (node (lf 64324987412517) (lf 9371729708147047514152) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 1157552657918656538) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768852) (lf 91268994875406) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7674638256168252850312) (lf 963857187447529502) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11584834534455804051482) (lf 9372062977818008420398) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135804250415303) (lf 1157562556342026308) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084829) (lf 16509747220) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 34636696870927) (lf 7896026197850478526480) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 9372081008709192351820) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 909809597228335126) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 9076897045045469675542) (lf 3277077) (lf 3277077))) (node (node (lf 8560118009301034123428) (lf 8855274910680699322396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 43435877294091) (lf 9395511308) (lf 43435877294091) (lf 43435877294091)) (node (lf 132506789159081) (lf 7453124193896525578252) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 7453286336677250744356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3449251) (lf 7305793456577180106802) (lf 5033271307)) (node (lf 1098981675520925860) (lf 9150566937645734903848) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948497) (lf 1157559255793827878) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 9224173755661961019406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047979033067543) (lf 1116991671687995444) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 7822320307239519846454) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 1157552661676752978) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 1126015363751493652) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270365) (lf 6862900447727854010392) (lf 270365) (lf 270365)) (node (lf 11953868503918762827842) (lf 9372026971011221946454) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6376054863) (lf 747687707224096804) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 134150754304026) (lf 3391773) (lf 3391773))) (node (node (lf 846773498580074636) (lf 7895963155152276619294) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14631420107) (lf 17248141326) (lf 14631420107) (lf 14631420107)) (node (lf 16913399980) (lf 107761535320076) (lf 16913399980) (lf 16913399980)) (node (lf 3457353) (lf 107763280150566) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112160656195725) (lf 3383707) (lf 8560181070686570725444) (lf 112160656195725)) (node (lf 7010591510958326464662) (lf 8043600166933097791534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995624981) (lf 17248632906) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 9224470993237368012814) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673615371) (lf 1080973869248479299) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341791) (lf 9371846811632964010042) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978075) (lf 693631317556019212) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105597) (lf 9224110709665224228886) (lf 2105597) (lf 2105597))) (node (node (lf 98967590600869) (lf 6420178592157042720796) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393167559) (lf 88520216608782) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 15570370664) (lf 761945) (lf 761945)) (node (lf 3326247) (lf 9224263834251578359834) (lf 3326247) (lf 3326247))) (node (node (lf 3288719401) (lf 7896026205547059920926) (lf 3288719401) (lf 3288719401)) (node (lf 14832738501) (lf 270356) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735759) (lf 8560181039900245147660) (lf 140203907735759) (lf 140203907735759)) (node (lf 3293523) (lf 8560235097389424853030) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11745239183) (lf 1143997876692082712) (lf 9076897071433748742214) (lf 11745239183)) (node (lf 12416639157) (lf 9298086850338686091310) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109380) (lf 16778215457) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727732002907) (lf 747687700647411732) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 51129237069845) (lf 1144050653250650179) (lf 51129237069845) (lf 51129237069845)) (node (lf 9371806279240076607646) (lf 7896134315027861192776) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 120410684874907) (lf 1098956383531728910) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 7305712376390724501526) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241189) (lf 6862963500321660567580) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 141300532838470) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 1107994369112064070) (lf 1777825) (lf 1777825)) (node (lf 3391797) (lf 6567788577942053109796) (lf 3391797) (lf 3391797))) (node (node (lf 16174686377) (lf 8043708244528061857822) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967751) (lf 10067386390) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192074449) (lf 6051207674188580175886) (lf 132507192074449) (lf 132507192074449)) (node (lf 3162467) (lf 130855037943876) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 10268844169) (lf 3178869) (lf 135254024044626) (lf 10268844169)) (node (lf 33538661720085) (lf 8043618178033072422952) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965257) (lf 11006910500) (lf 7583965257) (lf 7583965257)) (node (lf 16712114357) (lf 97866064740366) (lf 16712114357) (lf 16712114357))) (node (node (lf 46732801155093) (lf 1144001175226703902) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260109979) (lf 7822257255745224917044) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804116164807) (lf 1157552660871446598) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619388) (lf 1044932977064558612) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 86441664369572614550798358) (lf 9150512881256066826256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 9298239990318203011150) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 747682209665957914) (lf 16980353243) (lf 16980353243)) (node (lf 3277079) (lf 9076536759274302636058) (lf 3277079) (lf 3277079))) (node (node (lf 1417261) (lf 8043699236229295472668) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 891801246301208588) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033337000) (lf 801717702841499660) (lf 131957033337000) (lf 131957033337000)) (node (lf 3260741) (lf 9002893903664964468772) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9814001127880497659915) (lf 3187075) (lf 7453376416366379712562) (lf 9814001127880497659915)) (node (lf 34638307680295) (lf 9372062974519473537064) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522263958689046594) (lf 11946696754) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684415537855774774) (lf 9002902898769591320590) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10330428900450345598996) (lf 963870381587324982) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107741) (lf 9150539923744552026166) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 1157560358258262098) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824383) (lf 1126034055449444372) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319069) (lf 7895963151853741735960) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 9372026973210245202010) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 1098968478159634468) (lf 14967070935) (lf 14967070935)) (node (lf 3440927) (lf 7748434236359582302234) (lf 3440927) (lf 3440927))) (node (node (lf 61026049777679) (lf 8043555122140730982430) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 909805195020738574) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 127552744914956) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 127554489745446) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1171471) (lf 3539327) (lf 7748542345840383574084) (lf 1171471)) (node (lf 9076653869361651826838) (lf 8043618181331607306286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995510293) (lf 17248698450) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955257345633878072) (lf 882787994900283412) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404224882845128286218) (lf 963886874261880867) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341879) (lf 8043735281518988918842) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 909804099670196236) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 7748380190965030502422) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 7379409283991684235292) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 88521021915162) (lf 117661570236615) (lf 117661570236615)) (node (lf 106390194915959185433296928) (lf 16778330234) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522857) (lf 8560235090792355086362) (lf 3522857) (lf 3522857))) (node (node (lf 3288702993) (lf 7527109338470707314718) (lf 3288702993) (lf 3288702993)) (node (lf 44535523139655) (lf 108862456250388) (lf 44535523139655) (lf 44535523139655)) (node (lf 139654084813006) (lf 9002920912068589207564) (lf 139654084813006) (lf 139654084813006)) (node (lf 3424599) (lf 108863597101106) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11745353871) (lf 954848888546943004) (lf 9224416983027188301898) (lf 11745353871)) (node (lf 12416622745) (lf 9150539919346505515054) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 1157532868319674418) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243630651) (lf 945846087204503572) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 85837127663781805736280084) (lf 7895891089861657165840) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 7896161336625625464904) (lf 499769) (lf 499769)) (node (lf 8191345281055680184474) (lf 91268592222228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3383707) (lf 7748515298953851863062) (lf 3383707) (lf 3383707))) (node (node (lf 10920940896786848227366) (lf 8043564128240474112028) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912455598217) (lf 141302814539880) (lf 114912455598217) (lf 114912455598217)) (node (lf 194620672196642) (lf 1107996568135319626) (lf 194620672196642) (lf 194620672196642)) (node (lf 3359035) (lf 8781397866791225835556) (lf 3359035) (lf 3359035))) (node (node (lf 1378131176279400482) (lf 8043744273325080887326) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 113813078204559) (lf 1157540563022135318) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007251) (lf 7453160223793056235534) (lf 2007251) (lf 2007251)) (node (lf 3309923) (lf 111063962566726) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 1171593) (lf 3211631) (lf 135253218738246) (lf 1171593)) (node (lf 12550840499) (lf 9372026940224896368670) (lf 12550840499) (lf 12550840499)) (node (lf 131405532684431) (lf 1157562553255018518) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056403) (lf 84671925010446) (lf 2056403) (lf 2056403))) (node (node (lf 10035244966473436872716) (lf 1144000075715338268) (lf 9224471042715391262824) (lf 10035244966473436872716)) (node (lf 33539064487963) (lf 8855419035764380090414) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426781003847) (lf 1157560356110778418) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 13153894420) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 7895918111459421437968) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788214909369626001440) (lf 9298122893429356281928) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 127552476479508) (lf 6241869909) (lf 6241869909)) (node (lf 3375377) (lf 8781559988681230073878) (lf 3375377) (lf 3375377))) (node (node (lf 128104447402149) (lf 8043600157037493141532) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 141303754063990) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 1099009160089862254) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 111061680865316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490266249) (lf 3252619) (lf 137454523727976) (lf 13490266249)) (node (lf 103915996995749) (lf 7600959370658021179432) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948559) (lf 11141390374) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 127552879132686) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237015) (lf 819750794189783086) (lf 1237015) (lf 1237015)) (node (lf 1126003273486450842) (lf 9371927873127721943092) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076798002144061472918) (lf 1157562556476244038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599005) (lf 945864778902454292) (lf 16980599005) (lf 16980599005))) (node (node (lf 7010483411371519295630) (lf 6715317487938654404632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445588753034933305504) (lf 9371909876321398472788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 909811796251590682) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 97866870046746) (lf 3424537) (lf 3424537))) (node (node (lf 11068316686594672459788) (lf 9150566931048665137180) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99740291179273090748661770) (lf 1157562552583929868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 6567734521552385032204) (lf 7449960523) (lf 7449960523)) (node (lf 3227975) (lf 9076707901557701165092) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42333143965709) (lf 3391869) (lf 9002920932959310135346) (lf 42333143965709)) (node (lf 65424633159703) (lf 9372080991117006307372) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 13288128545) (lf 14698586323) (lf 14698586323)) (node (lf 140204444672183) (lf 9002920913168100835342) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454294) (lf 900822184887795747) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058205) (lf 9372026953419035902006) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 1157560359734657128) (lf 16711885013) (lf 16711885013)) (node (lf 9445881518900173848766) (lf 7748326147769501958166) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 417827) (lf 9371765728147973521432) (lf 417827) (lf 417827)) (node (lf 14228750533) (lf 9372081032898448162936) (lf 14228750533) (lf 14228750533)) (node (lf 17114587343) (lf 1098969577671262246) (lf 17114587343) (lf 17114587343)) (node (lf 3309861) (lf 7305793443383040573466) (lf 3309861) (lf 3309861))) (node (node (lf 855780697969049742) (lf 6715425577628246376478) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432139) (lf 1157555955648282638) (lf 14027432139) (lf 14027432139)) (node (lf 62129856700463) (lf 7231925394598193938444) (lf 62129856700463) (lf 62129856700463)) (node (lf 3490125) (lf 7231925408891845099558) (lf 3490125) (lf 3490125)))) (node (node (node (lf 43432789794827) (lf 711652306357305368) (lf 8560199086184591867974) (lf 43432789794827)) (node (lf 8120639543) (lf 9150485876150976970798) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 17248927854) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812229816) (lf 882790193923571732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119857371906203) (lf 1135024762163740707) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325087) (lf 9150566947541339553850) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357895706) (lf 693632417067646990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 111060741341206) (lf 3260675) (lf 3260675))) (node (node (lf 11745435815) (lf 8043492070646436053020) (lf 11745435815) (lf 11745435815)) (node (lf 57729796874309) (lf 1319048) (lf 57729796874309) (lf 57729796874309)) (node (lf 1826977) (lf 891820487486259268) (lf 1826977) (lf 1826977)) (node (lf 3359023) (lf 9076843004048964386842) (lf 3359023) (lf 3359023))) (node (node (lf 11879702701) (lf 8855274911780210950174) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556239) (lf 141302814277652) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 747675606019375118) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 134152364916786) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1237135) (lf 3375473) (lf 130855440597066) (lf 1237135)) (node (lf 33538661834789) (lf 7600842277067709333544) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125265038) (lf 891801247240732698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867093) (lf 90169483231246) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 837756396002107422) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624193450035) (lf 9298239972726016966702) (lf 67624193450035) (lf 67624193450035)) (node (lf 65426780905495) (lf 1157552660737228868) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846119099) (lf 15570108436) (lf 16846119099) (lf 16846119099))) (node (node (lf 17044242358287) (lf 9371720687753653223440) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 9298276015816687157320) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 747680010642702358) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 9002956946363166375958) (lf 3490065) (lf 3490065))) (node (node (lf 128104447385737) (lf 7600896313666168111132) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 738678858970333196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 78074720927756) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473729) (lf 134151425392676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900812294652559497) (lf 3375481) (lf 135256305746036) (lf 900812294652559497)) (node (lf 1098981675520925874) (lf 9150512894450206359592) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027432081) (lf 1157536166049300518) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 137448483930126) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447049751) (lf 1116988373153112110) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 7379535399074901999670) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 1157560357721391178) (lf 5973401625) (lf 5973401625)) (node (lf 69827243729007) (lf 1071967769371164692) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8191210140627843072142) (lf 6198817661073102192664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 680003) (lf 9372081013107238862932) (lf 680003) (lf 680003)) (node (lf 6376087631) (lf 1098962980601495578) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 115459056353306) (lf 3244315) (lf 3244315))) (node (node (lf 12684992677) (lf 9372080982320913285148) (lf 12684992677) (lf 12684992677)) (node (lf 119860593524939) (lf 9529729038) (lf 119860593524939) (lf 119860593524939)) (node (lf 16174915757) (lf 7305658327697637818380) (lf 16174915757) (lf 16174915757)) (node (lf 3375433) (lf 9224471005331995918372) (lf 3375433) (lf 3375433)))) (node (node (node (lf 112711552868493) (lf 3506557) (lf 9224480020227832070194) (lf 112711552868493)) (node (lf 105015642841255) (lf 7600878309163263246382) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972369477) (lf 13556596769) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310192311) (lf 9076842997451894620174) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 1116994970222805027) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 8855337977568157040698) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 1157562559563251828) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 90170020102166) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681179164706) (lf 9372080980121890029592) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1468216364308684866) (lf 137449759055994) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778333) (lf 13288669254) (lf 778333) (lf 778333)) (node (lf 3227943) (lf 9224254827052323602458) (lf 3227943) (lf 3227943))) (node (node (lf 8781505959783715618958) (lf 8043591150937750011934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738507) (lf 1157562552718147598) (lf 14832738507) (lf 14832738507)) (node (lf 13503521126143666798638) (lf 9076680866765797359628) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3195219) (lf 9002902911963730853926) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9961593105863934074890) (lf 963853888912646168) (lf 9002956972751445442630) (lf 9961593105863934074890)) (node (lf 3825541145) (lf 7896134300734210031662) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406084) (lf 16510099574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979499) (lf 1098962979258581012) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1286173) (lf 1117024657037197379) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 9372026955618059157562) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 909805199181824014) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 134150485868566) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 9371657643955939688476) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 141299190661170) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810593) (lf 909835985507401798) (lf 1810593) (lf 1810593)) (node (lf 3277107) (lf 9224470999834437779482) (lf 3277107) (lf 3277107))) (node (node (lf 11879686289) (lf 8043681222930297585694) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300615) (lf 1157516373765963798) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194345) (lf 945833992576466958) (lf 16175194345) (lf 16175194345)) (node (lf 3490145) (lf 111063828348996) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1630359) (lf 3482023) (lf 127557442535506) (lf 1630359)) (node (lf 64324987412501) (lf 7896026211044618059816) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 1157562553523453978) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 7453232281387094294542) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252833928) (lf 963857187447791646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751533025091610) (lf 9372080992216517935150) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122609976631495) (lf 1157536168196784198) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732084797) (lf 16778215444) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52228882915343) (lf 9371765723749927010320) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 8855401038958056620110) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 945838394247364630) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 9224470997635414523926) (lf 3293461) (lf 3293461))) (node (node (lf 8560081976655523119240) (lf 9150422815860589019164) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 58829979623499) (lf 10805673996) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835670185) (lf 9002650696090946486284) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 9224173767756588924964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1812062219) (lf 3473785) (lf 7453367409167124955186) (lf 1812062219)) (node (lf 1499191) (lf 9298140890235679752232) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1157560355305472038) (lf 1728595) (lf 1728595)) (node (lf 1684415537923154006) (lf 7305793436785970806798) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033116695) (lf 837769590745808950) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107765) (lf 9371846809433940754486) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 1157555960211685458) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186097745982) (lf 1099005860212703252) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270361) (lf 7600770210677578252312) (lf 270361) (lf 270361)) (node (lf 1459208065542299714) (lf 9372062999808240975958) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523604055) (lf 11006967844) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 135250265948186) (lf 3473693) (lf 3473693))) (node (node (lf 1433647) (lf 8043537107742221467678) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1157522970298957838) (lf 1679437) (lf 1679437)) (node (lf 16107798700) (lf 108861046964236) (lf 16107798700) (lf 16107798700)) (node (lf 3490121) (lf 108862791794726) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112161729937549) (lf 3441023) (lf 8781541999571487998020) (lf 112161729937549)) (node (lf 9076653869361651925158) (lf 8855256906177794457646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158341) (lf 14093533217) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 9224480000436622770190) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50029859659787) (lf 1117002666804314147) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341883) (lf 8043699252721969889338) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195859) (lf 9396355084) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105593) (lf 91269531746326) (lf 2105593) (lf 2105593))) (node (node (lf 11544101029) (lf 6641539521041959993372) (lf 11544101029) (lf 11544101029)) (node (lf 13893181639) (lf 141296774742030) (lf 13893181639) (lf 13893181639)) (node (lf 761937) (lf 15973023854) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 9002920919765170602010) (lf 3424553) (lf 3424553))) (node (node (lf 3288719377) (lf 8043600158137004769310) (lf 3288719377) (lf 3288719377)) (node (lf 13758931085) (lf 1318932) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 9002902897670079692812) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342675) (lf 9076743931454231822374) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13892722831) (lf 711654505380560924) (lf 9002956974950468698186) (lf 13892722831)) (node (lf 12416639145) (lf 9371873826633658515502) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653364932) (lf 16778535034) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727732002875) (lf 11006148628) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 33537051025421) (lf 5829855753602429288464) (lf 33537051025421) (lf 33537051025421)) (node (lf 516157) (lf 8855365006862502707272) (lf 516157) (lf 516157)) (node (lf 138003407855771) (lf 1107963582786486286) (lf 138003407855771) (lf 138003407855771)) (node (lf 3482023) (lf 7453286328980669349910) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128487) (lf 8043555121041219354652) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125705) (lf 115459526557778) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 1044946173352017994) (lf 2105553) (lf 2105553)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031))) (node (node (lf 16174686353) (lf 9150512888952648220702) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 17248206870) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464106941382832) (lf 82472901722126) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3195235) (lf 134153572876356) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 11342585993) (lf 3277173) (lf 137453047332946) (lf 11342585993)) (node (lf 64325524299813) (lf 8855274917277769089064) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436416017) (lf 17248321572) (lf 5436416017) (lf 5436416017)) (node (lf 16980549845) (lf 107761669537806) (lf 16980549845) (lf 16980549845))) (node (node (lf 46732801187861) (lf 783718698635870248) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844221082) (lf 8043618184630142189620) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076798002144061571270) (lf 1157555959406379078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 1125997771565187092) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550798350) (lf 9372026932528314974224) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 9372026966613175435342) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 10335879194) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 91269800181786) (lf 3293463) (lf 3293463))) (node (node (lf 26941055082509) (lf 8043708243428550230044) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081278475) (lf 1098966829160628236) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355079848104) (lf 891789696731086860) (lf 136355079848104) (lf 136355079848104)) (node (lf 3293509) (lf 7453376408669798318116) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155085) (lf 3219847) (lf 7748524321546269409330) (lf 1155085)) (node (lf 34638307680279) (lf 9372080988917983051816) (lf 34638307680279) (lf 34638307680279)) (node (lf 1522266157712302146) (lf 17248436274) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 17114800375) (lf 9076689875064563744782) (lf 17114800375) (lf 17114800375))) (node (node (lf 84628054252200188107210772) (lf 1116992771199516707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 9371900852629469298742) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 1126015366369067090) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106334) (lf 1126035154961088532) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319065) (lf 7600842268271616311320) (lf 1319065) (lf 1319065)) (node (lf 116561924391109) (lf 9298276025712291807322) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070927) (lf 11141185574) (lf 14967070927) (lf 14967070927)) (node (lf 3490079) (lf 8560090975604278968346) (lf 3490079) (lf 3490079))) (node (node (lf 11142328850567662002190) (lf 6862972508620426952734) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 51132458639373) (lf 909805198712061966) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826572574827) (lf 130851279847436) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293515) (lf 130853024677926) (lf 3293515) (lf 3293515)))) (node (node (node (lf 25840603766799) (lf 711647908310794256) (lf 9224281871739832057924) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 9371783754641110941742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045589) (lf 15570575464) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554793) (lf 945838390622994452) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404368998033204142090) (lf 981901273039798307) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228243487) (lf 8043744288718243676218) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 945832896689225740) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195139) (lf 8560036930209727168534) (lf 3195139) (lf 3195139))) (node (node (lf 1324083581899038754) (lf 7526983236581629083676) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1646665) (lf 90170759118884) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 891810591881609266) (lf 1827037) (lf 1827037)) (node (lf 3391789) (lf 9002956948562189631514) (lf 3391789) (lf 3391789))) (node (node (lf 7583703085) (lf 7600896314765679738910) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534087) (lf 141300532297748) (lf 52232104534087) (lf 52232104534087)) (node (lf 139654084812974) (lf 9076707888363561631756) (lf 139654084812974) (lf 139654084812974)) (node (lf 3359067) (lf 111062620389426) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13892837519) (lf 963856087936163868) (lf 9003083075740035301450) (lf 13892837519)) (node (lf 16711622837) (lf 9298113871936450363438) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 1157536166854606898) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243499579) (lf 1098968476816801812) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280076) (lf 5829873768000938803216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 8855392028460266979400) (lf 499761) (lf 499761)) (node (lf 9224371956933029675162) (lf 1114132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3358987) (lf 9002893895968383074326) (lf 3358987) (lf 3358987))) (node (node (lf 10920940896786848227364) (lf 6862999529118679597084) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 128107668906181) (lf 130852689346670) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1044950571398529106) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 9076545771971115532324) (lf 3391803) (lf 3391803))) (node (node (lf 1378133375302656034) (lf 8855419026968287068190) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 131406606491851) (lf 1157552657650221078) (lf 131406606491851) (lf 131406606491851)) (node (lf 2007219) (lf 7748308128972945932302) (lf 2007219) (lf 2007219)) (node (lf 3342691) (lf 115462009143366) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 1237129) (lf 3244399) (lf 137452242026566) (lf 1237129)) (node (lf 12550856883) (lf 9372062969021915398174) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297862) (lf 10335035418) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056371) (lf 7231817309306648477710) (lf 2056371) (lf 2056371))) (node (node (lf 82209907429036952849072140) (lf 756691601501478942) (lf 9224471046013926146158) (lf 82209907429036952849072140)) (node (lf 67624059232307) (lf 9150566940944269787182) (lf 67624059232307) (lf 67624059232307)) (node (lf 47834326425623) (lf 1157562555134066738) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114816731) (lf 13288128532) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282853224602) (lf 8043492064049366286352) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564861) (lf 9371909869724328706120) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 134149546344468) (lf 6241869901) (lf 6241869901)) (node (lf 3408145) (lf 9002920917566147346454) (lf 3408145) (lf 3408145))) (node (node (lf 128104447402121) (lf 9371765730346996776988) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 137449759113338) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361844068098120) (lf 1126030757854134382) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3375425) (lf 115459727441956) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187435657) (lf 3277175) (lf 134156391448686) (lf 110511187435657)) (node (lf 134702322573477) (lf 7822320299542938452008) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448465) (lf 17248337958) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 130851414065166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238650343447) (lf 837765192699297838) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004372998078618) (lf 9372026952319524274228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798001593970114710) (lf 1157552661139882058) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598973) (lf 1044943972181000212) (lf 16980598973) (lf 16980598973))) (node (node (lf 8191075032088930599054) (lf 6862891440528599253016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 9150666041026793046100) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 945840593270620186) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 107762474844186) (lf 3473689) (lf 3473689))) (node (node (lf 97318390243469) (lf 9298140883638609985564) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233316286277107722) (lf 1157507577135939598) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266891) (lf 9002704739286475030540) (lf 8255266891) (lf 8255266891)) (node (lf 3260743) (lf 9002956954059747770404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42334217707533) (lf 3416479) (lf 9224281861844227407922) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 9371756733043346669614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698602707) (lf 13288874054) (lf 14698602707) (lf 14698602707)) (node (lf 136905775308983) (lf 9076707889463073259534) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7969822190145161576584) (lf 927843783054745658) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 9372062982216054931510) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 1157562558757945448) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 8559982887014198624278) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 8043618169236979400728) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 10805641345) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 1107976776926019622) (lf 14966972575) (lf 14966972575)) (node (lf 3326245) (lf 7453367395972985421850) (lf 3326245) (lf 3326245))) (node (node (lf 1071961176731410598) (lf 6862999530218191224862) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121509793849541) (lf 1157559254183215118) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324303) (lf 7305712370893166362636) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539277) (lf 7453286337776762372134) (lf 3539277) (lf 3539277)))) (node (node (node (lf 43433863536651) (lf 711652308504789016) (lf 9002920943954426413126) (lf 43433863536651)) (node (lf 3825639465) (lf 9298059828740921819182) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319301) (lf 16375881844) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302006923448) (lf 891797393312530452) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 981886983952629915) (lf 1144031961552699427) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 9298140900131284402234) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 747675612596191246) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 115458787917846) (lf 3285391) (lf 3285391))) (node (node (lf 12282306727) (lf 8855148809891132719132) (lf 12282306727) (lf 12282306727)) (node (lf 12101532535098593321030) (lf 1114241) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810649) (lf 945863683014803524) (lf 1810649) (lf 1810649)) (node (lf 3457327) (lf 9224416956638909235226) (lf 3457327) (lf 3457327))) (node (node (lf 11879702697) (lf 9150422816960100646942) (lf 11879702697) (lf 11879702697)) (node (lf 61028197523471) (lf 141303619682324) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323012656) (lf 9529622542) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3408225) (lf 135251876560946) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1368207) (lf 3408241) (lf 134153975529546) (lf 1368207)) (node (lf 33538661834773) (lf 8855220874082240544808) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465225) (lf 1044919782924886042) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 6567779558648170446862) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6493974569610265067656) (lf 837756396606275614) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624193450011) (lf 9372026949020989390894) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151126) (lf 1157559257807093828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663316666) (lf 15972810772) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870935) (lf 8855220860888101011472) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105535) (lf 9372062992111659581512) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 10067443734) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 9224416954439885979670) (lf 3522833) (lf 3522833))) (node (node (lf 128105521160329) (lf 7822257242551085383708) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 1157515273583230988) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 7231763265011608305676) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 135250937036836) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006739467) (lf 3408249) (lf 137455329034356) (lf 1006739467)) (node (lf 1098979476296319140) (lf 9150539916047970631720) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16174948553) (lf 1157540564095877158) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 8560090969007209201678) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252030385236410391) (lf 1144009971319988270) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107771) (lf 8043618185729653817398) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 1157562556744679498) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227999) (lf 1098989367538040852) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1318945) (lf 6420178589958019465240) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9298140915524447191126) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 1107970179856252954) (lf 8523604059) (lf 8523604059)) (node (lf 3277083) (lf 127553684439066) (lf 3277083) (lf 3277083))) (node (node (lf 11611185293) (lf 6715371534432717832222) (lf 11611185293) (lf 11611185293)) (node (lf 13826097355) (lf 10805690382) (lf 13826097355) (lf 13826097355)) (node (lf 16980222125) (lf 7453232280287582666764) (lf 16980222125) (lf 16980222125)) (node (lf 3408201) (lf 9224480012531250675748) (lf 3408201) (lf 3408201)))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 7453376426261984362564) (lf 112711552966797)) (node (lf 100617327796375) (lf 7822239238048180518958) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369429) (lf 13557309514) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144050661371592886) (lf 9224416950041839468558) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50029859676187) (lf 1116994970222878778) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 9150485882748046737466) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 1126035157578367094) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 7453223278585886048278) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681447600162) (lf 6198817663272125448220) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1468220762355195970) (lf 88520082391052) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 778329) (lf 13557104714) (lf 778329) (lf 778329)) (node (lf 3260711) (lf 8560181047596826542106) (lf 3260711) (lf 3260711))) (node (node (lf 1071961176664227982) (lf 9371756724247253647390) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758980237) (lf 141297310679060) (lf 13758980237) (lf 13758980237)) (node (lf 110621361578709332567638062) (lf 7453376395475658784780) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3227987) (lf 9002920926362240368678) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9961593105864873598986) (lf 963853888912908312) (lf 9076743949046417866822) (lf 9961593105864873598986)) (node (lf 8120639529) (lf 8855364992568851546158) (lf 8120639529) (lf 8120639529)) (node (lf 990910679573217476) (lf 16509837430) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827377979483) (lf 1107970178647539732) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15944730714125) (lf 1135043453861691427) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 9298276008120105762874) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356763) (lf 945833996200853518) (lf 138003676356763) (lf 138003676356763)) (node (lf 3350935) (lf 135249997512726) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 6862945485923151052828) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 141300398620740) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777873) (lf 945864782526431302) (lf 1777873) (lf 1777873)) (node (lf 3309875) (lf 9224480007033692536858) (lf 3309875) (lf 3309875))) (node (node (lf 16174686381) (lf 7896125284738862252062) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967755) (lf 10066599958) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194321) (lf 1098956382188765198) (lf 16175194321) (lf 16175194321)) (node (lf 3514795) (lf 115461874925636) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1630375) (lf 3506545) (lf 130855977467986) (lf 1630375)) (node (lf 31339638464533) (lf 9371765736944066543656) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965261) (lf 747687708901818404) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 7748380186566983991310) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 29139004497941) (lf 981871586225709086) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 7896026217641687826484) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068499) (lf 945864784204152902) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727329235005) (lf 882803388063301652) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 52231030431771) (lf 7379535378184181071888) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 9371909873022863589454) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 1107967980832997398) (lf 14832853205) (lf 14832853205)) (node (lf 3326229) (lf 9224480004834669281302) (lf 3326229) (lf 3326229))) (node (node (lf 8560118005452542083208) (lf 9297996768450533867548) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50032947060747) (lf 9396297740) (lf 50032947060747) (lf 50032947060747)) (node (lf 136355549880520) (lf 693631310173995020) (lf 136355549880520) (lf 136355549880520)) (node (lf 3195205) (lf 7453367401470543560740) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033287691) (lf 3506553) (lf 8781532982476628590642) (lf 5033287691)) (node (lf 31339772796967) (lf 9371927866530652176424) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033618231379) (lf 1157562554328760358) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537923153974) (lf 9002893891570336563214) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963870386419859607) (lf 954863182198259747) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094009373) (lf 8855364996966898057270) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 1157559258746617938) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711701987074490430) (lf 1126027458379579412) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270353) (lf 8043492068447412797464) (lf 270353) (lf 270353)) (node (lf 1459212463588810818) (lf 9372081014206750490710) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6375989279) (lf 801730902752641060) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 137449289236506) (lf 3490077) (lf 3490077))) (node (node (lf 26941189316623) (lf 9371702681051725103134) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 891801246435426318) (lf 44535388921925) (lf 44535388921925)) (node (lf 16913105068) (lf 111060070252556) (lf 16913105068) (lf 16913105068)) (node (lf 3539273) (lf 111061815083046) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112161730035853) (lf 3473791) (lf 9002902928456405270596) (lf 112161730035853)) (node (lf 9076653869361651925142) (lf 9150404811357684154414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 46734814781461) (lf 14094180434) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 693636807732150292) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738740763) (lf 1117002666804314179) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 8043708259921224646714) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 801717708613107724) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105585) (lf 7231871356900223533078) (lf 2105585) (lf 2105585))) (node (node (lf 12080971941) (lf 6715326497336932417564) (lf 12080971941) (lf 12080971941)) (node (lf 14430052551) (lf 10805641236) (lf 14430052551) (lf 14430052551)) (node (lf 1056857) (lf 16375677044) (lf 1056857) (lf 1056857)) (node (lf 3457321) (lf 9076707896060143026202) (lf 3457321) (lf 3457321))) (node (node (lf 7583703087) (lf 8855256897381701435422) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 2105364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191861423) (lf 9076689873965052117004) (lf 132507191861423) (lf 132507191861423)) (node (lf 3424597) (lf 9076843010646034153510) (lf 3424597) (lf 3424597)))) (node (node (node (lf 96217938927759) (lf 711654507528044572) (lf 9076743951245441122378) (lf 96217938927759)) (node (lf 16711622839) (lf 8043735274921919152174) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716100) (lf 16778272890) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727731871803) (lf 882795691481792532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069837) (lf 6420151563962208682000) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 9150512912042392404040) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 84671522357268) (lf 138003407790235) (lf 138003407790235)) (node (lf 3514795) (lf 9076599807470062682134) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999399) (lf 9297933718055750565916) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 141301338144850) (lf 128106595147913) (lf 128106595147913)) (node (lf 1712289) (lf 1071967771116290122) (lf 1712289) (lf 1712289)) (node (lf 3408183) (lf 7748380198661611896868) (lf 3408183) (lf 3408183))) (node (node (lf 1466419) (lf 8043735266125826129950) (lf 1466419) (lf 1466419)) (node (lf 122609439695047) (lf 1157522970835828758) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023669) (lf 6567716508253387145230) (lf 2023669) (lf 2023669)) (node (lf 3228003) (lf 135253084520516) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 13490069641) (lf 3309941) (lf 130857453863016) (lf 13490069641)) (node (lf 64324987297813) (lf 9150422822457658785832) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965201) (lf 1157533966891794468) (lf 7583965201) (lf 7583965201)) (node (lf 16443416757) (lf 108861181181966) (lf 16443416757) (lf 16443416757))) (node (node (lf 1243039678521868309) (lf 900812289283219496) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1126004373065261234) (lf 8855364995867386429492) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8191327264458147414166) (lf 1098987171535028294) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227422780) (lf 891820483057057812) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86441664369572614550765582) (lf 9372062961325334003728) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 9372062995410194464846) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 801725405194502170) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 6567788572444494970906) (lf 3326231) (lf 3326231))) (node (node (lf 33538124849165) (lf 8043735265026314502172) (lf 33538124849165) (lf 33538124849165)) (node (lf 58829174300683) (lf 1107974028415385612) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117024664621220008) (lf 1098955282677137420) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3342661) (lf 9224263839749136498724) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957888523) (lf 3244411) (lf 9002902918560800620594) (lf 24740957888523)) (node (lf 30239992635415) (lf 9371729710346070769708) (lf 30239992635415) (lf 30239992635415)) (node (lf 1522266157846519874) (lf 13153894433) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16712130775) (lf 7748542316153569624078) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573028833030774806) (lf 1116992771199623222) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107373) (lf 8855401025763917086774) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 1157562557281550418) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099734106302) (lf 84672461881366) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1319057) (lf 6715425574329711493144) (lf 1319057) (lf 1319057)) (node (lf 116561924391109) (lf 9372063002007264231514) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587355) (lf 801732002264268838) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 9002812833374113513498) (lf 3178789) (lf 3178789))) (node (node (lf 91277957943850287122137102) (lf 8043564129339985739806) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249052440094493458444) (lf 1157536164438687758) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856929871) (lf 134149814779916) (lf 62129856929871) (lf 62129856929871)) (node (lf 3342667) (lf 134151559610406) (lf 3342667) (lf 3342667)))) (node (node (node (lf 43432789811215) (lf 711647910458277904) (lf 9076743947946906239044) (lf 43432789811215)) (node (lf 3825655861) (lf 7600959373956556062766) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 15570313320) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238745) (lf 1098960780235292692) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404369013426366930954) (lf 1117009263874179107) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341871) (lf 9298122885732774887482) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 1107962483274858508) (lf 67626072629275) (lf 67626072629275)) (node (lf 3219847) (lf 97866601611286) (lf 3219847) (lf 3219847))) (node (node (lf 1324087979945549858) (lf 7600770212876601507868) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 44535120453701) (lf 91270270746662) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 909824990391124018) (lf 1827033) (lf 1827033)) (node (lf 3457325) (lf 9076743924857162055706) (lf 3457325) (lf 3457325))) (node (node (lf 3288670225) (lf 7822257243650597011486) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556295) (lf 115459526115348) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957436039342) (lf 9224281840953506480140) (lf 131957436039342) (lf 131957436039342)) (node (lf 3391835) (lf 115460666966066) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13892968591) (lf 981870486714081308) (lf 9224444004624952574026) (lf 13892968591)) (node (lf 12416524441) (lf 9371900848231422787630) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254343) (lf 1157540564901183538) (lf 65426915254343) (lf 65426915254343)) (node (lf 67627146502203) (lf 1125990074983677972) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 85837127663781805736230924) (lf 6862891436130552741904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 9150539933640156676168) (lf 466993) (lf 466993)) (node (lf 9224371956933029609626) (lf 97865662087188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 9076680872263355498518) (lf 3244301) (lf 3244301))) (node (node (lf 97318121824421) (lf 8043591149838238384156) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 134151224230004) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 1108000966181830738) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 97867541135396) (lf 3473723) (lf 3473723))) (node (node (lf 1378133375436873762) (lf 9150566932148176764958) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 131405532717199) (lf 1157559254720086038) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056439) (lf 9002686725987477143566) (lf 2056439) (lf 2056439)) (node (lf 3178857) (lf 127556637229126) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 1368201) (lf 3285391) (lf 115462277578826) (lf 1368201)) (node (lf 102266796671155) (lf 9372080983420424912926) (lf 102266796671155) (lf 102266796671155)) (node (lf 8191291231262545068174) (lf 10805788698) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1728691) (lf 7453178238191565750286) (lf 1728691) (lf 1728691))) (node (node (lf 10035389090458612408334) (lf 783713201077731358) (lf 9224480053213180903534) (lf 10035389090458612408334)) (node (lf 67624059232283) (lf 9371927869829187059758) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003799) (lf 1157533969039278148) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114816699) (lf 13556596756) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282853224588) (lf 9371657637358869921808) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 9150566955237920948296) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 137448081276948) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 9076707893861119770646) (lf 3440913) (lf 3440913))) (node (node (lf 101716168319113) (lf 7379535384781250838556) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262138234951729288) (lf 725157614727577612) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361844068098088) (lf 1108019657879502964) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408193) (lf 127554355527716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261177481) (lf 3309943) (lf 135255903092846) (lf 110512261177481)) (node (lf 846777897163571364) (lf 9371846801737359360040) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14027432137) (lf 1157522971909570598) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982617780) (lf 134149948997646) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47830836387863) (lf 963865983540813870) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 9372062981116543303732) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 1157555959674814538) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 1098987168514752532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104918) (lf 7895909108658213191704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 581699) (lf 9372026969911710318676) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 1044919785072951322) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 108861986488346) (lf 3490073) (lf 3490073))) (node (node (lf 11879686309) (lf 9371927859933582409756) (lf 11879686309) (lf 11879686309)) (node (lf 99740291233317385788735498) (lf 747686058359308302) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517069) (lf 90169349013516) (lf 16980517069) (lf 16980517069)) (node (lf 3293511) (lf 9076743930354720194596) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9887797121271134789642) (lf 3441021) (lf 9224416969833048768562) (lf 9887797121271134789642)) (node (lf 93696104730989123407757334) (lf 6863008546213539004462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119861130461395) (lf 13288611910) (lf 119861130461395) (lf 119861130461395)) (node (lf 17114783959) (lf 9224281842053018107918) (lf 17114783959) (lf 17114783959))) (node (node (lf 972878685320454280) (lf 954865381221548067) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 9372080996614564446262) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1157560360137310318) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 9002704744784033169430) (lf 1056895) (lf 1056895))) (node (node (lf 29140078370853) (lf 7896125281440327368728) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 88520082333708) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 11946491954) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 7748515301152875118618) (lf 3162407) (lf 3162407))) (node (node (lf 1071953480082833550) (lf 7822230222052832739358) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13758980293) (lf 1107974028549603342) (lf 13758980293) (lf 13758980293)) (node (lf 69826438324271) (lf 7453286323483111211020) (lf 69826438324271) (lf 69826438324271)) (node (lf 3490127) (lf 7748434242956652068902) (lf 3490127) (lf 3490127)))) (node (node (node (lf 43433863667727) (lf 783709902542848024) (lf 9076707920249398837318) (lf 43433863667727)) (node (lf 3825639449) (lf 9371846805035894243374) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 16375619700) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854496202495295672) (lf 945840589646282772) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119859250954395) (lf 1144031961552699459) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819292335) (lf 9371927876426256826426) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 9530572814) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 127553416003606) (lf 3293443) (lf 3293443))) (node (node (lf 12282355879) (lf 9150296715071022415900) (lf 12282355879) (lf 12282355879)) (node (lf 12101532535098593321028) (lf 2105480) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1810641) (lf 1071964472581406788) (lf 1810641) (lf 1810641)) (node (lf 3162419) (lf 9224443978236673507354) (lf 3162419) (lf 3162419))) (node (node (lf 16174686383) (lf 9297996769550045495326) (lf 16174686383) (lf 16174686383)) (node (lf 61029271330831) (lf 135250735710228) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279995991730552880) (lf 891790796242714638) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3440993) (lf 137450899849266) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1630351) (lf 3441009) (lf 135253487173706) (lf 1630351)) (node (lf 29140480991253) (lf 9150368779262130241576) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965263) (lf 1044919784603189274) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 9224110705267177717774) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850316) (lf 954849988058570782) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67623924949019) (lf 9298276001523035996206) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441748167) (lf 1157560357318737988) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 16375513108) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 9371756716550672252944) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 9372081006510169096264) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 882787999464062998) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 9224443976037650251798) (lf 3178773) (lf 3178773))) (node (node (lf 6789194545579406164104) (lf 8043618171436002656284) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 58829174317131) (lf 1157516373094875148) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803241) (lf 7305550241306580729868) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 137449960325156) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1812045835) (lf 3424633) (lf 137455463252086) (lf 1812045835)) (node (lf 1098981675319574692) (lf 8043744278822639026216) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027399313) (lf 1157552658723962918) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 9076599803072016171022) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047977422454807) (lf 963869282075574307) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074925) (lf 9297996782744185028662) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 1044950573076250706) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634747998) (lf 1107996566926999572) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270367) (lf 6641539518842936737816) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 9371927891819419615318) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 1125984578365767706) (lf 6376087583) (lf 6376087583)) (node (lf 3293467) (lf 130852219371546) (lf 3293467) (lf 3293467))) (node (node (lf 12684992653) (lf 6862945487022662680606) (lf 12684992653) (lf 12684992653)) (node (lf 14631403723) (lf 9530515470) (lf 14631403723) (lf 14631403723)) (node (lf 16913400012) (lf 97865930522636) (lf 16913400012) (lf 16913400012)) (node (lf 3424585) (lf 97867675353126) (lf 3424585) (lf 3424585)))) (node (node (node (lf 94568470151309) (lf 3359103) (lf 7748524331441874059332) (lf 94568470151309)) (node (lf 135801968418983) (lf 7896026214343152943150) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995625029) (lf 13557047370) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 9224443971639603740686) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 1144016568389754938) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 9298059835337991585850) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978131) (lf 1157562559697469558) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105599) (lf 9076536757075279380502) (lf 2105599) (lf 2105599))) (node (node (lf 99517413531813) (lf 6346391615862070296604) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757849154) (lf 141296640524300) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 778321) (lf 14093975634) (lf 778321) (lf 778321)) (node (lf 3309863) (lf 9002902905366661087258) (lf 3309863) (lf 3309863))) (node (node (lf 3288719405) (lf 6863008537417445982238) (lf 3288719405) (lf 3288719405)) (node (lf 14027432133) (lf 141297579147284) (lf 14027432133) (lf 14027432133)) (node (lf 13503584176538449985582) (lf 7748524300655548481548) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3277139) (lf 9224281855247157641254) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10671497359) (lf 1116976278525206552) (lf 9003056051943247773766) (lf 10671497359)) (node (lf 8120639513) (lf 9150512897748741242926) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269854716114) (lf 17248993398) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979451) (lf 1125984577425457172) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 33537051025429) (lf 1144050653250650147) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 9372062984415078187066) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 1044913188003184654) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 137449020801046) (lf 3416479) (lf 3416479))) (node (node (lf 31338833174565) (lf 8043537106642709839900) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 108862456791110) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105561) (lf 1098987169857306694) (lf 2105561) (lf 2105561)) (node (lf 3326259) (lf 91270471270436) (lf 3326259) (lf 3326259))) (node (node (lf 11879653521) (lf 8043699237328807100446) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300559) (lf 10805755926) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194289) (lf 1125977980355641358) (lf 16175194289) (lf 16175194289)) (node (lf 3539297) (lf 127556503011396) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 891803995751956616) (lf 3539313) (lf 134154512400466) (lf 891803995751956616)) (node (lf 64325255864357) (lf 7379535391378320605224) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 1157516374705487908) (lf 5436448785) (lf 5436448785)) (node (lf 16980582645) (lf 9002758783581515202574) (lf 16980582645) (lf 16980582645))) (node (node (lf 46731190542357) (lf 1116979577060089886) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610971) (lf 9371765743541136310324) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631447) (lf 1157540566243360838) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020102025499227619420) (lf 891810587452260372) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882882575) (lf 8043618164838932889616) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 9150666037728258162766) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 1125982379342512150) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 90170288537626) (lf 3211543) (lf 3211543))) (node (node (lf 8560118009301034123400) (lf 9371783744745506291740) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 58829040082955) (lf 17248124940) (lf 58829040082955) (lf 58829040082955)) (node (lf 136355549880488) (lf 9395404812) (lf 136355549880488) (lf 136355549880488)) (node (lf 3227973) (lf 7748515306650433257508) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033385995) (lf 3539321) (lf 9076680887656518287410) (lf 5033385995)) (node (lf 31339772796951) (lf 9372026945722454507560) (lf 31339772796951) (lf 31339772796951)) (node (lf 12470404365078758056002) (lf 11945787425) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1684412239320891446) (lf 7748524301755060109326) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 31337759301653) (lf 963870381587218467) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 8855392018564662329398) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 1108000967859552338) (lf 8120901657) (lf 8120901657)) (node (lf 140204578824415) (lf 1108019656671526932) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319071) (lf 6715371531134182948888) (lf 1319071) (lf 1319071)) (node (lf 1459212463857246274) (lf 9298239996915272777818) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8523603999) (lf 882795696045457444) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 7305712378589747757082) (lf 3359007) (lf 3359007))) (node (node (lf 34637770711055) (lf 6862963501421172195358) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 1157533965415399438) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554572898476) (lf 115458116829196) (lf 138554572898476) (lf 138554572898476)) (node (lf 3195211) (lf 115459861659686) (lf 3195211) (lf 3195211)))) (node (node (node (lf 918828892453732493) (lf 3506559) (lf 9076689904751377694788) (lf 918828892453732493)) (node (lf 9076626847213796245654) (lf 9297978763947629002798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135158293) (lf 14093918290) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445145505848) (lf 10066509844) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738707979) (lf 963883575726948419) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309023) (lf 8855364999165921312826) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 891789701160681484) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162371) (lf 7453232285785140805654) (lf 3162371) (lf 3162371))) (node (node (lf 12081004709) (lf 6862900449926877265948) (lf 12081004709) (lf 12081004709)) (node (lf 14430101703) (lf 17248092180) (lf 14430101703) (lf 14430101703)) (node (lf 1056849) (lf 16509894774) (lf 1056849) (lf 1056849)) (node (lf 3506473) (lf 9224281848650087874586) (lf 3506473) (lf 3506473))) (node (node (lf 3288703017) (lf 7379535385880762466334) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 97867339808788) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 7748542315054057996300) (lf 140203773255855) (lf 140203773255855)) (node (lf 3539285) (lf 107764085456946) (lf 3539285) (lf 3539285)))) (node (node (node (lf 113810124972175) (lf 837755297094647836) (lf 8781695125257353756746) (lf 113810124972175)) (node (lf 12416622761) (lf 8855392014166615818286) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 17249026170) (lf 1761367) (lf 1761367)) (node (lf 69827243630683) (lf 909817289648668692) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 51129237020685) (lf 7600743184681767469072) (lf 51129237020685) (lf 51129237020685)) (node (lf 516145) (lf 9371873840927309676616) (lf 516145) (lf 516145)) (node (lf 9224371956933029675210) (lf 90169080578068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 9224173760060007530518) (lf 3547567) (lf 3547567))) (node (node (lf 10920724719606218145828) (lf 6862972507520915324956) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 128107132035269) (lf 127554154463336) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445732885817342951584) (lf 1098989368880562250) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567))) (node (node (lf 32439284441139) (lf 9371900839435329765406) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 1157533965952270358) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056437) (lf 7231799294908138962958) (lf 2056437) (lf 2056437)) (node (lf 3260771) (lf 137452107808836) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 11342651529) (lf 3342709) (lf 134155988795496) (lf 11342651529)) (node (lf 93091568025198314593222676) (lf 9297996775047603634216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448525) (lf 945846092506480676) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 111060204470286) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1243039680132481045) (lf 1080956277062393896) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9224227824150620029082) (lf 9150566944242804670516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571222) (lf 1107994370789785670) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025498824769596) (lf 1126007667169984532) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 87421577519247) (lf 9372080975723843518480) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105521) (lf 9372081009808703979598) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 882790198487318554) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 7453232287984164061210) (lf 3375385) (lf 3375385))) (node (node (lf 11068316686594672459788) (lf 8043744272225569259548) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 58829979607051) (lf 1157560353560641548) (lf 58829979607051) (lf 58829979607051)) (node (lf 1117024664621220008) (lf 82472767504396) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162439) (lf 8560199067492894195748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217674763) (lf 3277179) (lf 9076689894855773044786) (lf 42334217674763)) (node (lf 65424633258023) (lf 8043618180232095678508) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953392339) (lf 13154656324) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 8560199055398266290190) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028833030774804) (lf 1144014369366392867) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107357) (lf 9298140897932261146678) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 1099005863232700520) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099733975230) (lf 7231817313704694988822) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 7896017195049270280216) (lf 303139) (lf 303139)) (node (lf 13691846853) (lf 9372063014101892137072) (lf 13691846853) (lf 13691846853)) (node (lf 14967070879) (lf 909818393321357350) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 9076599809669085937690) (lf 3195173) (lf 3195173))) (node (node (lf 131404458746023) (lf 8855220868584682405918) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249052440094493409292) (lf 945844441963970574) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826572574799) (lf 135249326424076) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391821) (lf 135251071254566) (lf 3391821) (lf 3391821)))) (node (node (node (lf 43433863553039) (lf 837748700024881168) (lf 9224317900536851087428) (lf 43433863553039)) (node (lf 3825655849) (lf 7822320302841473335342) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400632852) (lf 17248878696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302812360920) (lf 10334978068) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10404369013426501148682) (lf 1117010363385823267) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341855) (lf 9371909862027747311674) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961290) (lf 78074452541454) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 107762206408726) (lf 3227907) (lf 3227907))) (node (node (lf 1324087980348203042) (lf 7822131141761518780444) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 48933166964805) (lf 141298385354790) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 945853787410153522) (lf 1827025) (lf 1827025)) (node (lf 3506477) (lf 9224317877447106904090) (lf 3506477) (lf 3506477))) (node (node (lf 7583703081) (lf 7896044219945569435678) (lf 7583703081) (lf 7583703081)) (node (lf 43435743043599) (lf 141301337702420) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788145326) (lf 675618010907705358) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3490139) (lf 127555295051826) (lf 3490139) (lf 3490139)))) (node (node (node (lf 927837191354318991) (lf 1116978477548462108) (lf 9224471026222716846154) (lf 927837191354318991)) (node (lf 16711622825) (lf 9150548926545760272430) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 1157552659529269298) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306041455445884986) (lf 11140382740) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 103914386186381) (lf 8043483056850111528976) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 9371900862525073948744) (lf 1056825) (lf 1056825)) (node (lf 9224362949183415074970) (lf 107761266884628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 7453376400973216923670) (lf 3211535) (lf 3211535))) (node (node (lf 101716168335525) (lf 6863008536317934354460) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 141303619846260) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 1099005861554978920) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 107763145932836) (lf 3506491) (lf 3506491))) (node (node (lf 102816619602099) (lf 9298140884738121613342) (lf 102816619602099) (lf 102816619602099)) (node (lf 131406606491847) (lf 1157560354231730198) (lf 131406606491847) (lf 131406606491847)) (node (lf 2023635) (lf 9076473702282449567758) (lf 2023635) (lf 2023635)) (node (lf 3211625) (lf 130855172161606) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p31468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196421f86930d2a2c6c59c852b09c128e636a86cf0af628e42be858321f228da51cc57b0daa1b4c3678b3f0b0228e487cc00d21cb0c7c18d90f8958b016413081330daa1b3c36287070f12021c181891b05aa01d45464abb95760d9a561c6d50da6053c2cf4abb865a11d23acc6f70eb12ace0c58152942b0ce423a4943a1561e7a025c6cf0da62b1436a86d10ade15a42d7804b128612bc2598abb15660ce4236498583c210742f442b385661a7a4a1c04b0daa1b442d785b10d9e15a4190831521ca250c4c2804d020d250e8ac86cf0da62b1436a8ac30da22b1c362856f06420c6c28982b90d3e2a5c42182fd04da09bc3778a151286203406385e90052106455950e58d9e1b4c56286d1158e15bc2b486090c16439254bc2b90a26196434f882d12272114421404b8daa1b442d785b122b21b3c3698ac515862b1c362856906420c5454b8a1504da077c8b3916d0cb220b441786ef0de2210c40785e90aa6107434f89130572012c8aa516d8d9e1b4c56284b722ae250a8b3ca970daa1b442d791590d9e1b4c5628ac70ade15a4304860b157611d419c91658b3e317a8afc7430f371f843cd4a978daa1b442d886cf0da62b14563831b0bf2181c54b5159a2b217e48b286cf0da62b143688ac70daa2b0c2bf8a15063616c454bc22922be2a5a8b2c60722b31b3c36a8ac30da62b142be8ab30da245942d885af22ce0ce436886cf158e1b4c8ac8ac4a2cf1b3c36a8ac30da62b142bf8a1506360c548b3916b829e08c28b4c6f70e51459e36786d3158a1b445638a970c1a32d42b7856908d6323455d845517c9459636a86d10b62459c2fd856f0ad211b436786d3158a1b54561857f142a1b4418d831522ca189a8b3c6d50da216bc2d886cf15861b4c562857d156615fc50a831b062a0ce431385fb22cb053c113516380062de28b0ccc5194a135c658515f8c1a31a28aec3330f2715e43c9915b90721fc28accabb0c1631a28abc56f06420c6c0618005018d45560838984a2a70ca401a83a2a2a31b5436885ae8f9f10f4371c0010f9e201c37147a1853203823a8c7510f420d328a7c31f061a005400781c2a29b0c7c18680110016070a8a5c6cf0a8615da8a4c58f0ccd451e0f4814f031d25d68a382ad055225d28a3c971056e26528a1c427228544d62b086cf2269451609c8104925b017c02e892ca2870ce41c15141898211ba89bc4210a7624ec89b8577075244fe2608342a27b17f412a513b867214741ea493b8a2a145c1a149339266016c49d47878f0e0c0a89bc421226e15da89cc4470c0613f2891d12306050d5632685ff06aa127289bc36b080d44d62ed840aa2671bdc3f7513182c20942897c6f1105d44b63c3912b908a1d6a894c16303851fae37a87eb0ab1449615b9124a24f157420351258a1e068c1df875f0f871fb43e151238f0a213e428884e8e2f20ec38b4771908a1dc2890c197223f00541c4511d898e199288dc0df0f9b1f34395c8230e552e362c9866697172e345c58322a23307a4160814f0361445e09d910f0ade0c8a114c14f058208a2091c13702451ae60df86b90bc1445661d8c390645444e35c85daa223308c612832297ab2f4c5ea8322a21f04ec06250e9826e0b8c0914749a1d21d22886c8230e011ad636385330d6911ee240847b0ab11de64288778a2171b1c35a5109908a1cc2883c3031022204c3c5483d904620f2882c5590fb621443f1510386da0d62880d0d702b51fce3f98578a1ff1d3438cc8070e3143f636a86d10d9e2c7c2e08b18943b06e45d84a1b8ae60c8418f804b011d285e36a86d3143a285c2be8a1a8f4f1f843d350fb8dbe1caa87cc003032d1bb63768750a1ef1d441a787a18dda1ea236ec6dd064e1e841a750cb865643b237fc83b0dfd057e0a090cb02bd43d619381410daa1b4c2ca859706b605ac1a5815b0ed71e9c3f0874e8dcb1dac37290f38dc60002877c32b21dd43c636a86cf0bb143be24190ed869e10f4875c7a121d320ec3e547b990461ee2873c3370db31e4c36c86d78dae0002861c141218543962378aba8e8b1bb43a250e38daa1b4486a50e187920d0a21dc32b0875437e85587c8a1430004850814c8e1f20e438740dd805e03b406e4ab58b92170455a50cf8282433a86ec23f0906434a86dc32b0c1a182c0fd90d108751f463f087d08fef15e421d87f721b3201c3e750d78af21d2441d87f2a1ab0f1c2d750d3865610f40fe90d18fa21f843b650cf8372057a866c17102b942d62bc90b503f9432e3a486dd0ed207f2864c0ed0141431e848876883f307e43b486dd0e920572862c23d17fd430e11f81fca1831fdc2bc50bf8ece42f641c873ca17742e485a8578a17308440fd5093a1261ee285bc2130af207ec85ac7f72167201c3b546df90461b7a858c01d012142be3188a90a12f425c1d347bb8fc21eea370c3a50f721b84856c6df0001425e84b87b88f6f42643db50ab90721e4a854c3290af1429e0af909da13a1d22852c6d30d9e228c456862d11551ba62bc87f90dcf1ba43738000a1470ca436a86cf15062a1c2df83a6a1431cf441c86d6a13f0d3c3d0909d8dba1b6e36d8000a1371fcc84cc83b0f41425e37090958fea15e2849c8230fe9424641d8748a11f0c9c1948c92a11b0504612508b8282057a844c14303f110de195843683230c7c18d81610321) (ReplayFast.packedGroup 6 0x58c89a8bb68de71b543698594856f1b54369800d0b2a439203cd183179a1b3c36a891b0da62cfc8ab894904de12dc09986d116821b142b4832106360c544da857b230e0164005800d0de62c6c2089195151a01e45018535056e0bdc0ec8a41228e2a9430680950cb226a441581050df203248b742b78d9e1b4c36a8b3f22ae252413784b7026600ec362831b061a021438382b70de20b5c8c851958d9e1b4c36a8b3f22ae252413784b7026600ec362831b061a074c0428707056e1bc416a9191905e012c32b862904b11bce8c3800d00b2460c4da857b0d9e1b548ab8949123604cc01d807b00fa280c54682db03a6020c15bc6cf0da61b5459f826f096e04cc3688b410d8a0c6c38387090de21bcc417878b0cb20c0c30682b7154a451c52051878d9e1b548ab89491236460c5d2856f0ae60e0c18f830d176e44a489a4bb7a3061b3c36a891b1636461c54685df00be2f0c5db83dd177a0f248a85187863e0c348944ba58daa1b3c369856106420c7c18d830d0026003c00a812b032e280c8c3859516620d4c0538b1b00ba2e928c1c6cf0daa246c8ab8949026600ec51b81dd23222db48ca86f10e0e0224041841100b22c6c1a99182a32b077436786d30daa2cfc13784b702661b142b9856f0e461d4c41780bd0146464c1c4857b02f2195c0ac86292311464e36a86cf0ac20c841868353001e2c6c5a9812b00ba280a8c8c6cf0daa246c51b81dd22ae25243698b3f04de12dc099803b0da22d0436285730ade15a42b0832106360c541868003000a0024003802b0256280c8c880890e0e1bc4391882f017a462405380a50c522cc402586570caa1274128857b0c1618341c08b27154a0ce421f81ff00a203a408251918d9e1b5436985730ade158420891511636101c1e4859707012f3636786d512361b4c59f9157129209bc25b81330d8a15cc2b78561232a4644208841b22a22c6c5848353017e2d5c3938003000a001c37a8407179a20d41e4918923260e028cac6cf0daa0c7c18681d303ba2a3451b816316ae000c0e151938c5215ec32b51918d9e1b5448d86d3167e455c4a4826f096e00ec8c7c133017e02248c6c72310621c1a8c5c5730ade0c7c18d819707122db28c4c6d50d9e15bc2b0831b061a128c12c8b310152012a8c3c6d50d9e15cc190831f06ae002458d80911236461602e8b52a3071b3c36a8573063e0c84048891b0ade1584208841b16362c248a8840707920e0a3b9c8510ee54606190831b0ade030a8bfc485166145f641a917b8fda1c9a8bccc4118920d8462f51778daa1b3c0e085daa2430ae407e42b38c1a0aca4fbcc8118620c6c1868bfd04a227da513c6d50d9e289c2be9120944f1b543678a2716112de62bf8b78a2db45b43f151758ab245ce39188310fcd45c63798708a2df1cdc08d516d90a21cda3d5c0bf0f5603f28b3c63922b31da4410c83b1041455618d830d0bea094a0fcc14103f144862c18a36944f15fc51350f98da21b3c3698b430daa2d042b9856f07164316587857d16f1424e36986d10d9e2d0c3178b3499531b443678561061a0c840958a070da62d0c36285730ade0e045e08c8b19322fec587811706be156432c912f0fcd2e0e18f831b062a0c340038011222d2db636a86d30b3a1b3c59f8a371612160c5bc4b5f990643146194b338daa1b4c2b9856f07061652591cca909ae332a562c37d067d2a9e19b915f029528f636a86d3030a165a502c43f01d127de11e804a8def1bdc38649cda13615e24e0c6d30da215bc2b486270bf211b24dac5730ade0c7c18d8023224124762b98321063e009c049490f8daa1b4c0c18596921708fc02547f18fe215e2484c031120f15e484983a28f571cc442287208d2b1bcc40841df8c1208c203ac075009602a40ef469396e22db41b08b788b3f19641b3883310261ec20efc35b0146012c36a86d30d9e15bc2b085f50bf217ec2ca849f16622ccc2be8c7f0482330a03ac0a30096029403b80a90ac20c8418680750b3e077c095459f86b61b5436986d10d9e0c6c18a8a07140628144fb857d0c1602645bf8cc1139a167c0c5823083bf012c18d831503be08ac001800d16be090c3008b8283bf012c05180a5015201dc03a81df04c21b4c367869316520264553469386b6028c36786c50ade15842be86930d2a17a440786f10f5e20bc1b383650cae11741a2862909462c8a349c6d50da6165466041df8daa1b4c36886cf16822cfc593860b00062dfa03bc6d50d9e1584190830d0832106c2068a0312362c6c03b812a80eb15bc2b4847508de098436a86cf0ae61584190831f061a1a4c03a812b1406077c0f089b5120e006c04840758daa1b3c03a8a0303aa07844e08071120d01d62b7856908ea0cb436a86d30d9e28e41b387b10de620cc3d58b3f03aa0784548807512391eae2b785610daa1b3c36286590cae18a434a8b31001e128a34ac6d10d9e07540ed81df03c21a54306891f00ea2a4a34ac6cf06360c5434a8075121e242c8b589088d2b1b3c18d8315148a28f48b58a108d270cb42b08321061a1a54349812a8d2b1b5436986cf0d8a280c502857d06ce17a43d78831101d1a4e02c8433065a098409986d50da61b4436786c50ac20c841868127019228e41b387ab0f5e1ec437c86f10de61f6c383880f1066021c2f4891b16822cfc5988ac500ee)) (q (ReplayFast.packedGroup 6 0x120c24d8b348b3f10642be84b30b3d1d6e0cc80548e6b2f8c645845519611cc664c8cb117f6121459a46f58c9a067a378c5132242192434f46ef86de0cfa0cfc6d10d9e424c0cf8b348c93212c257c7ed0e69067e0548bfe80eb01d44d3899701aa25aa03ac07513d2033457340f9981231dc1478c3a8187441c2f44077804a1b4c3678aef0afe288203ac0cf01962802037cc2f198608fc63f40258daa1b3c2b48321062a01bc0128107135100968a886cf0da61b5459f831f062a0c6c03a8573064201bc049891b004a1b445a080770186182c3068b27154a44ec5b68b4f008245ac52040c380ee01d45bf40778d9e1b4c36a8b3f063e0c3418a831b033e028c03a9117129209bc25b86d116820ae428986c50ade158430485f90d3e210c377882d0caa18a424f8b31090e2dd203ac025033e028c36886cf0daa2d0415c851300de1b4c59f86c50ae60c6c18680c3164e03e44158949096e09bc3ad80770c12454489d8b0900ea1a7c42186ef105a1954314800704b101de8a886d10d9e1b545a085130572030c59380f9105625243698b3f096e09bc3ad856f0ad20254552831b062a11d4118813100ee03ec037857306420c7c19c912d1236077e001808e80ef1b3c36a80c3164e20ac4a486d11682144c15c80f90da62cfc25b826f0eb60254552819f01461b142b785690ac20c8418d8315061a1cc439a86ef0dea1eb442581df0c1211bc23a822b065a454419c8b0900ea1a740ff8aeb0cea2ce421f8b31014e280c03b812b14720d9a206c3b322a1077e39a86f510961b3c36a90e481f3067c05186d50d9e15bc2b0832106360c340648127140603343248b38818700940cf80a30da21b3c36a8b410572144c3698b3f0d8a15bc2b4856106420c6c186860b095e030c06481271406033459c84fd09f219a4219869b108e1bc43ea845f012e1032061c6cf0da61b5459f86d11682067c05182b90a2615bc190831b081a12bc098826f012e03e2012c1df004a1b5436780c3167213c40cf80a30daa1b3c2b7856106420c6c1868003001204ac24e8a031662029c20641df8daa1b3c012819f01862ce4278891d0daa1b3c0ef8a15164d077e36786d30daa2cfc18f830d062a0c6c0cf80a3222e252413784b70262025c0ef8bcc942b1b3c36a8573063e0c8403780931236067c051856f2326450c8a8491d8d9e1b5418f830d062a0c6c0519117129215cc190806f0126246c2b7856116da2e945ba849d22fe2dc2061c4cd004a03ac07380250192067c05186d50d9e15bc190831b142a289c061891d129202541018aa4944f0c54186829c923b067c05186d50d9e15bc190831b018624744a44a15804a067c05186cf0daa15bc2b0832106360c3414c85fd0c06095424f804b166202a42064025833e028c36a86d10d9e1584190831b061a049c5018025167203344158949014a012c48e8095154a2854609868d03fe44f250ac6d10d9e1b545a08315061a19a433a8aeb03fe0a7a48ec6cf0da61b5459f826f096e1b445a082b90a261d6e09880f981f21cc40efc6ef0e4202fa012c19f01461b3c36a856f06420c6c20686cf0daa00940ef8b27012e2f3a012c6cf0daa0c342b0819f01460c840938a03062a043c0658aeb0eb62c9c4158949012e009433482a09057067c05191808eb71b3c36a819f01460c842b7831b0c93077c206c0c31291077e36786d5061a15840cf80a30642049c501856f014e0294598804b087e192424f40258da21b3c36a8b410572144c098806f0da62cfc362857306420c7c30584af0d36210c37787210fca15648a883a916361044206891b1612024c48e8025146e252413680be833f1b4436786d516820ae428986d3167e1b1418d8315151a1bbc421819f05661a7c0ef8aa4833f454436a86cf0da22d043698b3f05722a3437788430a261b1434f860b164e18240cf856f0ad228520cfc6cf0daa2f543ad819f154a0254415475b976e1b5436786d3167e289c2ce800517f5067e5db8145151a1bbc3ad86cf0daa053c52080030da21b3c36a8b41057201bc2b98321063e023c48d804103b2067a5eac31f06360c541868bd4a25b1b543678081008229040a7915700552ede54686ef225a18245ab86d50d9e2f34593856f0ad22edc23a833922a144b636a86cf151a1bbc42190e58da22d0415c85130d8a1a7a5dbc6cf0daa0c8418d856f018e252404a8aa50ae60c7c037809312362db45db814f008229025e6c6cf0daa210c3688b410572144c3698b3f0d8a182c34f4bb780de2d3a546c6cf0daa04c43698b3f0e42455c4a484b704de02f2415d15712911eae0998513012a44823aac8130ea91cde09987aa8e470c0c05e87890df320c439142b78f120c0a03cd12d060501be03c82b700162fcc36786d500f2455c4a482b700de280c0398b1b0a6a01c454682db001e000c006918b0af6002c02c86d3167e09bc25b813300761b445a086c50ad20c8418d8315061a462405286290096195c128882b105a1be437787370e62046c06481051352144c065912115d602540ff8aa4856f1b3c36986d5167e15cc190831f0122007400d8a2722c901e636a86d3230601e401185950daa1b3c03c8007063e0c34001918300462c240e180090ae644d45db917880f3460c36786d51236455c4a48573063e0c6c5d2807916120adc37981970d26) (ReplayFast.packedGroup 6 0x12dc2ac917301750066049801900061b44367801d0ade03142b4847516560c8418d80c71296007c4d5809716ad007e00e86cf0da215bc062856908ea2cac3698b4302ce183c554801f003200ec2b9800f21f20e0c5878ac30042290c48f804901ed059e00e8b7e812700640018019001e009436786d10ae60c7c1908093123e10740f08135018a006402c86d316861b142b78383161e15f40b38984818b006400e86d10d9e0c6c18a8003001a002c062822b13ee116c554821316d5031618d80190016003418680c50c02096222cc75102b9031636786d106420c6c00c800b0ade000c062894b08b20d543698ac70dea15bc2b086070939116e36786d106420c6c00c800b0ade000c062894b001a11641aa857b0da62d0c2b0830d04a22b1c22d80a9166a12742ff84a288b712dc13781330d8a02ec5fa8beb0e4e08fc3f688350cad116600c916308b21b4436786d3168600942b9856f0afa15fc5878a3b00460e2222cc00f00310d5636a86d304db0db42ca401f803a1b4436783210ade15a418d83150462031c00f84751552252c5f28099165507fe5e28bc10ca22f220cfc26d02f5008636786d106420c6c2b780c7129600743698b43004a067c5bf802116ad07561e48050833f12dc20e81e1026a15f404483670e1a045e3c887b481ef1b4436a81990b6d01c604b850d0e6d008600e86d10d9e15bc2b4832d08ba075200fc01d0da21b3c3698b430ade15a418d8315046211d4554860f1655006600e86d10d9e1b4c5a180250d8a0c842b9856f0ac20c340108b0f083215f42598071001200140958a0701ee33045e08c9917f6045c0ff894b0032007c48f8a3b03c201741368b1f081616e42f38811102620cc0cf865683ff04bc36886cf0da62d0c25980250afa106400e86c50ade15a42b0826f014e2cd425186290cae20bc41988351062204c3f687e70f621c9c2ac8367017e116c19681d588ea2caa0cfc629091607fa038c07101ef008437940718d9e1b4401286d316864314010c6d50ae601c41a98021033e44d2010c07103aa16e41a980250d9e1b4407b891f083a078409a86d316861b14190856f0ac20c340028023004204ac51d894b140e15fc13684b70bce204440988330e4a195c05e862908b1067e36a86d30ae615bc18f830d071244a42cb40718d9e1b4407b891f163e01c40cf914d0da21b3c58f86d51526177c02f8bc2833f1b443678b1f033e03dc48f83210ac20c340959185140d067e0388025081e1b3c36880f7123e078409a86d316861b141908561061a0014011812b1476281c2bf805d0bce059e0438815020b1fb438540f7864215cc18f90b080e31b4436780250da615bc2b0831f061a16e42e18a9303962e0c0b38011002a252c5638355033d007636886cf0da62d0c01286c50c1204142bd9157129604cc13784b70cb220bc418870701ee00ec038801d123e078420e808883ab15cc2b083530815007636a86d3064215cc18f8091003a006c2ce407181ee00ec36886cf0da62d0c3049157129609bc082857b0d8a12dc32c882f1062203c3838133004a01640ef891f00e201cc5498b1f03aa103c2e185e683bf078420e808481ef1b4436786d3168618248ab894b04de04142bd86c5096e196441788310e0e04cc01281df123e078420e80f700b2021a07bc6cf0da2077c48f846d004a107418a85690642041c4d586d3168618248ab894b04de04142bd86c5096e196441a87ed0e4e20bc41887e7026615841868b53169e2d5c05e80f7014615640958117140d11b601281e10d8a1b4436786d3168618248ab894b04de04142bd84b70cb220bc418880f083a179c2dc870702660c842b98561063e0c340048007000a000c043812b0816072c5038b1f00ce2a4a0efc3210ae60c7c0ef809288b3029c0ffc4a31669067e251819e820b0c542b4832108f6041430486d10d9e1b4c5a180250d8a158418d830d22ae252c099826f0caa00240038005000604ac5038709161e10642be859f17c62fec19680a7014a2704654846d166a2b1c22c8251165607fc50247098caa001400486d10d9e1b4c5a180250ade158401185f9147612742bf87308cab1b3c36886d316861954012447b8da21b3c3698b43004a11ec32ac655161e26d45bc8a3a88f71b4436786d31686455c4a5826f1356182401286c5064215841868009000a000c0958a0708f62c3c2be859f17c62fec5e0832d012e029c085846d16562cd4608843f01c511ee2b9856f08f60e0232ac6cf0da2455c4a590f9065a1b4c5a1826f0c120094362859e88db1b44367856f0ad211b439a8b2a88f71b4436786d3168611ec136826f147600a44a5447b86de17e430486d10d9e1b4c5a180250d8a15bc2b087d5129612dc23d857f1476009c48f81e1083a20ac32a862909362cd43848b1106722cac04b8bdf0f5a2f6a384c1310a22010c044870d0e121e4440987ef0e4a156424480bc9057009420e81e10da21b3c3698b43096e04c4417883510621fb43838727011202fc021809716220ce4595447b8da21b3c3698b430faa252c25b836f0bf204c430480250d8a15bc2b08be31962196404b882f106a2cac41887ed06721f9c3938b11017a105428880a308f6127459a47d586de17e436886cf0da62d0c0128029147615fc6588c990f5a17d466147ad8da21b3c2b785610c52))) (q (q (ReplayFast.packedGroup 6 0x39ea536c16b029129ae3e8874294c7115c1098a5d887243448444a5b88aa2112527c211211242fc0a64a43904218da520c453087128f63b286ea9477194422b861294730cac0004a378fa210e2499c3a3125b0d6c1d9833e90a3288476d4845887220ee86f833690731aa4319483189b210f2411c3df069d206e2f288198d2a1f8a08bc4b5022d204e0a190b6900f168c85146258b92189200ec13300391bc609886f08fff1b2454b47fd8286436a3fcc14121b91ed62dc87b480e312c403847ed925a24ca236c4b108d9024e2858092818b1b2406242b38d960aca3f0c6d322911f7e13991308f231b4c5c64337864a0cda32cc6cb0cb1195e365865681f704c407d40fd826203f2358c6c70d611ace36386b28d5f1b1c3574083826a020a198c32506610cd6192833486670c9419946998d921a620a4c13f02910d261938348869b0c9c1a6414b827e052a044c1350111021609a80848bd31b342f440bf826602fa05dc133017502e609980b8817b04cc05e469b8d921a6a34fc6c90d3d1a5e36486968d3b1b2434e43a386520e8a1d2c32907490e8619483a0874f0ca41d345e58d9a17923c0c7910f011d863c887608f8f1fb43ef47b38fda1f1a3c1c7ed0f651cee3f6873a80031e0c000476f8f061dba38ec7830e391c563c187148e5f1f84397471b8fc21c6a389c7e10e251f0640987c08ecb204c3b2475d90261d723ecc8310fb11ebe41887ae8eef20c43bb47dd908a1f723dfc8450f7d1dee422877a8073214401c47db90a21f6a3f7c80710351cb6403872c8e23201c38846fd90461bf23f4c83b0ffd1f9e41c88188fcb20e43fe45798ff215e22acc7ef0ab11f8e3f485588f1b1f9c2ac478b8fca156237dc7e30ab10c0e3c683028dd71e2c18140398df600e2000c6eb000120ce364852d0cda141c4194439865610e221ec32b087904660978118823704bc08d4087826a021a51ac143217107ee0a181fa82bb05040ae415b8282056a1a7c327069d0476097811c82cf1b440b34a2b8da644720efc13503bd26163668984845309dc1144a298b8643f2046c13d0119024609e8090811f04f404741038272040a095c1370255049e09b81268be71b542f940c78276031a060c13b0181199e36986668d871b3c36146658da61992331c6d30cc5198636986608cbf1b4c32f4125826e0492094c13702511b0636786c08d7f1b3c35f46bd8d9e1af235dc6cf0d751a9e36886a683e704f40f9478982f21d4e181878910621d4a3c7c3030ab244cc3c747858f0a0c0a513c3030f221e3a511c08b00a5288608f80e8941b050486641cd864e120c50641c7838e0c240e64a17947a2cca2e7c5a10b9d28561938a148ec721443b14a15828211622dec5c50b7a0092507c14321a5283626b90ec94171b4c3678025163a15f457b47b58f6a0f745de4a098b4216946534a07804a1b543688ad70cde2c62502d0990ed11cf609f873c93e7122c1a74803900630d248cc9f300b6246223dc03308f5280e36986d1161619b458349f78ca218da393c6d50e4e27dc2c1857f15e527de36a86d3162e160457a49bf89e20ec24d4c9a9149526ae3058a7c93531b4c3678a730c5a29ba4d3c327069e18dc3d28825900e20920a6c13f029920fe403883e932f1b543698a0b14de15fc536491f923e331a3d8c6d30f611c9e36a86d30e4d25264a58c6e901f1b4c4078a16923b3264661848319611ed64a4891d19351ec63d887b5141e15f4504496b984a06e4631494b98b2120c624494987c60f9464949119222016c4e8491f9936120c659491d87be329a0fec14303f90d2e193834a92370c9c1928c868e7b05342bc915b0e79243609f8aa690871b4c3678025167a15fc51a47ad8f5a2f2a36fc6df0d8a1b4402586df0cde2afa41ac6d50da2009459b866f15c11e8e40287a29067137c35887df0fda215a417c0370dc520b619390f72115143636a86cf0a1920ae36886cf160a2c043368b028e031b4436787010d8a2b7c3368adc900b208c40247018da21b3c3808ada9023050c85a47b18daa1b4c3d8480f8afe2b32401cc85047a300a3fdc66f02bd1fd6147815e8fab1f543fd8ca08fab1fd43ea470b8daa1b3c3858a6a8ff7325c2438bf68feb120c2458bf88e631cc45f58b5f0482309a3eaccb9090a2ffa3dac57f0b02298a3d8ca89141a160c53047ad861a0c6c1298bc317522f245d986ab12151d46193909e8e6b19cc33c80188e632d7c11f824317e91ca686b815c8e4f28a4515857d1445173e35585ce870f1b4c36783868e1b1b543698a6f14da15f452e470b962a17045894387870e1c2c316862b149d1c2e36786d3070e012c3178a808e1320ec401406f86360c34129806f00951c06596866f165d1bd63fd85788dbf1b440258aad0cda2aba362c67b0cea006232ac6cf00322a1c33a8a5a8c4b16fc486805d137d170e2e485c30049179e3fa90a88bbf0504880459f80ba017c4de459d8af2426c1a5450d94ba2bdc2e08af288f7042c03680010dbe1c02236c131012e09ac05f4117817e0d9408b8728870f29548578a7e83e710c40f98090870b0e142b6838688b7109c28b857686431b342f341678c4a147c35341078da209ec310866281ef04e408340c585721a72049c32f08260efa024c55922da0472010c131056a010407e401f800243ec06c401d84de) (ReplayFast.packedGroup 6 0x323c61983c707a6050465584f7173e135c01885790f76201a128c40d06360c3421b801304a110de21b8013081910de1138c850da21b542d7840d0da61b3c2b485610c4a17fc2fa864d0f5a1ff4401843715162a2433687fb150631e41e384f6886f200c23b86d50da61b442df8437151e29c41a8859514ca15f46178bfb047a31fa21bc5bf0da615a42b0866d086e2a1453783a909ed1ff66408bfd047a30c221bc66d0c161fec63e8c27065610dc0a087d10ff91fee336870b17f208f461647ad8daa1b4c3688a5514a6295c2df8a4b06a21654524857d198a32c46608c7f0cda1c2a312c6d50da61b442b785610e62295452b86250d560e1c24f84410bf226d452346258e62333c64187fb1865089e64286d50da216c42d7840d17ee15cc2b7856106360c3400780130012005450d812b221e089c30185ff0c0e095439887ad009618944888941149610241d48357088d250602580130ade0c6c004910f001e1584186812b002a1b540dc8ab50b822fac1ab894115792446303830d06360954398804b0c061b542208443132e24440dc85c117d625064a080a713a9265e02586d114ae29441c3866d199d089e2068015001e089c1968c850daa1b442d78bf70da61b3c2b9856f0ad215842358a4d14d2265c53b8a7914f6287453e840907520d4c53a859514be19b42be8cc494d3089c5144a619962114c6604a4d8ad20cb42b7822708d61034009831b002a321436a830d0bfa181412a8731009628a4523cab70b822932514cc6908a6316250ec6d50d9e29f453b85bf14d1282e2d08a07847a20424e0ccb90d5632f24cbc31f06360c541868a1d2221215663b86ab18dd089e19686d50da216c42d785730ad217ec42a83d5035a0c6c18a8227138121562fa85fb0bee32142068bf7002a21544b5c0130e61215618a830d053a1b448aa804b10aa291c52b866f18ed215602586d512d62ad41fc87ac8ffb16ec2bc418f802a063a3dad0d108751c2e33787fc8b6f1cfc848815c8b3b1fa42c5440d97ee1034631450da13a0572206c50d0daa1b4c2ca835b081a423c3da85b7121e31241ee85a3183604fc2ce45b78a1a1b543698595081a16dc3da835b211e42343858c4906962e5c3d4803100011ec618f831b062a0c3487a91108b6f1b4c36a850d0b2e165420688550b6e062c0018997143a1ec462449b58c16332a4cbc855181116de36a86d10ae615bc18f831b0706063c1e981ad0b6d215636a850d0da2285c1e985ae8f6b103462847b18da61b542cb831f0636056487a818f00061ed2286c40d18a22fdc2868c628e1b1a5442a450d8a1a1c2e1ee8c488a1b1c342b9856f17ee158420684050e1614341c4800712d6000c5d8470d8ae62fdc2b0840d080a1c2c2868c5f136a265a385c40d0ae62fdc2b0840506b631241ee870b0e1a317a385cc5f0ae62fdc2b0840d080a28a462483dd06b6298436a86d3062a0c343d88a0b0b822c5c54e870b18ee281c300829c8e170f741ad8a0b0ade1584637862b0ca21aac3858ccb0bf2126a54ec6d30daa2c5c368856f0ac216bc2d885f707a6180c2fe911909362a74589860d0c563322649c5c30daa1b4c3678a890b7e2a42530cc850ade15cc1c08bf70ac210342028a609917328c6488361198932165fb8c62984b0f341d6440d982610342b7857321c60e045fb8c6314c345e428647b18f62170c393450d8daa1b3c28685c314c216fc533491b923615e43cd8c4122f20cca609d0e30daa1b4c36885730ade0c7c18a85950b6216bc2cb8383079a062c0d8440da1c61032596c361165930464a1834a881b10341eb917918823124596c34b165a1e7a604c31f06360c54186911098070d848ae4bff876616ba5fbc6d50d9e176a5fac5d70d852f9613a866484fb00540e34029805209f40634be3898212e41ac4bdf86d60d025edc35b0b312f563278636979f1f4421e4bcd87ba0e8a5e5c483069d2f265029088978b244c3c34bc3890e10e25e0c23f02b91f1e121815c8eff1f1c3bf4bbd86220c5c1154bb7848207f25d9c45d066d2ea616081e306452e960df9112971b19442c54b83847e42225bfc16b02b52de61b7819696eb08240aa4b71847e2c9e0ae816b164e0552588c48716212db6241834c96d7448c3594b5f8f720e925abc277032d2d4e0f68152969f133421d4b438a060cda5a0c2750cc524ce199915f0291096e1ef893284af096c1838256926724cc1a54b3f86c20cca59cc0d500d92cde22490e6966b11941a14b3384fe198a0c6c18d0cc52cc61b6833e965f090c5064b2da1560cca36cc6d906652cae1ef87a7069d2c9e10490888bcf0e8c3dc85e6963f0d6c19d410181c604e40808576963b115c21c4b1b84822baa58cc37d06812c56224843a9623090c0594b0f86de0d02584c26f0f1d27364e68b0787ba0d3a582c00f002637da581c24321152c0638b80b28e771cec1814a37946e209a57bc9cd06992bd61d9844906852bce25e866295df133421e4aeb84224222573c35b15bf11241a04add8c6e160c0ae4adb86c20d3256bc6510c252b1e51b857895870cfc1a1835b08922afe1a68aafa1d610e2554c0b10e3243ca553c6e7154b1db48444527852a149a54bd089013210e2549c2132111149e14b83228597149c16580f6951b1adc2ec4a8187be1d4253fc45308ae39d2539cf9908aa)) (q (ReplayFast.packedGroup 6 0x15a42358c4108a60cc446e8792840b081463b4625840a31dc3018c588b870ca437045c183223142123c16b16e901de1238076886f006436a86cf063e0c340e281c30806176203bc0770d8a210a123c6d50da61b4412386c50cda2ba4576857f143d091e3688835048e15fc519866f1431091e36986d1167619bc5714205848e006418f830d18de081463485c10322314436a86cf0bb20f5c21b8c490bf2073462c4437a2a20ecc36786d50bb20f5c0c88c510b4a0ca418f831b062a0c342018bb122a617ec3dc911502864252102c19118a2169419480190daa1b4c36886cf0ae6158432884370d56318c2ec83d70b8607042038bb106a200d4312814311be23b461d86310cde22ec10288ca8c4b064462885a50daa1b445ff85e68b870f5c18f830d038642342018579081a312221bc6510322314419480190daa1b4c367831f061a23bc2bc87a7086e17641eb85c30386100c1a58c488b871b3c36a85d9032200642b9856103820d4c2034437863e0c342e04247848e0e1e8a78018848f0644847866900321b4c36886cf0ad2158418a830d070e314463785a50ca22c2c586866f1406091c27b860705390e1e0c886690ade15a42b08c690bf213dc24d89491055091e0d986d50da61b3c18f831b062a0c344618acd15a22b2c3f9862d101e42448458aab02c244420c8c6d30da21b3c2b9856f21c60e1c21b8c13070219540c8862522f2317c6378651161619ac58641918caa170c2b7857321c610dc6098381070e18242b485610322091c662860308d6126c48e8a6115f1091e123860318ed16f638685e4848f06443128655003210dc32681590ade15cc8718c1307020e1c30486d50da61b3c2b4856108d6126c2de8af915fe2bf457d87d50a66194432985bb0afe028c3578a2510a605843bb8ab105b2091a2dec3870c1228a42e141918caa006421b864d0b86304c1c3860921c61b5436986cf0ade15a42b086931916180c235849b0b7a326464b8ca108a619445928b29164216043188a2d157206040c845bda1c60e1c21b8c130b86195431285bd1916180c30483d706c224746588a610c672abc1a745bd8ade15cc1c0917921e218242b785690ac231dc301846b093616f4659891f0c6516f62b0856f093616f44a48af08cab10dc60990e322f21c0487886548e0310dc3008315061a17f414e86250ade15cc8718c1307021b4436787010e6a2b443358ace8e030f5c21b85fd0b86328c1a5879f215609448a846558c4a19542d08c628cab17f463b464d8daa1b3c18f830d038a070c1fe85d88c67114c57c4625870e15bc2b990e3086e304c1c086d50da61b4418f831b062a0c342d783b322f2317c48d814311a64454300865118dd171e32886328b87438c6204437803210dc36a86cf07ee1762206c7a706950e1e1c38c6900320c7c186840d21e217060e4800d038910de18f830d001e00540e5440d80320c7c186840d07ee0fe40e4440d8da21b542d783a90cd20c5418685fb053a17d42fc856f0ac2126c4a48700870f31a42fb8c7684a30ecc199422780661b9a0ffc9130f1501be0a185788097135c21e4019881a00541138c4100de321436886d50b5e10345fb86d30d9e15a42b083c706aa006430086050c0e13dc12881ff186630bc6158c35185a194435584d71679006636886d50b5e0f4c1e38c850032170c1d98bf7009617f412881ff171e309c61580310286179a128c5a3141232b20ffc6d10daa16bc1e3825118a1012e36886d50b5e0f4c2068355078e01bc64280190b860ecc369831b061a094c02585c10b8e07fc1c38c7b1856329411f865115810e1e642840d0da21b542d783b300320f4c02585c30b8e0ca41288b8f184e00c40a1890684a30ca436886d50b5e0f4c64280190b860ecc0a085790f760e8c0188b9680970c6c1868253009507fe6198cab173e0504194890880df103463485fb00de45542fa85f7190a2154025c96b009501be00a840c804b050484a4019881a005411386d10daa16bc36986cf0ade15a41288019152207fc03785ff0bea10dc20686cf0ad215841e3835509ee2a1c8b083550da61b3c5488025063e0c6c326406f8da61b3c1288a91004a089c206831f063601bc64783550c9a330a037c1ff0da61b3c1288a91004a089c36886d50b5e103418f831b070e0f1c1aa862500de19362bf857d14222de453346258d9e15a42b085fb0c0e13dc5438625164632d2312c6d30d9e2a4400c860d0ca2291466282030ca90e1e36986cf152200642b78569070e17ec3038437991a11ac4d5438798520c6c1868253121631e20ffc6cf04a222b4113831b061a17f430281ff04a630a463c890b191d09461138c850daa1b4c368856f0ad20c6c18682510bee180c2fe860504a60e1c0ff8c2918f2323c2358c8d047e291c52a860b14ad0e1e19590a5197107fe36886d50b5e0f4c2068355078e18142fe86030bee32141d98bf718d20c6c186825303fe309c5c78c33185e30ac0a1862483ff1b4c0ff8c7b1956329411f865114a907fe2b9856f0ac231bc1c3849f001610244d48c9307c607fa128c227190a1b4436a85af0766103412886010bf6181c4e0832b086e324461a8ccf19960f1c1aa83d3028232b46628ba30c4b168c32880311926241a21bcc8504a2180430389c10656089c36886d50b5e15a42b085a10d56) (ReplayFast.packedGroup 6 0x29ee2d1803514f52a2e16481e383c606c2544c3af083e0ec2543c3c306291cfe3f4873e950b108c2f94a83835a28841e988038b66200c2da4a7d819e07ea53dc32907c6425a53cc5470d7d29de199838f0695299e230834094af115421d464d864a1932528c7350a760eba3fbc32b0fed2936266856b0ac629442198a6709f213dc5268139026e1e8452b4a7586da166252bcc390272002c5f7813701c20a04006800f1846295c6224a7183061662526ca6714991b7636e87ca94df000c52f4a6794ce0ea45388a5f001629bc53383d714a21334865848517dd29c609e813900a129be5378a5f001e3112537c13d0272299c1d4805094cf29245334a69844a0552533cc2514bd29962438a5a94bf297c5c94a61826e04e4189830b100d297e0168bac94af121411e8a0e94ab0d6c529c16b0b352946528813d027231542788c07005e2e4c1e6805094a32924526cc4d006a2eb2525cb9300623132524c00316c5291e37c82b6823714dc16f811a948b196c2cd46e58dca07f2519c13d027605ac0158b4c945b025c04a86de94530d845b74a25864a1b9a510c1ad02ad287e26d843c943b038428d80f69437165c2cc84c704f6186433186010455285e2d18bcc8643078420e8320894b09bc25b80bd231a021a250c4a50aba1282508c5470255282626d843a9407156c2b384088353146c27d41a5834a06a415149e98872437c19a4167858a059a4eac3f9075927061fe83ac937312f432f49b7890a10e20f5c7150f390236046817d03d6054a212c425136b14ec205496b8286265c4b549ab879a06b402949a9835a054a4cbc0071a8d04a61778547025126560c1827b02a925ae0a181411f5d253e229882a8d1314f434486be9297131c261834092930d0c1d7833f098214ec28a84210549250626b843a926717d433249238a4a03da48fc52101ed24760ab827702a51b863708ad6830f061c0aa491b885a17ca488c51d0549243e0a982c102a9242e0c1815292131d743be48ef883e102245dc54317e91d4e45d88df0c6223ba014c4c9005105de09f814104d61d4c0bb49078c7e2f92469c3c506d60a92461c5450a8e178215ec1e9057a0a8a456c45d066921560c1859a90a70c740a0830b06320c4c888800716c5210e0768b54905720ac19b48358fa610e2415d0df0875203e24290ca900f0a740704459864e1162401c2c50b4e059c1a147fd8b6216cc16287fb8a461a9a3eac4230baa079c2f947b986c216241a587a710011ed6059834f0e3a1ea22a0c54105490e9e2d284dd074d1ec619490968a1b050411e850c8f5b0b1c8a247938c7e2d023c8c27f0f211dde89581a08e6b0f1c1d644ef89de0eba398c3d3067d1ca62f585dc8aef17ac2d9401980322ea2080c0190201149e00c852688b7006422d4323803244da152c0190aed0a8e00c8322845f0a8c18282a4845b08bc187822c8e4f0ecc1eb83ac8ad315a44ff470d819a2652385c02d0dcd1c063cd881c8de7185421d86e18fa2207236fc33522be052a36ac3c915891b4e0b581548da30fe41d846cf864a1ba2362c2df0d651abe22988448c9b193419b469392c20294493466b92aa029c4914655933227bc0658ad289e713cc0714653929e26e406789b68c9b04fc3c9462582821ca22e0c3290fed11660a0848b048611622b9c23d211115be19286f48ad32b9406589a48ac342f40a5446b89b210ea21bc037074d1016897878c8807114c19a4387a1820d568599088831f00240c7431f8766015218dc14121ae433a18ac4f1075d0c364ef89cf015224c2114c66d13d107061e483ac832300240cb407d8c521ac200cc19118a20e1c00c407782e2056a00ccc49003201f487881c100ed03e60c0815280ef006403e90f101f201dc1ad917918be0cfc1e983b3172e2d9c018872718c606042d18c1b027e179a03ec1910ae615842029177080d006600c831f061a07140e1807d21e103e603b835b0de501de00c81b30daa1b4418f8315061a03e403b83550b6216bc1e981b1121e071487883d70f623122102c21d029507061ee8c6280ef01dc62f40f980ee317c00c81b30daa1b4c36885730ade0c7c18685970b2a05ac07c8a17070607140c590f122a216c41eb83b3033207044998c1721ea30720e0ca17190e43d461440f9a2a20ecc21b890f0daa1b4c2cb816b0da216c40cc8c411266306a03bc19118a2070418d820501f2100c2fe85f50daa1b442ff85b118ee07d403b822918d2316436986d109ae11ac571860d15c903e610281c10636100c2fe81f50bea1b543688c6901f217fc2d88c770d8a1b7c62c81f708d608a403b446b8da61b443678a9f15421c2c55140f9863607d40e084030bfa03e41028019063e0c3423581610fbe28840e1446b8636070420185fd040a01dc63b4205838217f40c885690ac20812201c1f5062a0c342fe829c8637070418f831b062a0c343009114840b17fc27b41c1840a17dc0e043318f6a07ea0e0c5c10c4a08146378c690ca20cc42d18c6321e210cc00c860503820c7c0c880190ae6158418681c3002a101a0e0c3d718de06cc18f831b062a0c340e0840300164444624894b0e6220b2198c32900321b5436886cf063e0c342d783b306620f4c5cb8605006230ec0a186f50bce170c3b783d7099a43c434681c90502002c5db8bf2866331a421986d30ade)))) (q (q (q (ReplayFast.packedGroup 6 0x394096813905fe0984137826712fe273c54d864300ea14dc15886210c4615a456c85130962025c34f86f11096010402187eb147e195420e85ab15c10ac609d894504de273c130897f0ae21e4a07ec13b128a15c430480fd04c209bc4bf8793139d03f6189856b0c1203f457286a7027625142b882b1012e2b64301846e856304f448b82b1147e0764077813b128a0394096860b0aaa154425b8021139e12bc16b83028c1704f448b82b1147e01040ec813b128a182c2a9918e8c1704f448b813b128a0ac451f804101de1cda07ec0fd139e182c56c860d153604ec4a2826f0e6604f448b82b1147e01040ec860901de03942b88319062615ac1188475028a0ce40d18ac915a21d7a07ec609027a245c1588a3f03b203f457086c901de04ec4a280e50ae20c64096866705ae1f842c68a19159209ac56883028e67182409e8917056228fc0ec80fd15c201042b8831902722b4c02b8733139e199c3f0858d14662862399c13d122e105c1588a3f00820764304857106320c4c2b5860d0c162a6c56c823108ea051419691248563182409e89170ae20c6418980f30ad2077c0ee81e114322b843f089cf0c1a45ac54d41df81e615a4289813d122e04dc4f085630aea03f457085ab15a6105c02181df22e21f0404283bd00b2016c02e838d14b22b542ea840883bf04f448b80f30ad203f457085ab15a6010c09d894506320c4c39987ab153608c40d68b9281fb144c36480ef027a245c09d8945026e27840728571063204b409c89a3083a273c33382d70af6261440a88170d2a04145138b1304c228644bf87910c862b2403a84b50a6e1f8a079c0ef027a245c09d8945062615ac2d485ad0d4e2b8456980430a2203cc39980fd03be025454d41df86320c4c302822a81e704f448b841d03c2158c2ba91710f821a540ef83bd0bca01641f1838d0b72102456a40ef81ca0be417d82b501e60ac407782b9147e2a6c57285a915c204f448b841d027625142b88089231e041425884b7102a2b644e785e90af62a72591c69f082e07fa061c1e1083a030a585c139027a23fc4c780e503b207844b985a9134120662d389e68faf107440c89848f7f105c021878b0f7e0ef222fc13701ca17dc4fd8697019a142449286090c3e18844ee89c50962025c133845e8d2f03944fd89250bee182409b813915c601d434b861f0c4226344bd85030962099c04c845f97d2136c22f87d722d202fa34bc1370272255c16f852f027a23f42b8831902761c344f385070d2e2104424884f0d2a1ac435986290b7219942bd8985161626424fdc5f70c1203942b88319027a04dc09c813b019e035447d8ae300ea19ec29682d313f625a415686991082212442786950d621acc31485b90cca15ec4c28b0b12c927ee09b813b0272248430f862112be254c04c8be8934304dc09c89a1019627ea586c137027203942b1830b0d7e2c3403a4b21826e04e44b780cb13652c5e2fa8b0c962709ac04480f3144d2c362b883190cca04f409d85eb1617163c2c6802b170a2e043558b7a95c7158c18585f50d7d273e07289cf15c515a60728137027215a2584c2d30d612a662b88319062615ac04b8095045611bc54c4aada18e05724fed0c90e1e1b5a4e7c137027227f24bfc0e5026e04e455689cf019a25fa57fc68d0bfa22ea57ec5eb15f61a042d747818f02213257dc5eb0bb52be61fe83b095ef07842f2481b83c2107440d4af1896e2c22576c6ab0c712ba61e683ae9403196c2cb4229845219d43378a00845308a44f040e5826e04e40728c06959f04e409b813b124212ac25b89610c82259a362d1690dee2b3a08ac5370d8902ee08a841d03c21e3c18180f101ea04148bd81df021602ea08ac1e10229268e0f084b704de0ae45748115822a044c0878303020a45ec4d14ae98572144c20e81e1096e09bc3c785590222043437b81df01da007216bc13713c204e416f82d700ea190c5564ad1a2f6041425a8ad0959b15c409b826b04ce26cc4e586230f212a7e2b88319026e216442686b10c52198c304861f15d119062b8856306320c2c3208a9f0cc5291e09b8139059a0b4c4e986ad8c8601d234dc26b03ba0c0c523810515990c8609b81390196190c03a813d120a10741558571063204b4083866516822ad44ff868d0af61824666869b1092212c34a87eb0d5a0c82321c5710ac60c2c3218a9f16812ba634d89fe95a3106c567c0bf159b03b40444a4783ba291c05f4acb87ee0ec23ecc623133912363c687d909192b0609b813901aa033c33a8968957b04f409b890103c2278a55cc1370272279406689928e1b04dc09c870c934b04f409b8901083a10444f185d113b5249609b81390276249406689309347077c07680ba850f04f409681390276263c4d289a311fe24a44d08287051a1b2413781e1083a2ade51388170bc927f64d180cb13f92ad6065851313fd24d609b8139027624d40658928880b1b2c13784b7080a195a08ec0a504c21cec08e4ab1826e04e433d866f0ad1279e09b81390cda1c3638689e694ff120c58e4a73951e1ea41a5409b81360cda3d6ca7f14e5146e28d87ac95571b8c21d4aa386560c946b24aa18e56036a13cc32706c22bda063c279098a031a54fc5f70d7d01360268922953b09ec311866688d300cc000446788ce11a41524a91878e0eba547c1410001) (ReplayFast.packedGroup 6 0x4144c7813712c60b4409d892901ca18a404b89cf094a0294053810f1306267c358864b00e9025e03e81390042263c09b896305a204b407780f106060a9c04b40f18272039409b86c716961a0403a40ef827604e4010892904ce025e05d897c80fb021409c8021131e039409b896305a204f447f80970a9603bc078807501e6021c38180fd109e01f207ec09701de04e4010898f0ad20ab4364813712c60b4409d89290ae20c640968705020a244c181869904de182433189ce81e703c434681370272039404b80ef0042258c09e88ff0ac615d402c810b00ba30044cd80f30026102a079c021027204dc4b1813d11fe01744cd805b12f203940788075012e03bc042898f0b72175408a85bd134103c609c81370042258c09e88ff0ac60c2c079899b01e2016c4bc85d7117617f436040f1804204e42b48097026e152c4c782ad0d9202144b182d1027624a409e88ff025a03c2079c139004215a404b81370a96263c15686c9010a258c168813b125204f447f812d00ba03c608e89830c86273c13786eb22e2021a077c569026e04e4010898f01ca158c18586690cde1a4403a86bf0bea319204bc1390042263c2b482ad0d92021409b896305a204ec494813d11fe039409680970cde01d4041899b00ba14d408e8af11306190c4e740838cd2158c1858137027203942b48021131e19bc03a86bf0d8216e4041863b050d025e09c8021131e0ab43648085026e258c168813b125203942b88319025a1a74420884b109a213c513826104de099c4c189cf12fa190c03a85370d621fac31484b10fb2198a042c1390042263c09b896305a204ec494813d11fe03942b8812d0aae154c20b841d082219544d0899b0b56169c2b4897501061a744268a2704d60984137896f1306273c2c78906810703942b1813702720c2c334866f00af01d42e886c080430394429813d026e025c49a80cb120a225407780f100420bd414682cf148e273c25b80570ad22ad406288471092213437c9171017e1b1405e80ed082211ec041405781ca025c49a80cb01de03c40108a47139e12dc09b813905a601d416789bd059a274c09e89050556158c096857500ae268420e80f30ca616b44f780430a2203f440a81050f861fac04283bd07c201641c689f10bae102207ec13d026e241420e831d061617a457b857f0b7226cc07ac161038903ce20e804103421d7c082808880af04dc09e89050272169c2d489ef00ae010c5c940f1827a04dc07280970196241409c86cd0d9226844ff85a70b5227bc02b8043168d03be09e813701ca025c06589050ac60c2c0e981e1137a26840ff813d026e039404b80cb120a07844d0813903b2194c2d485690d1a08a46394021826e039404b80cb055624d40968139062615ac010854d0aa212ac25884b7096a27e44fa89cf13d619045668075144e2a7c3348ab10c3e1a9a010c13701ca025c065893502720084130826f04ce274c4e789cb0c8601d405d8569156a1a3455880c51096210442780ef0a6627e43228b0d06422682077c13d026e039404b80cb120a04b43f5841d0d6226843148b0c817715c4189856b020e18842fe86a6804304f409b80e5012e032c48282ab126a04b43758a270f0e0c0c3ae87c10d2a2134884917b15a202ec34d80ef00421e3c07880be8043039404b80cb026e26cc4f5813d120a0aac2ba831d0a9603cc2f289a10b2217cc01085690d3a08a42e885d30b3e27c2010c13d026e039404b80cb120a0aac49a81390b52169c32989ef0082068c0108a2d077d03ce02c813701ca025c0658563027215d418585b907ce27c4205835113f214cc0ef807481df04b404b82ab0f0e02ec513884d0dd61a548b8813d026e039406589050ac604e418580f5010a152c02080430ca619542d685ab0ad2268434e8af70cd208a42dc86c0817704f409b80e5012e032c48282ab0272105c20e8655134216ac32980410eed025e0728319027a04dc09681390aea0c74185813b13c2251448b80ef01fa025c15889cf0d9612dc07985f715c601d416f853701762b8416b857b0be616e417f8ad50faa29642fa81d300b617ec375811d0eca25fc0de815904a50bfe09680e5026e278409e89170276251415889cf0d9612dc04b80ef027203cc2fb8ae300ea0b7c05d8ae10a6e03f4208805d01ea076451f85a90ad2144c3f5884b0d3d03d6375878f22e203d404240f38276251415889cf096e1b2c04b80ef027a245c09b89e101ca04b40798ae103c2107405d8111021a1292079c13713c203942b18139061603cc16f82db00ea29640ffc5d303bf1b042fe86c281e704ec4a282b1139e12dc365809701fa03bc09e8917025a04e42ba831d05ae15ec2f980f3144e077c4268a3f00822e6c02b85a70ad2144c34f40f38276251415889cf096e1b2c07e80ef027a245c09b89e101ca04b409c81d903a628fc52c80f30b56174c2b48ad300ea144c34f84170a6e07fa16bc6cb0ffe196457288370b52289c0ec8a3e8563025c07e80ef027a245c09d80e50ae20c6409682d705622d24333857b01862b843f0858d00562df2158c0e505ae025c07e80ef027a245c09d8945026e278409681390bee2b8c03a86c705622b840f080bb144e1544258884d15b21a7c30f8ae4856304dc09c80e50bee2b8c58b8074812f03f4077813d122e04ec4a2813713c2)) (q (ReplayFast.packedGroup 6 0x28c12a849f061903be189856b0cd21a9c4f340bb826e04f4480812d0af6164407740978836025a041c021026e04e44ab8509027a240402380e5124a09bc25b86cb025a020c05d857b017e03be3eb89e2817f158c18585eb03bd02ee09b813912ae04f4480812d0aea0c7405d89e30be6269404b40bb825a02e620e80978d8a1562041c13701ca008449280470ac60c2c2a7852b0a52276c4ef8083016a278c04b81370272255c09e890104de12dc2dc8af70d8a205a05ac575063a17442f94083826e14a44ef854f0ac60c2c2bd80830bd2278c2f580978c8e1b0a041c13709aa04e44ab8509062615ac406891300fb031438686810d4d011e01080e50ae20c6409e8137025a04e409d8047019a142406789011262279404180970f22199c3f089d70af601f44f18abd096a1b344c2881515a21fac130852d0d5a25fa04bc0830042039402380cd026e033c4f28509027215d418e86090bee2b8c22f80750e1a14b44f382b90d3e2104427809705ee2af4359858f0b7217ca04bc609008e039401080cf019a04dc4f2845f0e1a0ae4284869f10921a54420884f027217dc571807513ce14b4041813d120215c418c809705ea1ac431486650af6163c03e85e913c5025e304804701ca008406780cd026e279422f870d0572142434f884b010604dc09d8931027a24042b8831915a2275c2c98932810700840728047019a04dc06789e5027624c42848139135e020c30485f715c6117c03a870d13ce0ae434f88470df211b44ee8623138a02545f4408381ca008402380cf027604dc066813d120207744f28571063204e4331866700fa020c04480410086194c4ec85ad0e1a18ec31f863d0bfa08a418680b51801020e09b813d12020c642b8866700fa15ec09d893103ba15ac38381050df21ebc40a846d0bd227744f1858d13ae12d455d407d883a106c4f1858d13ad011e01080e50ae20c6409e8139012e1a5c333807d008e249447e80b90106107420d89910b1a261a041c13d027223f44b681dd0106021a05cc13d027223f44b681dd04d604dc4ab83190ae2199c2bd812d06260164085805b00ba04444bb898b0176264436689850186205440b917b0eb202e40bd8145043208c44bd40bb8ac615d418e830b0bd6072c00a840a810704f409c88fd12da077409b89570a5e0c642b886670af604b42b5813b0e0e041437b87af102a17a44c8858d0056261c5a284b506ce1564196850308ea2632023c3190ae2008434b86670af6020c31480e5027a04dc09c83130276035447d89210176253413581dd008e25942c685eb005625645bd8b7d096a106c077875702f605e40a280f1010e1c1c37c80bf043a08c44a940f182b204dc09c831d061601640dc81cb12a103be09c813d026e23ec20d813b124212d42b18575020a1e0c043836500b20d141f2840b12b9011e09b813b0272039401080d5124204f447d81dd04d621d406b8853025a1b3420e89851016205440b884f020a1d64044817b21e642b438886fd008e2b3c03a867b1611011e8bd826b0fd602fc28285032192051c023407d81ca008404b83190ae21a5c333857b00fa1e440778853027a04dc0968139124a23f443b89571322261c069852f0d9a10744c284b5102a1e0c3f583670a0a140c87340ef863215c401086970cce15ec0728853027a04dc09681390276035c06a88fb10ea24844b289590d9a10744c284b5102a1a543c1836700021e7405d87e30a0a2d0a05dc02101ca04dc09c852d0a5201d43208960812f04dc09c8ab901aa259a041c0210ae20c6434b866280fb00842b88319027201f44c986970fc101f601080e50ae20c6409b813901aa259c4fd87e0804303942b88319027a04e4010898f11fe01f40ee81e112de268404189cf0fc2163c4994083804201f40728139131e04f447f81e113422c2c2b481d912e616ac4cc850f082e07744b781d312f20bf4180813712c604ec494812d061612dc04180bd0146029408789830fd61f7c42582b3040225f2041c02100fa2c2c2b48139027a23fc0ec897301ca263c0f089a10b562664287841705f60c0409b8963025a1c8437c89130f1a1a7429a808313350216085811322ea02f203ec137027200844b1813b1252263c072807d012e042c07782f9054e25f405d89cf096e02f409c802100fa025c02c813712c604f447f805b12f201744cd80fd131e03bc153897d0176273c07282a912e616a44d0807501e2044c04282d10e3e1c94427869501e617a42bf8b2081df04dc09c80e5004201f404b805912c604f447f805b12f201744cd80fd00ea1b1c07881130216263c168813b125215c418c812d020e273c0778785056e213c37c86b1017a18a425886630c3e2672083c4b704de1c8a07ec31d0616175c0e440f382720c7418586b10d6618b42dc898302c2072a078c139004204dc4b180e500fa263c068887d10a60c4c2b580f0812f01f409c8021131e039409b896301a221f442983130ad6025c078c6690d4e2b8c03a86790dd1025e03e8085027200844c7813712c60b4409e88ff0ae20c640968087020a025c07889cf0cc603bc08385f712fa2d2c153830281e304e409e802111fe02140438105131e04dc4b182d1027624a418c812d06161b2c13784a50606028c05282a7130625f41008254812f04e409e802111fe02140438703109e) (ReplayFast.packedGroup 6 0x1142a5854f0a5625740238969055a1a74424869503be04e409e813711f616e42e88af712c9011e09b813901ca015c03a8681062615ac023405b862615ac3348ac1008f2b8c3534045826e04e4072805700ea011c010801d019e04ec06a8921096e04f447d86cb0ac604b4185807105e60b3c4a88087008a25a434e884b0fd61074208896512ba174c57f86c0808b011c36580e50042007406780d5026e04ec09c8921096e01c4179805700ea0b344aa82cf12a2021c042876105ee04f447d812d063a0c2c02d87e30d2a020c4ad80450ca616a44b2881b012e01f2022c0450341020e02d81370272169c0418964810f04dc09c83130ad6141c281896912be1a0430d86a6810704e409e813711f60c7418580970bca01f64a685b901e901c609b813901ca015c03a804700420074067813b01aa248425b813d11f61b2c2b1830b00e2205c03e86530552076404285530a0e14144b4895b0b4e259404185e4810b213409b812d0272156434e805b12d101f609c813d026e23ec096807d0ab2105c20e895b0b56259203ec13702720212038c04701ca008400e80cf026e04ec09c80d5124209bc09e88fb0d9604b403e865300e20216283850512d216b44ad407181ca04e409b8021003a035409680470d96033c09e88fb02762484137807d0ca6015c03a84b70ac60c2c03889690b52259440d80838b721a04360407d855207645134071808e0394010801d019e04dc09d813901aa248413784b7027a23ec365812d055a1a74513884b03c207643f589650ca6105c2d5895a80af011c0728021003a033c09b813b02720354490826f096e04f447d86cb025a19ec29682d300ae25a428382ad0d3a212c42687eb144e105c20e81d912b625942d5865280af007416980210a5a19ec02380e5019e04dc09d813901aa2484137813d11f61b2c2b8812d0aea015c282850312b6257c2d385ad12ca194c0f082a90186289c2bd857d10b2256435986b1067216fc315838112ba0d444b0405781ca008400e80cf01aa016c169852d0cf6011c09b813b0272248425b887501ae1b2c429812d00ae256437d884f0fb61acc35886290c562584038843309be168c3744071826e04e443a88530ae2158c24d835112ba1714374405b827204f409b88fb082e10744ad85a712c9015e00e82d3004214b433d804701ca033c09b813b02720354490826f096e04f447d86cb0ae2158c18c812d0616106c37d8559109e45a435880bd0c5218b431580a312aa258424f860704a9007601081370272039400e85f700ae033457180750a5a04f44808509008e249425b86cb025a016c3df84dd09b217e465d405b8042039402b80cd026e04e400e85f715c601d4296813d12021424023892504de12dc36589d900b616ac32982b500821cdc04a89c500e218744ee405b826e04f4480812d13c62af405c4057826e04e4072801d0bee2b8c03a802112ae14bc09e88fd0c12011c492826f096e1b2c096805700b6264403e82fb03b225c42d585a913122c8c386407d827204b4492813d11fa04dc4ab852f00b6264416f8083082e01f440c898880b7078420e808280af039400e85f700421344639401d81ca0084042801d019a04e428289890a06263409e88fd00ae264420e81e110ee034c023892504de12dc4298137010e0164085805b00ba02f44bb898b0e4a03f434a80750bca16ec3744087827a04e447e841d03c215c42b58087020a20544c2857d08ea0ce44c34085827a04e401080e5003a033447e8057132210740f0852f008e249413784b70d9604b40414057827a04e401080e5003a033447e852f008e249413784b70d96158c09b812d061602ec02b896d010a15643f586f7109602fc4b881d9011226242d380b50e1a25d4334866d0f1e01d416d86c10ba625da05fc0bb02720c6418985a90e1a0acc8b5897a811304f409c88fd03b2011404440b5817604e42d585a712ea1a7438640858042039400e80cd0272015c4b6813d11fa011c492826f0d9604dc20b8411083626244c589870b5616444b880b503b201d416f80ef00f9015e0728021019a02ec09e813911fa14bc023892504de12dc3658563026e04b41858085082e10444c4898b0b4e1c3405f86690cda015a05fc0cd027204f447e812d124a14bc05d8085082e26242d3870d0b5625d40ee807d0d3a043442386f9017902ee09c85070a0a1c342d38988810b0774041c0850ab21bdc043407d827a04e447e812d0aa6105c4c485ab0b4e25d43868a27109a1a7200ec04701ca0084492826f0ae204f409b81390ad624044ab807d00ea00740778417083a27644f185ab0b4e194c34682b500822e8403883d308ea277203ec137010626bc023802101ca158c185807d134a077a03ec925026e04f448081dd0272255c284826f096e1b2c09683130ad61b14426855909aa01f204bc57f1309020e09b813d1202039409c8575063a020c55e81d903a6194c4dd85ab13b2105c00e80bf0ba617ca041c021026e04e44ab8509027a240402380e5124a09bc25b86cb025a020c03a852d012e275c05d80ef003a105c20e841113b2278c4ed85ab0b4e1f54329870d13760ad434e82dd178900760728021026e04e403a80ef0a5a255c2848047124a12dc36585710ac60c6409683130ad60c2c09d87eb1096031438686a70bfa18143018a99003a))) (q (q (ReplayFast.packedGroup 6 0x401c2d2901a8a3314642d7480b88a61cce0a18732900b40442d0900a8fff0ebc00e83cb05491b960a186e481eb050c19280f521e6047406fc72b2166037a3f4c5a30b423d5a3f0c1071c5508a622982288fbf083c22a81fe8fb7114c3fb4253861615ac189829f04a51f662d08eee8faf1f5c2d285a11e051f5e78485a31e1d1d6e120875a86ab0d5431046cb8d962c423dfc03302161efc87947d5a05217dc812477f89c61dfc14947cf89b60a3c37bc03302161bdc87942f59606121c17a47c38f961f4c848876f02ba091c5c1478f96222c0c03080008897113c225878e8353223c46380d50196236c0d488788f7f1c6405947aba1822094576479788a61bc23c9c48709622eda3c8c0351c2111ce22a84728f07253c6c94473842611ca3c0c6d302b91d7e0a190d70ebd1dde01a8e208ebf08f40bb824702b918760a0861c8ebb00dc367475b9d9208f4790475786b609423a5c28f1f1d1d2611e90a68e8f1d9c39bc7e715ad1cce19285588e5f1fa42c44725864a05048734723847a2a9a1f0c7690eda1d9c848879b0fce0f840ae46e5847a1b92390c21302ed1c7e22e8ea283d7087422e83b703d510062d186f487e710041f982a48e1b13d457445358a6a0cda383c13f0d9d1c162d185788e0713d41d74701805e364237ec74f02b91bee19290e681bf037c05581fc8def1cb406f447394b60cdc3ce87150ede11ca378c48704821bbe51b89f685cf0b9c0e146e38216446c21d46df866e071421d46dd847a433a36cc28f20091b2e069843c8d8b090457646ad905e1ab2361c45708751abe24286ae8737121419385790f4e1f442a8843d07361ba2360c6cd0d96161a359c39908791ac62f481fc8d5b1214418447b864e0f7c23d469f88a60582010c02122fa02f234dc78105251a66229846a8d2f0c9c601469586c240220f5c1eb21911a46229845d1d111a262ea81710e8e42f4310468188a626da33dc02f027e08744fe466f805e000229bc143064e14da2ebc4550bad19b6295859f0f3e13348558251075d199e873800107661f4c5a783ae8ccb115c4db46578422083c747465588ae4322329c02f0dcd192e16f8647a18e1752322c6ff00d1190e397876c8c831db40fd463f891609043da45b78b6e188231ec74f2115188e27a83b08c43083c0a5461f8b6e052a30ec0330dd116a61d985a88c370d843d4879d06961c9c59f4227864e089a305c17102950c36241830c86430f5c19045d582e21752186cb830ed20c343b645e996021da2045c32708d1013e045804e8bcb09441d645d788a63aca2eac23d02b917163d487d30601167e242859f0a5517060b882048b7f1f2c50787170b7b034405945bb8482459a2d4c3d71659167e875843c81e3115410780f08b27083c0bb438781e60e1a2c7ca6b040916363a282048ae70ecc58f456988a6156626c8037155507ae0f583368aaf05c46a0455589b616843fb455388aa3a122a8c485069d153e22984551d4d0c8624283208a9b121436e89b68a97114c22a8e8e8a830f5c17d45378dc626da29acb5f0f2d14ce22a83610a5b0cd44a1852b890a0d32186d0990619149602780530a4a4512287c0371c0514260b88cee8a03390c2298e3c89ff1c0430944df9c2e114c70a44d584f6199a268c5a31399126e15a8e1e85830b0c160849b06220b0c1608091009d12fe0b5814a896b2e0c258d0d1087112be8ac89f689571ea41a644a59c72114c71b449b80aa10ac027447587622a242a04473a11202a404f44718f3a0cd2236ca951386029c49e445f8a7e049220ec41d1392029449f441d815602a4497441785d604aa208c79d066d0d561aa8740880b038427e43e78fde184a1f0c3350b06184a1dfc27f0ccd0e9e2418160872b15e437a879b0b820cdc1ca8a38870f1d0c0a5407980f206821b2c5150a3a0eba0f0c0131be506560f081951c91078622981e086a308445c14331984a2ba41eb8321899a432a186c7d106030d3c17fc3d705fb2bbc1d842fb98220cd217cc33512860d32044c36101110bde0048cea85eb1d2421c42f38f7a0e9216fc2110ae50b5e239856508e10b1e108814a85630ac430a42b781de1bd215ac5a51c550ace1c9839715550ac63f78740851b135c2d287f6850f3874137c00919cd09860b883610dbd096e14784db141d094e27d801c845308440ffc28f09b60cc20f0c45d1bd5076625f835883a70eb41d883b3099a20aa0e2c4cd07660eba0dec0eb0eb5068e1ad8146832b114c22a8dec8327114c21c87cb0f92426485583370e4e0d3a0bcc03504b505de0a1838682c30cac5634147864a1b62096c135103504760a187ce822f00d45404115827e42ea089c13502ed043e0998116821b04cc2024107828611a2046c007011904161b488d281fb25241d640f5864a42b2079c13f0dcd03c6192890c80fb107c03e40ef864e2a3a072c3c714a1033e19389f2804312dc01040cd832a0c5c0c940c586f6299a061c037074d02fe28980c4809b0b1c02640bb85de29e205cc2ef142102d62638790812f0b94344409587660eb2044c453010f2db42418aae810b0f1c37740838bd6165a03ec421067d01d61f281b9105901c6280855b09fd016e22b87f680af122c1a64047900a1d2a022c5190d4d00861378656803b158c09b813906160394010801d019e035402b807500b6) (ReplayFast.packedGroup 6 0x62c1ba859a81eb08f40fc40d581aa0c9407a85e9046e355a06bc0071a99035606b80d5000e060c2fe823b0bea355211dc45312a23562114c3d70755035607a857b0bfa08dc2fa8d331aaa08a406a4237800e035a06ac11d090a114c34085370fa63e3c1088c7118ea035206bc0d701ea047419285e91f7d047619280d281af17d425240d58e3a1d143b7814b029a16f40fd81d7046e08ec141878881a7121411e80d50b7e035c06986b081ab08f4242814321e6047406a86e4894b03d424284a50f9e114c34085370f961f4c3c98d3a8f9f202c19287cf1f79202e19281430d5a121440584530d0214dc3e587d30f2634fa405c32502861ab46bb47cf890a050c11e85c50e3a1dbc2de8000894b129407a47938e2e1dbc11e85bc894b129424284530d0214dc3e587d300661c5c3b785bd047a000c70845bd8b7a07f2252c485064a3ef40018143047a1efc71340f5894a005407a456982860c948158569201d1cce0a187ce81eb0c940a180f5090e09043df84a50d97003470e40f581ea400a252c4a501ea0c9439987930bee0344243824104b63f02068c48702861b2c42c876d176e034406b87170f9610f23c9c3250f261f862fb902e8f27050c26d828f0dee003c7144733894a03d480184870482096c2fb9004894b1f84252845301ea15ec19287330f2624fc243824114c63a1a3c9c45302860c94405848704821e4c21c88450f7e1f2c1d9871713aa0344708493f828624fa405cfbf047a0434748455588a615523f0c4a508a603d41929003090e1e4c21c87cb1f661c5c068cb1101a22162252c0f520020c948158143090e09043df800f1c4d03d62fe84a5101617d419287e101ea115475c40f589b200dc14780f48e47050c39147e182861562371c18b02a91b7e0048d4c894b17f425245e58fa61e7436f455585be1db426fc79b0fa21b7a252c4a509be40442fa90050aaa114c8164555801e050c192850112a61f4a280c3f7087613341d844a589be12942fa85e50a0225542aa800d1c3d1406147814308661b8c2298fcd047a07f43b6800f0a0200cc51246e3851e28242aa87d30ede07f411e800f1c2519be14783250cde114c7e686e50066003c721466f801e19ba2f2d06508a607fc1098ea0894b17d42528015001e1b8c22985e5047a3ef22f2c3f7051e096c0fe84770eda0d643cd835b0bc91b8e1478a0903fe15543e9876f03fa08f470b82131bc519be1478a090aaa1f4c3b781fd047a38241148e16894b0a3c26d84330cde003437187e109491b8e0ff85551c72084c6f3466f8cde1b8a4acc325005e1b92337c54f051e050c50481ff0fa608243b78a2103fa08f43378daa8dc70a3c371823d03fa1db43e8854f1411255622a84531d591b8e7b982291f95137e26f902909be1b8c00a8ffe8dc71b8c22985f520491b8e1478a090fa61dbc0fe823d1f75155614784db00661b8a26fc55508aa3a4c2aa84df002a137c14784db08a6050c192800d0dee17d471c44df864a0a3c2d08a0709b617d422984331f96003c26f87e1806603d22aac9550aaa40441929005001e1f843e9879d14ae255e0e2833692ab3a4c2aac1430aa9254e2348e2a92a32dd40ff44d1864a13422e5c5cb0ca5253635085b49293120c49e883a928b17ac2ca45418a8220ea49fc559201d24f61eb8632926b1e943d490b312631bb45b8448189061202329d09921220d2c329815a925f0ec434285d892531f4c3ce84530dbd0e662428399073a0e7c407439982861d441cc811c872b0c941ca40d58e320354059466d86c219b22f4c485048221642df80d701a617a45db45bf890a16fc21e44b18bfa400a240c48108721f2c3e990910ede12c45c147818ef20a4a3b3c36102e22852389c63706b61b26327859a8a2308f4593409d82620272258c20903ee1e0204ec1330139120624184b1218511ce2f5818b0b3106960aa815702fe0692056c12f026602b21f0c21307c22a4a086c4550426298c2398a9309021db43b387130f361f9c050809f066a184c2888413021919fe36386c90cfd1e3e38e86ed0f1d19de243843d0cfa19dc8b381fc924b120c21c4917899a2ba2190cae906423092489ce4f0b46391a486c32f068e0e82483c03709b204723efc7df1cfd24167c68a211b7d19be192866e92030ff441d447181de11c247fd0050b4a3fe247ed0050b423ffa47dc4870f551b2e36586e68fd31fa42d28f6691b7169484248d38b461694824443789b210da463c0311b4107be0f780909177050476948958b463ba2447c5a31fc121e62d28eee8e7717ac2cc465382d62f6a106c3250ca507e651089a9023708240b581f8816f08f40a1848708721f2c3e98717212220843b78001162202c4581815d0c722e0c5db812f05a202dc03081d10d8e046c106873a8d97121c38d87d10d9521de2d28e9290b3121c120814321e6047438c90b3016603545db484f8482121c52e47ab8b421eaa2e5c5e30b950d8e0a183250a1a1b948738147023a05cc0ba828905060d8c225c48108951f363e680dc9077115441d83ac909b11541fc89d510770ec41d984cd1075212e71585f71c4d212611f90ce908f42748674841805a367a41dc83b14ad20c60d987288f8708f43e1482f8fa2012a416c4f90039206e7e085a11f7520662d08d58902f406c2d09014902b00dc0198e3c901b)) (q (ReplayFast.packedGroup 6 0x20da06dc4d901b5105638586fc877b00145f641dd8586247a0edc003175500fe1938171027e0d8459687b906960bec3cf90990a1642f40a582af03ba00fc0ed83970fe5076e20a81db077a1f143b081a08c8f0cac373446d9042424484c8483047e2b745b6441d883a11b228ac5150a7a0a922f4ca7d08750bf617e85e909b2136c82d45e9a0be137482c42fd9e963d1c26b8f4485a70d9417e42ab8ea618ac31788be8227222c44c8873110a218c42d82d30d8e0aac08945bd87ae1cd2228c2a708a114de290914488a309943c2444d88a211343f5452f90d622dc05288908a03197442a44df898e197a264c3ff151912f625d84bd128911d62d985af089f0b241f0c51f0d4d0bf625c847485b7145425c853905490a261478fc084770d0419f84b91221087e1b08a7682eb3fc40dc8fb082bf05040168846828706e47f040b7805a386203ac0750cda0c9405b85bd012902de03a80950286057c08d823d016e400422983e11d0902de2fa80b72005057e11e83f707620eb426683b309921d3c3b68b26828702540a1815f02e70a0c70e415f805a14da0a1c23d001e00240af86ed0bca11540a1415fa116339c0dc8d52828703d40a18d96812b0c9403a823d02820254391800121e61b9428685bf054e1c640b8817302ea0b3c0568c190f0e17943b8845308aa087a04ac075012a057c11d8f8082bf01d41fb83b1075a13341d9800909921d3c2ea8d32812b01d404a864b08a6074c2f28647021b0fe47c04095864a01d40a080951f0240042ea90910fe617dc47e4095864a01d408d8141012a003c0af86f5021a3c5c70585e902f50436192814100ea1bd42d0810c82bf1bb42ea8646821b1a2474785f71d25025603a8f890d123a3203ac075012a12142e286ed0ede144206ac07b01d1025608d80d5012a043408d80d502be02561fb809500ea0fdc14484870f860bf2144c3f705110b461fe81d2812b114c28087c92156025419b4289907609ae74785f51d21035608d80d502be043605b823d021a3a120afc289016f02dc74240d5801e08f406a845302be09ac86784df0e9d09ae08d826b016e3792135c23d021a37920afc0d508a60c940a08e2502be121c3c7883482bf08f40868e8c81ab01d40a2823d02360c940a0838d04d60b4486781b90e9e1d34848815f0b7e1c6c3e890b30fe600b484485a104120a9c06a848705b6241206ac0d5089e10e216dc5f50bfa40b2168ce270bea212c47d8e2884d708f40a08e25204a17d481387d50f1e1f4c33b86f4816f0c9405b417b805a369a06ac0b3087a0b44297877e816f115405b407582b203540bd8485064a01d42dc86eb0b8a08f40a0871d0dda1dbc00080b1016602b4845815d211209ac16d806103a2082c0dd8763175e1e12375c07507fa20ec365c00319f505ee242823d0b8a1c74376876f016202cc056908b02ba42240fe826b05b607441538c190dd61d540bd46478dda191a03ac3250d9601d4242823d0282171438e86ed000202cc84580611c4901d6242823d00ea17143b78705a112083c6f246cb890a08f400185c50ede42241078cfa88030ca420046b186521c12356c3270dcd04b6366812c83bb0c9c539411383ba044a337c38d0fd1199e0a08a388a1f00d428745e98b421c347c744c98f361f4419985e90879076626481d88bd311dc1ad835881ab03542cfcfb30ad3002469d40d581aa15567c0811d801234ca06ac0d50239154e41d8cfa81ab00242aa80d5090e14ce6aa83b58bea355a06ac009047a035422a8cfa823b155408e84870513400c2fa90008507000c6a5426786e2116a11bc0091aa5050e0168de4823b08f42a980d4821f083c74240d58bca27a4422871d0ede104c058908904ce083c08740d181a2046c08e811b01a203540a183250d5a402208ec3610a66167c26c8e8682370344336811b01aa001c6a8411b81a219b406a80d1023a3ee206fc1570236054a068c237050600541928289006e0ed43588289076a0c9406f828f01a21f842b443b5864a037c14783b50bfa3f022acc00f1c210ed619280df051e00dc06a81430db642441da85d50bfa17a21dac5fd20450a2619282891f6a0344807428985123ed406a9009047a0ed4225c5f720190ed622983e11d0d0a267da9011051e25646da85f501ea19ba141c0d5064a0a0c14480df051e3ff480190050f2e0d8e2fb900085070c9414187330bfa4012141c6cb05050a2611b8ff8850708dc06a8143064a3fe401b84d901be0a241418fb31ffa311c62187230a1a0d8c2ac890704ca05cc1da844a8b7f050c3a440df89b200dc0a18907215a037c8794237846e00542df86670d0300cc70e46678aa6050c19286668b7f003411bc2370b7e1a0400784a5064a1ac642c8fbe8d033ecc2dfc237064a034480180091aad08de11b85bf064a17f40078e110e663f02323ce0b0dba3e2211bc5fd064a08dc2df85e90066191c1fb83b1075a003c26683b3129e17d47134647864a003c7158e25051e282a2f4c6e50e461434123874a8b7f3ecc11b83251f0216f401785368b7b1c8c123850c8a6f03d46d942378bfa08da252c0331c2108ee3448e84846f0354192823704763f0419280d50fbe08ee11d902302e21434019800f1c5508ee11e828f0e6607f43b4800f21221754711423781aa40141478fb3047a07f43238ffc83f3) (q (ReplayFast.packedGroup 6 0x17f40c341a38bf217dc2fd81878ae2158c09b8139062615d42b5830b053a1ffc0a7c0e109f5008e00c832d01760c4c18e85ab0b5a06c419283b314de061c59b8571063204f409d80230056053c0c589330c4d008e0048571062615d40118381143605520c3c0bb14de0ecc00c831d062606c45e981a300320c9409e813b005600240c590e7000211743ce8c9d167e32fa0b3c0190dcd050600c86fa827f28a45bb40bb81760f3462640bb865a15d42b5838d01760f52063c4cd0502007205dc38d0176158c09b8139062615ac18580c70202180c14e84048203158c09b81390ad613e427b868b01c1031e2b88563026e0c4c2ba830b003a040414d40bb8ae2158c09b83130aea15ac18586050c0e13dc00e8101054102d600c879d0f321e6c3b787ef0af207ec33986148033050409f896b00323dbc05d80b5044209cc0aa40b58176050409f80191ede25ac2fd8601040202d40b386e3018d02d600c814112d618047df80bb040217ec09f8f6f02aa055c0f4818705c202d41274187817625ac1008141003218047df85fb0e9210cc1a0833f0a3a11bc4a582490b3d059e0a080191f723efc3308186818f00640a08d3a8177050400c87970e9202ec32780c71f661c6c7de84570352059c40e87d10cca1e1a0d4c0bb028204fc00c8f6f035225ac30087490f2e00640a0871b1f7a115c0638fb301763efc3318af30906130c46c40c78176050409f80191ede1e5c3a4896b018e112422a84571f623ef41a0822514d2055c1b7836d04fe07a40cb40c78176050409f80191ede1d24219896b03f217ec11182d7040e18041108af3018d088e0a0813f00323dbc3a484331296088c089c34102260cfa111c94b016a0db426a815483f307e405d8141027e00647b7896b0bf6180410180c709862ccc0aa40c7803205047df8749018e23620fcc0bb0c9e050409f80191ede1d244b5847708721f243f381670bf6180457981a984fe05520b3c141027e00647b7896b041208943098fbc817725ac3008141003202ec7df81671a76050400c813f1ede1c6c0c381f91f71061e3cb8749028200647d8845508663ef416b865111b9059e3cb8749028200647d884551f7e04fc7b7843312d63ecc24184390f9642641a68d3b06c23ee4371822505ae001425088d88177050409f80191ede25ac05d8221030e34ea063c487044502ee0a0813f00323dbc7df87970e9225ac05d8209044a3ef422b80c71f66120c53f87cb0f9242643f3834d15ae0d6c7dc87590b35031e3a48797003205044b5813f1ede02ec1128fbd08ae08247df80c708ee06a421c836d0f921cdc7dc40c78e921e5c00c814112d604fc7b780bb044a3ef422b8fbf10a60aac063836b06d20db47dc86510c0a080c46e8fc102ce232c28a88ed0cea23a2063c00900320d040638013001e22ec05c824c8177050409f80191ede3efc3a4843312d605540ab81e9057a17ec30282e106820cfc0d4851d055611bc05d8013098a093445d42e186de0db40cb41a98e9210cc1a081a9067d0af60a080191f7e093e7d982498e92120c0a0813f00323dbc0ab8797086625ac2fd8fbd14fe1f2c84c834d06b60d0419f851d0b5a11bc25c860c8447004c45d401992d617ec00c41bf898a030200cc13f00321d4a0d4c4b902271474237401982261e5c3a4896b049600640d48457000e35520d4c007002223744b58601049222d43a484331aae18bc3b84019803205540d4896a803325ac00c81a983061804330401992d6088c08982490f2e1d242198853049e19845798663000e242c2b2856d0aba132c0b48019002a004400682e1037e0bac302878b081626a41d680f71aaa355c27b80e708ae09340d48ebc849f18044b5411392d6092c08984c30c02198a125c17f04420552089c24912d6092c08984c10972131442a80150c02001c00887491aae0aac177824d1dd63b843a58ee6849b1d24243852e8227092c126874908660b5c237855b0ace147449d85210dd6005400382490e9210cc4b580c70712060c2cb8169002200340f982e105da0bac30080e9093e044c1558762849b1d2421982d702aa060c0c0824d0aca159c28e911f067d09363a4843302aa06044b5846f097218044b582491aae0aac1728206849709244b5885304960af4103424b849225ac4298223054605f40a9801902d109263a4896b04660934127824b1dda1c6c1248eeb1dce1bbc24180151dc1092e4b585fb12d6093c3a4824b090e12143aac0152005092e003824912d6093c1198d551aae1bbc6a842498eaa09240c1824b0b2d1bbe3cb874908ae1bba124c96b049e093412482330f2e1d2409f864f0f263e3476584870c6e209c3e88439089211546998f7f06822c64515479392d617ec4b5824f049219843318183098e1664125c15512d6092c124885304461e4a3cbc1411cfe001c67d474b89061d2a3c9cb5305451e2e0c1890b0b56286a3b8c8d9002a1282155c2ab0ee10be61b082f88a6b0edc29a478791761dfe0028d3a857b0af40aa4759831634ea3a4c7590e911dc646f88b70c5a23923b1ce291e66042c7764761802a3e023acc60712d51d5609f8753800e34ca3a5c65111bd183647188df0c1a22ba15ec2bd02ad1d266a781410e67001c7db471b8bf625aa37ec34307011bae19f82d68cef17e411544e38f161f74271465d8eb2) (ReplayFast.packedGroup 6 0xd845ec402b827e1a5c00ec13f02360c4c1858041013600ac3018607053e00741d4844506b100ae06580bb028a026c01580410c8e15c418c831d0cc6063c2cd40bb8136010409f811b187e008c27b85710ac602ec323849f06b207a40ab40bb8196046c05d8c3f064a0ecc6108c1f08a61312065c5f70bf6094a015c0cb187e046c05d813f079a0104007832500562d345a88843018d00ae0c2835b008204f409d802b002a06420c2c11b017606a461f40cb808200245ac40418082311204dc0bb187e046c1d987928083046c3b18c07017630fc0118325076613dc2b88563027a04dc09d83a50002093c3ce90910136032c32384a3156609441ad802b02d606140018c6b09161f1c60a8ba7082a042c06380411205094661f82510235032e05d8c0707aa17d42b88763187e0c940b3876d09ee158c18c813702720c2c2518b81091617ec12a8b6904822edc4e880cb13010f561ea8763187e0c9405d811b02ce1db41d9864717022df45ad8b1b0d5e2da43038b7287ab02ec603809b074a0f542ba86478c0217fc35845758aea15c41c18763187e0c94127909100021ea418c813d026e198c42a8b5d17022c0c121848b019e06cc28a83d700fe2d421eac5710ec630fc19284f70ac60c6409b8139061604ec2fa84a316aa2e04076848b018e1a4c5a88981001a096204dc13f02360f345a68c3f064a04fc08d83cd074a059c3a180010f3a046c61f8023064a0ecc18c813d06260c74185813b15662e2c199835b005605ac001814b17122e1c04d80c6874b046c61f8325076600043ce8b3f18b50bce1b081468177301c61f82a10176046a150c02f17250a6e1d285a518e504fe2ba856b02360f543758c3e818f1d8c111872d018d046e61f8325027e1d8c189830b02021c0c15082f3005a191c3cf87ab0536007426687b901da1d8c5eb811b17b91eae302813e8f3f180c09f4647827e04043818c0685e704fc0808703180e04fc08084ef05e62efc0018b7285e7191c3b182f3090a3112179c101075e1334150802f0dd103662428186818f042c06c80c70f7104fe09f8c3f05431bac5c9413f8f3e00ec09f8607189a292c6398c5509ae0bca09fcc3f0ec604dc09c813f0ee2315407184cd149a053c1d683f70f5631120a7cc7318c216842b7413f9492301c61f8325029e1d8c189830b05422eb400e84cd027d1efe24386e88ce732543b88c0a85e719cc61f8c7305e62e4a0a7c14f0f3d1ee60858aa10491053e1408607003a158c09b81390ad6053a3d8c00112511eae24286e88f3f0c4c185829d026e04e4070879e85e731341db85a505e51e7e189830b053a30e400e8a4d099a1d8c18c8313063a0c2c61f8c73180e0c94147813f0dca2eb400691108f2f10ec1a58449163d1e4e1ad81468f1f1d141034697826e04e434b80e28f1700043ce4787826e04e4070477189e213f23b1c4f717dd064618c831d03211d7624285c48eb342f41024751805e059a3a5c45513d11d260198a8e87c70f8c2d184368e6f302c38dcbd901da2e62385c7a5104a27da37dc1670e9d1bde26686e986561ba237ad0d9040518f60b3863c8ddf42640d1469789e213d434b46eb827a04e405d80508dd31a7c21e46e781ba1cac12446db82ce2a9227ec1370272038a1a4c4fd06910d5610783548daf0c9c25546cf878e0cfa358c5fd04a51ab61b683408d3f00043e9469794c2094e2b18252895700042554673864a0ca464442f380020bca332c485091632da330c18302d1189e1a584fd80021ea227bc00516c5040608084f309ee180c31344f38ac60c4c2b5830b09f904062798607020113ce27981008c4f158c189856b0616189a080c1370272040407144f3826e04e4189830b09e6201a27ec2a109fa0072323c00f175913de2b1813702720c4c2b5830b0c0e181427b801d01c60a82313c29b10591836192845d09891056192813d0276051c126835b217a29b40154019803210522f3c0190e15170e00c8646874f00641d344d1803213422d6c0190d3d0e5600c83948b3f00643c7457980321eaa106c01904190ade00c82b68adf00643674565803215ba146c019051914be00c875c88030064200452180321f6a28ac0190f7d13e600c86b0873700641cd4469803211a226ac0190d2d132e00c90a088f7006423d42278032089a045c0190115131600c90e6894300643564279803209e202dc01900b50ace00c82b2880b006437441178032045a1c0c01914f50b9600c87f685c300643d841618032058215ec0190b850aae00c85e684e70064554424f80321b6a126c0190dad092600c90ac84470064879420780321bd2101c0192181080600c87f083f3006484a41b1803215e20d1c0190fe5000600c8000830f00643a8401f8032007a09fc0190ded008e01180bb030e068c0068a5f002a04fc0d4c3b3028d068e1d980bb0ad615d419683d5062604dc09c830b034606a41d4801d01c60a84302829a83530ec4526814683470c4c18e80bb03620c640c38023032e055419685710aea0e2c2b583d5034604fc00981e907620c641898359088a06a411541e9826e04e4189830b075200740718203053506a62b8856306b2180424f4187876602ec2b58575065a0f542d58023034615c40c3835b0706003c52f81478032051a0c3c32d0ad615d41ea85710632165433186010bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb600a801304ad1eae02b87a70d251276681849d19ed142e3638b6a8127142c25687e30f82024a35ac1711aa10c8e5de815086370c8c18d901685b30b6435a47a3967e250c56d42bd80620af22c6c21d15ae05c42c6881e8f43334c1d2c03107490f061e0813e8f3f0d84456474b89be299c32f472786c21d2a373c32b040100ae195802a8d270c9c0d8413987d604e21f7c0e503520fbc39a465d9032354a2b2c49308c604fa28dc69315ad0ef601786e683b7014428d8052826b1334172413387de0eb2098c01f0aca310a00ec4290039007e5b081db003e0274629802d006a00cc5c88c4b180a02be2788ae880d311dc034401f82662d8400f80af189501a62248446803f2d841938135025e007c1eb824f0dfe01a40ed401f813a314c4df8603180a31c400f8607186d007e098812f051e007a099c327026a04bc0998727175504ce0018b60815f0f7c0ed409d826619745f683bd025e159462180af0e321e94295835b0e2e1f2c04e8c3d15be26da32ec00516c1036e098812f01b50a6e2d2829a877b2d842b28c43090a0ef22b2c00916c10fc61ff83f0896716941ef829a872705ac30f409d97a2115404e87110f320cdc1d9809d0e1e1f2438a84550aca10ec1c984cd075e312a04ec455013909a624189a7069e18cc3078bc8833f160c25982690cba067a22dc36108b51e4e1b08b6c885710ac2d94787984a0f340d689ab07fa07cc2d9477184aa0c14115476b8f460d3a255c32706c212aa3b1cee508f6401a189c02d06251d1e2b691268e6f00d425047278c8a093a38dc02f064e1b9a37bc4c70cc51a7e34f84388dd7136421d803706561a7a362c2130e8e2e0a35ec3d315891ac61828311038514ee0678a05176d0afe2a289be81c703a407182bf124501f65748c250a760f34367807d0686130449d813e83cb07940e18307032d1676328859d03450b8e07182e301cd1abe2ee86650bb113e62d2902c881b0f7420684f886971e9c3cd834b0e4e0cca34bc3611ad9184e30986938fce0802348c32b005e088a289c0cf09161e9441286c4824f0bbc09342b9800a04aa07dc513057203ea176c5b903721aac45188c105da1af2339c53b0811199617686be8cb3118c1a146478b5e2a2c2d945bd806e00bc6da4591847e16da262c031098907c60f88591123509a61348658891b10d4294848c85c70b8c09541278a8e049a052c5bd014a24e40558936814b02940538a128b7b26c449580a9135916ee2a288ee8aeb135c15e45718bd617622b5c73515220614367456388c204fa210c35308420e222a8c3ad030a0eba293c3270dde2db227ec5bb176d13de2638421027d13ce69e8d43042234c2251cf051d9a0844779449f9dea3b3c1088f10893b05c467c4467851e356222dc6ef06950e4619481a321320adc1c8834a888b022c714441586c240821f8c3f1027d0fce1e9834287ab133407343a5865210121bbc7ad1f2e3e9422e8e7886933f5c7fb828f1e490c8e3488fed063b115c741431b8a963fca18cce9b04223ae2189c0ed0f710a7607182bf05390c2e84590ff01650b6e2d0831a85a71da43e58a96854b43840e0844912790a8e1508d351a72084c67b42a18542358410e8cfc854308441078d04853f107c1bb833e8537135c170426787be18ca11dc76b069d007600e823a84a700741694251803a0b6a0f4c01d04cd069600e81a483ab00741f941a9803a119a082c01d020903f600e80fc83230074293418f803a116a0c2c01d0645053e00e914a827f0074152413d803a0a8a09dc035000104e61e083ac826f0f1c39a8353067d046e1e3834282030fe439a40cb82a60cfc2d585988137069c0f8815280ff0c9419b8043a1560802011c4d90579007600e8139027a032c08d813f064e059c3b68023026e04e403f828100861e843b18c39176e17f4635407f8f0e008a021c0430136046c09f832700021ef41d9807f099a0a6c626409b80461dc462a811b0ec6121409f86f700fd010e5c9809b0046007427b85710ac604f409b813902021dc424e811b0e6a0f5c09d814f13da258402189028277007419f835b027a04ec0c2814f031e23e20a7c14f0ec5063e09c813b124e010c4a34185864e04fc3b180a70691053e2428c54827f293403f40cb83aa0402063c1670eda2eda03fc4fd0047008c03f84f281771a4c4c0407f8c8e31ac04d8c450ec6301c00e848b029e007409c813d03aa0a82011cc070c8e31ac323809b020202ec3018763003a04e409e81d501960c6409b8313063a0c2c08d86650046061c3a783d700fe06cc0068b03222102ee00e8139027a04040ea80cb01361d8c09b813f0216031c0c280bb0e3621d205dc101003a04e409e81d50196031c05d81858ec60074245814f8b7a061a063c01d027204f408081d50196191c04d8c9f064e031a09fc763003a04e409e810103aa032c323809b176a2f1c193848b0002180c2e28bbe818f2e745e38be701da031a08dc09b1889032e1508c068177026c6058737018e2ed2020c3f70e6900ae37785508047059c2e183271929007609b8139003a00ac3d0811b187e008c189856b008217ec35385b10bd6007409b81390f4230fc0718a4d029d010609b8139003a038c5268041013700245b14041827e00743b880c9187e0c9408d83b3028e13140208455195e0d84339404197c2) (ReplayFast.packedGroup 6 0xc9c194832b08ee125415184971dfe1104192832706524134303903904823a846b58b1920c60e2c2fc9064871712bc54942e7897612e41a082e706250dce1958fec86cb0cac199c3251fd90c4e19283271fd10b9e192832b091e3fb2151d0750926419a0f4c16115ce149a0ecca170f6e2c1a04bc3f70012063c2a98096832b339c0168cd2831f0fdc1d683c7020b00246a4409787ee0ec41fb83ad00820cb400481e90786063c150809709220d641ad8c25076604140078ced0d36336a0c7c55d0a720e2c1ac409787ee0eb40078c250a2e004c0208105032a13ec0c785e101721afc04b83051439063e1fb83ad0542063c2d5800900260054020810503660764689847707ee07a46128009002a01040828325001e35ec6768cdb1a8235f40168243160616fc3a68d5f104a17ec4fb901683b3003c20b83f703b2063c2f781e90082041417381e502a6344c0528d7b0aae3e120c7c19507ee17742ec83ef0cc904160ca83f7001e26fc009818f1596139c22f8015075a041424781d90bfe17e4009860704ae002418985e10bb217bc2d581c30c0e0c1418382a28627181c33286bf0bba0c1418385ab054719dc20e81570545063e1fb8013137e0eb41d981050ada13941ad8c2506663af485583250fbe0932082c3f70762139c1d681950e92063c21484990d5d01061fb804106260d94082819507ee0dcc2af878309321a441d6478387ee109c1d6437389ca0dcc1fb84470756124c24782a08e93139c3dc44e587ee0d6424783b10fc20eb21b9c01309ce139409f83731a1d0106020831386261c961e38fec85430f2c392404180820fdc4df80a3032a003c00a800907620eb427384e508be0f0c2ff813f091e076430382570bf21d242f085d90bde16ac0e18607060a0c1c15047498146181c12b86650d7e177418283070b560a8633b8157083a0a8469b436587ee2f8c1d883ad06ca139c392c3c3027d041609c83b1075a139c2728105027e123c1ac469188521aba189c3f7075906561fb80090c060eb40ca8313078e3592189c19507ee0eb41d986030026188c00783131cb63b0c6fd85f7006618347854313864a06541fb83b1099a180c0048623001e33b46928d010626309466d4195832a1a4422a800907ee188c1d883ad076613340078015184a17dc3a4872500662162392ccd11a3200b4392474999c6216401787828d2306543a483f70c460ec41d684cd0012003c61285f7078e1ec47028e351b1a1a4486c86c28f63347c195803306261efc2fe8dca832b04dc0ca800919fd06561fb86230c060eb41d9800f0f62378461285f71b12065401781408f630fdc311832b184a215400080090bee24a4682474987ee188c009832b075a003c3a48ddf1caa17dc1e380331cba1ec472c4749802600240078ce107ee188c00980091a120fdc31183b1075a0ecc266803310b204dc3a4485988aa05023a4c32b00261d242fb87d30d863bea3a4c013002a3afc58287491da9215601680331b29010e19280430665192622e807e894b192401984a51c32214e71080751be519267918ebd1e5601d478d41e987ee1ca42b885eb07de07a4497866483d30fdc2b883ef07620eb40f4863b12890fbe1fb853d076104f60be817f027903ee1e3861715220d0c49d83ef08dd02fe05f864901f514ae2958ae7136d208e24188228e3f153c38f906a8e17090c245870b15b51e2e192878a89ff087427f88ac9097169410348478f8e1fac3a7484588a6121c21e47eb86521faa421c03507be189a41bc00719a520d62d28db4905b120c34987d1143d2076241845708791ed61ef81cc8b8b120c2e2463d886a0e82185c4550bc9018e1e689c080c30c9c030830b01661ed438c80650445018619380610f520d3c03380630c79018637680ef00c2422a169ca89075e0f2c09f40b185a602c240cc3c91381202e1fd813e89e7029420e817109e5201e2d28404880308145358b1c827704ec200480386563fea3f6c23f0fd903ce0b880f30c411ffe26c805a86ab05ac1aa478f8f1e18822c7c58f0d851fde22b816081e703cc3a147f389b21b0a3f8c23f02e21fb65568aea8bd317a405047eb806a059a218c4d7086105d60ba8e1a8f73139409f469d8bee0c6a34dc02d028d19d63068e888cb736846d7828f1b81166e33a869b0d39129e32d8a010b3610b41c1426788a6099a246c4a70919189e19386268ee300cc3dc46ef864e1bba138c2710ee11b1622b86c48aeb16942ba40d3864e034a3adc329120d1bd6051875a885f200c0ab40db806e036a04ec09d18a5007e00f8c4285670ca415942b7864e0ada0f8c73107a606b44d481f10b65009e217802703dd1a7e2428278887b0cac34f44318dea10f2215c43108551fa622a83a6804308f411f8020891b140c24647818f021e123f1c0351fb501be19585c300dd13b6276813e83db07b42f947e18a2e14e409f466b8fda23dc479806711e902ee05d866b015602a449047df805e367a377c3e50b421bbc1a7449989320d623eec4e9027d185e1e3913f0d9d148e29186170d4d1f3626d87cd1411008e01b80228fb726a400d89aa8fab062c1be80ca8b2b0db42ca84c30d591dae3b585ce8f9f109c3e2c4c707051f0e19384048f831f0472e8efb08aa3c2a3e0c7c11cb6117477c47c188ae114c72c42d98c620b62047c3cd011d)) (q (ReplayFast.packedGroup 6 0x1a3c2d740ed80ce0d0c07680670bf211d409283a91521049e23a812588461cd2080c28f03f5024686a8a91024a16ca02ec0670122040402e812701da2cd423a80bb0121017602e83c0824f0174151412585920112088c3291ae5017600a805d001e0ca40888e1f03723ed2088c00f01220174033832b024a017e047805e82072a1439a41018122019c19f8103012201742dc8067085a0d0c260811106da246c0f6831102020fbc033809108ca118c30186a70b690406048805d00ce0cac02f8101024b3edc0dc8e2082230ca41938ff900ce02441a1842d01ca1304048832b064e04fc2318ffa8207024403381030d9e00342a84103802a0ca419380071ad502461fb827502060c4a02ec329064a01740488fea82070ccc192801502e9024602e8333064a3fc202ec06700ba024408181110685048e2ad855d08dd044619583271ff6019c23080aa8207017424a40ed80ce13ba062c749075d02ae1d683af07da1d22048c3c100bb02440d980ab00ba019c1b4836f011e017c19480bb08c604fc6ba83ff0bb902ee03383428157019c19f408f88c20dac19e405f827212441fa838a80bb023c03383250656024402e80410bf204e40f685f3023616d4188860308c61a9a02ec00f0122023c194900b0366019c1948013001217e400a81f3082e17b419f83430bfe0dac1a984df08c6181c2f081bf027e095c2a38ceb03660ca4335805d00be0dcc1f4891881230fbc195832500824052047cb3100cf04a40918067011e0944055812300ce023c04880bb05ce13a41ac854507a6038a05dc123083e0d62055c125084e0ce41b587dd088d0246092844709d210fc5ef813e80cf019c1e082510bfe019c04782e9083e049c009832901560db400480150bf2125c09286730b760d04062814f0c0e180c0df87ad0206198c18b830f04fe024429185370b3216ac2928cd9022237a47038df901da02ea081c009011e0db41a081bf002a049c033832904da0f4c2d38103022237a47038e45095e3642088c32905da3d5475781111bb502ae033808f05d2107c09380130156125c204855d00120302055c067011e0ba40938013065202ac6fc82dd092e23ba16ec32900ce049c7228e3f0aba15142fc865f1c86194416e40ab801202aa220c3291e0e0fa425d42d9865235cc16c86511af10b6616c88e087d33c1c78086511e0902ae174841f00ce049c04780130652005424b84090b76150c303825707d221c4434886510da18c40558f0687d3019c1f48440892f107c1ff82e7024a44e2220c06706523442174c2e906b10fa61f4889306e6181c12b43e98652042c69142e9811e440c00a801306720dbc30182e885db095c17683e90486222445c80a710d10fa61948fc51e3e090422042ed84ae0ca47798f091e063b5c11f82ec86e702a4053888885d3181c0478067065217e40928447227217fc29e82570e960ba42f081b31af2019c19484bb06e619446b943738652410c782907f1f9a3d4c12087f485d3019c19482e9097635d429c907f0ca241e2174c067065235e2173c51d0ac50b76470886f05b3029c44b412980ce0fba093c00f0245049628b855682470ca403383ea811f0ca41928feb00cf019c303837280cf125c17383730c0626fc1e3832505b2023c1a4822f0245017e033805f10b9048e192832b064e223445288c500ce38cc00a84fa811f0b6424b82e706e6180c4df83c7064a023c117834902520c9419388cf114a23142e480130bc2414a047c2d904a20b9c1b989bf092e180c1e38325024a048c87481270abe0c241a488a5118a017c047885e85b30f1c13ac325064e095600780031ac5049e1948325064e049c1178349114a233c46288c905ba172429883e90f66215c88582d90c5218ac45988cd05d209d412a4497864a0cac25c8041092d12e61e38312892f00540e3c00f038d0dce19283c706e50ea6230874880bb218446b805d11250d9624b8fd885cf0d9407282e6822303b4194832b10ea220c43e8881022220ca173c2e706cb0d9418942e786ca0cac193825107520b9c25c8ffa86cb0ea412883f509ca0d9425c82e686cb0ea4272801304a20d941fa832b064a01042be85ff0c0e00241928015088e130c2a98d668afb0ea427283f5083e094409f85578a3a111a2a9c669064a1aec12b8d690a731aac25d88e70c5e2302257c0ed095d13ee020817489cb0f1c0048aa286cb0f1c1b244bb91e2238431888bc897311842234365864a0d943018ff6895f21ec441862b10fd12661e480e2892f1b647934495864e3ffa248c1390e920eaa247c3291aed117e22f88eb11aa1604450445f88be22742be889e88bf160c2bf88d08883042c444443f86d20d021f5c3271ff10f0619383291ff10cce1928327012e3fa2173c3c50781094e0b8859084a30b9c129841704a2124c15082d307d60eb2114c4cd04510946195825106650fae1f58748882f09441fbc329064a3faa128c25305ce0fdc1e783d1027e124c12843f78686094c173833f06d21594129825184a20fbe194832b200d094608d813904a22a42129c25305470c9c40142538546094c189438b8cb204fa129c3c7068610fc12942a385460c941938329209a0b9c1f7838b027e0f441a1438b864a0c9c194838b20990fbe194832705460c9482682e708c604fc1c5cd6b06f30f3c1bc833e8547) (ReplayFast.packedGroup 6 0x34b2066c0291e5205dc0388f6d0b4a3c6418985fb1ed203347b1817105d1033679485a5005239b410e8d2d06fa2c64224820703ce1d143278a53029501c60bb83131e2e0ca40388f29019a0a7416485a5039a07a41b741cd89ae05c40b7816d181a303c79d8e691e9a08fc3fc820f039a120c142828b14ba0f641ed844d06050b260148f411ea23d9411f848308da05c405487cb0d66068a14ecf290012349c69782c91a390336066829d06ea120c1b94375805216942184373881234821b7cf370b22399214ecf411ea208fc2418d2f1632112414e8e6e819b002469783ab0d5901c60148177065210cc0388f171e520dbc2fd83f706ea169442584d70346080c3a286ed10424364066837302e21f1c00283f086e739a47a68a7f1ec103360668d211a560dcc693848302e20f042e343759eca05c41ba43f780523c5c1b78f2902ee17ec202884b0e8a00241fb4405801234ba1f5c57515ea0a321b7c32902ee0c4c79485fb080a0dbc2d284d708120fac695440987562c621b7cf291a5e3dac7a88b1909061124737836f103a0e743194405801234ac69785a509ae0fae02d8cf486eb3dac12c8e6e86df07a47a843299e2e05dc189832906de0fac79483750052068c10390910e8a1dbc202823f02ba05c47348a931ec1101679d8f3d0b8239821f5c0291e2e0c4c0bb832906de3ca43038f5f1eb23d6c425817107d50fde6938d2b0b8233d21f8cec51d8e170472a436f862605dc78b83291e5217ec2fc8f5f1eb23ce4164c5a502e20b22194c3f106de3ca41fb85a5065110060b586c887ef00a47a08d2f1ed608fc1be8e6f0b6e1c840b5873b0cdd0dbe0148f290bf23d7c79c85a506dd0fc63038f2a87d71d141028e6684db29d4136859516650d3624186e882ef05dc79942e9840e1d141028e6c82ef3c5c1748f3306263c5c794830f0bee18141f5817716321af4224834d047e0fc41088a5d109e00142418ec087e33d3c6d28483006210f21a6c6bd07d63cdc79e8da300622074730418d8e7606344a24177805234ac68e8351047e08443b48177212220842d1834c87df120c15e43eb805200241b68d2b1a3a08fc3f6821102d605dc39d85a31a510fa63e586b283e720840f9431386263c921f3c82f0d250eae224828c864f115418b431386260eac19343c18c5a18c451889b9145d0eae79483ab1e690efe2908f30875700a426b85a50406436452b8e5e864f0c9c799439186c20e4426a43a982e2081c3a286211cd90e560cc838b8e761d5c2bb43758b4a3d947a081710b2239ba1b9ca0d1a4d0dbe11f85931ccd0d361b58d28854705ac151433983660d320b3c02902cd0c9e18983271e3504560148114864f3ca4193833886d7422c0ae8369836605ac1a6cafb01061aa43278634865300a4103876f06510ce679580290656081c3b7860706533c8c11f8f311e462a4c72f43279e523c5c19485fb064d0cce0018d1a864f0c9c195c5a51e690ca611f85fb1e450c9e0148f23014e05da192c453062d07ce5ea81f286270c4c7994317872a0acc0a0839f10550c4e16c8f1b061e3c5c79286050bee3c9c2418f311e46114c10884b485d317dc30282e91e610c3e3018f2a861317dc79842ed84860942175c17104a10ba679187f11e590b761db814085b3002468d42c9847e09420f4c48303d10af61e98ac285470dd439d429d841e297213ec935090209d65738b6c84b3115c10e82050802187c3a0862f07cd095e32781f284a300a4312423b805205da118c6790c7108b65c6873f029507ce84c9091069a29540ae41e78052184a0f2c0290df6433a0eac9450ae2193c41c41cb8052201a0e3c0290d6606c20e1c3611085053e2d284d705790446121806081db0a7407440c18052177a05dca1d01d102a611d815c814f083c72f40a5851e380a047c4490dd5019e014840480833b840078df280530ca4192804100523faa02ec1ad0aed00a6020832907d603b42ff8251014a00a41b483588053019c07680290012004c04780c1166217e432f80bb002a029c0e3804100ba0ca444d88ab115215fc6b940a781da17e402e85f306120c4418b81e70136096411888a710ce228c30380a903c9029605d8041014a003c50140a584a2019c07685f9011e0754598865f038604fc0a785450c0e005403380ed011e2cc432f80410052002400980c10176017412b8441014a05544878bbd04560c1c0e588a710ce029c44340a5814a0104194822d02221274279841d1f42084c7c841c380ce2cc4020802900120da4211845f022102ee009806701da023c05d83f1002a0d0c03380ed011e094459885f90cbe003c00480c101760d641b48603027e181c221847504ae17bc0f9822d03ca09d42e9854905d6070a13ac05d10ce229c461837283e703b43038067011e094459885f90cbe003c02080290012030402e832902aa243c115848f060e070c455886711860b641f440bb81da118c05d41e580820ca425183e9116100a600780ed00ce023c1288b310bf20efc19f85ff002a002400980290082017419481e5114e22ac43383e9015207cc12b88a283e7181c076c3ef00830104193832b1ff604dc19583251fda010603380ed062a13bc02f83250c0e0d2403384ef06560c940768041062a003c303805d045e09f445241bf87560fb440540ed864a0c9c0768fe88253))) (q (q (ReplayFast.packedGroup 6 0x150622a85408b0710cc2c145dd801e3e022e9c6a32281173e3e987a90aad172e7c080971f1117267c085c780263b2a2cac0010b2a17922e0c69306031f443d38483060116fe0058eca8b07160c0e6859f800634ca2cec483157e115473945939d9616460028d328b07073470585830b2200cc0e685930bfa3e322cac5f706ed164e07785c48b2307347c245838b06073408e4583839a3e02135c6051ef9073630181cd04d6154a272c243091602a2114c5fd20310736114826b039a061427241cd8bee06143018e210066088c3888e89202e0c6c10e860d039a02841d981bc8b03083c186457f800a3b7a135c229019209ac1e481c1075e076c0398229030a09aa2bec5fd1c510a0e0058ede84d709ac14186cb0aea145400185798bfa355a2bac0031a91158e3028fd6888b17f4748426b850617f413585751fea1114185426b8aea158c1358e828aeb17142b185c50116145470d4563811637922abc3c715221cd426683d70f2d08a61148537050608a43028daf0bfa36fc2e2823f0ede42241078d968a932a4439a84cd07ae43ba114c2290a92155a2afc20f0ab708fc21845578c06154e0018d4e8aa317dc80b454984521814141802f01de17142fe8fe501a6151e0058eec8a6f180c6db45259b62365c28a85fd1b7d145622a894889cb180c7f6426b925209aa19ec7a70fa209d2114c60509ca1454141833d09ca1814114833f1fae3fbc127846d0a2f17f47fa4229867e03bc3e983c70d9e0d0c1ad84490c4e08a421d427584ea2492272c60509ca0cfc70c85fd02ce38a43b6823f0e091396302833d0a4a14dc6698605067a149429b85fd083a1d3c28b84e48a73355c1a88d548a2f0f1c28b4537878e2b12292cfd71b6210743b685fd0bee3fd41a88ff28a47180c710451d88922c6228dc48b08c514562fe86031b6e3f7480c8e21202608fc0b88018867b17f419e82830c0a0cfc25084cb8eda17dc30184a59fba40641a89016882b3f7480c884920290cf62fe833d0c0a0a0c19f80ef049e1e743e98283082a114c2fb901f1fc611b48154415924a105419a433d8c0a0cf42fe833f0bee10462e1876d1c5238641a88e2686d708fc1b5433d8c0a0cfc2fb85fd08660cb4141833d0a2e0ecc1a3c69d02810cf612786ff01de1e743e985c30eda1d3c19e84531482100c492843b068e3f948138a3503722ce219ed025205621247f14285867a133414242838506003c2088185001235242658283001e002400985f70866056406485150c0a129228ac00112523552208c283001e0cfc04b84cb0822170c3a786050bfa339c272cd531aae21246a3441180120a0a19fc02f0066362a141c283067e1a043028fd91ffa03cc742433f8bfa104427284ca830b0f240e083af030a0cfa272c5f70c0a2ba41e6868300fa16d40cc90011fb20844527814d047e1d144949056882317f427284111ffe17ac1fe892e882318142fb84cb1ffe145c1d983c71fd23f6480084530a2a104228bc5eb0c8e2bf228ac76f020e0d4471d44e5850617f430284e48a1b05c4752448f891e10ea27dc02f0066363a279c03303c913a6019814089cb3f6470e8db3200608fc0af44df88ba0ca2265c6031ff613160048d4e89833fec04b901488c7090c1d541bf88c606fa1f4c48308da08fc1f480a889770aa43c04397873a0e5c59644b98372173a25bc0350f7d12d6245811682f31e9c3dd81788967090411d44af87a6288a1f3c48507cd128e5e78692877f2cac3494071877e01c224ec21104750b8601a83df05c1125e86c8202892b059c3b6438f86c21c1c313838f028d11a601a806688cb0f5c1ad81d4877f001c68d438b9486068a195c16b07150c9639b8692839b08741b740719e3611a40388f2908ca0c940e68f1706560efc0b88201217a3c8c22182c71cd50efe7b08f650b4a135c02d8e6885fb42640d1407188d23ca403882fd0bfa0efa204c1670c810efe79a84091a350c962fa807085fb0734234843300e23ca419282fd1e9616942fa8f4900b6398a192c1cd08d201c479485f5064a3ca426b85a5077d0c961928f6a892300d4259448fa1b2088a240d0ab040111a603885ff1e551196300807088bf00043ce40298052212a22dc0290a351136014845a81e700a4079438780520e1a221c0290f1d04ee014813a877b00a41de40c78052031a220c0290b3910fe01484c485b700a416d443180521b6a216c0290ee102d601480b4884f00a43a840198052006220ec0290bcd105e01485be873300a41cc440580521c8a1fbc029140d057e014815e87e300a42cf43db805215e21ecc0290dc90f06014875e875700a428a43a9805218721bac0290e410dce014846886df00a42654329805219ea083c029020d0c4e014850c804b00a40124273805209ca127c029049d0936014824c849300a412442238052088a103c029040d080e0148202840300a410041f9805207e20d8c0290361068e01481a2800300a4000430380521cf2174c02910250b260148810853b114c18441cd8bfa01c20bbc7090b95033622486ac80e33c6c01483131e5205dc0388f6d1e3216940668f3f039a0ea47b141cd9eda3cfc79485a5039a3d7426b8d2d16320a1622482e4839b00a42bd8f6d1e5216940e68f69042234b458c84491cda079c103872104c61c5404f8021896e00820e6c4651632) (ReplayFast.packedGroup 6 0x27425680010f7a0f7c08b835d074214a421a850309c2315c882426780f63a1c3018e831d121a7418b42598c0a09643018fdc84b317f413386051fbe05c47f285f71fc6096474042678c0a0b6403d83950c060f8c7ee85fd1c3217dc7f28fe31046120c3d482670dda3f5c0ad837d1a8d0f8e30286031fba17f416c8605072a3f642fb85eb04da3f5c1938e80872b386401a888f00cd0bf617e882285b301ec16c436b8c02403a1b3c0091ab90d6603d83478dbe3fe2199c07b1c3d0b663028fda8567083c21842999d0e157c807408f8c06023a13fc0091ff1086e1f4857c838f042c31f408f811e38842fe81c682f305e40d8415b868a1cec4a2816b04fe198c10d815a838f181403d808f102a093c84881c720263f7416c9018838f20540e3421b8e8e20c20e3c167038e3f7410d9018838f093c848841481b705ac1ca408f811e036c03d85fd1c3e00dc26c834d1c51036e03d808f0066022c3de87a901b618140e3421b904e1d3c1b541c7844e1db42fb85fd038d085e1f281b902ed07ae6a68187800a3b8a06dc3df1046210c26c843706b60e841d982b308920cbc19d8516811f01ec04788150c0a17dc2fe8186811f01ec0478e1f0c0a17dc2fe80c90a1e1042066c0131dc5023e06d807b011e0f4c1a184490dd617f401985c30eda18142fb81c6811f01ec06d808f019a1a7437540cd8066170c3a1860520123f6c30582110895023e01985c30eda023c3028217019a07aa10bc5fd0bee1814019822321b2170c3b68217001214e47f186991fad085e01985c30eda071e7ed900f06a24032047c1c707a63fe40478342838f00cc11190d91ff23fa434c836281b7036c30285fd00f60a642fb818782ce1db425240db830e01ec14c80db044643640e385fd0436033430285f7044643642e1876d0dd6112458782170fe636641a88cdc842f170c3a782171b91086e2fe85c30eda376c3028dc706a217dc6ec41c79b9a17dc6e987f31b35036e0c3807b0532036c0e385fd1c3e136430285f7019a086c004850919e61fb43df830f802637d210dc00919e1071e70e80db830e01ec14c841d0e9e1db40e385fd061e181406685f701b61bac2248b0f042e0d44108838702e2360210bcd7f02e203cc5e08eb681b7088c86c80cd00021ef41f1872d01b61074400874f1fc61fcc3758e9902e201dc1c381b7036a085c10d860f0b16161c20c86cd156d033606686ea861f10743b6860503d50b660b88bc083d700242fb85fd1aba35dc1a88d78838f0a6411190d9083a1d3c7fc81c70c0a17dc0f587f31d2e0844286838683d740f483785fd02e22f0483841c78446436420e876d0bfa18143758449163217dc6b787f31d2e0d446b84187830e3fb40c3807b05323fac11190d90bee3fcc3f98e82830f061c6db8187038e01ec14c83b7068d071e03d8dd71d52137c2fb9072830f01ec14c822321b2061c0f582d90d32071c18743298b461c1a187ca570bee36720e3c0010f7a088c86c8167038d0b6614c822321b217dc4aa843a853b083c2f441eb89b201ec6da84d900f607ac26c807b0bee40341948e8683d7115422985f71d59061e03d8187053a0b646e7906103d617dc83542d989b211546e683290bee419214ecea109b23a8a14cc03700661c020e3c3b7028e0e841ad83d7038e11dc1ac41cd876e115421f418789f6088c86c8e8514ae3fea04ac82503a901ee301809500f63e1204ac603012a01ec2a940958c0601ec0e680950e1a3caa04ac07b030e025438186030e49061e03d80950e06180c1d98e211b6e00b42fb8675202d025603d81cd061d01ee03d870d012903c6242823d00c102562c1807b012a30941eb8ae9099a43bc2f640d59e4e025c797409585b23c9a03dc2990e060f1c03d8095053203547be870309ea3dfc03a80f11d9504361b387af0e71025603d8da700f6025414c8e0b005a188c1eb8187090a164a04ac095031e0a6204ac07b012a0a6408686228533160c03d8f16812b01ec2198e0b1b4e3dfc016859480f701ec0c780950b060cca134c23f04d1035627a862305320352078c11f01c501ee0788703012a188c27a807b01c503c62c180f11e4a160c2fe8e5f0a2a3cca078c0950b063c9c1fc8f251076397a04ac29d031e03c42928094853b160c6d080f1853a1c0c1e380f082eb339c0028df281e30a7438183b30c46107c1eb84f502ea02541a285cf005a386c03a8b2d1be6388c0718de502421504078840b06b605ac39d45cf87ae061c24183b300021e7421985fd1fea1a7419b429d812a160c701802d053a3c942b1c0010b9d05d60ba80950ac600b43028e188ac7188c1eb818709061814184c5fd1fc90a76701802d00021f4c14e89250bd902562c180950612063c2f94309812a05d40c7c3c70e0505d62c186051e4502560ba8563012a3fa40c78edf1fe2386c6d88249847a057a04ac2490ac605d404a8df30612367a2b1c2490ac618146d78e1906131c0c1d985ee8493160c79285831b42160c701802d000224a418441758b06179c30986230e0613d41eb81591c3636c47f4802d012e09240ba910d00da0424071461380263d0a2f9ce031e4e368420e80970e9e3cbc42485ed8bfa3cca2f3c5e70e060ecc2f680131a9517b600485ec8bdf10cc01683468bdb38746d98e85005a21622f3c58300263c9a2efc02d0001)) (q (ReplayFast.packedGroup 6 0x17e42ff8028815b072c777402985460f8c0148013015a234c10386ed08d238bc7168e0d165e37d2056c1b7063a0e343eb846880530a8c1f180ad054e38bc7168e311c1a05c401486ed0f8e0c3a153c2a3015a0f8c0098035054e072c7c942a7854e05c423485a51dee211c82542a7806a072c82340ad8546004c05642658b4a3e3a056c3e3015a06de15983710b4a3934728864b1c1d02b601a85b9015a019c2d28f151da23c343f88f12815b00d411e840507b21fac12782a70e9e209c38b80ad00ce0c4c20b85a504ca07440db83391f523eb47d5865113ee18d4244850a867317541089082854717fc009838d05460ce43eb84690012338219cc2a30672234c234800919d10ce615183e3071a0c7419c85a512250ce61b883e2863b08f401a81e5080a3e2410888db00cd0a8e18e8edd063a0f8c15182b39bfe37f46f88e01047e08442d2823a85470c741f18035056608fc19c85a51da23c4c108861f0546345a19cc20703460944376882102d60ce484542b38bd60acc767849f01b63bf218ec3e3063a0fa47178e310b4a00a40d186ed10420da21f4c31d07c600d403385a520961fac3a7882706d3090c58183690f8d0c761f1838d063a126c1b84395806210121b8c23d07290c761f180350fd61d3c11e8313211605ac0d9873b01062bec39483710cc60ffc18386be850f09b435682870be20c72143c26d0be20a1a1f1c0150ad10eae01880351b150e7e01a8e1a873b1e44033439984820eaa1cac23b1c4e0844705436380263bba1acc33300cd0d462d29022869b11a4199c5a51fcd0cbe2d28fc0818b118406242598a0e166a0fac1f504b10ca61e3847481230f1c048431d88c2159218cc4f109310c2601b88c685cf0f1c2da42cf878a1962097c7db0f0d01660a28058809304bc0244263876e10fa010c263004100762ff85f904da124c1b6801d16610ace2ff85f904d90a1e8818b3107fe0b9c356427384820aca12cc20f0631068603d8f8281631e9484c871901610266243823d080a09cc04c843c80d73e1402cc05904b2068434486cb00d5016603580590251099e77280051a9d096603581758016086a0adc00b1a19008e0118af50dd504a60018d50821b120c25140d38cae08ea02cc60300b101b61cc839a80b3056c0d0806b01a601ec0ba81310006032402c8d4d0cd233ec5b281290bfa355c086806c84af00c46cf41a180d6000c3028d4682eb01ac001800f1a95056e12b8d4e8253083c1008203047642f48598239046a18840a681fb02da12ea069c60300d6034c2a940db80021e741b780db070d034e0ba807b00e204a406985f709b200dc0ad834d0dd6112458c857882b701ac01b86eb0b8611243b68b19001e12c41a88d6e825305d403d807102b604a4375875b034217dc18e8ff2834300dc077879d0f7a1ea426c82b7121a29da094c15b02ea01ec038806b034217dc0948255820a3fa2094c4d9001e40041088453129e17ac37983b3025106860d08255006e09641948d5284b3136412c85a30a4200248004259801e3ffa0d0c609001e0d8a069c07b00e201ac0ba81a101a6002c77141a180f606840354257800601aa10dc0031a1905d60ba807b00e2056c30284d9006e3b743df83088343003c7fc415b80f6056c0354175801601aa0adc0031a99050601a9006823300b46da4093890a045a047c171047a0942035c25900f601ac049808f0a46387c0a08e1f1c4605c410d408f812601ac12c852300f6023c70f81190af905061cd8174823319a4036810d090608fc0d18257071504361cf839d21dd024e035828680db08fc0b3855b0e9e1db41058bc12116430c0b68067059e0a4c2d181bb0eca1df2035c06b04b201ec047806d06b201ec047825900d60cf4036c333028101ae03d808f04b2024c0d0806b00da180c114406d83ea18a413387eb099501ae2bd832d065e03c419e803507be210c3f58117049e0d6c3a7847908fe1bfc03581b90bfa409c2fb815a80d7422c036806b0472046420d810c867b17f4807432f89060cf411f86690e9e1db44138bc121162e0c861863902da06dc10586c7052604c41974333806a1fac3a7876d06650d662fe8035204205c41c382110bee40aa199c669047e156c5e090c32116082c0b68171036e0a4c0988c5d065f1de422841a186b2096401a808f0fd61d3c3b681a1096200242bc41a18cd208fc2ad8bc106a2430c845820b02da06dc14981310ef217dc6338450828308fc80481710b6e3a1a049c1410126386c29183271bc90506199809380f609640498feb1d0600d410783948127024c12c808f028200d401d86690fd61db4197820f03410cbe19786031d110cbe16c82999d0a002467d41a186de0e1c21881fb02da08e415481a112120a4a0a0c07b011e096414c86691896313c0a082678c06401a0a0c20f08aa099c3a1876d0c4205340b7816d02810a6603d8e8684cf1e6c3e88337066a10e4197843a828342240fd82390975024e12c807b011e024c1338259041e0a6401a8141072b156c28b4141876e0504301869c8533096403d808f0532024a197c5290a0a12a420984e2853300b42fe829885b30f7c01a83170002210c08b87bd065e18f2049cdb11b6a14dc01a8b91172a19a421983951b66045c421831708fe0d7404982d8872b059c3b685f71b7a0b7c0098d9e85b3) (q (ReplayFast.packedGroup 6 0x17e439a80e501220494006840a882339cc7c285491f1a17d47c585fd068a115c39a80e501220f5c092854d0b7e102a1bbc28f082103661f2802d01b1072e1bb8f7d1ede01ec21081cb1f0a1cd4548856b07ae133440785be839739cc03d8f8f078e17e418a8f8b03963c5a1bbc7530c023e243038f8d0c0a3dbc7c78f8509060ddc1f281b90ed511d61f284b8886f03ec2b543778b3e382a143c28706ee3e6c7b9807b1f3a16842e543779f060a1c1bb8f7c84eb1f4c13a43778c0e0ddc21b8f851f0e3dfc1b085f50b3a3e3221bc5f51f0a15247c643778c0e10dc1bb4451805a20721bbcf851f0e3dfc1bb8361157e120c21fc6011f1910de21f8436889700bc111443f878e27042b54439903a39ca055c2a1015503161e38379018a0d0a21bcf6f00f610867c785a11f11104626d83bc85ff06c43e8848505fe00aa1aac7d10f4e155a143cf83050e3e1c7c083551efe39cc1b083a388aa0d321aac59f0ad50a1e7c282738c0e3df2082c7350c2e1084367408f84e6016414382a7050e023c1398059020a10441aa8035001e1ab47298449092e25021aac0010fa61ef459886ad076611241d14287820a023c1b6827300b2002411f82870b4a168c6c28d0706aa1cea143c41104e611a4082808f06da0024007801319c2121c143408f84e6023c2d2805903c9023e1398437001e004c03380351c96023c6ff443784e600246a8825319f50e8e21c83a308ee10da139c273002a3efa21bc3d7220510560188d9684e7002400a800f00263394685803504e633e2082c415001e041420883270012016468385a500ce00d466f443589ae12da20ac015082210541938e7e80971f4c025441f8bee3fca20dc0370b85105e0188cd2882300742624405901a019a123c457048d10061078b8287b3135c1ec43ff88aa0a32123c21308b5006600c824708610fd622a828f0f990fa622a90c887b71dbc49843d9876e20aa00ec00f00390e2e80780311b7d0dce1ad828686b300c46d44351806236c216dc24307b50a7e41a8dc0850f081c37682430f8e10041c5426d86b23f6a132c7290cca15c2124c3512011031e1328f82814b13e4806404d8c8e1fec2d8401d8c0e004c1f4804d012e38940268e19009a00740638df30c0638ac0528e10818f013406341438d5613f2063c159083501360a1804d0026031a0a1c015009a180c00983e9012e3b4c77482db1ddd031e00e8ebc809b17fc051801d009a3ccc3018015009a3f9401983e9012e059c3a78fbf06ce1b74843404d87d2025c3018015014600740268f1b1e6a0ba4797404d802a028c00e860307d2025c01981670e9e01347d781431605013612080c7082e3f0200ec3e9003a13c418a89bf07ea17e4171804d123a055c161822a83c300b46d041b7805a36a202fce870426403201cc28f07fd00a60168066803b00e402f84050072017c0f0803900be00742ff8410803b181c01c85ff04920a1c014803904920db4009837300b217fc0ac801d0bf22cc4881826d07ae0a7c2dd85e30e6219cc0718071006606dc000841f0d56168440481b90b990926014824900120f62124c3730052004c02c85f9086a3bcc78182491e1110d621a82e9208241dc325907a886b016483c90450c9641fa1b9c03906e6017e1e3805e883f410475582731e050a1e2fc82868837005470840398c0e00e220cc0091a19105e79a84f32051105600a8fb086e700a41b944118052403a0dbc03320fa3c240db8fce880b00a470f43ff892a430a01cc039012e0fa601486de87b3025c6a64373802a3ed217bc1b90b42030211bc5a11c5507860148f82807308dc7f082371c3208dc7be8237002a00e43018fe703c23f5c2d082db05ee002468e42db8b420ea20f0cfe71f8616840f082f71e3908de00a80390c060d1411b85cb1c163e3c7b782b50b8d092611f82da818f00cc14780c6846f092411b436780660a3c1ec4357841e0402052c5a1014a0fda137d0b304050926124826e85ef13c418a83b30c9a11242238357137d092600a803904920bdc1b385ff002600241b98ed305b608fc68a4373862a0ecc27885ff056a16847df81a30c9a1aac1208821089218e423b844686cf1684009800906ce081c0838d0886cf17fc1b380330dea0b6c78d43678b421c1a17bc0130012343c12485ff002a3fd41748fb08493005401c860306c6092427885ff205e3f0411f815f15d23702124cfc11e6a08f4279416d841e00cc147840880730d9c0b680290072005430182f70052402c01482490b42081c03386ed005a1b746d642499f9e41f41248ddc807300a47c1803906cf00a41b342e984860b6a01cc03902db00a4066403980760054301802905d2384c5dd8bb91c8e390411e85a104760b240338251051e0a2c01c816d08a10ba63018015005240447da900b056b08f416d41e18b420dcc10341cb851e0ba206fc23f01bd00a60e581e10c0e180c0e582b500520f8c0e580671c3203d41d541cb8c06181c0e5434d89020cd20e5c1cb06990dc62f5826c86d3156c1238bc0869b11a42d2836286730c4c0b58155041210120e5c5ff069a0f8c01a80290672072c8174339806a101410487eb0e9e1b4c3e3402980520f8c02c811c863b16947fb430f8b4a3562159c5a30b4a40a2153c5a5205d0a8e2d281e580123562014c607005106de12181e48053) (ReplayFast.packedGroup 6 0x17e47c68f8b1ce608fc54987370ed900e600e8f810c0617fc7bf80391f190b6e4df85a9062900e618c860700720b6a154c44706fe130c4a2403982ee3df47c780c70bf20efc022817b00723c5c1548314808b17ac1e6804515d1018611f848b00c10efe7c58f870e16164a154c3b305510e1e01980388633181c18c82da86e7122c1b987aa86333df47c6823f0bf20f7216dc01f1edd0b3617e85271f2a0d847cf41ed89ae016a0b4c0071aad024e003865c803f007c30380931c420b6c04982cd03d9024e1d0801f0c020efc1c38093063205a21dfc319003e18043aa43198632120c08b838785b6035a18cc2db059a0e1c0518629002a0c621dac60120310b6e16d80071a9d0b6e16d83998022001c68642db87320b6c2428193003e001c2fd8d5487330e6404b848887330e641d0c00719cd0e661668493000e354c00380111a1a121406c83e50dde432c48b8dc0870f005425242db85b6001c6a443499fe216847fb433180663c9216dc0071a9e001c16d41b983723cba16dc33119ce0d2416d416d8f5220a40b6419b8362066c10143498ad60e1c1a48d56870f007c1bcc605061d0dbe43c8ee2854f0a9c807434989060efc6a6430f861e353216dc2db002a387216dc01505b63fea19fc53f02550b6e16d83318c02007a16dc015059a3fa400882db063340148018ff9086a3b8216dc01f030a17ec8018ee1200236cc243802d087a115c74241ed82821012092d0d5024a07b2166c605003d0aa67c58da71ce60a76016860c85270bec1eb81d285173dfc7c287931f0d007e003801e84eb3e1421c8f8a84bf13c44df831507f60c641e282e302560c1407b401f803e34ca0dfc379037d08de11b8e24837f06fc12f408b8002022a0dfc6cf0c2e0f1c37e8749037d097e23c85f90d9e185c1e381ed0dfa147c35383290622040a119c41b0361075e19f8e02835f403c2fa900c803f001c00f419d86f21b3c30b83c703da125c2e986fc83371e9c412816c803f007c6a340c3903a3a52045c7a904e9007e673801f0bf2124c00f808b071a1fac2fb80c3006a093c84c882300ce16942fa902e8117022c6a6416d89062f2c2328b6c8117007c045849282d30044776408b8116353c01683b519a6120c198414d9b8216846dd408b9a9e00042e283b4803f339c249814d011603241a28d4d006a1fac3b68d55042211a451a8aeb06de0e1c2d2801f059a075c154825f05261de45b28784829b022c249856b029a339c2788d551a922ba43018211068a05646ac801f19a62d94016836f070e10c425080010336067412f876d146a186c1458788829b339c6aa816d0ad6124c0b481af0076353c1a2801f1ab22d9449482110e8a1dbc0a6814b146a2bac0eb82a90516097c03c41af8ad635220b6c56b0116355438681699a92353c66985df1251022e0458d46820f117c20140458aee16bc0d780448117339c0b485f902d2124c16d808a81872034349408b80e2041c3de808b046605b406182d9203508ce038808b0c1208cc16c8550846701c40b6d00701a20044771408b820e1ef401985f702da030c80d808b1fed05b6808816d1d0d05a624982db00e20a746aa8603006608441c3816b044e1db45758233020240440b48011036611ec777429d85b601c414e81070fa635546a786991a990a7624982db00e2089c3b6803307320a747478211146a04041a490110116406a14ec16d05390e66334829d1a92089c3b680331d1e08445758387046600440b5816903661d8c0458d4c853b00cc1118711044e1db43a181070fa6083c310843102d608cc008816903661d8c14e84570732022c80642db9a36124c16d82270eda17e46aa8a350c06119a16dcd1b0ad6353c00882da87333b7c7fb83990a2d0b6e68680d11a91022e1ef808b0f7a1bac26c8449074215cc42140c387be030a06ec4dd01b9014e26d828f05b5009e0138052894b004477044a3857e0b8a24fc3c9062912660168706892f0de435081ec892b084c51d4399890e0e62249c0150913001c6a54481805a36da23fc3b30f4511de01887c288eb000c6ac446f8fb23ba21c0c3811fc110fe81785a1204d105681685a12049104631c88210345103620a8e8685cf00c46d741ed85ce07b486a440b86663f6a1c0c5a11fcd0bd6159880485b70d5c32180dc80af122c3898056856b159c2b6846e8373168479a413b827600742dc840a827716e409d86051f0a0b6c1c0813b05b610342058e731c163dbc0dc82b51efe10fc22a82f50b8d0ad67c18137081504ee16d82b50276382a15ac40b056a00547c1807b1edd0d4e00e8f80850b0d4c14243819f1e135c1c042b585b610347be81771f1e3dbc70582b50b9110360bb8760881705dc7c042db82ee17720e8c28f084e19020cfc1d1033d01ae0358f748243048420541cb805a1282090c12101c5050e245814282ef3e2416d860303963dfc210859f02ed0f7673983751f1505de70583e5089a3e1c3a98f6f037205dc0d140479092011c23a42db9f123e142c88d3303961034765848507ba3b2c7c180071ede01ec7c7843f090a0b6a206c5911a66072c7bf8f7d1d9612141ee8f8300ea001c7b743dd89a23dfa155c5a3074d072e7c481cb1a663e0c15580350006382a155c5a307ba103449682aa87030e0470541cb8822072c23c834508ed11e61e384ee88ef))))) (q (q (q (ReplayFast.packedGroup 6 0x6400280c90c0613c418a800301da0f2c071830501ee128a064c00505fa000c06480ef02ce097c76f8e5706163b92064c37f0756214c03a848080330e9402480030232065c13e80c9000604640cb8339000a3b8c776835f023203bc40f87d30b4a04642fe85f5101a126c0528e93053e006410986c308ae185411c81c108110d7e6d98ff911fe00c42fe81972005087e1d283690232059c3a7876d16e209f410f43098bfe3fd2166c5ff201d09f62ff8603054d087e1b48119074a0b3410f8049074a0da408c816704be001413e42cd82323fa47428db31ff20edc16688590bfe3fea10fc24f043e0c742fe8308843f03bc10f8e8720120d7c803421f8f3a1ea410f8fef1d160c9c809427d9dc60dbc13e8894874b012400281b10782367c20e80031be50e5615b82d286d3000c024435f86c20fea13ec27d00910a961b0854084fb17dc058427b80060462058c18b0dc6243c115827b010501266a380490162352467d827d0bf211e46aa8d4d0426105c2ad835c84fb334c13e85fd001e355c1528ce684fb353c6a5827d0af102c60248d4901620d7c20b80fd1a990d7e0b3874f06d20d762ff8d568163334c0248d4901620d74016800f19cd0d760248d4919a602c419c830c8163353c67d8d4b06ba00b4673800b016234321aecd4f1a96356419c8d0d0016339c24885631a990d462fe902a84af095c771431986a23faa13ac4d70d85049e1e3861706321b3c1a181270711075e8178e9106ee3cca058c23d090a02c413a825e82bf00c47ed80fd878e03f204cc5f5054d01266a381d70092352c00e8d4f19f6334c04c80970bfa354c6ab884d047e057c6734099803a353c67d8cd31a9a00c42fe8d5701320c360098d0c83af01246a5801d1a9e33ec669845503ae025c32e81b1107610741fc8ce683af356418781d71a990b5e1df8066853b3a1404b8e8c84c73a2403a8e56839b004c72b40498092180c0e6830f04c61e8466c4263861e0e946a6420d9d26169474341cd99a601246a38cfb039a19742ff8d57041a13c418a8af90bf20ecc673829d1aa9083668d820d08ce106a0e6ccfb00ce00b4673800b1a1a08f41ba819f8bf23552024cd4f009233ec22a83171a9a17f428a8d56832b0e541d8411f87fa0992024cd4f1a8e01241868cfa809333ec22a8049061e01be0e681948093334c67d84550092098c6a640498052356403a8cfb08aa01bc0a28d0d19ce047c1a6835f06ba012430485f51aae0c04241823f0e9e209c52e86372116067c5e0404996ca115419682d71aaa084c2908375138e134c267823900910fee22a8470872b13ac132430d9ab20c3466941d19b6e406c7ee81d11e550c361fa8d1a857f365c72f81d11d2501be037830f1a9e06540e684551d0201d4156c00b1cad07360e983fd0cb9065667d8d4f08aa17940ca80ee80df01bc15681cc85730d846a841cd8412002c6a381cd1b6e401c1ca8ee4839b09bc844823d1cae367c0e68ee2855b351c0378209055a17d40058d4f00ea0c3477642ad87f6353a037c4051a9e351c673806f055a0fea076c4f101da0afc15c442583160f1218ec31d1fd5106e3b690c2880b0464033425984b23f62201c4031dc10ab601682ad0bea36fa201c0971dd10fee03a81b10f360fec22989570a410fee6de8eeb083a002c713414f876e053a194c1ad065228820ebc4d703ad0ca62f587fc80e70ca4612807313550f861668fd887bb15d470d43c58e761bdc04140339be600cc75e43bf801e04621d5c8411be50dfe6d8802d1c350a4e229836105250ca60978c251356109457443118e5e1e52184cff51fda11b47f742fd9ff63fa403a8ee085a736cc20e8e1c859b38748018db3054b08fc15242ad87b617120cbc24f21220da204dc3d3035a26a448e85b30136065a152c02d003101760f883d300b90a861e08ee08537176c2f08429080d078e394854315f5013635881e300990a2e092891b06221a9a094c1291c450a1e0bc8e20850b1244711426b8b7a0c2479441198756046470f42698346080c86c90990a55097e3a7876d0a2109667ed80971fc1078624f825e837f00740df41d7806214d20e0c2ad04b106860d081d6811b0d647da401f811a007a0c2c8190309068601981e083373dd40bdc00d003d040e3c5879e8073382c01c855481e3199c3e986c280d7025c08d83c706522cc4081812506220f82022c3c903820a141d7403980723e14022806b0bee066a035c03900d603c47c181a104d205dc0bd800102da3e320d0c1a104d32ba461284cd07ae43bc7c641a182f63e3400087a9051503c62fa804480d701142fa8f831f1a120c152817b0115011602280f10072007c03540f1803e3dbc022826b008a06841ef85fd1f1609a47c6404580723e1400f8f6f008a03c42c942758fa214aa0d9c4a10e9e09d41eb85710e5218ec0d98b7f010509d612785eb0c4e0d6c3298945036618ec57d4045808a18047be419b87be00d414d8f8e808b007c1a2819b071a0a1c0bb8039008a3e340bd827484e70fec2f580830e76131c27b82a10a320b4a0cdc27300720dfc0638f8502ee066c1664273803e0d14139838d050e0c640bb427380720dfc06382731f0a120c17e87f71ced0dfe7d38fa309223eb2139cfa11f4a1ed47d5403986a609cc2b58038863317ac0484273803e09cc2ff8f6f1f06) (ReplayFast.packedGroup 6 0x37c166402188ba08041ba81e7069a1c3c1b08021013d00a60a6804f063600a474183171d1100a60a6804f06360094089803b144226a40d6820904ee08ac162805b0b4a16d41d9806f00520c5c80b4029866e1e7438a80a10f321fbc30a8029017d01be08981ad00b605340e8831d01be145a02dc113029a013c0128a21135209dc11582c30636016c02ac1ad00a9016e089814d009e009451089a904ee08ac16182bb1fda3fcc02d83d500dd013e0e88113009e06b42ff80df1d21013e027801d029a044c01d8025144226a40d6820904ee08ac16281ef0b4a16d41d9822101de180c05240ef88ba0cdc3ce87990e2a1fbc05080f7017e00dc27480ef1c390886301831c83df044c5108209009e07440f78e27006a156c2ff902a83df044c5108025135209dc11582c3035a07440a68375047e0c2422e8055863e01fa027c11303a205340128159144226a40d68bbd04ee08ac16182c5009e01545ab83b31aaa07bc06f85a30b6217fc2f5902683df03d40d8879b17660a0a0e8c14d004a3a047f18fd708ba074418b8fdc83a300947f18e81029a3f5c22e8113003a3f640e88e1907be0bec1b08d471fbe07b60c589a883a300940898a21135206b413b822b0586013c6a3414d82b2044c02ec05d004f26a40d683d3004e1cc202ec1ad095e0172089c025009200640048fdb1d0236bc7f18fd90062044c7ee80ef103a1f4c7f282750bfa3f9a089c603004a00647ed8daf006201241998009056e3f6206ec049004b1814012407388aa061a037cff31d061ffc7924029806e1832012c5fb01ba00943ed802500e60372012c0dd0c0e01bc08980fd063607440128029026b002447e4029830e36c47f481350052386a012c11301ba181c03780fd063607440128349029a000c11b802d01de1792012c187068a000c1bf8024826b04d436841d18cba061c6a441c5800a3bba0d0c0051dd506263ed807380e626ac4d481ad001e0622089c60700de405480d8d4f000600143008e211dca0ba480c406f81ba04bc0374103838a33ea037c0dd0b72181c081806f03420a743008e910226120c745854906360be474141c5800a395a0d0c06f01ba000c08180970b72180408980fd03423fa48008db3200638740168845000a100a0d0c1a10a820d8480f8db92042114471141a186fe3fcc40e8ff480df040c0e281a10c0e0c6c06e80970c0e061c0378d4a838b06846a4410381ba16e43038e890982405c0e28fed0c02353c0018e210902044c08190128227044c21241c581ba0684001856a834303740cbc097024d062621581ee830f01fc092c1c505c903c61e381250686113c21740dd8bf603c40cb827f032e03740c480f1201a3a1c3039007030e0bd44d48a21035a0ca40b587fd2012178c3cf83610621061e22a8161090a061a06ec0f1032e09fc0cb80f11b6a181c803900d03123a1c0d082f504f6115412690ab115a03741ad8472834311541d3836a832f3534078c5fb0312065c30380f106360c5a0cbc6070312203480b81971b6e3a2480b81ad1a9e19240d883b30fd6288c71041978c0e065c744418981e23fdc2fd86071fda0c6c1468fea822708840c4815481e317ec54181d10c0e40340d08ff9077e044c8048e870c0e401c22b901101e2199c033881f0ce218443008651201d07460f68009150607b40e883bf07d635620f6c1d1034223fc742900503da40020e8ca830c0e06847fd880d05ad044e007836d0d5a2cc4089812312962f8c4a288ee83432a0c2fd81a11d0e181c803900d1a9a000c08c881d06d5068630381a10006074408c808b056e087e30082a683a3203414341a183420744749820d07ce0ab42488de483a3074405284771b7907460d081d10062207411190d904ea075e300902e83a30a7c0f68dc08343181c6a74197876e19220b3cdd108b6375204dc6cb1bc9017602e809a81ef117430a40dd85ba1a5419a4025872a06c200cc019004700240244019803203f40114019804600640248025032e03dc30180dd02620ce407781670f521e743a7876d16e206842ff8ff5205e40847998e911b7e31b41478361167e2b6c38d8471077212320d0c6e30bfe082412f40f7809203740b382230e9e1db43888b7101ee06847418db11e4a1a748648213083d068606e82230e2206842fe901920420a9474841a18dc617f410490191fea3ccc74883e91b7d03de06e81670e9e1db45b880ef0fa603dc0d082090dc607441048145043e40640eb8904843f087c1148a090bea0c6a114ce93054a408a10fce89042617d480b41d19e563cb41528e5e8343088c3888409057e074432d84550876432433e8f34832f00640248db31e4e00bc19c8ee1032e3fec00585ff07c1065e7938db31d0a3fa41fa8003200a17f41f040258032012401282b701bb000c0d040258092000c16981b080470064135802306be065c13e826b04461c44077881f0fa6065c01280dd1d0e36d479490070bee0d4402f865481bb03bc3e985ed045211ac2fb835108ae1112012c2230e22059c3b6880d0132083414f80a50426115c36186151526102486482390381008e10f801904d60adc6d98ff900463c9c742860306ca4014012872b01b9008e7938ff900463fea12fcf33020240ba07bce831b623fb479283771fed03263018ffa8033006407e80c881db120471040c98092)) (q (ReplayFast.packedGroup 6 0xf1430381970111035e302801b0306060430380d68113355c6a88d4b1aaa353c0448d4881af01b432e8097003600440828d511a9634346a7866d1a9102166a98cd31a9634346a780d919cd01b600d8085000e0de42d18007061e354c6a38cfb02f6180c6a780511aa201b46a585f70bfa35546ab84570de20c32028c5fd00a101b63018d4f002201b4686408581ae006a028c1830bee020c4ca83c48037021469d811300363edc04b8fb3000638440028ed30eba000419081b68037025c7d980031c22006c1d983151e36089c3b685f90c06181c7de8fc11f5e04041098e7e8037025c7d980031c22037c7d880051da604ec61283cd15d20f5c18a84cd165a3c6c2168fb901d609cc00d80508277025c7d980031c22037c7d881b705e612840a38fb90eda0d6c39d85f90bfe181c0c58fbd1f7e3ebc58d80388227021469d8fb502763edc19780df1f6204bc18b40df81be3edc089813b9f6a180c197411381be03147db40fb8c063f0206fc43300123ecc089832f1f6a03ec03e80df1c21044e2fb8fbd0bfa18147d780f31f723efc0898a7f1cfd044e7df87c90fce125473f40f396320df44a284c30319037e06f8da8810b34ec7dd881b0b463ed40898fb1010a11e407941139036044c09cc6031f6d04be229811b8bee3ef2089c433065a3eec40d869d000638440048fb307ca18cc24180f78bfa3efa079c3c7158a0672065c18302aa032c04189950c321bda06dc0db00aa00a407985f901a608fc1ae40f381b600a40bc8055000600142fc8df3047a034a06dc02901b6019c2a9877681b700a41c680db00ce0e6c12b8005082d036e04e802901b635641cd81c481b70a3422483f2805300a404ec05900a900a601482b30b4a0e3400c80c701e6408c749820f013a036a079c029071a006406382a30b4a40141cb838e80531694014809d806a11d471540298b4a03dc0148ff7049a42f415985a5071a006406380f30c42408c0b58d5906fa1cea014c5a50566006474f8e7d1d7617d42ff81f51d72027475880291d6a147468340f78b4a00647c7855b071a083c106409d81ee044c07b80591d2605c40608203107e081c3a282eb046a08e40d885b90fd6052c0a4820b03ee073c33f81bb013a28f2089c05910ed03de0b886210e861fac85e868900b20e3410088790016126a07ac2432005033622b80cc81df000c6a240df805a158a06ec0191f02016480240d1843a11742c6826120d9033610e86e114fd02fe09d8f78816b004c05a40b7806a3ed205acf1b1da603447d840b1875e26d41d640ad88a6061a04ac13900d603940d4811a810f15fc6a4407387fe3a12037c5fb0a960c5a02fc0030071015600c804f8b3e00e2025c3c91661012622982d0808315c429e811e804b120c49280870c661f2c1ad83d710420752011c48b0f8e1164272874d06b60f5c04a4019808206240128019004a3a0401185f700920094020804b012e00741c0805e80930094020804b009202147eb404b804a00640128e810096013c012804900aa3f646d78fe51fba1154241843d000602da02fc0731fb9012e020802500aa3f646d78fd700de3f72020c0411d0e02b402f8041009603d40e640ad8082017c0d680ad156633ea056c05f02b2017402080230bee012c05680f5055a3a0c74280b50b4a02c205aceb105b237ba058cde507be113474540ad8096017c0d685ff01be0104748405f80be012e02080251d01010605680b50082012c07a80cc815b02c4020c025009600241a280ad006a02d40098d4701ea0102056c04b0026008c05a89a90bee05ac05f8313015902fe012826c816b012c00480dc809f17d4011404b809e02d40d680230096037c30481ae816b012c058c0251fb502a60b580a88097008c2fb804a80b7000c70c404b80b6012c47f81b10fd6387202dc0b1009623fc00582a0809702c402780b501de016c02a81ed01ee169405f804b07220a12025c04b004617d47fa40f7a04638ac0e18ff681df000c05a40bf9fda0e4480940b58162013c02a80b48097120c1ed804a816b02d407a815a816b356467384911a9d02c605a804f016207b40128d46816302c4012840b07223f7a058c0251fae016e027815900b9013e0128019004a3f6c0128019009e0c9c02d404f809e02c401280191fb502c60128019016202d60128fd8816302c405a80310116009401180190bea3f9205ac025003236ba058c0250032016a02fc0250031016e0128fdd00ab17e401140298dd610c40008409091e08e440f81c10c29008e0148189004a008c014802500aa016c74040558052009402a805b8312006202ac029031200947ec8fe31b5e012402a86031fba000c70c85fd005a20747f24055804a016c7f18029070201547ee80b508ae061c7eb4055804a36bc02480551fae117403f81b10766109c18a8f2280b700a409780251fc63f6402f8fdd00b600a405a8fd7052602c47ef40b59b5e3f747ec806f82be158a02fc02500b63f8c01480551fae17fc0588fe51fbe1c2c0028edc80b700a4012812f009101563ea81be809f00947eb402184260082014c113144200944d4827704560b1416181ad00524034743814d1fd63f6c02f804f200e016c02a806f01be403a02ace8708ba0152037c5fd05e9016e22e85b50b620ecc2f58337201202d4362833d2021013e0128fdb035a) (ReplayFast.packedGroup 6 0x11a2055c01b0add02a600d84048087006c02140a58036068a04cc01b074d025e22a82aa8127006c100408b80360e72042c01b0361020e00d81250c9901ae03583c70e6a024421180b08103006c181407b80361f0a03bc01b04f101b600d806680c705540ab81ab0279018606e8fb2809b0dec14540498d4a08aa020cf7d00b205ec7d7403f84e20552014c3c708c20cea012c48b0221008e00c807a8037006c04e801b0046009418780290492181c205803f0bfe0a9a01fc019018e094c1064029803a23fc00c80c70bf217fc30380a5054e102c024800506dd0096011801d003600640128029007e197447e85ff087e01040dc860709e226fc54383150bf20e045748415009211bc0058120809308fc24582df03e61da2020c5ff087e007447e800508de146c0018236807f006c00c8023004a0e3400e81590b7217e401f804d0bfe181c13283d7008201240028d591aae351c1c38ce6809301240308e29205e0d9c776406180c203741c38e1c80c301847158df3051e14ea030c387038e3bba024c2591fca024c76e4041804a006c0ac8019004617e402685ff007e181c2dc8041000a012406a8f331c063af40308f22809313c405584bd05510106012801b02b2006401185f9009a17fc13286070052355c6a38d55047e08441c98272807f009400f80228053108400f8038804b008c2ff8023003a00a400d8019004a108447e806d087e0d840b885f9082a08b41088607070100962dc8023003a00a4098801b003200946998d4b007e3542012c023003a00a4098801b00320094002804100923f7c7738ffd2042408c0308e2300c62be46dc84cd09e23a2c796828f077901262dc838d003a012477082590c9617e480040498b7200fe1b081710c360d2c3a286ed1002182c0a4807702ba1b042c4825d007e0abc0e782d5081e2ada020c01d00723e047c38f8d1d962704245847e804b181c011c029003600946a78817101a025c00c8f8520363a2402490190046404c0688253202e17ec7ee4023901a406c40b80492032168426080051dca008c7108af907fa0102024ce890b42130400c8f85065a17d480b831b043a09848098049000a3b92024c5f5202e00647c286011fba0b7c11e8211149e1db430f81990f360caa011c0191f0a18a428d848b04863cac3b39013032a008c0b58272804b00a400d8019010200942108039120239ca012c0810052006c01280830cba35646aa8049012e352c2fa8d57047e120c3b3825b1aa2346c0ca83d7015209ca041c083010a022a049c48b08c63862045c0751d1e17ec740408588aa20ec2f283d70ede1534042809701164002041c08308aa17943b780850342022e2dc84550bca1dbc3a2883b071a17d42fd808b1fca145412c408b841e18843058b8302d609cc8104085882a17d421f85fb08020e02041ce8f0106025c2fa85fb000a3b847778edd1dda171411f848306021dbc0fe8827046101266aa85fb1a8d009604080290036012404282111a8e197404b8d4b0052114c1498d510c0200946ab40858cba025c6a5801b0052114c1308d511252074c3a284bf04e501260248085000a0a4c22989290326074c3a28483090a3bb477382730c0205ac1638edc810b064c242800508dd0126024813481073a342d08e928093025c19680491c3a24a40028ee105fa0fc47ec860120050206014801b061e020400488fe810300640638081202202141538e8708aa020c124817104c2036410780a50bf6102a041c455010605ac06c85f50149020e17a85eb01061664500864f06b613fc0524085841a120c17a84550e4e00941244081864e0832014c01b00320204049830f018e2034106831d001223fc01486bd07a60fbc1248343054e02640b884490c02029406c840b01b64042014c29f010a404401480310816022c10f40858b4a000c00c80c705ea0464250808b0e86403c0d781b3010a0812049c081003610dc7fb8349012e3fa47f680191efe3a0c0498ff30636035c7fa80d902d605c47f78273010618ec2b840d9843a163c10286710561035e00c8f7f019a00947f74093812e3fa400c8f7f0bea17ec7fa85811fad020604082f50cba03141a4408180360064040830f018e083418e85ff054e17e4079824904a6181c205408582e20922040c01d003602140408d490bf2049a040c019018a3dfc04086070bfe13c42fc8fd71fea2be45748ff304220dfc2ad40819d063c940498063184a0f34574800503b6386c1eb8edf01020cc40858645049d024e00c8f7f1e4a36c422590b306ae181c7eb4089800a000c0f040859ab203147fb404d803e17ac27381e315d2013200fc5ff15f2139c08f401b8036007c0bd406da03a1684811401f80da03f40368085012e006c0038d4b0126006c0368189010a001c0448d47001a007c04b85b919a63524673802d01ae355406c83851aa20ae40838d4f0bfe0b6c6ab822f1a36194423382270c4e1b5c0a38915100214c423e83bb025a161206cc097000e060c39d8083132a131c37b83830c760fb42b840d780da006c042800d0312001c6738cd3005a17e42fa8d4f1aae120c00084ab02da3542044c01b00da17f40428051000e17dc04b860301110216042800d0035021600d806d000e19740c486030036005400880848127006c302809301ae1814036801b0c02092c2fd8007012e))) (q (q (ReplayFast.packedGroup 6 0xcc11e804180823a12023c047006634ec0018fb51c2217fc25a8fbe808f00cc2fc823d01a60152019cd0d003a3b8402380dd1dc63ba40718ecb01123b7c0688069000600ca044c089000600cc0364047803a3b84071817b1da60274777821b1be6011c2ff8eec81c700640038ed281bb02c410d8df280ff01547b74069814a42644df831509e20f5c1d9834f00d201fa061c23f008102ee0cc8070817300647da40a7814e046204bc28f0269000607580ed0001024e3ac8092811f15840494063847a0102017c02f1b51014600c8fb28093083c07e4043847e0402020c20f023100fe22a8112806302740188049007e010c1a280bb008205ec03180b9000e01442fb85fd011e107c6c3900d1b06025c682408f811e3fd40478feb0906045c05fc00d0741023e2298099071602aa018c043068a00fc05d80410c0a023c0bd80630172001c02885f70bfa358405f803119aa0edc6ae4031a06e40cc6e18031018502fe0d99037206a40cc6e1848300620762047c605017d010e04e860500863ebc04e8043007e0104302817b00c617dc04780150171023e04780152061023e06e808f002a40e206ec0151b89023e1db81b3002a40f201fc603007e18147ee403f81ba02ec30280e300a217f42fb808f030600fc066c90f019902e605d8183000e010438180b90b56054a071c09d0091037604e817b009218140bd809d0c063f1a05dc09d0176012430280bb1f5d036670880cf836e01b2064c0191ef902ee05d85f70bfa00540ac80110c061c0c1d9862307ae010406480d901ca43640678ef90f82249477e40cf814a42640b680cf20b9036609080a500fe42643e085d7019e4202064c0410c0a010c81d8ef11d2e40fc5329030817717dc301801502f6018c0038159008202ec036831906360ae40b040bb8c0a010c6ad408f834e05f419140638c0a06b451080f9123a17dc115800d0581012602485f7008604e47de8453013203da024c0411f61010e1f18fb300c617dc02187031ff1010e04780490b5605ec00383b30082180c02180b9830629c43e78596811f01242d5817b0c06018c020904d0bee0f0c2fe80c9000e060c53887c50b2d01260bd804901721c0c27a86230176038c0738545059616c4047868d0ba2077a05cc0631ff101260bd860300c601040c48049209a02e4830408f852e1a3417780e880c717dc031860502f606ac0d3808f030601442fe803f019b00340aa81c9060e08aa01fc1830cc2004401f408f80c6180c0bd81ad008217f404780c9a0aa414474e904f0352415a047c71f00fe0edc6e98d9b0426059a031c063011e0edc301817b0bee03e4485804380fe010c2a7869720d102ee1408295052e04f40dc8150811f01047f4406380823fa40478063019202e61d9860502f626a4510891d02fa06442fb854f045620ac07f83d4811f0124031c17b01f2335a024c60502f6253451085b5123a0122020c18f00c605ec2fe80b9013a3ed405d8041011e3eca020c60500c6010205fc09d1f5d02ee04e80b90bfa180c302806302f63dc40cd8f731ef639c405f85f706e23ef40d48f7681730274031817b023602e4302806302f6063c7da85fd0c0602ec7e38fd301ca42cc58d8ed90016070205dc06302f617f40c78fbf090601b415e808c81731814031817b0c0617f40c78fb501720d1406c85f701e634c205cc5f71f7a024c05d87e71ee200e40cd8f771ef6125405c40bb8bee3ef405d8fd11f923f540e08115020204341408241099a214205dc5f71f7a068470880bb0006350205dc0b9019a03ba05cc00319f1018e301806300320712031c015038e02e42fb82b5001a009c0c78123080e1ae403181dd00220b8c34580dc817300441a183d1079e0d040e380070bfa032c05d817f02fa064405c8389036204fc26486b70b4e1a3205cc1c7017605f40bf81910686063c2ae8bdf001a058c14d8685017102ee1a183cf07e60d0400385fd0196063c0068015121e054c2d58389174a15743a3812b0bb21a1c05d41c783e200340c780a8838b063c02e80668387121408841c1834238420dfc01d1fb106ee1738fda8373082407ec0fd03f500a623c802881c3003c07041b388a601fa0d8c93b09d906be22a80a08037006c3f441a98036091a056c01b0159008600d8020830f006c0c341a380360b820b3c01b02cd011600d80448343006c192419d80360dca0ccc01b0465065600d85c082f3006c0bc4193803612ca0c6c01b0821043600d810c8303006c10b416d80360bfa0b5c01b05d5058600d834c82bf006c176415d803607a20adc01b0885055e00d882c829b006c34f414b80361b9a015c01b0055051e00d844080ff006c03f413b803616b209ac01b07ed04ce00d867e825b006c290412780360ea2092c01b0735048600d84d4823f006c3264119803608ea08ac01b0229044e00d82e48223006c0b040e58036080a048c01b03f101ae00d82c8809b006c24c4029822217e403585f9078e0b3c09980e5012204fc0268028822303142fc801d024d042e00e8fb2820f006c1d14105803609a2080c01b093903f600d826e81d7006c10340e19c22037e016806c805f00bc03640678036023403340dd81ce0cfc07040d982ee3dca069c01b01a5035e00d82508183006c06040d58fc63862068c01b0e0d031e00d852e817302e407440b18036) (ReplayFast.packedGroup 6 0x940188035005600146ac402b82b605140bd80210122029406080d700da023c093883d21320b540da8065043208540158bcb048a1dd43b9877b0f0a0a4409940358012008c009814502f600840b886b5000a04147734031828a05ec010803102e204a2018c0250296023c85e87e5043208540a48129028a05ec01080c1039e035c16a803b02621b0403c40258012008c0a2817b00420164749809b09223a1c0b68102801305140bd802100b20d14007802500123a4c7458de502e2021417b829d0fd63a1a004c0250026003c0a2817b004200c400486b502b601b402280d480630094007814502f600840188e2302e2024c2fd8e26806301b40a2817b0042009401a80090d6a004c04980450bf64032012c013028a05ec010805903ca012c00486ad08920a346a64013806e009400980eb0e2a00e40188455023e0ecc01f8043041e02040de80a0807f05140bd802101ca436452b8455023e14140838413022214a425480eb0e2a04c45f88edd0f1a056c10786f902de02f404f40138c02004a01cc103006300e40188013007e18040a2817b0042028c00e8e8704c63a0201fc031004a049414c40399d0600c60188037804a00ce017806d1fd615d41cf40318026009422a81c30046006c00486011a8d0096009801d1a9e00147728e89003618047ee401b828a05ec0318020802700740a2817b0042004c80c8d4f003a000c00480051c42008c0128ee4802705140bd802100b2004c7fb902f028a05ec01080e521b20164749845500362f0c1b18022802700c40098e9108aa355c00480050046070c776401381ca4364019845500362f0c0118013083100ce0a2817b004203ac67d8003000a37941f88e56806335241ee802f1fd61244004802280530cb4014845500de00c477181c3068d00c6009845500de008c04c836a805300a4743402f84aa05b4043402180da014407290d9004200c47e0802f1f6a023426b828d089239fc1f98a571f6100be0288085004200c40178fb1012a0d54011402f80920142010c01d1f6e00bc01080371e3600cc6d480531cfd00ce1f984491cfe083c0ff402180423ebc01780b500463ec478d84db02ae04b47df85f51f7900be7e0802f00663ed47d8812f030d00be0198fb51e3601f4017403780423eba019c145071a02ea010c14500423ed401b8039006601c201cc03700423ed40288fb10062016c73f403780423ed4028806d06b200dc78d83f30062112402b40218042014402a8e7e804300840288023005b039405290d92132155a010c02101c201446d48e7f00fa0152010c02100a23ed401c802d01c2014411190d91b522c541f940219f6a01447d88021007200fa02dc45500af0a347e04055808e3ec201ccfb5028a136426b803900e1014600e8fb68093011c73f403980623f02011c023007200d40b94039803a01247fd8023007205ec1f5806080930074011803902f63fec03080731fd1009e0068026807300e400c8fb31ff200340588e1c80730e34011cd4b007201247fe80231fb200647c0816b000a3b8430080f4804700640118f808093001c7d9403980723fe47f48e85003a3fec023c455030d00e60018ff90daa387406f8db28067031c7d8402d801e1e42014c0210032007c73980591d2633ec26b80030532068c6f240219d06007c73f817b0bf6152c3028e9307b2365c0d680f919f5007e744801d8c0e007400f802100a2007c01081bf003a3ecc7c080290bfe400a014c01d01863a12011c171021e023a010c067003f007c0168020803f008400f802900fe008c05c800b0032022a014c033007200640c4803301b1008600f80c9132e3eba00fc021003e00a47eb85f90bfe3f8c7f280471fbe05c41b08146808f008401485ff1fca067476e8043800a351a010c029003e00842fc85ff1fe6010c7fa40218bf2008411f80c302023a3a010c5ff0bf240ac0108e90805305140bd80691f5d007e014801f018a01247ed817900b500a600f8049037d007e00f801d1a95007e6a38029003e180c67381a11a9a0f1c18a8056805300cc6a3401f805217fc00f4029800e00a200fc6030bf200a4035817b00ee011c02a801f001a05e41d0404780f600a40bd85f90306242c0238661034e033203dc5f900ee00a40bd827102ca055203bc011005101ae0148067805a06fa02ac19701e100a6014805500fe180c5418066803f007c6ae4069805a1dfc0114057833e346c23381148093001401140338016008a016c011004717fc00fc033003e008c0bd802d009209042458193041206940aa816502c603ac0c6806b0e3a1aa414080b302120bc2024c169003d0106120817b0306055410490890ed24264410824100ad00b60208049003e00b405f4049906e007a023c5ff0195010603d8023803a122400fc033003e08f40118047003a0102023c01906a5008e00f8047006608f400c85f9004613c40698076804717e4011823d0032012481681011f1d0126011823d00d2012203bc03915f205da024c01900923e3a034c097014d012600c80971e2d007e07d80891f760124019810b008e19a40348fb10bfe3efc24580771f72007c06c40898216011c01980fb0cd217fc7df851302860f5c14489bf1e35012669d8003008e022401c86031cfe012414480af1e3502260c4804680d300a4023c047003a3ecc00e80191f02)) (q (ReplayFast.packedGroup 4 0xe00980190012008c006800280270004027400980020474004801500321562004c015003204dc004400b80ba033a004c0b700d9000e00581051da5000600980370002005c0018009028a05ec010805919a635340a78d58802f004c000802f002e008c0018001015a06542994017801e005c001800919a6013467340178006004c6a4400380da000c0098001002e00bc00180170002006c0238e808037006c00085fb0a95006e00180170106000200bc0130002002418c80290375000e0098001001201b4001831901d61c542068327041e36d4040803d035d000e001806d000205140bd8013004200241bf8075000a0eaa009c017000601b40098d4d0012105a00bc013001202a2009c013028a05ec01080590129004e011802d000300740048001003a154a004c01d0012099c00e8013001205140bd8021004a388400f80eb0dda028c036801b02823f7400b9013165e0ed200bc04b0daa005a012c01d0aa60026009814502f600840048023004a0414018802b02ea386467380db0daa387a018c14502f6008400980250012008c052810502f207ac36a81850302354a015c0130012008c0ae81050c02151c71440258012008c0a2817b004201640988025006200d40ad802b1fce00e4777815f03ad00e60a2817b0042016409880090046) (q (ReplayFast.packedGroup 3 0xcb41ad82b90a0200440c18d47094e34340208d56800b004c00c80010016008c0048003000a114c0e18d0d002234ea002cd550003000402f80190016008c0048003000e0014769814d090a3ee409d818b0dc63ef410482251cfe3ebc22a852d109e0d6c5228fbe80170054001800b0032003c708800d016e02aa006c00b003200340c48da8801b002c00c80e08017000408e4009803a353c00e80011f0a00643994003803a000c0058db7010a0024011801d000600047c280191f6e072c0068e208017007400180011f0a00647db80271fd9002600e84c5000700cc0018013001200640058e108013002401181050731) (ReplayFast.packedGroup 1 0x4c0018001003234ea001c00500020024001810719f5001600980050bf6000400580230006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31468 : (runProg 6 (evenMask 217) (s31468,get4 s31468 0) p31468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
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
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s31468 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3799,(R (R Z7657 u21 21) u85 85),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u121 Z1284 121),Z5306,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z2021,Z6290,Z2021,Z2021⟩,⟨(R u121 (R u113 Z2934 113) 121),Z7067,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨Z353,Z4183,Z7821,Z353⟩,⟨Z1466,Z5576,Z1466,Z1466⟩,⟨Z2202,Z6524,Z2202,Z2202⟩,⟨(R u121 Z3132 121),(R (R (R Z7227 u21 21) u74 74) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z706,Z4773,Z706,Z706⟩,⟨(R u32 Z1640 32),Z5774,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2347,(R (R Z6757 u4 4) u74 74),Z2347,Z2347⟩,⟨Z3385,Z7371,Z3385,Z3385⟩⟩,⟨⟨Z1018,Z5132,Z1018,Z1018⟩,⟨Z1865,(R Z6022 u4 4),Z1865,Z1865⟩,⟨Z2647,(R Z6872 u4 4),Z2647,Z2647⟩,⟨Z3596,(R (R Z7503 u21 21) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3852,(R (R Z7676 u21 21) u85 85),(R u67 Z176 67)⟩,⟨Z1335,Z5372,Z1335,Z1335⟩,⟨(R u112 Z2061 112),Z6390,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R (R Z7111 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4303,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1516 u85 85),Z5645,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2239,Z6596,Z2239,Z2239⟩,⟨(R u118 Z3189 118),(R Z7257 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z763,Z4904,Z763,Z763⟩,⟨(R u96 Z1657 96),Z5840,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),(R Z6784 u4 4),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,Z7421,Z3433,Z3433⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5183,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1893,Z6098,Z1893,Z1893⟩,⟨(R u49 Z2692 49),(R (R Z6934 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3644,Z7543,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z261,Z3873,Z7708,Z261⟩,⟨Z1376,Z5505,Z1376,Z1376⟩,⟨(R u121 Z2112 121),(R (R Z6456 u21 21) u85 85),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3031,Z7148,Z3031,Z3031⟩⟩,⟨⟨(R Z613 u74 74),Z4511,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1556 96),Z5702,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z6664,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3261,Z7298,Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4998,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5871,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2432 112),(R Z6811 u4 4),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3493,Z7443,Z3493,Z3493⟩⟩,⟨⟨Z1193,Z5234,Z1193,Z1193⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,⟨Z2796,(R (R Z6981 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3675,(R (R Z7577 u21 21) u85 85),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z314,Z4027,Z7769,Z314⟩,⟨(R u32 Z1419 32),Z5547,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,(R (R Z6478 u21 21) u85 85),Z2164,Z2164⟩,⟨Z3100,(R Z7191 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4683,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z5743,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2318,(R Z6732 u4 4),Z2318,Z2318⟩,⟨Z3322,(R (R Z7334 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z967,Z5067,Z967,Z967⟩,⟨Z1821,(R (R (R Z5981 u4 4) u21 21) u85 85),Z1821,Z1821⟩,⟨(R u112 Z2475 112),(R Z6836 u4 4),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3534,Z7476,Z3534,Z3534⟩⟩,⟨⟨(R u32 Z1221 32),Z5263,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1992,(R Z6210 u74 74),Z1992,Z1992⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7038 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3756,(R (R Z7639 u21 21) u85 85),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3825,(R (R Z7661 u21 21) u85 85),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1307,Z5330,Z1307,Z1307⟩,⟨Z2027,(R (R Z6304 u21 21) u85 85),Z2027,Z2027⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩,⟨⟨(R Z379 u4 4),Z4207,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1478,Z5581,Z1478,Z1478⟩,⟨Z2208,Z6538,Z2208,Z2208⟩,⟨Z3147,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z724,Z4798,Z724,Z724⟩,⟨(R u96 Z1645 96),Z5785,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),(R Z6764 u4 4),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,Z7376,Z3395,Z3395⟩⟩,⟨⟨Z1030,Z5139,Z1030,Z1030⟩,⟨Z1869,(R Z6034 u74 74),Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6884 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3616,(R (R Z7508 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z187,Z3857,(R (R Z7684 u21 21) u85 85),Z187⟩,⟨Z1355,Z5393,Z1355,Z1355⟩,⟨(R u112 Z2070 112),Z6412,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,(R (R Z7116 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z522,Z4407,Z522,Z522⟩,⟨(R u32 Z1521 32),Z5652,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2247 48),Z6620,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,(R Z7265 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z774,Z4916,Z774,Z774⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5851,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2402 48),(R Z6789 u4 4),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,(R (R Z7426 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z1138,Z5189,Z1138,Z1138⟩,⟨Z1899,Z6120,Z1899,Z1899⟩,⟨(R u118 Z2775 118),(R (R Z6959 u21 21) u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3651,Z7556,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z288,Z3877,Z7729,Z288⟩,⟨Z1388,Z5522,Z1388,Z1388⟩,⟨Z2136,(R (R Z6460 u21 21) u85 85),Z2136,Z2136⟩,⟨(R u121 Z3041 121),Z7155,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z618,Z4531,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5712,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),Z6704,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7305,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5053,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1787 u3 3),Z5943,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2453,(R (R (R Z6819 u4 4) u21 21) u85 85),Z2453,Z2453⟩,⟨Z3500,Z7450,Z3500,Z3500⟩⟩,⟨⟨(R Z1198 u85 85),Z5241,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1957,Z6164,Z1957,Z1957⟩,⟨Z2807,Z6989,Z2807,Z2807⟩,⟨Z3697,Z7582,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4075,Z7776,(R Z322 u3 3)⟩,⟨(R u32 Z1426 32),Z5559,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2179,(R (R Z6484 u21 21) u85 85),Z2179,Z2179⟩,⟨Z3105,(R Z7196 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4697,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z5748,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2334,(R Z6737 u4 4),Z2334,Z2334⟩,⟨Z3326,(R (R Z7339 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5071,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1845,(R Z5986 u4 4),Z1845,Z1845⟩,⟨(R u112 Z2479 112),(R Z6846 u4 4),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3555,Z7486,Z3555,Z3555⟩⟩,⟨⟨(R u96 Z1238 96),Z5267,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2003,(R Z6230 u74 74),Z2003,Z2003⟩,⟨(R Z2866 u54 54),(R Z7045 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3761,(R (R Z7643 u21 21) u85 85),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3829,(R (R Z7666 u21 21) u85 85),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1316,Z5339,Z1316,Z1316⟩,⟨(R u48 Z2039 48),Z6328,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7095 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z4229,Z404,Z404⟩,⟨(R Z1487 u21 21),Z5585,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2223,Z6568,Z2223,Z2223⟩,⟨Z3164,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3164,Z3164⟩⟩,⟨⟨Z738,Z4843,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5816,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),(R Z6771 u4 4),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3417,Z7395,Z3417,Z3417⟩⟩,⟨⟨Z1037,Z5144,Z1037,Z1037⟩,⟨Z1875,(R (R Z6053 u21 21) u85 85),Z1875,Z1875⟩,⟨Z2673,Z6893,Z2673,Z2673⟩,⟨Z3620,Z7514,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,Z7688,(R u1 Z201 1)⟩,⟨(R Z1359 u74 74),Z5409,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2076 112),Z6440,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,Z7127,Z3018,Z3018⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4459,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5665,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z6632,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3234,(R Z7277 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4926,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1734 u2 2),Z5859,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2406 48),(R Z6793 u4 4),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R (R Z7431 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R Z1142 u85 85),Z5202,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6124 u21 21) u85 85),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z6972 u21 21) u85 85),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3656,(R (R Z7568 u21 21) u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3881,Z7735,(R (R Z295 u66 66) u69 69)⟩,⟨Z1407,Z5527,Z1407,Z1407⟩,⟨Z2143,(R (R Z6464 u21 21) u85 85),Z2143,Z2143⟩,⟨Z3054,Z7171,Z3054,Z3054⟩⟩,⟨⟨Z632,Z4575,Z632,Z632⟩,⟨(R u32 Z1575 32),Z5716,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2305,(R Z6716 u4 4),Z2305,Z2305⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7319,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5059,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1796,(R Z5958 u4 4),Z1796,Z1796⟩,⟨(R u48 Z2461 48),(R (R (R Z6823 u4 4) u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3506,Z7460,Z3506,Z3506⟩⟩,⟨⟨(R u32 Z1206 32),Z5252,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1967 118),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2821,Z7003,Z2821,Z2821⟩,⟨Z3704,Z7612,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4119,Z7794,(R u67 Z332 67)⟩,⟨(R u96 Z1440 96),Z5564,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2186 u74 74),(R (R Z6489 u21 21) u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3113,(R Z7202 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z678,Z4727,Z678,Z678⟩,⟨Z1624,Z5762,Z1624,Z1624⟩,⟨Z2339,(R Z6745 u4 4),Z2339,Z2339⟩,⟨Z3333,Z7344,Z3333,Z3333⟩⟩,⟨⟨Z993,Z5091,Z993,Z993⟩,⟨Z1852,(R Z5996 u4 4),Z1852,Z1852⟩,⟨(R u112 Z2483 112),(R Z6854 u4 4),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3564,Z7490,Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1245 96),Z5287,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2009,(R (R Z6247 u21 21) u85 85),Z2009,Z2009⟩,⟨Z2872,Z7054,Z2872,Z2872⟩,⟨Z3765,(R (R Z7648 u21 21) u85 85),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3842,(R (R Z7671 u21 21) u85 85),(R u67 Z172 67)⟩,⟨Z1324,Z5368,Z1324,Z1324⟩,⟨(R u48 Z2047 48),(R (R Z6355 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2976 121),(R (R Z7107 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z475,Z4249,Z475,Z475⟩,⟨Z1511,Z5601,Z1511,Z1511⟩,⟨Z2229,Z6580,Z2229,Z2229⟩,⟨(R Z3180 u54 54),(R Z7242 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z747,Z4880,Z747,Z747⟩,⟨(R u96 Z1653 96),Z5833,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),(R Z6780 u4 4),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3427,Z7409,Z3427,Z3427⟩⟩,⟨⟨Z1095,Z5160,Z1095,Z1095⟩,⟨Z1885,Z6066,Z1885,Z1885⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6906 u74 74),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3637,Z7528,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3866,Z7697,(R Z218 u21 21)⟩,⟨Z1371,Z5416,Z1371,Z1371⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6450 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7142,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z586 u4 4),Z4491,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1535 32),Z5690,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),Z6648,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3252,(R Z7291 u74 74),Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4946,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z5865,Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R Z6803 u4 4),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3463,Z7437,Z3463,Z3463⟩⟩,⟨⟨Z1167,Z5217,Z1167,Z1167⟩,⟨Z1937,Z6137,Z1937,Z1937⟩,⟨Z2787,(R (R Z6976 u21 21) u85 85),Z2787,Z2787⟩,⟨Z3665,(R (R Z7572 u21 21) u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z300,Z3886,Z7741,Z300⟩,⟨Z1411,Z5537,Z1411,Z1411⟩,⟨Z2154,(R (R Z6468 u21 21) u85 85),Z2154,Z2154⟩,⟨Z3078,(R Z7178 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R Z639 u9 9),Z4649,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1579 32),Z5733,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,(R Z6723 u4 4),Z2313,Z2313⟩,⟨Z3318,Z7325,Z3318,Z3318⟩⟩,⟨⟨Z936,Z5063,Z936,Z936⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z5970 u4 4),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2471 48),(R (R (R Z6828 u4 4) u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3515,Z7468,Z3515,Z3515⟩⟩,⟨⟨(R u32 Z1215 32),Z5259,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1978,(R Z6198 u74 74),Z1978,Z1978⟩,⟨(R (R Z2834 u115 115) u117 117),Z7013,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3719,(R (R Z7634 u21 21) u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4161,Z7807,(R u67 Z343 67)⟩,⟨(R u96 Z1451 96),Z5569,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2191,Z6496,Z2191,Z2191⟩,⟨Z3120,(R Z7208 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z694,Z4745,Z694,Z694⟩,⟨(R u32 Z1632 32),Z5768,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2343,(R (R Z6751 u4 4) u74 74),Z2343,Z2343⟩,⟨Z3341,Z7355,Z3341,Z3341⟩⟩,⟨⟨(R Z1014 u4 4),Z5110,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1857,(R Z6008 u4 4),Z1857,Z1857⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6861 u4 4),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3589,Z7497,Z3589,Z3589⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5298,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2016,Z6268,Z2016,Z2016⟩,⟨(R u121 (R u113 Z2927 113) 121),Z7060,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,⟨Z3773,(R (R Z7652 u21 21) u85 85),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3820,(R (R Z7658 u21 21) u85 85),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u121 Z1287 121),Z5309,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2022,Z6292,Z2022,Z2022⟩,⟨(R u121 (R u113 Z2936 113) 121),(R (R Z7070 u21 21) u85 85),(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩⟩,⟨⟨(R Z374 u4 4),Z4187,Z7841,(R Z374 u4 4)⟩,⟨Z1472,Z5577,Z1472,Z1472⟩,⟨Z2203,Z6528,Z2203,Z2203⟩,⟨(R u121 Z3137 121),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4778,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1642 32),Z5777,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),(R (R Z6758 u4 4) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3392,Z7373,Z3392,Z3392⟩⟩,⟨⟨Z1019,Z5133,Z1019,Z1019⟩,⟨Z1866,(R Z6024 u4 4),Z1866,Z1866⟩,⟨Z2648,(R Z6878 u4 4),Z2648,Z2648⟩,⟨Z3613,(R (R Z7504 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3854,(R (R Z7677 u21 21) u85 85),(R u67 Z177 67)⟩,⟨Z1338,Z5374,Z1338,Z1338⟩,⟨(R u112 Z2064 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R (R Z7112 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z512,Z4375,Z512,Z512⟩,⟨(R Z1517 u85 85),Z5646,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2240,Z6600,Z2240,Z2240⟩,⟨(R u118 Z3192 118),(R Z7258 u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z771,Z4909,Z771,Z771⟩,⟨(R u96 Z1658 96),Z5842,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),(R Z6785 u4 4),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,(R (R Z7423 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R Z1121 u54 54),Z5184,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1894,Z6100,Z1894,Z1894⟩,⟨(R u49 Z2693 49),Z6935,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3645,Z7544,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z262,Z3874,Z7709,Z262⟩,⟨Z1380,Z5508,Z1380,Z1380⟩,⟨(R u121 Z2115 121),(R (R Z6457 u21 21) u85 85),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3032,Z7149,Z3032,Z3032⟩⟩,⟨⟨(R Z614 u74 74),Z4513,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1557 96),Z5704,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),Z6668,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3262,Z7300,Z3262,Z3262⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5001,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5872,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2435 112),(R Z6815 u4 4),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3495,Z7444,Z3495,Z3495⟩⟩,⟨⟨(R Z1195 u85 85),Z5235,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u118 Z1953 118),Z6156,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2797,Z6982,Z2797,Z2797⟩,⟨Z3677,Z7578,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z315,Z4053,Z7770,Z315⟩,⟨(R u32 Z1420 32),Z5548,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,(R (R Z6480 u21 21) u85 85),Z2167,Z2167⟩,⟨Z3101,(R Z7192 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4685,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5744,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2319,(R Z6733 u4 4),Z2319,Z2319⟩,⟨Z3323,(R (R Z7335 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u67 Z968 67),Z5068,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1830,(R (R (R Z5982 u4 4) u21 21) u85 85),Z1830,Z1830⟩,⟨(R u112 Z2476 112),(R Z6839 u4 4),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3536,Z7477,Z3536,Z3536⟩⟩,⟨⟨(R u96 Z1229 96),Z5264,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1993,(R Z6212 u74 74),Z1993,Z1993⟩,⟨Z2840,(R Z7040 u74 74),Z2840,Z2840⟩,⟨Z3758,(R (R Z7640 u21 21) u85 85),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3826,(R (R Z7663 u21 21) u85 85),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1312,Z5332,Z1312,Z1312⟩,⟨Z2028,Z6314,Z2028,Z2028⟩,⟨Z2958,(R (R Z7083 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z380,Z4209,Z380,Z380⟩,⟨Z1479,Z5582,Z1479,Z1479⟩,⟨Z2209,Z6548,Z2209,Z2209⟩,⟨(R u121 Z3150 121),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z735,Z4812,Z735,Z735⟩,⟨(R u96 Z1646 96),Z5786,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),(R Z6766 u4 4),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,Z7380,Z3397,Z3397⟩⟩,⟨⟨Z1031,Z5140,Z1031,Z1031⟩,⟨Z1870,Z6046,Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6889 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3617,(R (R Z7509 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3858,(R (R Z7685 u21 21) u85 85),(R Z193 u66 66)⟩,⟨(R Z1356 u74 74),Z5394,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2071 112),Z6420,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R (R Z7117 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z531,Z4411,Z531,Z531⟩,⟨(R u32 Z1522 32),Z5653,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),Z6624,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3222,(R Z7268 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z775,Z4921,Z775,Z775⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5852,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2403 48),(R Z6790 u4 4),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3445,(R (R Z7427 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R u118 Z1139 118),Z5192,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6121 u21 21) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u118 Z2776 118),Z6962,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3652,Z7565,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z289,Z3878,Z7732,Z289⟩,⟨Z1397,Z5524,Z1397,Z1397⟩,⟨Z2138,(R (R Z6461 u21 21) u85 85),Z2138,Z2138⟩,⟨Z3044,Z7161,Z3044,Z3044⟩⟩,⟨⟨Z621,Z4541,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5713,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),Z6708,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7308 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5056,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5951,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2456 48),(R (R (R Z6820 u4 4) u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3501,Z7452,Z3501,Z3501⟩⟩,⟨⟨Z1199,Z5242,Z1199,Z1199⟩,⟨(R u118 Z1958 118),Z6168,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2810 u51 51),Z6999,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3699,Z7602,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4097,Z7779,(R Z323 u3 3)⟩,⟨(R u32 Z1430 32),Z5560,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2183,(R (R Z6486 u21 21) u85 85),Z2183,Z2183⟩,⟨Z3107,(R Z7199 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z671,Z4711,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5749,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2336,(R Z6740 u4 4),Z2336,Z2336⟩,⟨Z3327,(R (R Z7340 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z989,Z5072,Z989,Z989⟩,⟨Z1846,(R Z5988 u4 4),Z1846,Z1846⟩,⟨(R u112 Z2480 112),(R Z6848 u4 4),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3559,Z7487,Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1241 96),Z5272,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2004,Z6244,Z2004,Z2004⟩,⟨(R u118 Z2867 118),(R Z7046 u74 74),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3762,(R (R Z7644 u21 21) u85 85),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3830,(R (R Z7667 u21 21) u85 85),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1317,Z5357,Z1317,Z1317⟩,⟨(R u48 Z2041 48),Z6348,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7099,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z405,Z4231,Z405,Z405⟩,⟨(R Z1490 u21 21),Z5586,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2226,Z6572,Z2226,Z2226⟩,⟨Z3165,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z739,Z4848,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5824,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),(R Z6772 u4 4),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3418,Z7396,Z3418,Z3418⟩⟩,⟨⟨Z1038,Z5145,Z1038,Z1038⟩,⟨Z1879,(R (R Z6054 u21 21) u85 85),Z1879,Z1879⟩,⟨Z2674,Z6898,Z2674,Z2674⟩,⟨Z3632,Z7521,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3862,Z7689,(R u1 Z205 1)⟩,⟨Z1360,Z5410,Z1360,Z1360⟩,⟨Z2083,Z6444,Z2083,Z2083⟩,⟨(R (R Z3020 u51 51) u57 57),Z7128,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4471,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5671,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z6640,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3235,(R Z7280 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4929,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5861,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2407 48),(R (R (R Z6794 u4 4) u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R (R Z7432 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z1148,Z5203,Z1148,Z1148⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z6973 u21 21) u85 85),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3658,(R (R Z7569 u21 21) u85 85),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3883,Z7737,(R (R Z296 u66 66) u69 69)⟩,⟨Z1408,Z5528,Z1408,Z1408⟩,⟨Z2144,(R (R Z6465 u21 21) u85 85),Z2144,Z2144⟩,⟨Z3067,Z7172,Z3067,Z3067⟩⟩,⟨⟨Z633,Z4577,Z633,Z633⟩,⟨(R u32 Z1576 32),Z5720,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2307,(R (R (R Z6719 u4 4) u21 21) u85 85),Z2307,Z2307⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7320 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5060,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u67 Z1798 67),(R Z5960 u4 4),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2462 48),(R (R (R Z6825 u4 4) u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,Z7465,Z3510,Z3510⟩⟩,⟨⟨(R u32 Z1209 32),Z5253,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1969 118),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2822,Z7006,Z2822,Z2822⟩,⟨Z3706,Z7616,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4121,Z7800,(R u67 Z333 67)⟩,⟨(R u96 Z1444 96),Z5565,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2187 u74 74),(R (R Z6490 u21 21) u85 85),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3114,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3114,Z3114⟩⟩,⟨⟨Z679,Z4734,Z679,Z679⟩,⟨(R u32 Z1627 32),Z5764,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2340,(R Z6746 u4 4),Z2340,Z2340⟩,⟨Z3335,Z7345,Z3335,Z3335⟩⟩,⟨⟨Z996,Z5097,Z996,Z996⟩,⟨Z1853,(R Z6002 u4 4),Z1853,Z1853⟩,⟨(R u112 Z2484 112),(R Z6857 u4 4),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3572,Z7492,Z3572,Z3572⟩⟩,⟨⟨(R u96 Z1247 96),Z5289,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2010,(R (R Z6248 u21 21) u85 85),Z2010,Z2010⟩,⟨Z2891,(R (R Z7056 u21 21) u85 85),Z2891,Z2891⟩,⟨Z3767,(R (R Z7649 u21 21) u85 85),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3847,(R (R Z7672 u21 21) u85 85),(R u67 Z173 67)⟩,⟨Z1325,Z5369,Z1325,Z1325⟩,⟨(R u48 Z2048 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z2978 121),(R (R Z7108 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z478,Z4259,Z478,Z478⟩,⟨(R Z1513 u85 85),Z5603,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2236,Z6588,Z2236,Z2236⟩,⟨Z3181,(R Z7247 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z748,Z4900,Z748,Z748⟩,⟨(R u96 Z1654 96),Z5834,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6781 u4 4) u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3428,(R (R Z7411 u21 21) u85 85),Z3428,Z3428⟩⟩,⟨⟨Z1107,Z5167,Z1107,Z1107⟩,⟨Z1886,Z6090,Z1886,Z1886⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6908 u74 74),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3639,Z7531,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z247,Z3868,Z7698,Z247⟩,⟨Z1372,Z5417,Z1372,Z1372⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6452 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u121 Z3026 121),Z7143,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z588,Z4501,Z588,Z588⟩,⟨(R u96 Z1546 96),Z5692,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),Z6650,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3258,(R Z7292 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4971,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5866,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2429 112),(R (R (R Z6806 u4 4) u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3465,Z7438,Z3465,Z3465⟩⟩,⟨⟨(R Z1172 u21 21),Z5224,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1942,Z6139,Z1942,Z1942⟩,⟨Z2789,(R (R Z6978 u21 21) u85 85),Z2789,Z2789⟩,⟨Z3668,(R (R Z7574 u21 21) u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z308,Z3981,Z7747,Z308⟩,⟨Z1412,Z5541,Z1412,Z1412⟩,⟨Z2155,(R (R Z6470 u21 21) u85 85),Z2155,Z2155⟩,⟨Z3080,(R Z7181 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R Z640 u9 9),Z4653,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1580 32),Z5738,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,(R Z6724 u4 4),Z2314,Z2314⟩,⟨Z3319,Z7326,Z3319,Z3319⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5064,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1818,(R Z5974 u4 4),Z1818,Z1818⟩,⟨(R u112 Z2472 112),(R Z6830 u4 4),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3528,Z7471,Z3528,Z3528⟩⟩,⟨⟨(R u32 Z1216 32),Z5260,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1988,(R Z6200 u74 74),Z1988,Z1988⟩,⟨(R (R Z2835 u115 115) u117 117),Z7014,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3733,(R (R Z7635 u21 21) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4167,Z7812,(R u67 Z344 67)⟩,⟨(R u96 Z1452 96),Z5570,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2193,Z6504,Z2193,Z2193⟩,⟨Z3121,(R Z7212 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z695,Z4751,Z695,Z695⟩,⟨(R u32 Z1633 32),Z5770,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2344,(R (R (R (R Z6752 u4 4) u21 21) u74 74) u85 85),Z2344,Z2344⟩,⟨Z3361,Z7359,Z3361,Z3361⟩⟩,⟨⟨(R Z1015 u4 4),Z5116,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1858,(R Z6014 u4 4),Z1858,Z1858⟩,⟨Z2628,(R Z6863 u4 4),Z2628,Z2628⟩,⟨Z3591,Z7499,Z3591,Z3591⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5303,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2017,Z6272,Z2017,Z2017⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7061,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,⟨Z3774,(R (R Z7653 u21 21) u85 85),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3821,(R (R Z7659 u21 21) u85 85),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u121 Z1293 121),Z5311,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z2024,(R (R Z6301 u21 21) u85 85),Z2024,Z2024⟩,⟨(R u121 (R u113 Z2937 113) 121),Z7072,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z377,Z4189,Z7850,Z377⟩,⟨Z1473,Z5578,Z1473,Z1473⟩,⟨Z2204,Z6532,Z2204,Z2204⟩,⟨(R u121 Z3143 121),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4779,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1643 96),Z5778,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),(R (R Z6761 u4 4) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3393,Z7374,Z3393,Z3393⟩⟩,⟨⟨Z1025,Z5137,Z1025,Z1025⟩,⟨Z1867,(R Z6026 u4 4),Z1867,Z1867⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6880 u4 4),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3614,(R (R Z7505 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z185,Z3855,(R (R Z7682 u21 21) u85 85),Z185⟩,⟨Z1342,Z5375,Z1342,Z1342⟩,⟨(R u112 Z2065 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R (R Z7114 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z518,Z4379,Z518,Z518⟩,⟨(R Z1518 u85 85),Z5649,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2241,Z6608,Z2241,Z2241⟩,⟨(R u118 Z3193 118),(R Z7259 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z772,Z4910,Z772,Z772⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5847,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2389 112),(R Z6786 u4 4),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,(R (R Z7424 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨Z1133,Z5185,Z1133,Z1133⟩,⟨Z1896,Z6108,Z1896,Z1896⟩,⟨(R u49 Z2698 49),Z6943,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3647,Z7549,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z263,Z3875,Z7711,Z263⟩,⟨Z1383,Z5520,Z1383,Z1383⟩,⟨(R u121 Z2121 121),(R (R Z6458 u21 21) u85 85),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3035,Z7150,Z3035,Z3035⟩⟩,⟨⟨Z616,Z4523,Z616,Z616⟩,⟨(R u96 Z1558 96),Z5706,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z6672,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,Z7301,Z3264,Z3264⟩⟩,⟨⟨Z883,Z5007,Z883,Z883⟩,⟨Z1765,(R Z5875 u4 4),Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R Z6816 u4 4),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3496,Z7445,Z3496,Z3496⟩⟩,⟨⟨(R Z1196 u85 85),Z5236,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1955,Z6160,Z1955,Z1955⟩,⟨Z2801,Z6983,Z2801,Z2801⟩,⟨Z3679,Z7580,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z316,Z4055,Z7773,Z316⟩,⟨(R u32 Z1424 32),Z5549,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2170,(R (R Z6482 u21 21) u85 85),Z2170,Z2170⟩,⟨Z3103,(R Z7193 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R Z668 u69 69),Z4689,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1602 96),Z5745,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,(R Z6735 u4 4),Z2326,Z2326⟩,⟨Z3324,(R (R Z7336 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u67 Z970 67),Z5069,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R Z1843 u4 4),(R (R (R Z5983 u4 4) u21 21) u85 85),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2477 112),(R Z6841 u4 4),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3540,Z7478,Z3540,Z3540⟩⟩,⟨⟨(R u96 Z1232 96),Z5265,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1996,(R Z6224 u74 74),Z1996,Z1996⟩,⟨(R Z2864 u54 54),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3759,(R (R Z7641 u21 21) u85 85),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3827,(R (R Z7664 u21 21) u85 85),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1313,Z5336,Z1313,Z1313⟩,⟨(R u48 Z2035 48),Z6325,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,Z7084,Z2959,Z2959⟩⟩,⟨⟨Z400,Z4211,Z400,Z400⟩,⟨Z1482,Z5583,Z1482,Z1482⟩,⟨Z2212,Z6560,Z2212,Z2212⟩,⟨(R Z3155 u117 117),(R (R (R Z7234 u21 21) u74 74) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z736,Z4822,Z736,Z736⟩,⟨(R u96 Z1647 96),Z5787,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z6767 u4 4) u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,Z7387,Z3399,Z3399⟩⟩,⟨⟨Z1035,Z5141,Z1035,Z1035⟩,⟨Z1871,Z6048,Z1871,Z1871⟩,⟨Z2671,Z6891,Z2671,Z2671⟩,⟨Z3618,(R (R Z7510 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3859,(R (R Z7686 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R Z1357 u74 74),Z5400,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u112 Z2073 112),Z6424,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,Z7122,Z3006,Z3006⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4419,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5658,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),Z6628,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3228,(R Z7269 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z777,Z4923,Z777,Z777⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨(R u48 Z2404 48),(R Z6791 u4 4),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3446,(R (R Z7428 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R u118 Z1140 118),Z5196,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6122 u21 21) u85 85),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u118 Z2780 118),Z6963,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3653,Z7566,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z293,Z3879,Z7733,Z293⟩,⟨Z1400,Z5525,Z1400,Z1400⟩,⟨Z2140,(R (R Z6462 u21 21) u85 85),Z2140,Z2140⟩,⟨(R Z3050 u115 115),Z7162,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z622,Z4543,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5714,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z6710,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7312,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5057,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5954 u4 4),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),(R (R (R Z6821 u4 4) u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3503,Z7455,Z3503,Z3503⟩⟩,⟨⟨(R Z1200 u85 85),Z5246,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u118 Z1960 118),(R Z6172 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2811,Z7001,Z2811,Z2811⟩,⟨Z3701,Z7609,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4099,Z7780,(R Z326 u3 3)⟩,⟨(R u32 Z1431 32),Z5562,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2184 u74 74),(R (R Z6487 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3108,(R Z7200 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z676,Z4721,Z676,Z676⟩,⟨(R u96 Z1607 96),Z5750,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2337,(R Z6741 u4 4),Z2337,Z2337⟩,⟨Z3328,(R (R Z7341 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z990,Z5077,Z990,Z990⟩,⟨Z1847,(R Z5992 u4 4),Z1847,Z1847⟩,⟨(R u112 Z2481 112),(R Z6849 u4 4),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3560,Z7488,Z3560,Z3560⟩⟩,⟨⟨(R u96 Z1242 96),Z5279,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2006,(R (R Z6245 u21 21) u85 85),Z2006,Z2006⟩,⟨(R u118 Z2869 118),(R Z7050 u74 74),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3763,(R (R Z7645 u21 21) u85 85),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3831,(R (R Z7669 u21 21) u85 85),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1321,Z5362,Z1321,Z1321⟩,⟨(R u48 Z2044 48),Z6350,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7100,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z471,Z4235,Z471,Z471⟩,⟨Z1502,Z5592,Z1502,Z1502⟩,⟨Z2227,Z6574,Z2227,Z2227⟩,⟨Z3177,(R Z7238 u74 74),Z3177,Z3177⟩⟩,⟨⟨Z740,Z4849,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5827,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),(R Z6777 u4 4),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3420,Z7397,Z3420,Z3420⟩⟩,⟨⟨Z1039,Z5146,Z1039,Z1039⟩,⟨Z1880,(R (R Z6055 u21 21) u85 85),Z1880,Z1880⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6902 u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3633,Z7523,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3863,Z7693,(R u1 Z207 1)⟩,⟨Z1362,Z5411,Z1362,Z1362⟩,⟨Z2084,Z6448,Z2084,Z2084⟩,⟨(R (R Z3021 u51 51) u57 57),Z7134,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z561 u73 73),Z4485,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1533 32),Z5683,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z6644,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3236,(R Z7282 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4932,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5862,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6795 u4 4),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R (R Z7433 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z1154,Z5207,Z1154,Z1154⟩,⟨Z1925,Z6134,Z1925,Z1925⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z6974 u21 21) u85 85),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3660,(R (R Z7570 u21 21) u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3884,Z7738,(R (R Z298 u66 66) u69 69)⟩,⟨Z1409,Z5529,Z1409,Z1409⟩,⟨Z2145,(R (R Z6466 u21 21) u85 85),Z2145,Z2145⟩,⟨Z3075,(R Z7173 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z634,Z4579,Z634,Z634⟩,⟨(R u32 Z1577 32),Z5727,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,(R Z6720 u4 4),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7322,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5061,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u67 Z1800 67),(R (R Z5962 u4 4) u74 74),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2466 48),(R (R (R Z6826 u4 4) u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3512,Z7466,Z3512,Z3512⟩⟩,⟨⟨(R u32 Z1210 32),Z5254,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,(R (R (R Z6188 u21 21) u74 74) u85 85),Z1972,Z1972⟩,⟨Z2823,Z7007,Z2823,Z2823⟩,⟨Z3710,Z7621,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z334,Z4123,Z7801,Z334⟩,⟨(R u96 Z1446 96),Z5567,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2188 u74 74),(R (R Z6491 u21 21) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3115,(R Z7205 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z680,Z4737,Z680,Z680⟩,⟨(R u32 Z1628 32),Z5765,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,(R (R Z6749 u4 4) u74 74),Z2341,Z2341⟩,⟨Z3337,Z7351,Z3337,Z3337⟩⟩,⟨⟨Z998,Z5100,Z998,Z998⟩,⟨Z1854,(R Z6004 u4 4),Z1854,Z1854⟩,⟨(R u112 Z2485 112),(R Z6859 u4 4),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3574,Z7494,Z3574,Z3574⟩⟩,⟨⟨Z1254,Z5293,Z1254,Z1254⟩,⟨Z2014,Z6252,Z2014,Z2014⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7057,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,⟨Z3769,(R (R Z7650 u21 21) u85 85),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z3848,(R (R Z7674 u21 21) u85 85),(R u67 Z174 67)⟩,⟨Z1327,Z5370,Z1327,Z1327⟩,⟨(R u48 Z2050 48),Z6368,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2982 121),(R (R Z7109 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4275,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1514 u85 85),Z5628,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2237,Z6590,Z2237,Z2237⟩,⟨(R Z3182 u54 54),(R Z7248 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z749,Z4902,Z749,Z749⟩,⟨(R u96 Z1655 96),Z5836,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),(R Z6782 u4 4),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3430,Z7412,Z3430,Z3430⟩⟩,⟨⟨Z1112,Z5173,Z1112,Z1112⟩,⟨Z1887,Z6094,Z1887,Z1887⟩,⟨(R Z2679 u115 115),(R Z6914 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3641,Z7538,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z255,Z3869,Z7702,Z255⟩,⟨Z1374,Z5430,Z1374,Z1374⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6453 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u121 Z3028 121),Z7145,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z590 u4 4),Z4503,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1547 96),Z5694,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z6652,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3259,(R (R Z7295 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4979,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5867,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2430 112),(R Z6807 u4 4),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3488,Z7441,Z3488,Z3488⟩⟩,⟨⟨Z1173,Z5230,Z1173,Z1173⟩,⟨(R Z1948 u54 54),Z6140,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2790,(R (R Z6979 u21 21) u85 85),Z2790,Z2790⟩,⟨Z3670,(R (R Z7575 u21 21) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z309,Z3983,Z7752,Z309⟩,⟨(R u32 Z1414 32),Z5543,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2156,(R (R Z6471 u21 21) u85 85),Z2156,Z2156⟩,⟨Z3092,(R Z7185 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R Z643 u9 9),Z4661,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1581 32),Z5741,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,(R Z6729 u4 4),Z2315,Z2315⟩,⟨Z3320,(R (R Z7332 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5065,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1819,(R Z5978 u4 4),Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R Z6831 u4 4),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3531,Z7472,Z3531,Z3531⟩⟩,⟨⟨(R u32 Z1218 32),Z5261,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1989,(R Z6206 u74 74),Z1989,Z1989⟩,⟨(R (R Z2836 u115 115) u117 117),Z7015,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3735,(R (R Z7636 u21 21) u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4171,Z7814,(R u67 Z345 67)⟩,⟨(R u96 Z1456 96),Z5571,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2197,Z6508,Z2197,Z2197⟩,⟨Z3125,(R Z7214 u74 74),Z3125,Z3125⟩⟩,⟨⟨Z697,Z4757,Z697,Z697⟩,⟨(R u32 Z1636 32),Z5771,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2345,(R (R Z6753 u4 4) u74 74),Z2345,Z2345⟩,⟨Z3375,Z7360,Z3375,Z3375⟩⟩,⟨⟨Z1016,Z5122,Z1016,Z1016⟩,⟨Z1860,(R Z6018 u4 4),Z1860,Z1860⟩,⟨Z2645,(R Z6867 u4 4),Z2645,Z2645⟩,⟨Z3594,(R (R Z7501 u21 21) u85 85),Z3594,Z3594⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5304,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2019,Z6284,Z2019,Z2019⟩,⟨(R u121 (R u113 Z2930 113) 121),Z7065,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,⟨Z3793,(R (R Z7654 u21 21) u85 85),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3823,(R (R Z7660 u21 21) u85 85),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5312,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2025,(R (R Z6302 u21 21) u85 85),Z2025,Z2025⟩,⟨(R u121 (R u113 Z2939 113) 121),Z7074,(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩⟩,⟨⟨(R Z378 u4 4),Z4199,Z7851,(R Z378 u4 4)⟩,⟨Z1476,Z5580,Z1476,Z1476⟩,⟨Z2205,Z6536,Z2205,Z2205⟩,⟨(R u121 Z3144 121),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4783,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1644 96),Z5780,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),(R (R Z6763 u4 4) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,Z7375,Z3394,Z3394⟩⟩,⟨⟨Z1029,Z5138,Z1029,Z1029⟩,⟨Z1868,Z6030,Z1868,Z1868⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6881 u4 4),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3615,(R (R Z7506 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z186,Z3856,(R (R Z7683 u21 21) u85 85),Z186⟩,⟨(R Z1354 u74 74),Z5381,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u112 Z2067 112),Z6408,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2998 u114 114),(R (R Z7115 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z519,Z4399,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5651,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),Z6616,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3207,(R Z7262 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z773,Z4915,Z773,Z773⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5849,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2390 112),(R Z6787 u4 4),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,(R (R Z7425 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u118 Z1134 118),Z5186,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1897,Z6118,Z1897,Z1897⟩,⟨(R u118 Z2774 118),(R (R Z6947 u21 21) u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3649,Z7550,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3876,Z7722,(R Z272 u2 2)⟩,⟨Z1385,Z5521,Z1385,Z1385⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6459 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u121 Z3037 121),Z7151,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z617 u74 74),Z4525,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),Z5707,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z6696,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7304,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z894,Z5023,Z894,Z894⟩,⟨Z1770,Z5879,Z1770,Z1770⟩,⟨(R u112 Z2437 112),(R (R (R Z6818 u4 4) u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3498,Z7446,Z3498,Z3498⟩⟩,⟨⟨(R Z1197 u85 85),Z5240,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u118 Z1956 118),Z6162,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2802,Z6984,Z2802,Z2802⟩,⟨Z3686,Z7581,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z320,Z4067,Z7774,Z320⟩,⟨(R u32 Z1425 32),Z5550,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,(R (R Z6483 u21 21) u85 85),Z2176,Z2176⟩,⟨Z3104,(R Z7195 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4691,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),Z5746,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,(R (R (R Z6736 u4 4) u21 21) u85 85),Z2332,Z2332⟩,⟨Z3325,(R (R Z7337 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u67 Z979 67),Z5070,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R Z1844 u4 4),(R (R (R Z5984 u4 4) u21 21) u85 85),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2478 112),(R Z6844 u4 4),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3553,Z7485,Z3553,Z3553⟩⟩,⟨⟨(R u96 Z1236 96),Z5266,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1997,(R Z6226 u74 74),Z1997,Z1997⟩,⟨Z2865,(R Z7044 u74 74),Z2865,Z2865⟩,⟨Z3760,(R (R Z7642 u21 21) u85 85),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3828,(R (R Z7665 u21 21) u85 85),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1315,Z5337,Z1315,Z1315⟩,⟨(R u48 Z2038 48),Z6327,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2962,Z7094,Z2962,Z2962⟩⟩,⟨⟨Z403,Z4225,Z403,Z403⟩,⟨Z1485,Z5584,Z1485,Z1485⟩,⟨Z2217,Z6564,Z2217,Z2217⟩,⟨Z3158,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z737,Z4837,Z737,Z737⟩,⟨(R u96 Z1648 96),Z5788,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),(R Z6769 u4 4),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,Z7394,Z3412,Z3412⟩⟩,⟨⟨Z1036,Z5143,Z1036,Z1036⟩,⟨Z1874,Z6052,Z1874,Z1874⟩,⟨Z2672,Z6892,Z2672,Z2672⟩,⟨Z3619,(R (R Z7511 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3860,(R (R Z7687 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R Z1358 u74 74),Z5403,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u112 Z2074 112),Z6428,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,Z7126,Z3009,Z3009⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4445,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5661,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),Z6630,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3232,(R Z7270 u74 74),Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4924,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z5856,Z1723,Z1723⟩,⟨(R u48 Z2405 48),(R Z6792 u4 4),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3447,(R (R Z7430 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R u118 Z1141 118),Z5197,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6123 u21 21) u85 85),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z6971 u21 21) u85 85),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3654,(R (R Z7567 u21 21) u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3880,Z7734,(R (R Z294 u66 66) u69 69)⟩,⟨Z1401,Z5526,Z1401,Z1401⟩,⟨Z2141,(R (R Z6463 u21 21) u85 85),Z2141,Z2141⟩,⟨Z3052,Z7169,Z3052,Z3052⟩⟩,⟨⟨Z628,Z4551,Z628,Z628⟩,⟨(R u32 Z1574 32),Z5715,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2301,Z6712,Z2301,Z2301⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7318,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z920,Z5058,Z920,Z920⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z5956 u4 4),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),(R (R (R Z6822 u4 4) u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3505,Z7458,Z3505,Z3505⟩⟩,⟨⟨(R u32 Z1203 32),Z5247,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1962 118),(R Z6176 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2813 u51 51),Z7002,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3703,Z7611,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4111,Z7784,(R u67 Z331 67)⟩,⟨(R u32 Z1432 32),Z5563,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2185 u74 74),(R (R Z6488 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3109,(R Z7201 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z677,Z4725,Z677,Z677⟩,⟨(R u96 Z1608 96),Z5751,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,(R Z6742 u4 4),Z2338,Z2338⟩,⟨Z3331,(R (R Z7342 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z991,Z5083,Z991,Z991⟩,⟨Z1848,(R Z5994 u4 4),Z1848,Z1848⟩,⟨(R u112 Z2482 112),(R Z6853 u4 4),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3561,(R (R Z7489 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨(R u96 Z1244 96),Z5280,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2007,(R (R Z6246 u21 21) u85 85),Z2007,Z2007⟩,⟨(R u118 Z2870 118),(R Z7052 u74 74),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3764,(R (R Z7646 u21 21) u85 85),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3832,(R (R Z7670 u21 21) u85 85),(R u67 Z139 67)⟩,⟨Z1322,Z5363,Z1322,Z1322⟩,⟨(R u48 Z2045 48),Z6352,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2973 121),Z7104,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z472,Z4243,Z472,Z472⟩,⟨Z1508,Z5597,Z1508,Z1508⟩,⟨Z2228,Z6576,Z2228,Z2228⟩,⟨(R Z3179 u54 54),(R Z7239 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z742,Z4854,Z742,Z742⟩,⟨(R u96 Z1652 96),Z5832,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),(R Z6778 u4 4),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3424,(R (R Z7399 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨Z1040,Z5147,Z1040,Z1040⟩,⟨Z1881,(R (R Z6056 u21 21) u85 85),Z1881,Z1881⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3635,Z7524,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3864,Z7695,(R u1 Z212 1)⟩,⟨Z1363,Z5414,Z1363,Z1363⟩,⟨(R Z2105 u9 9),(R (R Z6449 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7138,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z568,Z4489,Z568,Z568⟩,⟨(R u32 Z1534 32),Z5689,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6646,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3251,(R Z7290 u74 74),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4940,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5864,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6796 u4 4),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,Z7435,Z3460,Z3460⟩⟩,⟨⟨Z1165,Z5211,Z1165,Z1165⟩,⟨Z1931,Z6136,Z1931,Z1931⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6975 u21 21) u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3663,(R (R Z7571 u21 21) u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3885,Z7739,(R Z299 u66 66)⟩,⟨Z1410,Z5530,Z1410,Z1410⟩,⟨Z2146,(R (R Z6467 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3077,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z638,Z4627,Z638,Z638⟩,⟨(R u32 Z1578 32),Z5728,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R Z6722 u4 4),Z2312,Z2312⟩,⟨Z3317,Z7324,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5062,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u67 Z1809 67),(R (R Z5964 u4 4) u74 74),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2468 48),(R (R (R Z6827 u4 4) u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3514,Z7467,Z3514,Z3514⟩⟩,⟨⟨(R u32 Z1212 32),Z5258,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,(R Z6190 u74 74),Z1977,Z1977⟩,⟨Z2833,Z7009,Z2833,Z2833⟩,⟨Z3715,(R (R Z7633 u21 21) u85 85),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z335,Z4147,Z7804,Z335⟩,⟨(R u96 Z1450 96),Z5568,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,(R (R Z6492 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3119,(R Z7207 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z689,Z4743,Z689,Z689⟩,⟨(R u32 Z1629 32),Z5767,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2342,(R (R Z6750 u4 4) u74 74),Z2342,Z2342⟩,⟨Z3339,Z7352,Z3339,Z3339⟩⟩,⟨⟨(R Z1010 u4 4),Z5104,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1856,(R Z6006 u4 4),Z1856,Z1856⟩,⟨(R u112 Z2487 112),(R Z6860 u4 4),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3575,Z7495,Z3575,Z3575⟩⟩,⟨⟨Z1255,Z5297,Z1255,Z1255⟩,⟨Z2015,Z6260,Z2015,Z2015⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7058,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,⟨Z3771,(R (R Z7651 u21 21) u85 85),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z3849,(R (R Z7675 u21 21) u85 85),(R u67 Z175 67)⟩,⟨Z1333,Z5371,Z1333,Z1333⟩,⟨(R u112 Z2058 112),Z6374,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,(R (R Z7110 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4299,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1515,Z5644,Z1515,Z1515⟩,⟨Z2238,Z6594,Z2238,Z2238⟩,⟨(R Z3184 u54 54),(R Z7256 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z761,Z4903,Z761,Z761⟩,⟨(R u96 Z1656 96),Z5837,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),(R Z6783 u4 4),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3432,Z7415,Z3432,Z3432⟩⟩,⟨⟨(R Z1116 u21 21),Z5178,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1891,Z6096,Z1891,Z1891⟩,⟨(R Z2680 u114 114),(R (R Z6920 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3642,Z7540,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z257,Z3870,Z7703,Z257⟩,⟨Z1375,Z5459,Z1375,Z1375⟩,⟨Z2110,(R (R Z6454 u21 21) u85 85),Z2110,Z2110⟩,⟨(R u121 Z3029 121),Z7146,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z591 u4 4),Z4509,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1548 96),Z5700,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),Z6662,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3260,Z7297,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4985,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5870,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2431 112),(R Z6810 u4 4),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3489,Z7442,Z3489,Z3489⟩⟩,⟨⟨Z1192,Z5231,Z1192,Z1192⟩,⟨(R Z1950 u54 54),Z6142,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2795,(R (R Z6980 u21 21) u85 85),Z2795,Z2795⟩,⟨Z3672,(R (R Z7576 u21 21) u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z310,Z4007,Z7753,Z310⟩,⟨(R u32 Z1418 32),Z5544,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2159,(R (R Z6472 u21 21) u85 85),Z2159,Z2159⟩,⟨Z3099,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R Z644 u9 9),Z4681,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1582 32),Z5742,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2316,(R (R Z6731 u4 4) u74 74),Z2316,Z2316⟩,⟨Z3321,(R (R Z7333 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5066,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1820,(R Z5980 u4 4),Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R Z6832 u4 4),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3533,Z7473,Z3533,Z3533⟩⟩,⟨⟨(R u32 Z1219 32),Z5262,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1990,(R Z6208 u74 74),Z1990,Z1990⟩,⟨(R Z2838 u115 115),(R Z7037 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3739,(R (R Z7637 u21 21) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4179,Z7816,(R Z350 u69 69)⟩,⟨(R u96 Z1457 96),Z5574,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2200,Z6512,Z2200,Z2200⟩,⟨(R Z3127 u57 57),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z705,Z4763,Z705,Z705⟩,⟨(R u32 Z1638 32),Z5773,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2346,(R (R Z6754 u4 4) u74 74),Z2346,Z2346⟩,⟨Z3384,Z7362,Z3384,Z3384⟩⟩,⟨⟨Z1017,Z5127,Z1017,Z1017⟩,⟨Z1864,(R Z6020 u4 4),Z1864,Z1864⟩,⟨Z2646,(R Z6871 u4 4),Z2646,Z2646⟩,⟨Z3595,(R (R Z7502 u21 21) u85 85),Z3595,Z3595⟩⟩,⟨⟨Z1281,Z5305,Z1281,Z1281⟩,⟨Z2020,Z6288,Z2020,Z2020⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7066,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩,⟨Z3794,(R (R Z7656 u21 21) u85 85),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31468 ok31468)
