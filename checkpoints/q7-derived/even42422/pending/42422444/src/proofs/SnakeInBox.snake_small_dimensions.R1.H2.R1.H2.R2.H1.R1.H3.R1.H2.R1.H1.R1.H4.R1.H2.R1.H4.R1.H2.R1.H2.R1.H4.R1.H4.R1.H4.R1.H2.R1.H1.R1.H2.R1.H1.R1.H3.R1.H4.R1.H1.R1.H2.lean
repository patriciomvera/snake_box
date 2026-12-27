import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s20383 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 90170289356826) (lf 1204363) (lf 1204363)) (node (lf 1433759) (lf 945864784405479494) (lf 1433759) (lf 1433759)) (lf 15772246187) (lf 900809545872900120)) (node (node (lf 114358941221000) (lf 129755526561900) (lf 114358941221000) (lf 114358941221000)) (node (lf 130305886871693) (lf 1098986072627380266) (lf 130305886871693) (lf 130305886871693)) (lf 113643749955258445950812216) (lf 1144008874291871788)) (node (node (lf 1302559) (lf 1107963581578461198) (lf 1302559) (lf 1302559)) (lf 118761551708356) (lf 3277079) (lf 954875282128011340)) (node (node (lf 96218744414351) (lf 747682203894595610) (lf 96218744414351) (lf 96218744414351)) (lf 6241869909) (lf 3473761) (lf 7822194193255813709854))) (node (node (node (lf 11476770955) (lf 891803994811842598) (lf 11476770955) (lf 11476770955)) (node (lf 1630279) (lf 765703199473877030) (lf 1630279) (lf 1630279)) (lf 8523751535) (lf 900809546141335580)) (node (node (lf 47830836387863) (lf 675618016813301774) (lf 47830836387863) (lf 47830836387863)) (node (lf 114912858300559) (lf 13154238514) (lf 114912858300559) (lf 114912858300559)) (lf 140204713140443) (lf 900818892459933748)) (node (node (lf 1368227) (lf 90170020708374) (lf 1368227) (lf 1368227)) (lf 119311441748119) (lf 3457321) (lf 963886881576763476)) (node (node (lf 1482805) (lf 891797393312727066) (lf 1482805) (lf 1482805)) (lf 778273) (lf 3449251) (lf 78072707817486))) (node (node (node (lf 774704907479523466) (lf 1126008767621578822) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 14027399367) (lf 945863685028069414) (lf 14027399367) (lf 14027399367)) (lf 16846348531) (lf 878304192522305566)) (node (node (lf 1253401) (lf 891802895702867982) (lf 1253401) (lf 1253401)) (node (lf 5436416017) (lf 1126035154961088562) (lf 5436416017) (lf 5436416017)) (lf 16980590828) (lf 981884785264377910)) (node (node (lf 92919941079177) (lf 945838390623223830) (lf 92919941079177) (lf 92919941079177)) (lf 8120901719) (lf 3506491) (lf 1135039058432458864)) (node (node (lf 135252212498582) (lf 765703207124287526) (lf 135252212498582) (lf 135252212498582)) (lf 1089999767986520226) (lf 3408255) (lf 93465870680097))) (node (node (node (lf 113811198828687) (lf 11007000686) (lf 113811198828687) (lf 113811198828687)) (node (lf 120410416455883) (lf 9076743931454231822374) (lf 120410416455883) (lf 120410416455883)) (lf 9298262528114529304756) (lf 837761900606865448)) (node (node (lf 120407194837147) (lf 9224137726864941989902) (lf 120407194837147) (lf 120407194837147)) (node (lf 185823505580115) (lf 9224317901636362715206) (lf 185823505580115) (lf 185823505580115)) (lf 3318163) (lf 1116994973108994106)) (node (node (lf 95119232770189) (lf 1107967979624972310) (lf 95119232770189) (lf 95119232770189)) (lf 16711884953) (lf 3391821) (lf 8855148807692109463576)) (node (node (lf 138001260044443) (lf 1125993376337838122) (lf 138001260044443) (lf 138001260044443)) (lf 581671) (lf 954852740864573456) (lf 9396355182)))) (node (node (node (node (lf 1597587) (lf 11006967858) (lf 1597587) (lf 1597587)) (node (lf 466977) (lf 1126008769500627014) (lf 466977) (lf 466977)) (lf 62129722466349) (lf 963859940656201752)) (node (node (lf 115459056910483) (lf 108861047291974) (lf 115459056910483) (lf 115459056910483)) (node (lf 130305886822541) (lf 9076689890457726533674) (lf 130305886822541) (lf 130305886822541)) (lf 136905775554777) (lf 900815593925050414)) (node (node (lf 10551960966121102983182) (lf 693636809342795798) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 1761367) (lf 3244315) (lf 1080976071694614604)) (node (node (lf 3288719401) (lf 7748380193164053757978) (lf 3288719401) (lf 3288719401)) (lf 6241820701) (lf 3285391) (lf 7822203200455068467230))) (node (node (node (lf 13624270987) (lf 891806193835098154) (lf 13624270987) (lf 13624270987)) (node (lf 113263121064130) (lf 7748398214159633039398) (lf 113263121064130) (lf 113263121064130)) (lf 8523735087) (lf 963877533110681628)) (node (node (lf 1252047979033067543) (lf 6272586617472006963214) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 936862535504150670) (lf 945864778902454322) (lf 936862535504150670) (lf 936862535504150670)) (lf 9372081034555501134042) (lf 981883685752750132)) (node (node (lf 1026915284316102818) (lf 882796796496363542) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 135804116164807) (lf 3244331) (lf 1135023667417153620)) (node (node (lf 1999029) (lf 1107993270808395802) (lf 1999029) (lf 1999029)) (lf 106390194915959185433296928) (lf 3187075) (lf 107762206908438))) (node (node (node (lf 918828892453732493) (lf 107761670127630) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 14027399365) (lf 1126007670123216934) (lf 14027399365) (lf 14027399365)) (lf 68727597867093) (lf 927848736225869854)) (node (node (lf 14496768150) (lf 1107975677817045006) (lf 14496768150) (lf 14496768150)) (node (lf 16174948559) (lf 115461875155026) (lf 16174948559) (lf 16174948559)) (lf 69827243728991) (lf 1144014371850010678)) (node (node (lf 92919873962120) (lf 945863683954327574) (lf 92919873962120) (lf 92919873962120)) (lf 5973385241) (lf 3473729) (lf 5829855753602429288464)) (node (node (lf 8120639541) (lf 909818395200405542) (lf 8120639541) (lf 8120639541)) (lf 1876133) (lf 3539327) (lf 135247849472033))) (node (node (node (lf 927837191354318991) (lf 909818393589792806) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8634004080183119200394) (lf 1107976775717994534) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528440148023) (lf 1144006675268616232)) (node (node (lf 120409073885339) (lf 78072707956750) (lf 120409073885339) (lf 120409073885339)) (node (lf 8929206034056162730178) (lf 1126008766681956422) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3547567) (lf 918844286085726280)) (node (node (lf 95119165653132) (lf 747687708432056346) (lf 95119165653132) (lf 95119165653132)) (lf 50033349713947) (lf 3359055) (lf 6420178592157042720796)) (node (node (lf 8389107771) (lf 115459727441970) (lf 8389107771) (lf 8389107771)) (lf 16174882985) (lf 734172511369134104) (lf 747675612596191246)))) (node (node (node (node (lf 110512261243017) (lf 115459727884370) (lf 110512261243017) (lf 110512261243017)) (node (lf 1630403) (lf 115459727671378) (lf 1630403) (lf 1630403)) (lf 132507057627309) (lf 1135014318682636312)) (node (node (lf 696345) (lf 135249326424174) (lf 696345) (lf 696345)) (node (lf 1695823) (lf 9076707904856236048426) (lf 1695823) (lf 1695823)) (lf 2056315) (lf 963865988708352046)) (node (node (lf 10671579279) (lf 7748326147769501958166) (lf 10671579279) (lf 10671579279)) (lf 65426781003799) (lf 3391773) (lf 963883580894396494)) (node (node (lf 3288702993) (lf 882798995788087322) (lf 3288702993) (lf 3288702993)) (lf 8523604059) (lf 3482023) (lf 9298113875234985246772))) (node (node (node (lf 95117487743115) (lf 135249057988658) (lf 95117487743115) (lf 95117487743115)) (node (lf 1477229061658452038) (lf 891803990382493734) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 111225898279995991998988336) (lf 756694358199435294)) (node (node (lf 100615985504407) (lf 7748326143371455447054) (lf 100615985504407) (lf 100615985504407)) (node (lf 1712209) (lf 1126008766681628722) (lf 1712209) (lf 1712209)) (lf 68727732084845) (lf 1144013272338382900)) (node (node (lf 30239724216359) (lf 9076545764274534137878) (lf 30239724216359) (lf 30239724216359)) (lf 1108004270019068102) (lf 3506477) (lf 1117010366271782998)) (node (node (lf 65424767508519) (lf 891797395997245466) (lf 65424767508519) (lf 65424767508519)) (lf 1990885) (lf 3309947) (lf 13154680865))) (node (node (node (lf 43433863553039) (lf 765696608443908122) (lf 43433863553039) (lf 43433863553039)) (node (lf 13490495625) (lf 9002902911963730853926) (lf 13490495625) (lf 13490495625)) (lf 1675407238955171892) (lf 963877533244899358)) (node (node (lf 32437673631771) (lf 7748380186566983991310) (lf 32437673631771) (lf 32437673631771)) (node (lf 14027432081) (lf 135253084520558) (lf 14027432081) (lf 14027432081)) (lf 14093889002893308969054) (lf 918841538850160698)) (node (node (lf 163831125229611) (lf 891795196973989910) (lf 163831125229611) (lf 163831125229611)) (lf 14564384969) (lf 3424585) (lf 6862900443329807499280)) (node (node (lf 32439015923739) (lf 93469494624298) (lf 32439015923739) (lf 32439015923739)) (lf 16443547845) (lf 878288798419763216) (lf 134153572876321))) (node (node (node (lf 10035389090458612408334) (lf 1125991175703969830) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12249124504285802504266) (lf 9224480013630762303526) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 7986667575) (lf 837764099630121004)) (node (node (lf 8043618171440365453450) (lf 1126007668512604174) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8929206034056095482002) (lf 1107996566927294538) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3375377) (lf 963880282359513160)) (node (node (lf 129753983254668) (lf 891802896508174362) (lf 129753983254668) (lf 129753983254668)) (lf 120410684874907) (lf 3277139) (lf 7822131141761518780444)) (node (node (lf 8389107741) (lf 108864805830726) (lf 8389107741) (lf 8389107741)) (lf 131956697792680) (lf 774708756306296856) (lf 78074453278734)))) (node (node (node (node (lf 109962438312073) (lf 137449960439930) (lf 109962438312073) (lf 109962438312073)) (node (lf 954875284611965122) (lf 134151425392750) (lf 954875284611965122) (lf 954875284611965122)) (lf 8855504637150434525356) (lf 810737553593761820)) (node (node (lf 696373) (lf 6272568603073497448462) (lf 696373) (lf 696373)) (node (lf 61028197556239) (lf 1107978974741250090) (lf 61028197556239) (lf 61028197556239)) (lf 69827243499579) (lf 1135014320159031342)) (node (node (lf 270365) (lf 90170020216854) (lf 270365) (lf 270365)) (lf 103366625961301253300994070) (lf 3473695) (lf 1117005968225271886)) (node (node (lf 32439284441139) (lf 765696606430642202) (lf 32439284441139) (lf 32439284441139)) (lf 8523604047) (lf 3309941) (lf 108861046964257))) (node (node (node (lf 95118293082253) (lf 137452107923578) (lf 95118293082253) (lf 95118293082253)) (node (lf 114912455614661) (lf 1107976775717503014) (lf 114912455614661) (lf 114912455614661)) (lf 16175169744) (lf 878297595452440606)) (node (node (lf 963857191877664914) (lf 747687707626749966) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 5436448841) (lf 1108000964973576242) (lf 5436448841) (lf 5436448841)) (lf 114852675792886373586534460) (lf 927841589735833654)) (node (node (lf 100066833784994) (lf 9002776802378071228438) (lf 100066833784994) (lf 100066833784994)) (lf 1108003719927611542) (lf 3277107) (lf 1144031966183538774)) (node (node (lf 65424633159703) (lf 945840591525789722) (lf 65424633159703) (lf 65424633159703)) (lf 1925315) (lf 3473789) (lf 107763279904801))) (node (node (node (lf 96216999387275) (lf 13154680972) (lf 96216999387275) (lf 96216999387275)) (node (lf 50033081294923) (lf 909818391576526886) (lf 50033081294923) (lf 50033081294923)) (lf 139104664330421) (lf 1134996726899245086)) (node (node (lf 1270046982769180699) (lf 882798994982780942) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8855378520966094717072) (lf 8707773038774536716358) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1056893) (lf 963872585778118714)) (node (node (lf 8633913990596238000266) (lf 9224281846451064619030) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 16711885013) (lf 3244363) (lf 6346391613663047041048)) (node (node (lf 11585104750433446215706) (lf 945849391242690602) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 909383) (lf 837759150552727568) (lf 11007000712))) (node (node (node (lf 114908697059465) (lf 129751768203314) (lf 114908697059465) (lf 114908697059465)) (node (lf 114912724082885) (lf 1107978974740758570) (lf 114912724082885) (lf 114912724082885)) (lf 1144050661371822262) (lf 963864889196724268)) (node (node (lf 10537353356) (lf 909805197436993550) (lf 10537353356) (lf 10537353356)) (node (lf 134704738771155) (lf 1126034055449444462) (lf 134704738771155) (lf 134704738771155)) (lf 3522833) (lf 1135017068199903304)) (node (node (lf 61026049810471) (lf 1098968479367594010) (lf 61026049810471) (lf 61026049810471)) (lf 120410617757850) (lf 3318163) (lf 9371657643955939688476)) (node (node (lf 2089147) (lf 134153573269620) (lf 2089147) (lf 2089147)) (lf 15906726091) (lf 810737553325326360) (lf 107762206965782))))) (node (node (node (node (node (lf 1335435) (lf 107762475401242) (lf 1335435) (lf 1335435)) (node (lf 2089135) (lf 108862657904710) (lf 2089135) (lf 2089135)) (lf 1941613) (lf 900827138058944536)) (node (node (lf 10403111059) (lf 135253084700790) (lf 10403111059) (lf 10403111059)) (node (lf 130306155323589) (lf 1107993271882137642) (lf 130306155323589) (lf 130306155323589)) (lf 13872528070710259286072) (lf 810743601377476654)) (node (node (lf 17044242358287) (lf 1125977980356378638) (lf 17044242358287) (lf 17044242358287)) (lf 134154915848402) (lf 3375385) (lf 963882481382768716)) (node (node (lf 11745452175) (lf 882796796764799002) (lf 11745452175) (lf 11745452175)) (lf 6241869901) (lf 3490145) (lf 7895981169550786134046))) (node (node (node (lf 13624254603) (lf 91268592812070) (lf 13624254603) (lf 13624254603)) (node (lf 47834058006599) (lf 882798996593393702) (lf 47834058006599) (lf 47834058006599)) (lf 69826572574799) (lf 927831143905607708)) (node (node (lf 47832447000599) (lf 9076473702282449567758) (lf 47832447000599) (lf 47832447000599)) (node (lf 114912858267791) (lf 135253084520498) (lf 114912858267791) (lf 114912858267791)) (lf 139105067032763) (lf 927840490224205876)) (node (node (lf 1400995) (lf 1098968479099158550) (lf 1400995) (lf 1400995)) (lf 135804250415303) (lf 3506473) (lf 1080980469741125716)) (node (node (lf 7852171315) (lf 945840589646479386) (lf 7852171315) (lf 7852171315)) (lf 761937) (lf 3473785) (lf 78073983516686))) (node (node (node (lf 918820095555379338) (lf 137448081277038) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 14564270279) (lf 107763280494630) (lf 14564270279) (lf 14564270279)) (lf 16577880275) (lf 900809546275553310)) (node (node (lf 10330573028833030774806) (lf 909817294212382734) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 7583965201) (lf 945864786552963142) (lf 7583965201) (lf 7583965201)) (lf 16980541676) (lf 1080963977066709046)) (node (node (lf 11342766245) (lf 82470754467862) (lf 11342766245) (lf 11342766245)) (lf 5973401625) (lf 3350935) (lf 1144046257687216240)) (node (node (lf 3825655833) (lf 91270471368742) (lf 3825655833) (lf 3825655833)) (lf 1941733) (lf 3441023) (lf 1107978974740693025))) (node (node (node (lf 783713206245908618) (lf 91268860756006) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 129207314784459) (lf 9224317884044176670758) (lf 129207314784459) (lf 129207314784459)) (lf 2023543) (lf 900827139132686376)) (node (node (lf 102814874558611) (lf 107761669390350) (lf 102814874558611) (lf 102814874558611)) (node (lf 185823505596499) (lf 1062958371093446726) (lf 185823505596499) (lf 185823505596499)) (lf 3449251) (lf 1135009371618508858)) (node (node (lf 130303739125925) (lf 9076897045045469675542) (lf 130303739125925) (lf 130303739125925)) (lf 9150562459341049888920) (lf 3440973) (lf 9297870665461944008728)) (node (node (lf 137451504222362) (lf 13154680882) (lf 137451504222362) (lf 137451504222362)) (lf 16711983273) (lf 954870333050617872) (lf 135249326571638)))) (node (node (node (node (lf 106663500726410) (lf 13154680968) (lf 106663500726410) (lf 106663500726410)) (node (lf 401441) (lf 945866983428735050) (lf 401441) (lf 401441)) (lf 68726792233005) (lf 981874339165716504)) (node (node (lf 3557007385) (lf 1098987170125742150) (lf 3557007385) (lf 3557007385)) (node (lf 1062963875027697860) (lf 9224263843047671382058) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16712130777) (lf 918829992434565166)) (node (node (lf 10551960966121102950414) (lf 882790199426498582) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 48934106488855) (lf 3277083) (lf 1135019267223158860)) (node (node (lf 3288719377) (lf 747682207921127450) (lf 3288719377) (lf 3288719377)) (lf 8389369933) (lf 3375473) (lf 7822257243650597011486))) (node (node (node (lf 11476885643) (lf 93467616067626) (lf 11476885643) (lf 11476885643)) (node (lf 117661167575234) (lf 765703203500408870) (lf 117661167575234) (lf 117661167575234)) (lf 7449731119) (lf 1080953531236483100)) (node (node (lf 1252047979033116695) (lf 882790198889627662) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 114363102478478) (lf 108859033698354) (lf 114363102478478) (lf 114363102478478)) (lf 9372081034555501134010) (lf 1080962877555081268)) (node (node (lf 1026919682362613922) (lf 7305658333195195957270) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 118211661586583) (lf 3260715) (lf 1144030864524427348)) (node (node (lf 16376045732) (lf 1126007669317910554) (lf 16376045732) (lf 16376045732)) (lf 1777873) (lf 3219847) (lf 891795194289332246))) (node (node (node (lf 1171471) (lf 78074721714190) (lf 1171471) (lf 1171471)) (node (lf 114912455598217) (lf 7453376409769309945894) (lf 114912455598217) (lf 114912455598217)) (lf 68727597867061) (lf 954852741804097566)) (node (node (lf 118757524684936) (lf 747675606824828942) (lf 118757524684936) (lf 118757524684936)) (node (lf 14027448465) (lf 1108000970208362578) (lf 14027448465) (lf 14027448465)) (lf 14093889002893577470062) (lf 900822190994817082)) (node (node (lf 32438747504683) (lf 107762206752790) (lf 32438747504683) (lf 32438747504683)) (lf 5973286937) (lf 3506497) (lf 5829873768000938803216)) (node (node (lf 3825541145) (lf 91270471860262) (lf 3825541145) (lf 3825541145)) (lf 16443613413) (lf 878285499884830736) (lf 108864805060641))) (node (node (node (lf 927837191354310794) (lf 1062940780920668198) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8634058123378647646346) (lf 1125991174495911974) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8523800663) (lf 783720904101576748)) (node (node (lf 120409073901723) (lf 1098956382189010958) (lf 120409073901723) (lf 120409073901723)) (node (lf 8043744303020015894674) (lf 945866979804856394) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535) (lf 918844288233209928)) (node (node (lf 129753983303844) (lf 765702106941571098) (lf 129753983303844) (lf 129753983303844)) (lf 67626072694811) (lf 3440975) (lf 6641539521041959993372)) (node (node (lf 4094074925) (lf 11006754866) (lf 4094074925) (lf 4094074925)) (lf 16711753897) (lf 734173610880778264) (lf 107761670094862)))) (node (node (node (node (lf 92369178460297) (lf 11006967918) (lf 92369178460297) (lf 92369178460297)) (node (lf 1663171) (lf 1098993768806121554) (lf 1663171) (lf 1663171)) (lf 139104127393965) (lf 734173611149213724)) (node (node (lf 5704687641) (lf 5682272792713718054926) (lf 5704687641) (lf 5704687641)) (node (lf 52232104534087) (lf 9224281857446180896810) (lf 52232104534087) (lf 52232104534087)) (lf 69827377979483) (lf 981880387217866798)) (node (node (lf 10671546511) (lf 9076491721079005593622) (lf 10671546511) (lf 10671546511)) (lf 65427317907527) (lf 3359007) (lf 963883583041880142)) (node (node (lf 3288670225) (lf 7305676349792728727578) (lf 3288670225) (lf 3288670225)) (lf 6376054863) (lf 3506545) (lf 9371783759039157452854))) (node (node (node (lf 112709673787531) (lf 108864805601350) (lf 112709673787531) (lf 112709673787531)) (node (lf 180325813133382) (lf 945847186716246054) (lf 180325813133382) (lf 180325813133382)) (lf 13577380161132323012656) (lf 774708756708950046)) (node (node (lf 118208171548823) (lf 693632415322816526) (lf 118208171548823) (lf 118208171548823)) (node (lf 5436465229) (lf 111058056986674) (lf 5436465229) (lf 5436465229)) (lf 114852675792889672658419804) (lf 837769597188259894)) (node (node (lf 3154452519) (lf 882798995519651862) (lf 3154452519) (lf 3154452519)) (lf 972895731106496662) (lf 3162419) (lf 1135024764781297750)) (node (node (lf 30239992635415) (lf 9224263834251578359834) (lf 30239992635415) (lf 30239992635415)) (lf 1876163) (lf 3342715) (lf 108862657576993))) (node (node (node (lf 43433863667727) (lf 84671790989338) (lf 43433863667727) (lf 43433863667727)) (node (lf 14027399305) (lf 9076689888258703278118) (lf 14027399305) (lf 14027399305)) (lf 139104933028053) (lf 981874339568369694)) (node (node (lf 50029859676187) (lf 747675610851360782) (lf 50029859676187) (lf 50029859676187)) (node (lf 16174948553) (lf 137452107808878) (lf 16174948553) (lf 16174948553)) (lf 17114816759) (lf 927843788759089210)) (node (node (lf 6862972516324592599178) (lf 9076689879462610255894) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16711885015) (lf 3457353) (lf 7822131135164449013776)) (node (node (lf 67623924949035) (lf 107763549372458) (lf 67623924949035) (lf 67623924949035)) (lf 16443547813) (lf 783715955024183312) (lf 135253084520481))) (node (node (node (lf 1225023082331373585) (lf 93467884011562) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1495245659191222346) (lf 107763548438570) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 140204444672215) (lf 918828892922937388)) (node (node (lf 8043618172539877081226) (lf 891790798927478798) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1744981) (lf 9224480033421971603530) (lf 1744981) (lf 1744981)) (lf 3408145) (lf 963880284506996808)) (node (node (lf 1433647) (lf 909817295017689114) (lf 1433647) (lf 1433647)) (lf 138003407855771) (lf 3293523) (lf 7895918118056491204636)) (node (node (lf 1532087) (lf 111063829086282) (lf 1532087) (lf 1532087)) (lf 136354744303784) (lf 878296495538143256) (lf 1125977981296001038)))) (node (node (node (node (lf 900812294652559497) (lf 765703205245239334) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1026932878649893058) (lf 135250937036910) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9298240007368015970476) (lf 819744752848519196)) (node (node (lf 1243039680132513816) (lf 675618012786769934) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 61028197523471) (lf 1125993373519167530) (lf 61028197523471) (lf 61028197523471)) (lf 1702428837122097210) (lf 1144009973803499566)) (node (node (lf 270361) (lf 107763146604566) (lf 270361) (lf 270361)) (lf 103367511432038939215151126) (lf 3490079) (lf 1135020366734786638)) (node (node (lf 168228903354419) (lf 9076563780872066908186) (lf 168228903354419) (lf 168228903354419)) (lf 6375989279) (lf 3252619) (lf 747675612126429198))) (node (node (node (lf 112710479126669) (lf 945864782526431302) (lf 112710479126669) (lf 112710479126669)) (node (lf 119310502125765) (lf 1125991174495420454) (lf 119310502125765) (lf 119310502125765)) (lf 16577896691) (lf 810737553727979550)) (node (node (lf 963870386017198226) (lf 765702106136264718) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7583965261) (lf 135247849963570) (lf 7583965261) (lf 7583965261)) (lf 139105067245805) (lf 927848737836482614)) (node (node (lf 100067236438178) (lf 9076563778673043652630) (lf 100067236438178) (lf 100067236438178)) (lf 1777753) (lf 3309875) (lf 1080983768276009050)) (node (node (lf 12282290327) (lf 9224317877447106904090) (lf 12282290327) (lf 12282290327)) (lf 1925283) (lf 3506557) (lf 891803990382395425))) (node (node (node (lf 113809185431691) (lf 108862658150470) (lf 113809185431691) (lf 113809185431691)) (node (lf 181424653697099) (lf 9076707902657212792870) (lf 181424653697099) (lf 181424653697099)) (lf 9298276040563618513108) (lf 1144003926154002462)) (node (node (lf 1270064576834273307) (lf 7453250295785603809294) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1728595) (lf 909835983762571334) (lf 1728595) (lf 1728595)) (lf 1056889) (lf 963877535123947578)) (node (node (lf 8633913991695749628042) (lf 9076743922658138800150) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14564368537) (lf 3260747) (lf 6420178589958019465240)) (node (node (lf 12550758555) (lf 93469495115818) (lf 12550758555) (lf 12550758555)) (lf 909351) (lf 900809545336029200) (lf 91268861460518))) (node (node (node (lf 114908697043081) (lf 135249326424114) (lf 114908697043081) (lf 114908697043081)) (node (lf 114912724082829) (lf 891820489767960618) (lf 114912724082829) (lf 114912724082829)) (lf 1117028513516011702) (lf 1080958479508570156)) (node (node (lf 1286298) (lf 9224281842053018107918) (lf 1286298) (lf 1286298)) (node (lf 134704470319301) (lf 1126035154961088622) (lf 134704470319301) (lf 134704470319301)) (lf 3178773) (lf 1135017070347386952)) (node (node (lf 61026049810447) (lf 1107975678622351386) (lf 61026049810447) (lf 61026049810447)) (lf 137453652033690) (lf 3375457) (lf 7822338307344378200092)) (node (node (lf 1499311) (lf 135253084897398) (lf 1499311) (lf 1499311)) (lf 15906726059) (lf 819744752580083736) (lf 891795198718820374))))) (node (node (node (node (node (lf 1597579) (lf 91270472073254) (lf 1597579) (lf 1597579)) (node (lf 2089119) (lf 1098987171736354886) (lf 2089119) (lf 2089119)) (lf 68727060930637) (lf 927831143637172248)) (node (node (lf 14161207443) (lf 137452107956346) (lf 14161207443) (lf 14161207443)) (node (lf 114912724033677) (lf 1126007670391652394) (lf 114912724033677) (lf 114912724033677)) (lf 13872528070710125068344) (lf 819750800632234030)) (node (node (lf 10551681742394114621454) (lf 6125012669280108625942) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 134154714497220) (lf 3424537) (lf 963882483530252364)) (node (node (lf 96218677297294) (lf 7305658335394219212826) (lf 96218677297294) (lf 96218677297294)) (lf 6241820749) (lf 3514795) (lf 8043555122140730982430))) (node (node (node (lf 10403045515) (lf 1107976776926019622) (lf 10403045515) (lf 10403045515)) (node (lf 118211393167559) (lf 7305676356389798494246) (lf 118211393167559) (lf 118211393167559)) (lf 69826572574767) (lf 954852741669879836)) (node (node (lf 47832447049751) (lf 738675010813771790) (lf 47832447049751) (lf 47832447049751)) (node (lf 113813078204559) (lf 137452107808818) (lf 113813078204559) (lf 113813078204559)) (lf 140204578791643) (lf 954862087988478004)) (node (node (lf 99517413531813) (lf 1107975678353915926) (lf 99517413531813) (lf 99517413531813)) (lf 119311441649815) (lf 3522857) (lf 1117009266760155220)) (node (node (lf 1482916) (lf 1107970178647736346) (lf 1482916) (lf 1482916)) (lf 729121) (lf 3506553) (lf 765694402843910166))) (node (node (node (lf 918828891648401546) (lf 90169484083214) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 119310502125705) (lf 1098986072358944806) (lf 119310502125705) (lf 119310502125705)) (lf 16846315731) (lf 918823944785068062)) (node (node (lf 119307280507017) (lf 1062939681543258126) (lf 119307280507017) (lf 119307280507017)) (node (lf 14027448525) (lf 108864805388358) (lf 14027448525) (lf 14027448525)) (lf 2089087) (lf 1116992774085738550)) (node (node (lf 11342766217) (lf 1098960780235522070) (lf 11342766217) (lf 11342766217)) (lf 5973385289) (lf 3375425) (lf 1135043456478969976)) (node (node (lf 8120639543) (lf 107763280936998) (lf 8120639543) (lf 8120639543)) (lf 2007269) (lf 3473791) (lf 13153746977))) (node (node (node (lf 927828394321764490) (lf 107763280740390) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8634058124478226456770) (lf 1062940778907402278) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 69827109511255) (lf 927833893154439208)) (node (node (lf 120407060603027) (lf 891790796242960398) (lf 120407060603027) (lf 120407060603027)) (node (lf 120410953392339) (lf 1098987168515080262) (lf 120410953392339) (lf 120410953392339)) (lf 3482023) (lf 1135014320964337722)) (node (node (lf 130303739125901) (lf 9224470997635414523926) (lf 130303739125901) (lf 130303739125901)) (lf 1794139) (lf 3457357) (lf 9371657641756916432920)) (node (node (lf 4094124085) (lf 108862657577010) (lf 4094124085) (lf 4094124085)) (lf 16712081609) (lf 963859940119330832) (lf 675618018558132238)))) (node (node (node (node (lf 92919001391241) (lf 108862658117702) (lf 92919001391241) (lf 92919001391241)) (node (lf 11806492700915523780640) (lf 111061681160266) (lf 11806492700915523780640) (lf 11806492700915523780640)) (lf 139104396091597) (lf 1116982327987077144)) (node (node (lf 5704491033) (lf 111060070547530) (lf 5704491033) (lf 5704491033)) (node (lf 936861435992506508) (lf 7748542331546732412970) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712114393) (lf 927837191689322542)) (node (node (lf 87421577519247) (lf 7305604289999667413014) (lf 87421577519247) (lf 87421577519247)) (lf 65426781003847) (lf 3293467) (lf 1144026466477916236)) (node (node (lf 7583703087) (lf 9076545766473557393434) (lf 7583703087) (lf 7583703087)) (lf 6241755165) (lf 3441009) (lf 7822230229749414133804))) (node (node (node (lf 13624369291) (lf 13154451506) (lf 13624369291) (lf 13624369291)) (node (lf 117661570228418) (lf 9076563787469136674854) (lf 117661570228418) (lf 117661570228418)) (lf 69826438094895) (lf 1135014318951071772)) (node (node (lf 100615582834835) (lf 7305604285601620901902) (lf 100615582834835) (lf 100615582834835)) (node (lf 114363102445710) (lf 1098987168514752562) (lf 114363102445710) (lf 114363102445710)) (lf 9372076526007534436538) (lf 1116991674574110772)) (node (node (lf 1026919682631049378) (lf 7748380190965030502422) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 135804116164759) (lf 3309867) (lf 981902377450422358)) (node (node (lf 1499191) (lf 7453376403172240179226) (lf 1499191) (lf 1499191)) (lf 1769680) (lf 3244411) (lf 891797393312587802))) (node (node (node (lf 25840603766799) (lf 747680010911137814) (lf 25840603766799) (lf 25840603766799)) (node (lf 14564270277) (lf 7748524314949199642662) (lf 14564270277) (lf 14564270277)) (lf 66528305913909) (lf 954870333990141982)) (node (node (lf 14496768136) (lf 882796795959492622) (lf 14496768136) (lf 14496768136)) (node (lf 14027432137) (lf 129755526316140) (lf 14027432137) (lf 14027432137)) (lf 14093889002893577470046) (lf 900827140340645946)) (node (node (lf 163830319906859) (lf 1098986071285202966) (lf 163830319906859) (lf 163830319906859)) (lf 8120901657) (lf 3522881) (lf 6346391609265000529936)) (node (node (lf 8120639513) (lf 1107976778805067814) (lf 8120639513) (lf 8120639513)) (lf 15906676933) (lf 878287698908119056) (lf 115461874925601))) (node (node (node (lf 1225023081257508878) (lf 91268861247526) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 8634058124478159274122) (lf 9076897053841562697766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800631) (lf 810742501865848876)) (node (node (lf 6862900449933387776138) (lf 107761669881870) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8929188018558074372242) (lf 9076743951245441122378) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3260687) (lf 927851485340483656)) (node (node (lf 1062944631225090188) (lf 90170288652314) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 67626072629275) (lf 3195219) (lf 7379409283991684235292)) (node (node (lf 8389107765) (lf 135250937036850) (lf 8389107765) (lf 8389107765)) (lf 136355549839560) (lf 878288798956634136) (lf 891790800672309262)))) (node (node (node (node (lf 109961364504713) (lf 134151425556596) (lf 109961364504713) (lf 109961364504713)) (node (lf 1728707) (lf 1108000968060878930) (lf 1728707) (lf 1728707)) (lf 9298240007368016167116) (lf 878288799225069596)) (node (node (lf 696349) (lf 738672811790483470) (lf 696349) (lf 696349)) (node (lf 61028197556295) (lf 945849387618811946) (lf 61028197556295) (lf 61028197556295)) (lf 69827377979451) (lf 1080959579020197934)) (node (node (lf 87421510402190) (lf 9224065673668950442006) (lf 87421510402190) (lf 87421510402190)) (lf 52232641372183) (lf 3408159) (lf 981897979403911246)) (node (node (lf 7583703081) (lf 7453250302382673575962) (lf 7583703081) (lf 7583703081)) (lf 8523604055) (lf 3539313) (lf 9298113888429124780108))) (node (node (node (lf 112710479093899) (lf 13154451566) (lf 112710479093899) (lf 112710479093899)) (node (lf 1477229061658452038) (lf 91266847490086) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 13577380161132188794928) (lf 878296495940796446)) (node (node (lf 118209782161559) (lf 9076491716680959082510) (lf 118209782161559) (lf 118209782161559)) (node (lf 5436465225) (lf 1107996566926999602) (lf 5436465225) (lf 5436465225)) (lf 114852675792889672658288700) (lf 900819991971561526)) (node (node (lf 3691372583) (lf 7305676347593705472022) (lf 3691372583) (lf 3691372583)) (lf 1108004270019068054) (lf 3195187) (lf 1135024766928781398)) (node (node (lf 65424633258023) (lf 9076707896060143026202) (lf 65424633258023) (lf 65424633258023)) (lf 1876131) (lf 3391869) (lf 135250937036833))) (node (node (node (lf 1215997190170869775) (lf 1125984578634203162) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 14564270217) (lf 9224263840848648126502) (lf 14564270217) (lf 14564270217)) (lf 139104933028021) (lf 1080953531370700830)) (node (node (lf 50031738724379) (lf 9224119712466432475150) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399313) (lf 1126035159927177334) (lf 14027399313) (lf 14027399313)) (lf 17114808566) (lf 927848738104918074)) (node (node (lf 8633913991695816810658) (lf 9224263832052555104278) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 14564384921) (lf 3490121) (lf 7895918111459421437968)) (node (node (lf 67623924949019) (lf 891806195714146346) (lf 67623924949019) (lf 67623924949019)) (lf 15369543845) (lf 810737552788455440) (lf 108859033698337))) (node (node (node (lf 79724190736521) (lf 1062942979943923754) (lf 79724190736521) (lf 79724190736521)) (node (lf 12249124504285802504266) (lf 891806189405749290) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 136905775308983) (lf 927836092177694764)) (node (node (lf 1286173) (lf 9076689875064563744782) (lf 1286173) (lf 1286173)) (node (lf 7852433491) (lf 1108000964973805650) (lf 7852433491) (lf 7852433491)) (lf 3457297) (lf 1080973872671359048)) (node (node (lf 26941189349415) (lf 945846092036718618) (lf 26941189349415) (lf 26941189349415)) (lf 138003407790235) (lf 3342675) (lf 8855148809891132719132)) (node (node (lf 1532079) (lf 115461875597394) (lf 1532079) (lf 1532079)) (lf 136355549610152) (lf 783715955561054232) (lf 747680010642702358)))) (node (node (node (node (lf 9597722763) (lf 91268592320550) (lf 9597722763) (lf 9597722763)) (node (lf 1026937276696404162) (lf 1126034058268065908) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9298226494919463764140) (lf 837759151358033948)) (node (node (lf 1237015) (lf 882787999866339342) (lf 1237015) (lf 1237015)) (node (lf 100949364644900102929432590) (lf 9076897056040585953322) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1702429936633724986) (lf 819754099167117364)) (node (node (lf 270353) (lf 891802896239738902) (lf 270353) (lf 270353)) (lf 119311441748167) (lf 3522847) (lf 1144027565989544014)) (node (node (lf 168229171789875) (lf 9224137733462011756570) (lf 168229171789875) (lf 168229171789875)) (lf 8523603999) (lf 3408249) (lf 107761669251086))) (node (node (node (lf 112711552868493) (lf 108860778856518) (lf 112711552868493) (lf 112711552868493)) (node (lf 13490512069) (lf 891820489499525158) (lf 13490512069) (lf 13490512069)) (lf 16846332147) (lf 819744752982736926)) (node (node (lf 963870386419859607) (lf 90169483345934) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 5436448785) (lf 137447141654578) (lf 5436448785) (lf 5436448785)) (lf 139105000128748) (lf 954863187500105782)) (node (node (lf 1333096279248805926) (lf 9224137731262988501014) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 5973401685) (lf 3326259) (lf 1144034163059310682)) (node (node (lf 16577388695) (lf 1107970178648227866) (lf 16577388695) (lf 16577388695)) (lf 1990819) (lf 3359103) (lf 91266847391777))) (node (node (node (lf 113810124972175) (lf 111061681406026) (lf 113810124972175) (lf 113810124972175)) (node (lf 181425459003467) (lf 9224281855247157641254) (lf 181425459003467) (lf 181425459003467)) (lf 9298276040563618513076) (lf 783718705078321192)) (node (node (lf 1270064576834289691) (lf 7748398200965493506062) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 50033618231379) (lf 9224281872839343685702) (lf 50033618231379) (lf 50033618231379)) (lf 1056881) (lf 981886984287633466)) (node (node (lf 1417261) (lf 9224317875248083648534) (lf 1417261) (lf 1417261)) (lf 16711885001) (lf 3293515) (lf 6862900447727854010392)) (node (node (lf 16845856939) (lf 1098971778573565994) (lf 16845856939) (lf 16845856939)) (lf 974919) (lf 918823943845543952) (lf 13154484360))) (node (node (node (lf 114358941237388) (lf 137448349712434) (lf 114358941237388) (lf 114358941237388)) (node (lf 130305886871749) (lf 945863685296504874) (lf 130305886871749) (lf 130305886871749)) (lf 1144050111280234678) (lf 1116987276527599660)) (node (node (lf 10537353356) (lf 945833994456023054) (lf 10537353356) (lf 10537353356)) (node (lf 134704738771141) (lf 9224480056511715786868) (lf 134704738771141) (lf 134704738771141)) (lf 3162391) (lf 1144024267454660680)) (node (node (lf 61026049777679) (lf 1125990077131866138) (lf 61026049777679) (lf 61026049777679)) (lf 137453651968154) (lf 3408225) (lf 9298077833243826683932)) (node (node (lf 1499295) (lf 137452108152954) (lf 1499295) (lf 1499295)) (lf 16846250187) (lf 837759151089598488) (lf 82472499789846))))) (node (node (node (node (node (lf 1335443) (lf 93469495328810) (lf 1335443) (lf 1335443)) (node (lf 1144016572148727966) (lf 1107994370991112262) (lf 1144016572148727966) (lf 1144016572148727966)) (lf 68727060930605) (lf 954852741401444376)) (node (node (lf 14161240211) (lf 1062958373106712646) (lf 14161240211) (lf 14161240211)) (node (lf 130306155323533) (lf 891806192090267690) (lf 130306155323533) (lf 130306155323533)) (lf 16712130805) (lf 837765199141748782)) (node (node (lf 10551960966121102983190) (lf 6272586621870053474326) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 134154915848388) (lf 3195163) (lf 981896879892283468)) (node (node (lf 3288719405) (lf 7453232287984164061210) (lf 3288719405) (lf 3288719405)) (lf 8389369941) (lf 3539297) (lf 6715398556030482104350))) (node (node (node (lf 11476787339) (lf 107763549143082) (lf 11476787339) (lf 11476787339)) (node (lf 963883583378350274) (lf 7453250308979743342630) (lf 963883583378350274) (lf 963883583378350274)) (lf 62129856700463) (lf 963859940924637212)) (node (node (lf 1252030385236410391) (lf 6125012664882062114830) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 114363102478534) (lf 909835981346619442) (lf 114363102478534) (lf 114363102478534)) (lf 140204578660539) (lf 963869287243235380)) (node (node (lf 125905692598437) (lf 747680004871340054) (lf 125905692598437) (lf 125905692598437)) (lf 135804250415255) (lf 3195179) (lf 1135023665269669972)) (node (node (lf 16376045732) (lf 107762475188250) (lf 16376045732) (lf 16376045732)) (lf 663585) (lf 3539321) (lf 107762206122006))) (node (node (node (lf 918828892453707914) (lf 747675612864626702) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 13490512009) (lf 1107993271613702182) (lf 13490512009) (lf 13490512009)) (lf 2007157) (lf 927831144039825438)) (node (node (lf 10268885128) (lf 90169483837454) (lf 10268885128) (lf 10268885128)) (node (lf 14027448521) (lf 111063828643914) (lf 14027448521) (lf 14027448521)) (lf 69827243729007) (lf 1135007172595253302)) (node (node (lf 11342749833) (lf 1107967979624480790) (lf 11342749833) (lf 11342749833)) (lf 8120901717) (lf 3440961) (lf 1144050655733727352)) (node (node (lf 3825639465) (lf 891803996690890790) (lf 3825639465) (lf 3825639465)) (lf 1876165) (lf 3506559) (lf 108856349179937))) (node (node (node (lf 927837190414786698) (lf 891803995080278054) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8043708269824413548682) (lf 1098969576329035814) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69827109511223) (lf 1116985077504344104)) (node (node (lf 102814874558603) (lf 909805195020877838) (lf 102814874558603) (lf 102814874558603)) (node (lf 118211795902611) (lf 1107994367904038982) (lf 118211795902611) (lf 118211795902611)) (lf 3514795) (lf 1144016570873266234)) (node (node (lf 130303739076749) (lf 9224480004834669281302) (lf 130303739076749) (lf 130303739076749)) (lf 67626072694859) (lf 3490125) (lf 6198817663272125448220)) (node (node (lf 4094124077) (lf 111061680865330) (lf 4094124077) (lf 4094124077)) (lf 16712081577) (lf 1080953530431176720) (lf 90169484050446)))) (node (node (node (node (lf 110511187435657) (lf 111061681373258) (lf 110511187435657) (lf 110511187435657)) (node (lf 1614019) (lf 1126010968523882570) (lf 1614019) (lf 1614019)) (lf 139104396091565) (lf 1134996726496591896)) (node (node (lf 434201) (lf 1108015260101427308) (lf 434201) (lf 434201)) (node (lf 1062963875027697804) (lf 909820590599782442) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 136905708437720) (lf 954858789453594670)) (node (node (lf 10671579287) (lf 7453178242589612261398) (lf 10671579287) (lf 10671579287)) (lf 47834326425623) (lf 3326235) (lf 954876381639639118)) (node (node (lf 3288703017) (lf 9224119719063502241818) (lf 3288703017) (lf 3288703017)) (lf 8389369885) (lf 3457393) (lf 9298113870836938735660))) (node (node (node (lf 13624500363) (lf 108860778528818) (lf 13624500363) (lf 13624500363)) (node (lf 1646665) (lf 107763280003110) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 1144003926019784732)) (node (node (lf 118207768879251) (lf 7453178238191565750286) (lf 118207768879251) (lf 118207768879251)) (node (lf 113813011087502) (lf 1107994367903711282) (lf 113813011087502) (lf 113813011087502)) (lf 2072701) (lf 1135006073083625524)) (node (node (lf 1368103) (lf 747680008897871894) (lf 1368103) (lf 1368103)) (lf 135804116066455) (lf 3326251) (lf 1080981569252753494)) (node (node (lf 31339772698647) (lf 7748524308352129875994) (lf 31339772698647) (lf 31339772698647)) (lf 1925349) (lf 3277179) (lf 93469494558753))) (node (node (node (lf 43432789811215) (lf 1107967981101432854) (lf 43432789811215) (lf 43432789811215)) (node (lf 119310502109321) (lf 891803993067012134) (lf 119310502109321) (lf 119310502109321)) (lf 68727329169461) (lf 963859941058854942)) (node (node (lf 1269787) (lf 7453232281387094294542) (lf 1269787) (lf 1269787)) (node (lf 16174948557) (lf 134153572876398) (lf 16174948557) (lf 16174948557)) (lf 14093889002893577404510) (lf 918836589504331834)) (node (node (lf 163831125213227) (lf 1107993270539960342) (lf 163831125213227) (lf 163831125213227)) (lf 14564384981) (lf 3547567) (lf 6420178585559972954128)) (node (node (lf 1531963) (lf 1125991177314582566) (lf 1531963) (lf 1531963)) (lf 15906676901) (lf 734173610343907344) (lf 13154238497))) (node (node (node (lf 10035389090458612408334) (lf 1107976777194455078) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1679437) (lf 9224471006431507546150) (lf 1679437) (lf 1679437)) (lf 69826975031351) (lf 819749701120606252)) (node (node (lf 8043492070650799079562) (lf 1107993270003089422) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8929206032956583854226) (lf 1062960570116702282) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3293455) (lf 954873083104755784)) (node (node (lf 129753983303820) (lf 107763146637338) (lf 129753983303820) (lf 129753983303820)) (lf 138003407855819) (lf 3227987) (lf 7600770212876601507868)) (node (node (lf 8389107757) (lf 137449960325170) (lf 8389107757) (lf 8389107757)) (lf 136355549839528) (lf 756694357796782104) (lf 909805199181824014)))) (node (node (node (node (lf 109962438246537) (lf 135250937184374) (lf 109962438246537) (lf 109962438246537)) (node (lf 8412670172896167502018) (lf 1126015366570393682) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298240007368016167084) (lf 783715955829489692)) (node (node (lf 5704687645) (lf 6124994650483552600078) (lf 5704687645) (lf 5704687645)) (node (lf 43435743043599) (lf 9224317886243199926314) (lf 43435743043599) (lf 43435743043599)) (lf 68727731871803) (lf 1116988376039227438)) (node (node (lf 270367) (lf 747687708163620886) (lf 270367) (lf 270367)) (lf 65426780905495) (lf 3440927) (lf 1080977171206242382)) (node (node (lf 7583703057) (lf 7748398207562563272730) (lf 7583703057) (lf 7583703057)) (lf 6376054815) (lf 3178869) (lf 78074721083406))) (node (node (node (lf 112711552835723) (lf 135253084668022) (lf 112711552835723) (lf 112711552835723)) (node (lf 180325813190729) (lf 1098969576328544294) (lf 180325813190729) (lf 180325813190729)) (lf 16175177937) (lf 783715955963707422)) (node (node (lf 819742003801809042) (lf 9224065669270903930894) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7583965263) (lf 115456103563314) (lf 7583965263) (lf 7583965263)) (lf 114852675792889672121417788) (lf 918834390481076278)) (node (node (lf 95668787273890) (lf 765694407407386646) (lf 95668787273890) (lf 95668787273890)) (lf 1108004270018969750) (lf 3227955) (lf 1144031964036055126)) (node (node (lf 65424633258007) (lf 9224281848650087874586) (lf 65424633258007) (lf 65424633258007)) (lf 1990891) (lf 3416479) (lf 765703198936973345))) (node (node (node (lf 1216014783430770703) (lf 11007000626) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1663051) (lf 7748542329347709157414) (lf 1663051) (lf 1663051)) (lf 136905641074869) (lf 1116982328389730334)) (node (node (lf 50031738740763) (lf 765690005334343694) (lf 50031738740763) (lf 50031738740763)) (node (lf 16174948497) (lf 7748542346939895201862) (lf 16174948497) (lf 16174948497)) (lf 1056895) (lf 954865386523361338)) (node (node (lf 8633859947400709554314) (lf 7748542320551616135190) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14564368585) (lf 3539273) (lf 5829873772398985314328)) (node (node (lf 67623924883483) (lf 909820594223661098) (lf 67623924883483) (lf 67623924883483)) (lf 974959) (lf 819744752043212816) (lf 137447141654561))) (node (node (node (lf 114908697059469) (lf 1125993374727225386) (lf 114908697059469) (lf 114908697059469)) (node (lf 1495254456089575501) (lf 93465870745642) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 1144050661371822294) (lf 954857689941966892)) (node (node (lf 10478164998020239958042) (lf 7748542316153569624078) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 119311307530437) (lf 9224480037820018114642) (lf 119311307530437) (lf 119311307530437)) (lf 3490065) (lf 1117002669690388552)) (node (node (lf 25841409253391) (lf 90170289143834) (lf 25841409253391) (lf 25841409253391)) (lf 137453652033738) (lf 3424599) (lf 9150296715071022415900)) (node (node (lf 1532063) (lf 13154680942) (lf 1532063) (lf 1532063)) (lf 16846266603) (lf 878297595049787416) (lf 82472499298326)))) (node (node (node (node (lf 10403029131) (lf 107763280707622) (lf 10403029131) (lf 10403029131)) (node (lf 1026937276964839618) (lf 1126035157779693686) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 9298240007367613317292) (lf 878304192388087836)) (node (node (lf 30238650343447) (lf 7453160223793056235534) (lf 30238650343447) (lf 30238650343447)) (node (lf 114912858300615) (lf 108864805060658) (lf 114912858300615) (lf 114912858300615)) (lf 140204713140459) (lf 837768497676632116)) (node (node (lf 1351843) (lf 945846091768283158) (lf 1351843) (lf 1351843)) (lf 135804250415315) (lf 3424553) (lf 963886879429279828)) (node (node (lf 168229171806259) (lf 107762474696730) (lf 168229171806259) (lf 168229171806259)) (lf 778333) (lf 3424633) (lf 891790796242821134))) (node (node (node (lf 112711552966797) (lf 1107994369112064070) (lf 112711552966797) (lf 112711552966797)) (node (lf 110514274869385) (lf 909834888009039910) (lf 110514274869385) (lf 110514274869385)) (lf 16443662547) (lf 837759151492251678)) (node (node (lf 963870386419851410) (lf 107763146539022) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7583965257) (lf 1108019656671526962) (lf 7583965257) (lf 7583965257)) (lf 16980590836) (lf 963870386754863158)) (node (node (lf 162731479400489) (lf 891795194289471510) (lf 162731479400489) (lf 162731479400489)) (lf 5973401673) (lf 3391803) (lf 1117024659922944112)) (node (node (lf 135801968320663) (lf 1125984577426145306) (lf 135801968320663) (lf 135801968320663)) (lf 1597603) (lf 3383707) (lf 107763548373025))) (node (node (node (lf 113811198713999) (lf 129753379078252) (lf 113811198713999) (lf 113811198713999)) (node (lf 181425459019851) (lf 945847188595556390) (lf 181425459019851) (lf 181425459019851)) (lf 9150688575524852891828) (lf 819747502097350696)) (node (node (lf 102815008792731) (lf 765690009360875534) (lf 102815008792731) (lf 102815008792731)) (node (lf 185823237144659) (lf 945864780781600838) (lf 185823237144659) (lf 185823237144659)) (lf 3285391) (lf 1080966176089964602)) (node (node (lf 1351139265865973805) (lf 1098960780236013590) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 14564270233) (lf 3342667) (lf 7600770210677578252312)) (node (node (lf 16845856923) (lf 1107978977828323370) (lf 16845856923) (lf 16845856923)) (lf 974887) (lf 927831143100301328) (lf 108861047504966))) (node (node (node (lf 114358941237384) (lf 108864805634118) (lf 114358941237384) (lf 114358941237384)) (node (lf 112713566560397) (lf 107763548930090) (lf 112713566560397) (lf 112713566560397)) (lf 2039929) (lf 1135001675037114412)) (node (node (lf 1286284) (lf 9224317870850037137422) (lf 1286284) (lf 1286284)) (lf 1098997070630109380) (lf 3211543) (lf 927853684363739212)) (node (node (lf 11745452199) (lf 6272640667264605274138) (lf 11745452199) (lf 11745452199)) (lf 1126020317460381850) (lf 3440993) (lf 9298113862040845713436)) (node (node (lf 2089143) (lf 909835987386449990) (lf 2089143) (lf 2089143)) (lf 16846250155) (lf 878304192119652376) (lf 1107967980832997398))))))
set_option maxRecDepth 524288 in
private def p20383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11141768bbb863a0eb25dcc1ff09552df6120822894232df4508425b878e08f412d82288a73053c29c819c976f0f7c4e54bb187a22ec23fbc1b50fed2e761ef8b9c976b0f7c52f425b8522096c10d4bb387a2086a5d8c2fb043d2ebe22282f096fb0f5c4fb83d716f92eb6167843897570b2421c4b9f84be2e662ac82e096fb2e7c2318bab02420b6c11e8b9b16fa25dc43085a117320eac19a4bab87ba280a5b4c43d16d116261b4858889df13bc2964ba984a22caa5cfc3df173d2e9e11c8228974b08f41144ba385960a9a2b8c2f30ae20b7a5d0c3d7125d2e7e1eb89ca973b0f741eb8a4e8a8306d458e45358a3615020d8c1b10a692e6e11e822a97332cac5cbc34f07592e561a9848e97272c3c581859d86d20974170826f05e616da2c0c3d5025912d62ce85b5096914ce2c0853297230c245c7c29104592df61b4822904560a44184858984be15642c44b67841e10f45b34b6383a206740a781a102ba04b22dfc4e70b8d16de1ea821e8b53084408f85108b33047c21e859881230264048819b09fe02a22d0c2110a21165e0cf85918a7a157a2c4c36905c5161e581825e8b0b13645b14231857208c213bc38504ed15e626c8b7c8973136c25c455589ba16fa242c4db0909120e26d8482899b135c26644cf89ae133a265c4d7099501b608e806c8903136c2404073823a01ca21ac4dd0869030e08d80c2896b136425a44b389b212ca25bc4d9096d10c626e84308a8716142aa451b8b0a146a29ec5430a79143e2a1850e8a1b15e428645658b2215922bbc5a10aed15462d085508ac316dc2b0453f8b6e14fa285c5890a1516062d485968753161c1d4457f8b020ea22bec57f0751152e2be83a8841b152c10645498a9208325c5c20f1601041e08b81068213045c0844105822e0412038c11d00e1042e08b810a96f3083c5bc4b77841e2dda037c11d00dd2d5626e8b549657083c595421b841e086a134c21304d10556091815482a7048c0a94219841e086210fc20f043d0bb610a82ec85d7085417542e9842a0ba257fc4dd15fd085e1078216845708441154229842208a2177c21505dd0bc610a82f084cb084c132426d842609b209bc121026d099e109826684d7084c1354139824204e2094c11f025104ae08f812a825b047c0964159824605620adc12302b5055e09181568b1f00845c5454d841e163a28fc5a10a3d14d610683a90a6a15322a2c5450419153e106854f0a992c760cf81510a732c7429c4b8d821a01925b6c17d02f628925afc12316bd16c6091802716d9157624e85b10ab92e2e09183fb02ca056209dc123030204ea5c4c02700d513be2bc84ee8b5f16242d74b8786da097a2d9c083021a02fa297c52f093a150c2d94b8585ae01fa5c1c2cd075910ce26e843297030b5403e4b7f88b212fa5bec1f1096d140e28985028b1f0f1c2c74b7b816a2dba5bcc3cd04352dde1e6821e96eb0d445b9c2c707592dc61f283e7002d09de15c827689eb0ea427a810a84630d141184b6f86aa03225b6c18102b513de2c982c38b0a13da037c197058601ba5b5c01f0b452da61e283c096cf0f441e0451d84220f02274c4e90a392d960eb814e843b084411e821c96c707c41c784b516a612025b0c02f00152d7e013800a96b30f5410e4b41804a2d62290c5910a4114460418b408a0b168428240f78a2203da2dfc18d086912e622584b88af70ea403784e50b0113d6289857a89cb139427a45138b7e144a584c2df1612066a5aec12300152d6e08f83d30255163e128821a89f313a427c441f89ca163a20dc41f075e106a2d1c0870015154e2d185910aa500c6018800a8a4b13a42924b598106002a5abc02d00152d560cb82c3086912e60f684b896a716742dac5b70b692d4601280f2969f0cac1164b4d810e00940054b4b86ce0b82073c1250291038e07380e300152d2600f8044968f0c8c1564b4589ae0e0424c859f8752167c2664b43875213442cfc5bd0af5151e07280fa89c708342a384e30b3e120a59dcb3b06f12d0600f800a967f0d5c1814b3d841e0b1c59a83ad04c20d5c10f4b35858e2cd41d64b3b85d60bb4222837c9673083c10e4b339666083259bc11f0242052259ac23b0551285622084768a6b13a42c344ff8a6a13fa2c1c4e30b3d14461d485110b6e15f2273c4e70b060ea2298ca07061e28520afc1ef0716102c0af82770a62159e2c28566966715142dec5bf0b792cc613083788b5716ac27f4a178292283e090813a8b37285c1b48a0e8a13166c2844b2f8042002a596c1d514e52cae1e3821c96530fdc20e4b2787ee1062592c441078100de01b800a96470fdc590c3c307812c7e0bd8a348adb15b427f4b1d8b1214aa12dc26f04b515662ac856e8b6315e42d84b1b87fe0f0258cc4010781089e108822689a3135c26844df81ba142c26f855b04bd16b62cd85ac8b330f4c1e045738b1615a62df8568845b084411644e185c215cc22884e10b3114062c48500960b097c58281508a0f040c06e80570a0e13ae2d584ea962f0cac05f456d8b5615b22acc59b0ab12c56109827f043d13ee2d484fa962706d41868b0a9623067458482e0961f15e42b945718b1215c2586c23d07d92c2e171819f161315cc2bc853a8a6b16ac29a4b078b1214e2582c52d160715e42ae4b01803a002a294c59b0a512bfe15f81950865) (ReplayFast.packedGroup 6 0x15442b14cbb83a6054265cc3c9078a25e2653c3c9194d32de1ec8aa0996b0374286853a954b0dd41364a8587c2272a4d5ca85135607445524cb383a2053a147c14502720a3c09b45b18b6204ea658c3e1195f0f645214cad940632ae1ed89c6995303245fb4ca7878e32961ec89f6818f031c064835f002d328e1a78300991330fc0a28139181a3222650c32b0455327e0118c99075a0a7c1344c9d80f60aaa64dc247003113861b384e08a8f151c0234c9984f60eb264bc1450271323e0f98c8e99270ec46494c95848a08aa649c31d17960bb2648cc530759323e0fa8a0e860f0eac1834c8d8716139a456c8af11660a54456489b913622640e8889299170c1c1764c89844a2eac1fa45a7848608aa299c4e90b4d0f8e09c83e308f5114629984508adb0da412e40a98ada02a2643c1450031313662688d29823304445c48dd82f22372626c3e111e530461ed88c686df0dbc6088c4d04d93216123822a9907122c23b4c81833e12740d684c508f931fe0ea836b162131f65f7826881eb03d40ae8046832704740c9434d82360d322cfc1170b3d2d161c88b44986b047461a4c2b841e30aa2dbc5b704d131b60c68c6c8ce7047c3394c7782fe04da60bcc17141d2c660918b1882ab0fec0aa4c5787f2315a39cc3930e71312e1268c4a84cf008c1334c1187fa3042609c3c9182515e61c7857898e3100463b43cf879e31c2620c3cf188130361a98c0c8b570f342d541e1805607825f6c40117d92f3e1af8bce98f70f5410d4b1984262c6263cc00b002a020c0644c77805e09aa63ac2fb167109d61c2827498e706fc5074c7182ce04a2637c18d086531b621384328a0b14140614c638582318a635c525027d2f46197822a8a9311141e0452180e60b0c5e841938326072c2a48521027d05560b1815484cb0ab41324c6988860ca41784c6787f2008c140826a98cb051c09444e3878a121c1f6434d839a0d342714c638afe13940394c61873a133a25ac4b5090913e627c806e98bf0b04039457d8afa15dc18d455d83aa0db45c384c70ab931765e583ac93f30bd44fc4b9f85ea2e7a3b6c119023a045c3a5800f0ed9316e1ad80cc984b10046124c59807e03fa17ec2fd0759315e13e826a98ab08ac163822c89df13bc0a84c5384d60b141364673824605b43394c51876e0bc2133c27f04cd313e11d8b38989b0b142228baf172e0bba625c2f716553126194822c96b3083c5ac453583b214d40844c4784420ab2585c3111615138625884e0988b0c3c0d98b0a98870e740844c2f859630ba620c167025930fe1238228987b00640098c3b86a20b541d64c398422084c16482a68e730e6c1cc8651040a1ce261bc04d021530d615e83850af930ce1b582e097970d5c1a7822a964b00a4152826895670ff45924aa782822f2a472c8e515660a6414d8aa695672acc14b8aaa91cf112c4a248e591d2239414a88e698630584275444187921102617c05f00f9305620081fb1829055e0178156985b10042db8c2498570eb41a8834f16b116de1ea85b7043630a61ab8b72984f10046128bef8452307c116455f86ce2e7a0abc40117de07d40ab450f8a1e157a612c02f04d10b8e1b382e28b6307cc2d84c2386de2eba610c145026d307e1a88b82983b0a6412f42e384be15641714c1b87f60f0260cc0e901f5305e2008c1583e62fb25f7c40117dd304e0a183f298230dbc135401d803a01d4607c0fb0085303623a848e98170214196844305d92f5e13e8bd69813104c2604c0786c20332602c35106be02ea601c36101912e461da83ee8b570a2410d44eb804202ae0ab81f502b101fe03f804280af13ac2d58057172202aa600c03d002d2ffe13f854c965f048c597459f873a167a220c44116352ff62de84ce97f70b941bc4bf987760ef425480eb09552fde03a801483c30ffc0f0815897eb075c0a84b8d804a2e325efc3ff17bd2fce2c1857c97e300b41b8826a89df13bc02b4bef805e05625f6c02f02b52fae011827f04d107c60b0812881ef07c407b4be981fe03b258dc12316352f9e0c5810900e2139428c452f8a5e0542590c12307f62c825f2c3fb02ca00840ab4be38d36108c34a4be18b6a152a5aacb5509ee01ba2c3c5870a592f7e01581e102b52f7613083768927124c2c24bdb87ee16625ecc3f900460a041344bd787f209a25e8c59308692f3e00880cc97870d5c1a78226971704a4095815d034214e22a0c1d10a810b9e0a18bc302720a3e0b981ad1639096e490825b0806095c1ee83df179e0a3c521814317a10a3e1e48215023e2e945cd823d16b2086c17382c5051e2e2c1554bd586e6021c5d74bd38372226a5b5c21516d52d3610a8b4c976b0dcc256425b9242096c5e68bb484b70f7c490825b17a6050c5214bd384b62f465e58a4284b7096c1ee8bcf949e2f360a18bcb978607ec09c457186b6032212dc2111736096c11e83090ab615c45ac4b339666133a5e4c2d100f92e4e5c98bc78a5a14ec5b14bc58792051c12383f09787050c09b4bbd858a0aaa5dbc26f043d28460e88b1c92430f5c5088bb708c60f745018bbd010e02144bb892113d606dc0e88b1d02e604dc0a28812977b2ef44fb4bc197560fc25dfc32b169e08ac1638bbe977b0f1c5cd823d063a08a45de82fb075a0b2424783ec977b2ef41628216977f08ac12183ac977b)) (q (ReplayFast.packedGroup 6 0x10b4212875f17561d8201ac09b03fa2dec0918119022e00d41ad80c9015a2d84095800f028218543b9876d16be002c010822b02a9076e16b807c82ab045c08c879904460abc3b74141824603fc0108039001607cc1dc81588257048c08c811d022e17443a580890015031e16e87cc806b046408b80350ee203fc08b8035023a1d4c007800d0c9a0504091802103b6002a01ac141006a048c0958021018e06ec10a800b024604ac01080350282031c0dd817f0232047408b80ad02aa003407d874a82ab300c08c811703e206ac07d87770232045c3b5844d0fa1031e1078b39001e004406380ad001504ae0a0803502460554015817f03762ce40078011025602b4063417f842a168a0aac141006a046408e811702aa06ec10a80f90e960034007817f16be076e0568cdc82ff047408b811901f21d2c0bf80ad01920eac03e417f842a2dec1758b61167505560ed8b38828300d45bd83b1076605045af82ed02aa00ac010817f03b708bc07c876c82ff046408e811702fe03e43a5877105a208640dd417f82fe2ea40ddc7cd05ea1f420bfc11d022e01f43a9415582820ecc5ae414196f602b465380c906be08ac0a083d50f6500d61e280348283329c3e540898056008407c4035806a050404480ff0232047408b874b001a2d6c3d840898112048c08c81170042055430a800a82ab07ec0f9815300420504044858f02aa0edc0fd815a82ab048c08e811708c2130407d800b03c2351c2e84141811200d408c8117034a05040dd81f303f6054c07f86150ed22d7c3ce87b902fa1f3a0a9c02102c2054a0a0c1a501122dec6018141038210ec0f98c1503f607fc176845b02aa13045ef837912e5022600080ad180602240d281411732070421d81f303f6116c67184c08113000422f83b7087e10ec04481c102fe076c0ad412b8246046408e81170ba21d2c095800a806b048c10783d11672087c117800f00221db406380ad001600d4095c02b01f1026e04d87a5037604ac3e183df0f6d04ae04d81bd0f49026e0d68d1109fa13ec08d81190f7e1ebc1ea812b0342026c1798a6384a22ce23e0c3d90f81282e1e4812a92eb0bd463f44ff833613fc053497387fe12b22cdc59b12fa25d41b389728b37166c1b6836b141529760fe8201141d295e62e82ac931329ac4c5836d14b1261e4c38a6313120db452b498794ba0dac1b3898694bb29744c74d4d84c20df26a5c98b020624ba6a4ca4105ea291219ac339066a0d441144d47807205c26a2c1e51a87071c2a24d4180ba045269fc4bf082934f621f82fb05d934ee1a78c909a6734cc59c4d39859e0fb2385c3b5058e19ce16483ec880f1c2c33984070e1134de59b83f29a6b078c0fb80ee9a67307c10f46a18d421a8c11186a69a632e5c59c49c18242047c4e04d2f824228aa696c27f043534ae53f817d144534a60bb817b14bd349e090800a94ef05dc0be8a769a4b140c0844d23805a00bc4b5459f89ae167a2a4c2130a912ace1098ab286df0ff41b74d2187c23402683c3c51a0d31b615b8c6c98eb0f4463a4ccf805a333a552c02d1549318e08e8c629a3f07043424d1d82ee2c725b0c21316c112a625d84a89a37091c1f94d1985a610e2659c1d1033a14dc2948cb29a2f345c1e28ccb0786345e6428247028a0fcc1a9833496d3084c0908b68942305cc0d68a1096d30ff45b44af386d22bca5b0c12316c1306e0918c1a9647047c5914d1582ee2842095c1470255273e1ed89ce965312ec594428180020a0263bc3ff186105060a08c76999f0ff46674aa587fa2a92678c3d919e1344e1a7847a9a23045c08d80a69a1f0c3416f4d0d87b229aa685c3d91469299e1ec8a669a130f6c5434d078876121c22d4d0585e612be21d8b070b5e0674257849a961706dc5854d03973a294c680c3db07be2b9a67fc369152533d656d83db1495162618682950b112b761b58adc99c312ec20a4c6787b628e22a3c3d713d50a06633828102ce151a297c4c70a5d287e1eb8a1e992b0c9464a4bf582f62fd264dc4bb08c1015e0818056815f33846428147015e326a423c3db108d2e661fd8cf48adb0da45cc856c99fb0a7c1d6449d885a127267dc1d3160933e62438cd699ef0fac66b4cf58002058c0554a5d86d2297263fc1a318fd296e1eb8a34945b28b41ed83df15e128b652d8a58945728ac1ed83df153128ae51583d7145933ce1ef83db15e9334e0db8cd299e324bc041898a99df2eac27148c987ae2322676c3d713bd33ae08584e989d21722674cc3316c715bc5b1857499cf05840964ce58876121c23b4ce387fe056a670c147048e337464d4cdf86da097266ecc0307e5336e0e9898e99b30a9461f4a5b87ae296a66bc47b18e707fc23b432f865e08046394b638a5214f45b14cd3922606cc4c644af895e334a66ac1d103aa27822a4c3fd0a91334e0d0846099a30f6c56f4bcf83462812197c1bf065e2f4409c8bcf0179154e2418553046913be08181d109dd0a1e14383ac996b05ec0a8450f85460eb206ec25d0a1e03720cfccb5033d333e1ba826a991332141e28c88957b28ec1ed8abc999b0f6c4444ccb99123212664c3db1555331e55583db146133164d883db1309330e1528c2692ef0f6c4bb497b87ae25ea5f7c1d515152c9659282a517dd33061bc84ac997f27d4042891a997b025406d4563846e) (q (ReplayFast.packedGroup 6 0x1ee620684388f6f119426647b388a6123a226c04d031601c2061c09f0386030a1a3c34708991ec61b080ca846330d42a8823089f70b4427d443186c2123a1c9c46f09990aee15d843081cb0e4c07247af88e62e523d6c35507591eae05080c28f4f23446948a288f4b05f40bc88e08f3f2f5c1e68c57167a08d23cec2f707591e6613f85b68f2f0b2c040449d86ce074c2af82e10ade14a42d6849d02a11e2e1ae8b728f131ddc1d647838f061fdc3ff47858d1a1c5c212871c8d530eec001826d0e2a1aa447240c7800e000c063478382421ba40dc8830826304c42fd46e383ca07b4371401380260b5400c478182f21a123bcc6c316aa175a3bbc2c907e11dd60da86ef927e0c344a046e9836e06cc41246a98d821aa40cc86dc86930d241a586ee8c33186437486a48c47188c35f809f0c9d188e05080a30c79188631086270446188a312c093011618922f7c92b12620c3449641318bde04c42fa4773873a07440e984e9820e13a42664481872e0e7439b444d889a0724240475b8eb6254a3b8c3e1155d1dbe090812303091db627484d08ec30ef400387608ed7048c697476984560c94287476787c22a223b2c6bf04461ad23b1c12307c227023b0c35706a20bb23afc00703f602fa3aec3e112a51d6e09083e112611c9e090893107b625822f4c097012617a2357c7450e4e11343574759800e000c36e80d302b51d5e1da82cd1a711c6638c82230ded1d56373842d0d0d1d4e0d189788ea3047c091816a8e9b047c09f874c8e9f27e44fa474d823e048c4f78cd512f91d2e1b681d70db91d2617a8a7c8dd714b428680da8dd302342fc46bb8006010c25cc00d166d05060e484b908960502207c11f0246103c0b5464d857610d2320c1fb0d2518e667f8a968c6b26541b389968c2b001c00181231a69184e2fb887d03a221522fbc1d703a6214a2f9c11f10b117b608f81a4896b112425a4511824614444cb45d180222cda2d2c3b507e1168e08f812302d1165662d80b88b1b043405c458b98aa0eb22c3c809034620522c2c2c50ad7092410d455784360b14698454386fa0bc2292c43f05f61402018c211023e04f41e48147015e00c4291c247002d147e4c183df135114464dd81d31345142e35c86bb0015140e1fe8b248a0334cc17644ff8dd21bac1e044fd8656315464983ac87c706fc1f14227972e089a10bc27d079a085a056cc97190e02b42b844fb807a0202276c1e1079231ec20883f0890b12542c24217847a085a219c1a10b010ece1b3825c874f0ca45cd420b842a082a1d2c3cb16510e861a58c6285d710fc58c41058a06041211ac27d16f108be11e8b5884330ca45c7420b888a2c8a0a6c587029908260aa80c883e330bc00d417f86b20bb20aac35506b60bb2093c125024e118209fc1d703a625b209ec3c918c904ce0fe80bb0229038e1808bb30605029e05389ad15ba2b5a053c0a715c20db44d740a786d20d9c4d9405584262d5a007c1fd03f6003a01ac2230469003e08c800f022e038c08e874b001a1d9c02a86130eda18541d383a50416082401a8463026604dc053876f00b6002c05681c0826708d4635855681cb088c14e4035822e046400780e300aa1db408e874b0c2618541d383a5041200d43b7805b001608dc05685430b4a04ca01ac13f0ad6003c08c81170ed2038c08e874b001a1d9c02a876d009600d41d383a5041608241d080e50aae149409e8179014e0a7209fc00f01c61db42a883a7074a08da099c48318061dda072c235014f088c072405581c6003c01a8119023a045c02a81fd0e961db400681db0ece1dd4053876f185e1da4099851f0b1a2bfc0bd87968267082c104813e814f045c08c80a703fe1de2053c3a7041608241d084230866162c2ca85bd0a4a13441ef813c80ab0154071800f074e0e9410582090232047408b80a7001a01ec0fe876d0ece04cc09e85230a86311c11a41338232045c0fd81330ed1015602a8119022e003c07181fd01cb2dec3b940d982ee1ef2053c1fd0e950156184822d01c6003c08c811703fa1db43b782230f3e00d4071811d001e045c08c874b001a03943098615035a015427685010a16029c28887ad0f8e074406c40a78236045c05387aa81cb05cc0bb81370f75038e0078154818f026c06380e30015003e0fe800e81c717c40a585f4818f17cc0a585f6813717f42ff800a801f046c0078117023a1d2407f80390eb203ec2f685eb01c6026c3ae400f81fe03ec5bd817f018e00d408e8117001e173c2e880e30ea207ec0a5874e801f03ec5bd817f018e00d408b8075001a003c01d81f303f60394320814b0c71039608b8035003e06b407281f106b60324056851102b6052c31b40e5822e0bcc10c879d045e18dc28880e4845f05dc09b87b881cb046c08b87a70f8a026427f40c7803e047408b874d0c6618d43c1800f007614445b5800b01ca15c43c287810432031a0bfc0fb003e2dec08e8117007e00e42e785d10eaa1444064835f06b608640bf87a70f9a0c3c11587ca83e31e2c0a5878883c30f54094415b8c7e1904005412b807201f204dc0350236045c0fd814b0eb5022601d80fc806b00d404d8089025500d601a81558236046408b81fd0ead04ae0fe812a82832d4c242412b813600d408d811703f607cc0ff875b02b6338c3ae876507f613043b184950fae) (ReplayFast.packedGroup 6 0x1c00184a302b60ef417982ed0c9e00d4090811f02460654237863d03821d7c05c8637086212ec0b586330296301c4ec830d05e632145d48a7a832b047c22a863b000e000c251815b077a0bcc176864f006a065405f863d0332251c55c8623061e17ac5578c850f610656248865b0c9e0e5400380030946056c26685c7023e0cf426b80350242048c0e0875f017218dc218836109760c1c0b586470c6610b40a589da806b12442318a15006a0654327865b072a135c15f864b067a13342e3848b060f20c41d6864505620b2c1c28add0b9d0afe01a84cb142a0d6422983b510621e2c1d6821b060d06561de847d03f6065213ac12102460a840c24195942a132c01a8481022e118c00383b5000612443c5822b09160eb441882b105920b2c10d8063055e095c6118ad7090e130c2018195099a17042e2856109ca107c15f82750d1e11342f042bf8e12155434541958e861bf4386872b09ba15920c9c33d07961bc201ac3bd08fa0eec01a81f30959036625488c6806b08b408f8a15099611541de847d08c6001c09080030246124425181fb00d600d40ad864f0cb6191c31d8637072a133421685c5083e064c318818914d61f543e080d90f41064e1f38c6d0ca900d6240819507d60f9c2548193099a170c2e285c70aa2107c28d80350d1a1bb438b82bf18dd00d627486910d120cfc15a803489d315e463686de8327120439b871d0d361bf43a18053032506562408117023e11540ca86e70e3a1ac4334869b0312014c2748d450a26042406780d101f618ba274c1210f360f6c3d14195822e047c26b84cd0b7a152c0c78053085a231a0c7c6830cba13a40ca818f0d2a103c33545798246014c216810911be0744474454b8da61a8c332868d03123512274c6871a8a1972265c3bd08fa0eec0f984aa89671204274440b8812102c3a044a98f0a2f8c21684270e850fde08f81a687970d1419f871e81ab1d6406a80d10ca50e8626e84db0e7d0a762678c61072a193a0eec20303ea12aa01fc03f15c226ea0c9c2230539049e102806a824b1fa4411829b1041040608083090c4602942fd40f7873a33ac265403f93760694586843d079612ec22d812507ca0f9c208848d1a0e001401f8215001208441fb8403088e12441e780fd024e12ac5dc8c3904060cc4102806b017e076c60180f70952064c2ff86e50daa1b3430f86d10696136415985788327064c2f185cb011a17320c9c77b03261364394862d011a18420c9c1930b6a12cc37d86990c22062c1d04193832607740f486fa89531ce41cb86488327077433181930c05077608e833f0a9503de3bd86510e0a1cd439087130de61b6c3148117073603441a280f6824f00fc10a821303f20de42544125887a12ec1e58b0d000a0774107821307ee10540928127079e0fc4166828c83bb0fdc0ee84ab0406338a092c43d079612ec22d83f7082a2c34246828702d100fe4dd8b0d087a0f2c25d845b07ee2ccc20a8b4304062f7c0928b53007d0496092803e96a7002400283cf01fe07e410280ec807f002400281f9040a05a401f80ec96870fdc25d843d03be12aa599c4370f752ca61a983ac961b0e941fb83cb0976105c167843d0f76116a57fc31103721afa570cbdb03491146228819c849f093c5ac835b0029284e6168279185508d613e83cd046a0d5c10f49e99a6208aa4a6c4430652335c194878b0455252622182f0925f15345d48251027a051c01e892d8ae2006a491c54d04a204f40a38c0091eb23d449742818046047c140800a91eb0f64018892a8b1f163c0fa8be489db051c12884ec8f2b08f4496479180ca0804033452587a214923c7ca13034627a23c6c94d05ea2522138c923034624620f7c38504e107b60f6878f03d61e420f6c1ef03da1e322a5c2c10a951dfe111804f11e909c615c82708efb0e54546477b8efe1dec1c383890ef91dee3bf877b071e1e523bfc38507160e343bf4add823a139a56bc45305fd2a3626b8b42851710341454a81811602343524a7d89ae2cca2b2c385068a15fc2b282768e931d245404a6b89ae2ff46a24a298946130222ac455034d28461d5833293f30b3c1d649ef87c227041e049bb887a0f2c64d44a9887a0fdc25449af853e2e9a4d1c02905fa0a845eb499783f211e211cc239075925e616382d500c925ce59c84e3059e0bf24a0c2a104d124b61e3822b0aae08a21d7cb1504fe008c1d7826891a302ec603847a827308ac62a8c05075904de09c8a11026d01260248b4901f521f6168841890ab0dac1b68a8c90a70eac1544033828a00ca428c32905da315462e40f789b20acc07b4831858a0eb240ac35d091d1fde1e38585990a2ea461f834f0b0a0eb2112c4870876335c1128cee815b0d64689405987fa2d9a019c137041e09445d4854d015a005c1688d2700b200cc03e47d788860bb418f83ac8fa303fc07743b9803215c45ac40ab877202aa3e7c0ef03ee03c21d8c3b106e21f3c17843e387620cb41f147cf87620ebc1b8802d0f9b34ec17747b7872a1eda1c9c395072515ce2898106874705bc5918168873f01341cf83a317cd0ade160844c81cb0ad4072429d856e109c636857305391f2e1d583530f8f08ac15645f790a217dc42a47c5878e2c345ca8b9a8f870d441d6457982320e3c5f085788f7f093459547bd89160eb23ddc48d0759)))) (q (q (ReplayFast.packedGroup 6 0x34c23281010902001c05f847f024217bc39386ef036a1b0408f83ad06ae1af416e891e88db11940698101000e02fc1d683bd000e047c1ac87bf091a0bb40d5846c89030ef43de847a88ff1d841d641018202188c2f5446d8f1a09c4352446b8c6e02842fa446583fe00d2218c0c51a6d034e01a800701a60c6e0ff80be83930ed41f982d3172103760e4812101ba232a0e4c12102ee2c7a0cac123032a2702069c03509a6034a0caca7711ad03760bc88e881a7037436c8121023e070435f80d303320694353418f824627040da893a81a7063c39880d30242251c1ef892681a704840e080d2831f04840e086bf01ba1b643278035000e000c0e4819509421cb4079818f01ae334a0cac47f0242070435f86d9077a0ed439985ed0d4e11740cc844b0329072606e80350636128421885ed0e6611fc1de83b503921a9a218c12103821afc36c81990bda1a9a18dc12103821afc36c864f000e000c39680f3031e035c125c905036a244a0e4c45d11cd065651b81b9157d063e36c864f000e0484001872d01e6035c4d289090372260207bc5710e3d03760fc803481a7188c6018608806b00d4069818f01ba1cdc09081c108da1afa06ec19501ba063c39b80f709020ef400383bb092202743af80bf0d2207cc25586d903a2052c08386790a36103c2e3872f084a133a0c7c0d30246063c1ef89c0838f1b9c23286e0831f03dc0698035031e11ac09081c10d9206d40db811f0242245a0c7c0f701a6037424083bd000e0eec08f8123092202743af80bf017207cc25581c9097605ac125830b038e11540c7869e838f0c2c08b81a1031e1a1c338818703d60c6c6308a7d0b8e071c28d8661186e2cdc00685d886371a1c3aa84250da62eac36f418f89ae045c0e881070a32144c28d84e50b8e133c18d818f0cd62cdc2e8800d0d12174c0c88c5e8637052c21684250cea2eac33d430b8dce1a6c0a5868084970c2c12584650dce052c34d424b8dc2052c34b41c9824200d400380bf017207cc3af809d01ee034c06e8481022e047c21881a7063607240a484a309ae119437086970cce074412544a3822e1b9c34d87470cd2074426d824b831215cc6a241c981a600d400380b9086202fc08f81a706360eec1de81f30956130c0e480f7049611341868bce8497001c05c80c504960eb2226c11f0f1d0c6e35884650d59092e1de80070172055417683b5191616541258283043503de06983dd01ed0c2e34084650cf903de07b80d301ba00d4090830b03820c6c115822d071e1e2c19e438f88ca11a4364433d8e8e11bc362431b8242070449f81e502021b242328c030d890c2e003811f017207244f240f781a600d40038121024603dc185875f01721a440e48a75146205e4555430b8e6e04840e086bf08ce07940ec873083cb048449f81b914610766115835d0b1506be0908bd3119503de1ee80d381ba120401a80070242124407b8a3903b202fc4a3862301a602940d786090e6e13342e1858303ca162c3b84307823e27b20f2c33b06c2120c39840d381ee00d400381d9017e251c06e86bf0202034c4d28bd515720c3c0e48aae81a700d406e80f703b2001c05f894703ca124436486bf02020ef406780fb0c36034c36084a303921b1c557838f061e0c2c2cf8ab905620afe0aa83ac83cb1afc08086b303922abc1878ab917aa269406880fb0c35076601a80f70242070400380b90392066e557812107c228e207bc03501ee066a0e4c22b06be162a0cdc3b5023e205c53189fa832b00d43b540f781ba00d40038195057e03dc05f86c90d7e1acc091833d0ee624ea07bc3bb077a0afc25683650956065417980dd006a001c09081230922070404e875f01720d6c3d9858b033611643b381d10dce1a1c0bc817701ed066e24081170242047c25981070e6e1a6c37387470a2a145c28984db068214fc2bb831b05c215d429e819b03ca07242a281d902ea273215fc007060e065406e80350922113415f44598242047c4e6444d832a00d409081c101ba1afc19ec57102010afe240812103821b2426685c70a36048c498893b021605dc0fa8684832b00d400381ad017e047c49281210679037601a865b032a192c15f844d01ba193c09081c10c7a11bc393864f0242070431e846f067b047c0d989cc81bb073c32784910242070431e83930b8e11bc26b8395000e1f244a386230bd60d6c2c58aaf061e0c2c19e8bd518462ebc1d689a5156a0d9425182b101ba323432c444d8c9e196c01a8121057e070431e846f032a192c1de83bb0956113431185710bd51136003800302b604840e0863d023e251c0cc863b079711640d542bf832a192c32d84d70c9e0e5401a83bd000e048400183bb0246124404e875f017e02e431b81ad06b607cc25584ad02b61ecc1b2865708ca0d043db85c30b9215dc18d82bf147229e40bc8aba857f048408f812305c215d429e819b039207943da854f139a05d44ef41958cb6193c01a83bd000e0eec17982ed057e0654256865305ba07cc19ec64f000e048405f863d08de2ae453081b312b50afe32d864f006a0ef400383bb095619640f980bf0c7a11bc15f8447089e0fdc31d42bf85e60ef41da811f057e0694230430783e602fa15fcabf024229b40e08963036618f20cac64f0cb612440ca865708ca1edc2e18583068e17b431d41958cb6) (ReplayFast.packedGroup 6 0x2941d683bd0776047c0fe857703ee0804255811905160f2c05283ad06ae0d645ea83b5019610e4282840d04360c12145c3ad023e0694145835d09950a2e1d683b500062ce41b1840b0952103c1f3828b0032011c3f1411986760d7c1ad84b50de21c7c31387370e221a4408c8389056a0e642168a8c8aef001c1da8575817630141b084308ae7004420f8bd5014a0ef41dd854f01d612ac0fe83ad0aaa118c1168007023e02ec19e84550ad30d640f4c1e901f915561b081fd0679153e00380030f9d152e09081231382352436b867702961a3a2a2c357075914fe07f853d83d2186228cc11f143114161de83b509761172272c40d07d9132e00380bb077a11ec28284cb03d217e2265c4e5023e132a282c71f0bd21a9a272c69d01261af2038c22d00e1132e051892486330ed41f941e98bd2189430340fd82421a9c34e81b90621032e1de847b067a12a420540a5814a0b5c16980cb002a0b3c1da821b0006132c20780450fb9032e05280fd0576004416782d70ea2000c02282c9077a04840fe820108fa032c1f3833d03d20c3e1ed886e81970eac06580cc81fb10dc052c2bb18aa0eac0088007076a048408f831901fa0b5416882cb0436132c22a83f10972052403c807b02662f5420f8ad7061e2a04052860489970aec00883bd0776139207ec01105760c641d583bd076a0eec07e84cb0a0a105c25d848f03fa11f2282c3bd0776104c272c1f70955132e00184cb09ca1d4402044e585760044267c41f01f5132e00882bb01fa0b141c7c2010952047c43040fd80220aec18c83ab077a047c24884cb08fa123c25384cf01fa218408f8c55024605b41c7885b077a11f415884e509520b1c28285190e861cbc2f386f50e121b0c31584d7072a047419f8393071a16fa28cc4090e1a109434545058242048c447886b10ea21e40da878089cb048400183bb023e048c0c2838b009609a442e82950bbe1c5c37f840916a90e3e1de847d0d0219e433d866f08de22441c78423071619d207ec41f01f9133e001811f024613360b58044899707f400844b7966e0fc2253c3b50776338220fc3bd0776038406f84ac87170484091841e86330aec00883bd08ee07f419e838b0632129c10084a8894f0b1c274441f80c206121c7c6810cf610943354319876a080418c81e98006019c62a812100060eec091890115322b9c53481770d221a3411182970d1207a4578433d871e0cf4398440b823e286a1c7c38f0e6e119c35f40a5823e18240528600880b21ac1f0888687170ed416a83ec8683175c0cc85d884ab102c12a431b823e217a18ac2cd07e1062e039819703161a52187c11f0c42216a15dc2050021095633d84050cfd07961da818f843617ca069c11f0bca177c2ed80a58446216a038c0a304a900d6557830f157100461da8121006a034c0c78c5503ca0c6c00884cb03821d6c08087b1014a094c1f8800d040611c403842b78242048c44c889702f22282072c0e50c6e01442e741e9859a09a2072c053009e174a052c2d716e101c605286370c86173c32a833f00e2191c213822300a223ca038c4dd0316047415880070242000c1dd812309220b14157864518a61284253865902b60e2c20281e9096e16e42dd84e5083e139c03882bb062a2db2052c2b100060eec08b8397014a1a1436186b50bae137419f804d056e13c427285690afe039435c82c5055e1adc629838b09421b1a072c42701c9032e16b82d3002d004601a84d3099e133418d81e5031e31541d580d30242070408081c9019600440068341014a1ad42eb84e905921dfc35c44e9876a0fb21a0c341076a18f432b8643038a0fb415882c90c8e088c2a944cf831e00d41018470899b0c6c0f2818f18aa048425184cb89a600d223fc121024624ec4988177114511c60018063059601aa18dc035000e0c6a1a0c341067e1bda1c3c04d09e90c6616383ec862f0e1c1c5870083cb00d4003831b08c6063c62a80d3006a001c09081c108fe0b6c5ea8c23175e129c18c831701f611c40f289a10c7a1acc068861a88e3047c09181b70c7a1acc30d80d1132624844d6431988c611c418c4465876a0eec16282c908290c6609081c10006048c31e86b306321ae410182cb0d0a175c031804d11350c6631e81230632226c0298464863318f41cb8003009625e408586b50a2e0cfc1118577063111fe2318121031e315426580d288cb080c342418f81a60ef4003812108ca02fc0c7847f04560eb41b0815508f60c441ef84b489970f7c18844b5877a0d8423d8121000e05541158311023e0f8450344b38bda117a188c5ef0622294c1878a6086230c4418b8a4c837306d40dc86ee88ff063c236c35f0759095609085ef0eea1c9a0c7c18f048708ac121858a831f119424080d30202001c05f847f096611fc2368255006a119424080d30202001c05f81210996063c2f784b51255132e236825508ca12040698101000e02fc4a3893f0dde12d638c8c23054d063e0da818f04061a5c0bc89608967048423484a38eba24c223fc4650bf611b436281cd01a60d0c31e839704aa1ad40808007017e11fc35c82ad0096042c282851688ff047c111891c84ab11b401a84650902034c0808007017e124423f84a30942129c1d6833b06ae095425985fb0d8a1af436386b3039a07a41c384b4896704843c185ee8947)) (q (ReplayFast.packedGroup 6 0x1040728c3b09d1105602080e7082a169c2cf800300d6048407d804703b6039442345a7882a00442d383ad069e0d541fb84f28b4f0b3c2cfc1f9095113de1a9835508f202dc19a4415882a08a408f812113960f8450144a78d061a8c029863a882b004402080e706a203ec5c1800300d6011c5c080e51095062e0d98d1c81cf00440c58c3b01cd0e8e31e86b900a61a12073c3a30316039c03d83b50022105422acb2907d910561d1818b01ce01ec01c8011081e0eb41a7835306aa1132209c8e501ba1a32073cb370746062c073876f00ee00441da84a081cf062c20983a3031600e40208011076a11c41d6835307e60d541a7812101ce14f2209c3b5170a12da208c17911b1062e008818b06a20d541a98287802a105a0c5c0410242000c08f8123082a062c0b9830500c6065645d81791171062e0088287081e0ed42098b7507da047c091816b097630343d78403075a0b14158845505220ef409083bb031607d40c28275095a012c287836508221de40ca83e11382272425389c2832b047c09189ff13ca129c4ea418b8d2a174c345818d0c9a13dc0c540dd81ba0652118c345046110560088287081e0ed42098b7507da047c091816b097630343d784030746000c1d682c5008611541488041077a0eec20a804b08e20a84208877902e607d42568365023e048c50689db13d6129e0cc8b04882b01040908123030a081c0ef80fa88270a1c20780410242000c08f812300ca061407280d9050e103c1d6841505b2104c3a84415850e0eb42078253059a004459b8b910f5e129c3a84287823e048c1d68287086e05aa143c3a30ea20ed41dd828708291656162858b855a15de19183ac87130d5429e40e581ca191c2ef804d0d190de631f85d9009a1a1a120c253023e204a020c2050082090400883890aee0de42c5807d07560b54114837306660cc405980e105a20ed410d81fd077a047c5fc847908aa2b5c29e458b8776000c03e82d104d2047c08a8bfb016603e41e5c1a50a790de61c4804100060de41d682d10796011c07080fa87970eec001857700820de41d682d104d20b5416b82410b1604543a883cb09d1162e020857700220de41d682d504520e241b9810f06650de62bb838903fa00441de835306f20dcc08783350b07081423c457f835614f21bcc01106a20d4c1d5857704820e240fb83bd076a000c1dd8115040a0c84255837904d21ee41f645778482010400882cb075a15dc08a8579864a0ab22bbc04104820b2c1c48375055515d60d9878d0d4a066436b44f381f614f2226c5730a790906008824106a20ed41a983ed0082113403a801104820d541d5834f023e10e401f81ab0a7d1136008824106a20c3e1da83531a6d090602083ad05aa0b5c03c850280831134008804106aa0eb40598241076a000c1f682c9045208041998067061d113600880410166300a036c06d16aa13cc37a87230e12158413b44118baa2d54355439988e60cda020c041073203ec02042ff869e0bfa020c2410006047c091844d00860104282841102d515ce1de83b5023e116c0d542ff85ca2fec17f8279043515a616482cf04d1141600a8503876a12da267c2c909430eb41a983f2882f0ed469b43a580220ed41dd84bb007e0e9420b834f13f111361208015023e1f621c7c5a308310906120838987760ef40fb820509590906226838f0bda004412080b3077a0ed41c484a108ba133c07080f8899f14f422cc2e5167d0e26226838887470efc1de812307451136008800306a20eb41668043040a133a0c6c18d032e174a1c7c2410776000c0088b7506a20eb4166826905a60e3c0228751079700441de83bb094e2e543d781f7021e0cb4660438f80220d441d6825304921f721c4c01106a20eb41698b75071d0c3e1de83bb022a08140fb8bb4848300441a883ad16ea0ef400183bb0402019c08a820503ee12b41b98241142107a623a831882330a8c11440cb979e2792052c11f0356182430685f90c02183c302844b04462f3c5564011802202941d680cb000e0ed40fe85748197004405283ad023207dc1dd83bd040a12ac0fe84ad0796001c0658c2306ca140c6a08b3103d20e2423e80fb0242000c021830e83d308141de847d0006047c0918555067a0d741ac845501f6303c0b481e88713001c0658c2307960eec1de8011023208140fb84ad06ca07f423e84ab014a0eb41c48459099e1132281c205077a07f423e8201022a0eb400183bb0f2209a404487b909520e24226845988b226f2226c11f067a115422644598242048c5348ae712c22a6457a81d1188911361de847d0aaa15a419e438982422aec4a18ab715fe28d2065c3cb0022046410283bd03fa11f41dd81f7095a080425580a5075a0efc003800306f20a9c59d82f906b2130c07d833d0196102c207840d008e107c1c48458883f1ae4342842d0d910f2e1dd83bd0022046410281f7095a045405283ad077e001c5e5850316750aee08682ac823302941d685a700220aec088811883d30054001804103d21f8a08cc119014a001c00182a906ea1f3a1ccc205083d0aee00882bb083d0e2642781b310f500d60d98034823300441028118860b048c0be817b13810ad615a80930c090ad608f88e5089a2f3c14582f50a310a2e08f829b052a230a08cc0a5075a04642458a14823315cc008841f154a) (q (ReplayFast.packedGroup 6 0x9742ac8b4a85c72e6c5d2830905220b8a2e5c023181d17260438c5117e117160ea819c8b870a841d645c18b8205f40bd8a268b83233c0bc88da8b7f1e9c0be88dc8b7b0b5c03345bb810a2c5a2dcc3f715d116d66128b3d18e1169e2d38a7517de264a2d3c5b50b4e075c55845b59342074c4d942e985f610fc17445b180ba00522d5c1a90b01169e0ea81d11515167e2cf831d19f9167e5d38bba8b1b2dd46964217842e26bc5cb457f805225022b6c2fb007d15a61ef88ee8a6b26ac29a81d703a6267a29acb2d1321149e0e9818a89fb2e0c11443fb87f616c211ac27d046a087c4d1830289ef0c0c59c44ef94920d9c52044eb836a3452274c44319f113961a9839b85a20eb2084c39b021100f601e8bc889c7009403544db853205ec582405782f632d402b852689b308141bb80f28473113c58a8d2d179608e2267c44f162a1514696444f878e113a11dc23b063a08aa261c17b09dd12ee4a68c4887870f0c64444ad87b62b22255c3db1295129e1ed89c488b30f5c541431583660c52227c3c910160f141e48ca713e20f0c665842f938a109e1ed89f6883709bc2b6441587ae27ea209cbad07d9071620981c51199104e695817702f6290a204c6130bee21cc0ea887681c70b9407143f783a612c4228424b855e104a068c0d104950a961ae87ca844f0a9411340d1813a334a055c2f301a1001600280aa87d30d0c3d5416787aa059a0c9c2f303250a061098280879f020c2c640af879202ba1d8c08707610e9604284fc87430d5c5c141e1810602e20b3c5ab0512059c1e78c4107d22c9c0f04375823e2e6400541e183c22ddc63d8b7f07d2106a198c97304350c560db8a4685ff11f423c8a111651070e275818481cf105400a404983860734362404187be2a22008c01101ce010402483a506a60ed41a883ab02a310e41f6411983a21bac0a8404182320044198804085370ed43bb404186ea0bfc08c804901ce010400883b5075a0e9418a83b500060a6c4bc83f085370eec00182690242048c0c2866b0d1a1a2c34a840905362e9c1148c3b06e50dd607383b5075a0b5c16982cf04360dce001804486df069422f4331876a2dd43c4411982320bfe0b98041075a11c406cc0d903bb0c14090811f02460e82022c0450be5046602480e70022001c00183bb023207741b783ad074a0bfc2b4869485ff0eb4001866b05fe1a3441882cb0d160114204831a85ff10bc1d6800307760a4413482cd0452138c19841dd81ce0464335804900820eb41d2847103ba0b5416882d705961a2c34a868d0452102414dc2ff05362b8c14c8ad885370a6c14b8aee85ff047c46241dd88e2047c0ee8bbd059a1a340728229118e230c14a88c083bb0ed400180450ad617ca08cc04901ce01041de812100060eec08f8123030a2cdc0ee84bb075a25e408c807900ca09d46778831008a0bfc1f089c110de248443442ff823e216a15ac66d0be2024c33b411b822e046c2f540d181a21abc22486ac851b01f400a428b85de0cd20cac4d909b61d12068c44f0d5d012606881ff07760ef406881f30956130c25681fb07ee004460680e700820ed408f849116f60a3407d80ff019e0dd41b982ff0832012416b8c3b172e0fcc59b8075055630fc2098195056a2f3c387828b034628620cac683094e065217fc3b5084d0a3600383b5000603b417f828c884f307c27242ff88b20bfc5cb428d96f614f20f2c39d02150346073800301a20a340f28045008e0b2c21382ab199e03ea0f5c42b0e9e19dc34786bd0c0e1c9439581eb030e119c26d834c8857001c05b863b0d3a1a942fc809f0f19109e0f2801101a22dd40738003051a011416583ad06aa2fdc18744158242048c02f818483cb0044068828d16ea0792208c3b5099e2dd42d243a193b605dc4e54389802e30f416587ac86470eb419182a6851b00440688b750082001c1da8003058a34c41c483a101f20a3413087d087430e2400880d1058a0eb41aa835316ea0ed401d80151a6d0e2600880d1058a0eb41aa834f023e15fa068c0e7008200441de8007076a048400183bb023e048c068818500ca07d410181dd034e12b426181df075a2e5c27b837301f60e241d641df85ae21f20cac69f0d4618ec0ca866c838b104447641958736079c0a5853481a3000c020806b01a2048408f8c1081b3048408f8123032a231a068c0d1154a000c020806b0022039406c8413187608a206cc0410746047c06c81990389036606880d903be1a1a0e2c1ab094d036602080d103be071431f40d1800601040358011082a036406880e507460b5c0ed8c3b08722f6411484130bda129c0cc863f0d0e071602986d281a3000c020806b023e22f420a8003008201ac09181c50742109c31b842b1152034407d86168857047c0e888a4884f048421381d102f2229a213c12307b627021d0c68708561b4a0e2c12102460e8206cc4e901b207121d0c8b311be234c0e88687041b04d435941c580060104035811f1179036620a84e901b2000c020806b01ce047c2cf85a7038a1ae40cc81a70d4507161d08123084e195439f867b0d861a5408b839b038a079c0c3814b041a270428d81b30215109e08f84270d0a06640d586828b4f1b7c34384270da5167e08f88c681b3000c020806b0022047c3d780d889d31054020801109d21ebc10344e98022) (ReplayFast.packedGroup 6 0x62e045801108d607440e989be81ab004409181e30da61a1c3aa8053116623e4481874b11bd013e0e380110246078c00380030316013c04d80d506fa1b7206ac0070006004409181e3022a056c36980d50d0e014c1bf88e111520db446d437f8022048c0f186d3000e000c08a815b01aa1a1c0298365073617ac359809f06fe1d2c44f45eb8022048c0f186d3000e000c08a815b0d0e014c09081c103fe31a43aa88ad0e9623e21cdc6d30d0e014c008812111aa05e448140d586ca001c00180110246078c08a815b03f61acc04f80d506ff022c0038121121e0344449829718d2243206ac0d501f61872027c18b022a071c045801102460dfc2ef85eb03f6013c4e081b30c7a035c4ce849904061b22027c007077a0d9417882ef069e022c008812103a2074c4db88b7131e06cc35c863d04b2013c35b839b0bad17ae2ef8365022a022c00880070242048c2f881d103a626dc45b898f036605dc1d1868d0bd607022f8c5df022a022c09189c1036617c40ea849911520e8c0ff869b0bef0c144cc45f18bbe022c09189c103660d9408a8011000e048454988e1133a0e8c06b81c10c8e17ae63482970b4d177e04580110246177c0e881d51279177e04580110246241c0e9891486ff04540e3812306fe226c30087150ca61dbc029869286ff071c008837d06fd14460ea88a888d7022c00881231332075454d442d88d61a421bfc18b022a071c04580070242048c38a860b0ca6027c36081c103fe31a40fd873d0d26014c21688ad03a2237a0c5c1c7022a0f2c008837f0116048c0f180070006144436e815b0b9e062c2ef836d06d6255c29388f68bbf177c1b488ff020625722efc8fb020625620c5c0110246078c1bf86dd0b9e0f2c04585df122a062c45b45df8bbe22c429389108bbf0d9c487818b115d173e00881230b9e18d44ce45cf8246215400881230c711446008837f0116048c279851103aa2a4c54b893d11c20da408186528a2313cc1e5801106fe022c0918511133a241c4ca88a906ce06cc38a86530d82014c32044f380221d321e5c01106fe022c09181e30242261c4e086dd077f074466d41c78022000c1dd826d038e0dea1d0c4a901ca1fc20e3c3bb000609a40e38b83075a0b4400a82cf0a05071e1de8007076a047c0e382f905da0d4c1b741c782461d8411480110b9e03e42d3808b077a001c090811f0356071c17686a106b206640ec826198e607020ecc7650d71071e08f81ab0776000c13682e509e503e63b082290776000c13680110246078c003811f0d96026c36980f9035617ac34f82230db20b9404986d681f3004409181e305f21b5c07d80dd811a1872045c1c701ba0efc2ef8011077a001c1bd82610b86055408f81d9077e00441bd85df04c2170c00383bd05da0be40d58d4d0246078c00183a100ba172c07c83cb01361a7c045861c87970efc00885df04c235342e5812308110e860ec8011000e048c0f180b90bee17c2130c1d9000e0ef41df8011038e05cc1bd82ed0bbe0eec592812303c6000c13480670bee0e8416886cb0da61b641d6822305f217aa0ecc1c702e60efc2ef80110006047c1bd82e503b20984307806705a21eb404483ca8c1f03740e34603856a05cc0a580c70bc71b5c049869e83b3177c1df801106f60b9400381c7060e1f5c09083ad0642070418e83bd02aa000c1dd826916ea07640b9812303c60ed415684d507e6139402e820689cb048408f8423802a0522183c3bb060d07661dd8353075a0764183c57f01b907660b9800304c2139403380dc838f177c00183bb023e071c0ec8269060e0d4c64c8856860f17dc008812303c6000c2ef83bb03b209a437083070eae0eb2183c3bf038e00441bd812303c617dc3438121063e0c8410181c10dce1acc233830683b3004409181e30bee0efc0e3837b05ca0ef400383b50a021a1c2ef812104ea0eb418e8a2f07c22a7a0e3c0110246078c2fb8687077e177c1de8007038e076413a837b02ff05fc1d641d98022048c0f185f70bc61b9c0e385df00060eec13486d303b2180c1f286df08462a82301c11f04fe215a0ecc5f70022048c0f186d30db2071c0ec811f0d96088c4f245e38022048c0f185f704061a1a0e3c0110246078c2fb86870406004409181e30bee1b6434383bf0bbe0ef40038477038e178c13a837b075a1d840aa85d08bc7048451c822d0ee117461da83f301ce2cda206c3b507da103420943bf8022048c0f183bf0bee1b721dfc0110246078c2e885df077e180c3078605024218442f146038776000c1368011077a04840918b25045603740c2878b0d261a1c66b849909aa1a6a1dfc5df00060eec62985d10022048c0f18121077e183c59285770c050efe2ef86050ba2004409181e30242178c1df83bd076a0eec09186110dba075c4f7461182420dac1f08a328c1f177c30285d10022048c0f189a10b4e2aa4306c36b0db918161de800700060eec3e682f08c07135406e81850d361a4c24c86868bbf177c300c01106f917fe369871d092a1c6a2fcc3b51a6517de008811f02461d344e845f1823e001c001815b0db2026c05089188bdf0f842d345eb823e06ac008812303c6169c2f4c0cb0d3d178e1f089808bbf1744008812303c6047c4b689d10e96279a2e8c01102422af22e7c3bd000e055419085cd826602e22acc26f05e6))))) (q (q (q (ReplayFast.packedGroup 6 0xeec18f832301130dec135808901b901460b9804f0022048c0f180510bfa0d540608139075a081408d413988e20eb2060c0110246078c1064051809e001c0608051022602da09ac011024604cc3b5817915f60db44de4133952205e457840538022048c0f1832706420d3c1a9837b0bf21b8436e846713522b541b58aca80a3004409181e30d66022c00381210006014404f81b3036e056c10286e700a6046c1d6831f085229a208dc0110246078c3738173009e048408d837d0dba26243aa84250da60b2436f411b80060eec2bf82a105a2019a029c205009e0ef41dd83cb164a0bfc19c40518242047c09a8916809f004409181e3000e0484001805104f60454029809b02b6013c359809f030a1a1c15b83050266352a027c0530022048c0f1827b03f61a1c09081c1009e046c5ba83b50b2a086c0e24053823609ec09c804f0116004409081230bbe014c0e88199016206cc1f085a7053e15dc0c28d1e80a709ec2ef811b0272013c04580110242048c4e081b300a606140c5817d07c21a142d381c1053e15da029c08b0022048c029413382ee24da08dc27b02720144027808b0022048c0f183bd000e0ed409080030266046c1bf82db0c0a0bb41b28d4d1852086c14b809b0db2056c36780a10d960d0c1cb82b90812242c494889d0f5205dc08c84eb07191026091827b12650e361c6857c852f0144003813304f6177c15481fb085a06640918011052e1d8c2d34199811600440e881988143001c00180a101350dfe027829702720354156437986b212243c686d6857f0ef4245847a8553188c0808608852f001c028813304f604e402780110246078c1de83b50242000c14f822b030a295c1d6878b189e335c26a81c1067a23bc14b809b0d0e188c23f4297824604840c2827b00a2177c0c58305085909ee02880070b9a013c5ba805104f6035e16580d684f7013c2bc83ac81431b64050815a8273013c09c82aa8333066405841c787b6062a09cc051009e0b2c16380d7802a0b242814051809e001c06b811503fa02cc09c82af01ae08141de804f022a02cc0fe847d040201441da827b038e0a5c1d6835b06be155459c89a8852f0044090800307760b246298365052e262c4c780b1131a0c1429742978022048c0f181770d0e1a5434d8421031509ee06b8205077a045405981fd08fa0804028808b02462704454899b036a17dc34240d780a2013c09180d70ede09ec14b829f13320f644c9429780060eec0698c91024627041aa835f04560f844c9427b80a2071c27980110246078c090868702ee0c144c541c780a2022c008812303c6048445b88a703a60a5c34340d780a2004409181e302421dbc0e3868704f6035c453829782f222ca06bc76f0022048c0f181c701ae013a13dc0110246078c02781c70ede014445480d786f20b2c06b41c7809e00441da812301ae0b1c162821b0a6906660e98177116d02c604580110242048c66d89c080a3004409181e300a2022c0e880b1009e035c16383b5058a086c0908123030a0662058c08b00a2074402780110246078c1de8007076a048405881550c0a0eb46a682c704ea086c0ccc1c50d0d02c602780d5075a0d541af87c680a302c4300805081af0eb4154835506be08aa058c0b1024600441da80d501ae0eb41ad835f167214d206bc0b101aa034c09189c10022078c09086dd030a1a1c06b836b0f4a2a6a06bc121024616fc54a40d58022000c1dd837b18a502c602780110246078c1de8007023e05541d680b106fa09d414f80d50d0e077445d40d58246270400885ee81630ef40038155075a000c1dd8c5300a3022c008812303c6047c66a89e113ae0db436e404f8162014404580110246013c06b81d103aa2a4c06a88e081af013c00880b100a2022c06b81d3116e03544db40d78162014409188a9132a035614c818a809f0044058837d00a2022c09081230e2a013c06a83cb0b9e074c06b88b681ab0044058837d009e1c54028808b077a001c090812305de03544ce88b7131e035e0bb81850d19035600880070006126424b871d0e3607fc5bf850b03321a8a027c71501620144027808b03a2035c2e781c70c8d02c6028804f0022000c1dd812304d209b4069827b0811014e28888e080a3013c008812303c6000c1dd86d300a609a4136876f0d0e02c402880d380220ef400382bf06f501461168003077609a408f827b05a20b3402880d28163047c3d6827b05a21764028c0511089014e30080070006004409181e30162056c369804f0dba0a5c1aa80d5075a1dbc343805309aa11cc1bf82590eae1b3a1bfc1210246170447c40d58022048c0f18007000602c40ad8121030a035214bc12302420614008812303c6001c1de82f10dba173c1e5868702f217aa058c1150022048c0f186010dba013c0e385cf040a1b9c36983bd016602c411686d908fa1acc053846f052e0dfc5798af6852f22d414b89b486ff1d2c1b58aec838f0ef4003811501660bc2027c0110246078c09081c7009e11ac3b7837f0da61a1c3aa86010dba26242f58a9b151e0db44cc45eb8022048c0f18177116623e43a5890286ff071c1bf818a88d7001c102839b83fe02da1bfc08b0022048c1cd89c108d6075454988e10f4a0dfa235c123132a22a4182837e8737022c008812103a2074c4db898f116e05e41bfc2990d19) (ReplayFast.packedGroup 6 0x1c9430386bd03da061c233834c8127180c063868f01261a0a068c01101820ed41a98b3709aa014c1d5801501ce0d3c04f8557077a001c08f8207034a117c0688c1902560bbc0f540d1869e14f2060c3ab00a62d1a05cc3e10195027e02983b50242070423a83ed0592162a029c04f000e0484001811f00a6070423a81f30172027c0a485b117ee2fa204fc12100a607a40e0405381820e24060809f00a605cc02783bd000e000c068805107ce0eb41aa85b117ee265c5f440d1876a115406083ab0596030e06480148183014c0b9804f082e0d4c069409f876a027c1d68353018234da037c1210f0601bc40e40c1813e0eb41aa8bf7023e06941d6834f06aa14fa04fc3ab05460cda037c1210f061ba43fa405380a601bc04f8411023e285a04fc121023e070423a8149063101be02986890096013c0678b6f0b6217d431b834b00de0304342406f813e0414061405380a60f84029812101a201861ec882280a701bc068805300de018406b83bb164a035206bc36502462704148801102420ddc0408a3114aa33ec5254081863a143a030c061009e001c0fa8b5080df014c008812100de020434280d50a1e0a8c2bb835309aa1a5c34d846710490356090882080df035402983b50242047c2d88471027234c44e3801102420eec592831d06ee1a4c2778a3e80a701bc029804b009e033c06886870d1203542fa85b1069618dc0fc869b1886145c2a8823281ab013c1aa80d3822204e2068c05f16de0052037c3bd010203441d582c905460b2c19b806f040611e43d8850480df01bc34240d1861e0eb2040c121038211d438581f30101014e09081cf00a6070423a870b0103030409081c108ea02e40ff83ad06760d3c18f80810ba204840e084630d121a5c2fa85d3039a0b042a940818096013c0678011000e000c02f805d01021a2434d86370d1e2d44076803b18860ddc345851504ae0ae41c2856104e5030609081c108ea02e423181ff0096013c06785b1002a07ec1658b970d2e17d434d8637069207346218533090502e61da8355011719cc1d64053839e014c027800701160d541d6833305920b1416580b90d0a1ad436186b70bae080c03084dd0d922d4431e839d05ca08c435e40b9811206cc664408b811602c606b83ac8117073c029808906a6022c2e8868481170a1c02f805d0bea027c31b40898022048c49f893503a62552037c82f03661fea029c04f0022001c09083bb164a143c151831d0aee0ddc1aa81c116a201842d887830d09013e02981c7009d014e027808b024627040e880b080a3000c16485bc809f013c008812303c6001c09080510db2014c044822d0172135437380c100de1acc05f846f09450306008812303c602e426a86e700a21b64060846f03fa1aca060c04f022602e400884d50246078c04486d300a62584100875481730224028804f077a026c23e81fd00dd029e1ae83ac8137000c10181268113014402783bd0112026c23e8203040a11c4240409b8022048c0f180510db2022435984d50dce11bc1ca84d70136013c025878b0d960cfc05385c3075a180415882cb05920b1436e85d90dbe1b3c08e8197070615ea053c0110246078c359805300a2022c1de800702420d841ac80bb05da03444b3895b06f6183204dc0110246078c04486e100a21b643598469009e001c04d80bf00c21a1c090811f0246273450d817913bd026e008812303c6014436c80890d6611a40298726811307f4008812303c6014436c80070006056c1cb8053009e012c1de83b5024207fc0fd810b0dce1a1c23880630a26146c2e38089038202e406984b905e21b7404d835f01430d841f9409b809e00442e1850f0796173c053813502f20c3414e89b906da2baa044c6e709ae1b641cb811700220ef408f846319ae134421286df07ce339433081a7097e062434f86e31a85014e008812303c601441de8007023e014c30085430b361b72037c00303f601aa029c01100060eec037805306f609b2029c09d0242004409181e30116014c0d986b30382014402783bd0b86335c1b081fd014101be04e81210022048c0f1808b00a606cc35981c100a2013c1de800705da01bc2e1835919ad01be00383bd05e2013c00183bb0135014e04e8051009e0ef400380030776014c03782f10112026e134879105a20eb406980f88113014400383bd013a014c03782ed0022048c0f186d9009e048400185c302aa0d6404d8cd701460704359406f809e0144008812303c61b641dd8b25077a0ed4090831101aa0eb466b835909120d7436b8b391a91014e0088051077a001c2a183ca80a3013c1da8053075a014416b82d500f212da028c051009e000c3c8405180a60eb415880110246078c028868704061b9c26b804f0096001c00185c316ea0b2c16482c507160df436585d90dbe1b3c0ad86dd07060e7404485fd00de13c428981e5013a2dba044c11d069613e41d440538022048c0f180510d0e0d541a983510ba2004409181e3000e0d54028868704061b9c04486b300a60ef41a98479069e0cd417780f906f90226008812303c601440fd868680a3013c008812303c6001c0908003077605cc02881fd00d611c4031813916ea0d541a7809b0dae03040e087690642022415340c180a2013c0b9800303fa01ac09c80110246078c003835501360d3c36b806308e2)) (q (ReplayFast.packedGroup 6 0x1482036c7230e861bd432a870909ae0e742b2404d80da01cc32a804d0d2903ae0458361001e0eb416582c505920ac402580b3076a155c04e804f00220ef400183bb01d217b464881f503f211c41578bd106562e5465184610982100c03987230e861bd439d86550d2a179c1a2838109ae0e4408b8386801f022c1b083ad009e004408f812305920b14165800f098205ac5a4809f0635003e07582cb058a0b24158804b013a013c0678007080602e4087875f017e07fc00780730e5e1d0c37a86550d2a179c19f84d7072a01341cf84f480e7063421a85930586159c03985db0bc209dc2ee40e78246047c0b6812101cd03ae603808a81cf027c20240b9858a0b240458011076a0eec23284531a7d022e080808b0096046c64a83ab009e0aec05c40ab815603ac35240b9820e012c07b811b023e039c0458c95009e0ef400383b50006078405b8557069e0c840f980ed0bda117c07f80390a9602e40934107811603dc0838355002a046e59b811a824f048c352869f0d0619b40a58748823703dc18c410781160eac07b804b009e08ac08083cf0559040604580f700960ed4218408b81ee0ed404540f7858e0eb4025804f16ea0d7c08781e081d702ac357844b0e49034e2f185fc811b047c09189dc80a700440918abf15fa074c54e404b877a04840258b7500a607043c58cd680a7012c5ba83bd00a61e2c23d405380962dd4008805301d60d7426a833c80a7014c0258b75011a034c075cb7300950236029804b058e2dd4027801101ee17ec1d683570ec21af43938101040a1b2407586b3020e1b04070808d0c35041e24c82dd15ed03ae027801101d6037c30a40f985521c9a07bc04b058e11b2069c7270ec2090c01ac121006a0c42029c04b16ea00441de80530e6e1e2c069405380962dd426280530f160cf2029c04b16ea014c16380f708da034207bc54f009d034639683bd098a11f435f80110242034436c8499158229c40d9896681a31cb41c883bd098a11f402780cf0242048c06f82a903ea193c49d8931020e1a440bc876c80a7012c5ba84c5058e1e2c1d6833d06be0d5c304871f00a602343134053877a131423e804f024603a407086d90552193c49d8773128d012e1da80d1031e014c02540d1809603dc029c0c90236012c07c84b901a2014c00883bd000e0cec1b0815506b60cf45ee85ed096a1bc42f287370e621c7c353872d0582047426b834707020e445f940f781ee012c07c84b900a608ac027800307761aec06f80e903ea018c1358853019103de08d804b01f212e40688053009e00441de83b5023e048c09380f7169217b40b580c90ae2300c22f840306760cf425f84b50e661cc435383170281049e08d804b01f212e4068805300220ef400383b5058a0eb419d836102aa0d6c19e8bdd167217b425a872d08be1bc42f287370db21c7c0dd82c1168903de06883bd00a6046c23e804b01f212e41158007076a048410d80f702620bcc0c982ed062204d41c28177024e176c2eb82b908de1f4c09c417782420c4436481b9154606cc4a741278326049c0bb86ca824f04740c982bd070a135c1ca84e70b8e04841de847d0456001c17982ed0622048c0bb86b508de0e4c09381d3036624ea0bbc39509ae30d42a882bd046d04e61ed877c826b048406883bd00a6046c23e822b000e0bcc17683110326012c07c84b900220ed41dd84ff0d6e1774367870d058211bc08e8b45096a1c1c1d683770b8609d4345847f03660c1a098c04b01a204c42b8872a8263046c02581310ae21af2098c0f700a6046c025846f096a0322093c46f033503de06883bd00a6046c23e804b01f212e435f87370db203dc2f286f105821c0c1da821b023e048c0c98385024e05a433c412789ae047400881210322079c4418865110a13240d8411b8096034402983bd0242042e0e08c0308ed04162b181ee81f30c64601804a81430ed405040d18096014c06883ad06c200441de81ff01a711ec26a40d1809601761d580c88097034c0fc805301a20b2c11583ad055a034c0f983bd00a611f4090804b023e052402e85b10552037406bc33d1249034e06882cb00a60eb406980f901ad037609080f903820aa41da811f06b2123459c80dc81f30ef464140d781a6034416581210096047c0a480530456013c0e080e701ad03763c689250e3e1af4237872a81af081c08882ac81a7034416583ad00a600440ff82bf09a90346272804a80bb001c02983bd05e2013c1b8804b04562cdc5d180148097017402580d100a6034c06b80dd03f611c206bc053077a012c06ac12104c1034e06980d080bb012c0f980d1009e001c02e811116a1017602980d10242012c0e08011077a0ddc2e1848b19ad012e02980d101aa017402f82cb0096006411583b507e61ef406b40dd877a001c0bf40d7855204843fd87f50262013c067806f0ffe197c35f863d0626072c69283e881ab034400c8053077a000c06980630552080c23e87fd07ae1ffa069c111009d03462d282c900a61f1a060c3bd08fa08141544053876a014c250829b00a72dbc029409f87760ed420c8255080d014e090811f00a60eb4165842280a703041a783530756027c02983b50aae00441de811f166e005407384d501a207dc0d2845f097e14f40ca83b5077a117c02780070246038409582ef056a024c3a4868f0e56) (q (ReplayFast.packedGroup 6 0x12c02183ad000e013c00180f301e20d741ac801500721234100808c80870eb4003804b006a011c1de835305e2010c08f81a506ba0ed41ac8353077a047c230848b0b0e04840e0800f045203f4350883e8087001c1a9804f0006010c079404b806a012c02780e1075a0d6408f853d091a06aa025c04f001e012c2718203009e00d459481e1075a0d741ac807101b9012e0278035165207840248011009607fc1d682a906b201c426a835d076a0d6459c8011024612241bc89651272074c4a2404b806a2ca4007822d0242048c0c28003000e013c0768049006a011c00783bd076a04841dd811f040e012c072812b00fa00ec0d2841d087212a428c8461172e078424381c08097012401a804b0f7623aa025c035009e012c1b883ad06ba0d4c0f080dc8097081c0078365006a011c02780cf0022001c09080030246012c46f88d3120623cc47c81d30bfe0a4c0ad86e70212146c2e384d108c62c4c0e088fd03c20b94038404b801e00d4023801109520f9c1f280190fe61fb43f782950bfd01262238035023e06ac024804b0c0e023c352404b806a111c0248071023e06ac17a878f006a012c038c3bd000e2ca4176404b806a0eb400783b506ba0d4c1148b390d422b0a024c359075900d604481fd0112011c007804f00220ef400383b50242000c1dd811f024600d408680bb075a0d3c193832508b608140d5876f0156113407080df04da092c0698053009603bc53787a515f100d6044804f077a01c407083ad006a02c401a808900e20eb402780e103ee011c1028049172e14f2024c3b5077a1174007822d067a132c1ab80a50e4e02e405186d90e621ccc353844b00a500d60448071075a0cec02780e103ee011c1de811f035615cc22382fd05f22e5c5e580ad040a0cf4024894f01c6004401a81b30db21ccc39b8495158101262fd86c50d8e1b24359861b00921212038c5ed008e0ef40448093075a01c4058c0ad0a7901c619d83b5077a11740078007040a039c11682f1067a132c59f80a500e2012439887330e6e189c353872d0896124a049c089077a0eb42c180928073047c091803902d1024e00783bd000e047c10280e7045a0bc419e80d10a621c9a038c00f045a0ed41de845d014a01c405c4089809e0ef40038003011203cc0fa81f903e611e405b8093075a039c07c4093801e000c035804b016207740594089808e003c0278011077a0ed400183bb023e02245cb83ad08b606ac05580d50a7a03a406b832106ee09a462c81fb011b047c0d580930119035e08f83b5077a011c0448b9708b606ac3e183ad01aa14f400780110242000c1dd81c106320c7c0fd8b3706ee01ac00a8269007601f206ac04701122e5c1d680d5076a0ef422d811f035602ac007804f0022000c1dd853d01d2034c06b831f06ee09a40468c590406024a06bc05301ae0f7c07540ef83a60232075c121024603bc4e040d5823e0ed41de845b035602ac0088121024611e406a80d301d6270453780ef83a628da075c3df00a5035e008811f1439035608f81ab009e03a429e4089809e07841de812104c2013c0f083bd000e000c08f82a908f6022407681f901ad02261de82a9008e035402781e1001e08b41da811f01d215140d2845d01d602242f440eb801e047c13886a081ab013c0f083bd000e0ed408f845b05da03bc06a82a908f603ac06b804f01d2047c0d5800f0022001c00184d9075e09c421540d5877a0352077c04f000e000c07781f317d103be07f80eb823e06ac0278007000603b426581f90679039e00783bd000e0d3c14540d181a21cda071c00f045a0044090812313820c4451c8a7103a61b62063c12112a6294c0d98aae8173003c116811f03b2281a023c047075902ce02581af036e0ada058c00f000601ac08f841f0746231a025c69b0d2e119c3424047808e02c400884bf0982012c007804f077a001c001811f01660d3c17c81e101722f641bb80f303e607e405682a901ad02e60588047009e02cc1a781e10096003c1de8007000603fc07681f503e607e403580ad05520cf403e80e5114502ce00884bf00960ef41da84b2808f004425f804b077a0ed408f83ad016607f4025820501c60cf4007822d017200442608201009e0eb41de8479021e07dc08880b1097e0ed40018363002a2dfc17c807d07da10345ec840f06ee011c354876b001e08b40908123018e0c2c068807106221ae434286b704b204ca071c011097e012c1de83b5023e2e5c1b740b980220eb402584bf023e04840a483bd076a0c64059c35706dd02c600884bf009601cc1d6408b89523132039c3bd076a0d6c259406f86c20eb2036c04f0022001c00181f909b10136154800f045201bc0ec87fa80971eec00884be801f03dc007804b01160d4c058404b81ee003c025804f000e0784021c1fd0175003e0458361076a000c1dd83ad05920b14165804d00860e3c001804b001e02cc0278007009a03bc076808b06c228a400183ad058a0b2c02182c9076a022c02583bd01c617b4073846117a22e52026c08b06c20eb416582c50006047c091804d099a03fa026c5ed07760ed40458361001e0eb416482c50832057405c8403000e013c02580b3000603ac079836505960ac405a85570522048c02685db0bc2179c2ee85d506820d14039810502e60534539404d823a0134101806d032e) (ReplayFast.packedGroup 6 0x20dc0e881b700ae096c5664047810a16a4058402180420ca46428021074e110c1948839105a0344401821901c50086037832b190a01bc12b80e5008e0844037808500160e943f3884911c616a401088f11156024446c404780de011c12b80e50062011c5e680e7103d02465e38b03015d011e023806f06563212023c06f04ae0394108806f010a002c42c8047004201b404889c513c6209c27589fa812301bc42c804700da0844042800b00420cac29a89e3045a297414885bb13fa06b4069406f8f2a01bc018806f01222f342b487e880df031406f823f04ae08a411d806f0185037e04888be818b1f9c048c0910062031406f80e787be20da062c795012200c40488bcd103d024604887951235024606280e704ae0242073c9fd10b20134036810303aa0db407384df036e0a6450d40e7820607541b6819e81cb2d3c59a8ca081bf037c5cd40e386da2e1c0ea855b160e16bc64040e18a7614b40e9814f033a057421940af969e0a445c34031815e0844018800a81bf167c06440dd8b6a086a06cc3cd0469035e1b885c881ab0f1419840d38b2e2e1a068c443010e2142067c3291892315415540cb87ae290a064c3a70121031e1eb8924818b151c4f640a9992e07ec6104091974a2ef415582c917621f12047c09116120b7c04780a88117022c65440c187c2332205fc12f07c233d205dc3e11a1102e61e28251066102de1ed83e11589026e107809a81670f7c1ed8aba8163111419582ed18b61732055c3db15a1028e2a680a31751029e1ed8ac6814b30fc64e852281470bcc20d405d888a0ff4227805c81430f84668405b889e016a04fcb3d1a59026e041800a8127113c4f4408d884e0f6c1ef83c700a6286a045c075000d004e12283ab00263212044c3db01030f7c568407b84fe15fc267407987b62b12036c96f00da00cc4004073828a332c1238c3f078a2f0201cc32d007101c60a28d1a80df0b2c155406d92ee25a2033c20f08760f440228a15093e0bf422d4065975215642a6401984a2006202cc21508862c82001c00300b10176001851c806f000c01b40558006015202dc0030a91014e0018ab280a3000c63c404f80062c02026c00316d5012e0018b4c8093000c5a0404780061682005c0030015011600183c080870cb4274403b841e0f3460d4011802208aa00cc019018a13da018c147187e00c45e2852300b6076a01cc0030886085404281bf07c6252423e83c1094a0df201acba90ae2051c2a682510f3a0b4400d401598ea2e0c5d8401386a60542008c0810451003e2218850801b111c65c400786b60d5c00a4003801a00d400182cd05a20054003805c8007000c007800d006a094c2a682d900f617ca001c003006a0ed408f812305a60b5c21b821b02d60112006c035001e013c1da81210006048c0098b3707e20b540238003001e0eec01a83b500262cdc1f882cd04d20b540e4803b0072001c1d5801100ce092c00684a9008613541cc81ff01ca03043f240138072004c01a800f0242000c1dd82d7059e0124134868d00ce092c00683db0249012601a82d7001e013c09080030246011e0c2811100c9010e00782050951004e06c8035000605cc0078067013601440094039806a003c5be400d800e004409081230fe2208c41588430a4e1ff2003c035000e0b3c16b82d3076a086c08f8123086e05ac1b94007800e0034009c00f077600d416882d504520ed4090811f02460fc41f6814900f201ec0c284a90b46077c00881210026027c25e8487173a102a009c12114ca0f84571400d801e048c090804f171a061400384a9001a004c090811f0846090401a4007840a001a009c00d006a004c0918121001e013c5c68185021e0e84003c00d000e0e6a006c00f000600e401a800d05a201941d58121023e048c0c280e5008600d400682d10072003c0018065024604840c280e5075613f416780490115003601c803b008e00d4129800c809300e40278011000e000c26a81f9037a03cc05f832d06ed0036007803505b200342d240478006003c01a804f0242047c09182d700ca10dc0c2816b01ca2d2442240439932211201dc0350756033201cc10f009d00d601a8049009601340078043045a00e401a804f077a001c1da80030776047c601847b00a601bc10283ad02aa0d6c1af8073008e07e403685ed167203f40768269019603fc62c803b03b2152c07281b5035d01be021804d006a300c19e83ad008f010c1de804d006a300c23d804702420d6c1af80730bda02ac39380b914da06cc55f405380860ef40268035180611ec0238007076a17b40648571041211741af80ab04062ce419e81f501c602e42ba8abe809b010c01a83bd024207fc08580350092012e06283ac809300d42368035076a0eb41b08d3680871eb401a4039806a1eb401a846d006a01bc1de8cd7001e013c0018039022201aa01cc1fb04060cf4023804f0b66010c01c8035077a0ed402486d90e6215c422d871f0892014a024c04f0b6600d425a83ac8087003c116871b0e661be436380430e8900e60fa80388087088c23480c6807300d4007800300ce12e405083ac806b00d4594800f006a010c1f3803903ea012402781f903ee07cc25481e105520eb4246895e808700d41d6848b000e00d41d68353007207cc05d8043003207dc0264043814e00d201cc049006a)))) (q (q (ReplayFast.packedGroup 6 0x9f42db406b97562eb46124057801e2aaa013c1830226009c02b806a815f0bcc67440ab86ce074c0ce85390a7614dc58185290b5a0ecc12f8cbb09360acc0ba815e800b058c002837481530ff43cc40a599be16442e2409f850609245bc4095828e09441dc401987aa051c00c409387aa2e4a03dc3c7015100e603d8038811b095c0084007800e272a032c36700c9004e0078012808b085421f83d10089022e17d805e80ff003c00d400d812e003203ec0fb00fd0036009800d018a0042039c20f165d012e13f83710762035c2c682668073113c0008beb04fe027c13540298052012c01c406d98960eb2010c02100c7001c4fb40218f2a008202dc44f033a2c4429d82f3160601ca02ac00103ae2d9407a80da808f01541f840338756122c1268150805f085c5cd40258a1a2c3c04a80da8043025c4f8803300f9007604280a4800f006c0068011000e023400e89c5002201b46428b69181a325a00ec00d0fee006e04b801393e2025c031800d90161e5403e4007812e001c007800d1956003c04b803313e1003604b8007001e2032003c0070026006c008804713c5001e009801b0022001c0068021004a0074017815700b6129a00ec7f7003a27d2012c00700420034009801b0022022c60b8c2702e60a4414f802513ea07541b583d7117e141c4fd832f1235022e009800700420754006801b0022011c00e828f13b1007645f801d13a5011e4d780248043273c0038013003600440108c27053e00944fe402199aa0a3c4f0400d8026008400d40078026006c008800712fa0084006896b1a46011a02dc0110f3e08e40b84047880231f414f896f004b08fc049400d914a04fc65a852b160e06743a9800d0b0a25ba010ccd90021006e00987951015004e003809713ca2824500897100fa004c4f888c1003a27544ba8a0506d607541e8802113fe006c60e82990156281a010c975140a0f4406e827f10b500761b58bf502f614b42958119161e2c1c02d82e0802727c44b88a010026028c4ff4013803a216a003c025008e022c0638011018a001c0578011187e091c642829f004233f2003c007080221642278013193d031e6618010800f001c11f89af044e2caa045c047004a025c5048a0110b627c45ff89ff0116230414c855f05e62ea2045c02b01362ea4128808a80c700cc6564047808e01f4031881905c6202a03ec0971019017e2608d06808f025c03e80c8804b025c02380251012202c40c880d00c6201c24e82f3089e0872012c257002227945048a0113aa0d9c0e9849d09b60bcc17a88c113e22814012809b07a2087c48e826f1616097402f8a06808f025c06480c7019e011c0658007094d033e04b80c9018e01f406280cb90b62ffc4f840c7818e011c2278cab0b0a129a064c9ff0022203a063c07d018e33644f840c7806601f640587d904722032003c02d042626bc11f8239165601f400340c5987e01b41528cfc80530854042802881870bdc1d680b5850a15aa058c3d105d502be200816503862f92055c55b1a0a157a054c24d0916104a04ac095186500a6014800a812f025c65240a5888606fc19688d0812f0f6404b80331025007613f801c812f0f645424081878e09442a680b90826122c27b4073976e0972031c2570022003c408405187fe0562003c00700a100463fb80110062109a02fc4af0ab5004602e8011190a325c23a806c80bb00c44e2402186aa0a32008c021190a091c61f8011192d016e04b85c48043003c6428247187e345c64b8145184202d405281f080370a642ae400f977e12ec0074011828a30845bd801a801f00440408011001e008402f805b00b900461ef800f0042017c02d80110195017e0088021001e27141fd80731015016e013818102762a9c64781fd02a62e2402bc79700c5008602f80570042016a02fc3df00ae008452d405780be015c00880aa81031e54055405f87be015e01080570022291a02ec795148d015e0108ba100ae0172008c011001d0176007802100be017426a81b703820efc0f187930102004611e80108103290c2638a4880bb01743ca8a3f124201c6018881e80bf28ac010c79500422a8400780210096017a036c3c300e1017e4d38a7f03a20b9c4fb40218042015e025800e804300845e6806c80431e5420a845907ae2a8c0a181368037017c00d400f8042015c25d800f0152020452140a9801e0f5c1ed8a46812312ac494405b98ce2aea007cbcd001d0086010800f179a033c516400f801e015c064800e80af167c5cd400f885e003c4f14055902a0fba007c057001e231c44a80850151003e4fb805705b632fc02b809100b6003c5b08055143e25ec0ea8ced02f62c740d68a0f040216ec063405780ae22fa054c00f1191015e048805b13ee015c227808712de0f5c4fd844318922c6414884c313a5015e0078b6100aa27ec29a89d300ae25ba048c02113e5016e010805b13e5015e0db805680df0f6c3f0402189760082026c3db106900863ca8020808f0f6c40240218042011c01889e28043011c010803110b10086010804701522a9c63b804d00de2efc048894e80df027455381c1030a071408a806f015d02a621780a9008d02be47788ab11b207142a088cc80df01bc28f409187be24a2037c31502061e1a023c021088a084440587dd0fd620b402387f9164601344018c77104e) (q (ReplayFast.packedGroup 6 0x26051881c8007006c028809700360f840358cf100aa0f840358001004a000c054800902ba04f440f400987fa002465981a30b320132001c06b10ca01ec0ae8cb30346000c026407b80d604f43ed402580aa113c0e88b8b16c60f840358025149201ec17982df1a1e0c245388871007234b41db8cf680f7113c58a8870804b113c5e381d1004901561f0806b00ee020c2278a2f130201ec51d805505e62c54431405586d60b842b788630a1214a413f805480f70f840358a2f000202a4431405180360f84035809700a2207403580770106006c1f08051130228bc025807b009a28d42c480b9147101ee035807701060f844c08369173e0a5451a405180360f84035804b19e2113c0e88369178e2d8c2868cbd05c1006e00f801b00a201ac663807b149628f404989c680370144035807b003600444338011147a331c227800101522c540578a5480a301ac03b808300a2331203dc077010601ac662406d816e28f2028c06b00a2006c0088a2500f6055a028c01b00d6113c0008011009628c4512806d0a7601f409681a1033a17140e7805114a901f6008807b82c2219a03bc07707c20f6c4a8879500d6024203ccbcd003501de035807680c700440314077909a1fd447a891680eb028c3ed4071805e00ca02ec0710fee01c4017805c80e300bc3ca881e806700cc037c071138901b65818b0f0b3a28f2034c9c702c216ac51e4059844200c2022c035104500de0078036802b0bec5d48bb1002a0bec0228c1f16b101165d887d9050a01b200ac3d105f60ba410f8045001e006c00a849105f60f4421f821f00222f34025805903421184604858080b30bec1e8821f04de0ba41b2825d1606004469e808700b20054007806f1a16004405280e112fd016600a84910162016469e82e9010e0df202cc05906a231d202cc059001e01a419b4059802a124402c808a80df28c40528984802b0054035cbcd004101a60428524802b017c00a800f1a1a295200ac07f179a0054033c00f006100562b68bb100f6005202fc00f003d0116131804480af015c3ca8a4c80af0f6452f40319a4200c2029c3d910d901360268795148901365338a50809728fc52c83d90f2a292a020c097138d00fe1d5848f18250076553801c806f28d41ec8a30806732c451e40318062293c1ee8a6880630f64681402f803e00441ed879513ed007e00d8011803e0044037802f04720224007828107a6014c06382250982341c5e18300805f007c037801107a602dc58a80b505f900961b58024805b055c6168279030600b45f684fb03ee01a42e182fd0f7d00460178011009a1e54017c0bf003e0314017803102ce00fc1058ca307c234042698ce4806302dc1f080c1005e0314690801f07a602d4016843d090e019c269830908f206b40de806d19a2023c3fd402d828e282c5d48251087200b2017c3e100f20f84062802f02c204f400f83df02ce00c2017c0c512460f8406281670182007c0198037005e010201bc84101c22c3c04c883a80670f4c21f852505f6021c2608b3908b6169c23083eb034204a40ae8539105100c641f802f87a602d417e805e805b115c1fa401f805e00b400f8401186100be00f802d005e058c0ab402f805a031400f803100d61f741e4800f00661f12016c02d07b60362016c3db003e00bc01b8acf003e00bc1ed802d00ae00dc2c782f5009631dc56681a300f9015e1ed8ac9003e163c1f083db07aa33cc0198ade805f0f6c0178acf0f2a0f84445402f803e00bc1f0805702c616aa017c01f005e01d406982110882022203ac795018900be03a802f00ee22040d182f507b601f62708ad280ef1e541f0888703460bd41f083db09c22ba203ac3db01c62a82017c02d005d015e3ee801110fd00b601680d1003e00de0b085aa805b0f8400787df0352282a011c251028e04f42a6803d002d007e01183db14fe007c0978037004628ac1e48053001e00b406b40378176008e00f803700460a0403a403787c20f6c00f802305022222011c3c9003e008c02b83db006e027c0448ac9159e2b3402982f503460fdc5694037806e01d61ed80310fc100de01183e100ae0f6c00f8d2115c62b7c572805305ea068c2dc4023801e0f841ed801f0792035401180371589015e1f083db00ae012e1e483e107b602cc5508aab006700cc11e84f6806f09fc0258075006e2c5203ac0b50a9a01f201bc04b04fe1e7403b85ca803f0f6c01b801f14fd00de06e801f006e059c06b403781be007e00f80a700ea007e01b80dd011a1e541f083db1556032400f883d0136033a046c0dd07aa02d4036403787b600dc563803700eb02dc046804c806f0f5406e803701b601d4127825109ed036e3ca80e6806f00dc06d40e787c203961ed883c81c70f841ed8795155500de10a892f027a1534042803681bf003c05d40dd87b622340628795011a1f7206dc3db07c2003c41e40d9817e1e54563402f87c20f6c56f8795159100b6017802c81af0f841ea812f07b628ac543822f00660c0a037c06f006203161ed83e11111027e1ea8b15167e34b2016c0c5005a0fe413e809f01b20dec13240d587c2003c66640d387c221fa068c00f016d032e27680ca819f051c09e82510a9a2ea401e892c819705bc09e40c993622b6c0498ade815713b4040409981560d9c04c82e0818f08f406a40c587f2) (ReplayFast.packedGroup 4 0xf64002400b80a60016002879500dd00164338005147900060078001001600540348866801700040078a3c800332bc1ec80670002003c0204001888600ec00a804d042a0f5458d8001002e299451a82f30962068c22881d5131600ac00540018002140200ec001009d006e0008c8a80170004005401980022d8200bca491a1a1e5452a400d803a0032002c073000300143ca802f00d601040028795005e01ac000809d012a00260308820800b01ac0384003801e01e2000c077010a000400184ad00d601dc04280011482000e3ca800100ee0214050800100d601dc0428056800300043ca806300d601bc000c051004a000c03580010096001451180a310350016028806b003632bc002802500a201ac000804b06d2002400d844f002e31dc67381a100b60754686401780a201ac000804b00ea0092002c0970035000600d809700a2000c03580011036288c5ff80cb14450006028801b00d600040028caf02ae30b401e814704a2005a002c01b00d6014403b8caf1426305400280bd03ee08045f6400598b603341af8b2a8003000403b84011862009a000c051003601ac6578077010a0004002802d00310026028800300d628bc5108009009600e4431400980a201ac5178009004900e6200803880a30f8400d402580360f8400d806b19e1))) (q (ReplayFast.packedGroup 3 0x1e0018443065a302c00380430035001e0de80ac800301ac0008013000d0036014800c8003000465b801380d6003c00b8019002613b44e34013803200440094019802e13b404b4017801e005c410800f01c9005e1f0800b806e000604b806b0006000410a8011001604f4505815d0342005c00e80490196260c6598a22802f00440118cae801701ac00880608007000c005800f00be271c41080351479002e1f0809719620f640224007801e01b2000c05f000e2f34000400780420002002c3c90286011c68c803f087100060038001002e31dc0054001800a0094658800100320194025402580c20012000c00114be) (q (ReplayFast.packedGroup 2 0xf84110800900d6000c1ec83e10002290c2a6808101560a24430400380d60162000c001012e0044035800b0003001c000800d000500060038001000a0054007800700422a9c4194005800a0082003c00f000e00bc5274007801e00c4003800f002600444334013801e0f6c02040078006302c00383c70185) (ReplayFast.packedGroup 0 0x35805d003e00cc0018795138e00043ca8031000602ac410400380d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20383 : (runProg 6 (evenMask 217) (s20383,get4 s20383 0) p20383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h89 h95 h110 h111 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u31 := (R u95 Z1572 95)
  have u32 := Z1625
  have u96 := Z1626
  have u94 := (R u96 (R u95 Z1643 95) 96)
  have u92 := (R u96 (R u95 Z1644 95) 96)
  have u88 := (R u96 (R u95 Z1645 95) 96)
  have u80 := (R u96 (R u95 Z1646 95) 96)
  have u128 := (R u96 (R u95 Z1647 95) 96)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s20383 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6779 u4 4) u18 18),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u95 Z1606 95) 96),(R Z7532 u18 18),(R u96 (R u95 Z1606 95) 96),(R u96 (R u95 Z1606 95) 96)⟩,(R u113 Z2726 113),Z4082⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z6996 u6 6) u34 34),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1960,(R Z7649 u34 34),Z1960,Z1960⟩,Z3075,Z4366⟩,⟨⟨Z724,(R Z7168 u119 119),Z724,Z724⟩,(R (R Z2184 u74 74) u110 110),Z3427,Z4594⟩,⟨⟨Z1186,(R Z7412 u89 89),Z1186,Z1186⟩,(R u48 Z2349 48),Z3761,Z5215⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6809 u4 4),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1765,(R Z7567 u89 89),Z1765,Z1765⟩,(R u51 Z2792 51),Z4150⟩,⟨⟨Z519,(R Z7064 u119 119),Z519,Z519⟩,⟨Z2007,(R (R (R Z7693 u34 34) u89 89) u119 119),Z2007,Z2007⟩,Z3134,Z4430⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7316 u18 18) u119 119),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2219,Z3512,Z4652⟩,⟨⟨Z1307,(R Z7435 u89 89),Z1307,Z1307⟩,(R u48 Z2460 48),Z3861,(R Z6153 u119 119)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6855 u4 4),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u116 Z1850 116),(R Z7590 u34 34),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u113 Z2930 113),Z4212⟩,⟨⟨Z565,(R Z7086 u18 18),Z565,Z565⟩,⟨(R u48 Z2048 48),(R Z7732 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z3208 u94 94) u110 110) u128 128),Z4494⟩,⟨⟨Z1018,(R Z7346 u89 89),Z1018,Z1018⟩,(R u48 Z2248 48),Z3595,Z4714⟩,⟨⟨(R (R Z1410 u89 89) u92 92),(R Z7489 u18 18),(R (R Z1410 u89 89) u92 92),(R (R Z1410 u89 89) u92 92)⟩,(R (R u113 Z2521 113) u115 115),Z3882,(R Z6477 u119 119)⟩⟩,⟨⟨⟨Z346,(R (R (R Z6955 u6 6) u18 18) u119 119),Z346,Z346⟩,⟨Z1899,Z7616,Z1899,Z1899⟩,Z2997,Z4270⟩,⟨⟨Z648,Z7117,Z648,Z648⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7781,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3326,Z4542⟩,⟨⟨Z1127,(R Z7393 u119 119),Z1127,Z1127⟩,(R u112 Z2287 112),Z3672,Z4933⟩,⟨⟨Z1512,(R Z7511 u18 18),Z1512,Z1512⟩,(R u51 (R u49 Z2591 49) 51),Z4022,(R (R (R Z6727 u4 4) u6 6) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6795 u4 4) u18 18) u89 89),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1637 32),(R Z7538 u18 18),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z2750,Z4098⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z7005 u6 6) u119 119),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1969,Z7658,Z1969,Z1969⟩,Z3081,Z4382⟩,⟨⟨(R Z748 u31 31),(R Z7296 u89 89),(R Z748 u31 31),(R Z748 u31 31)⟩,Z2189,Z3445,Z4606⟩,⟨⟨(R u32 Z1206 32),Z7416,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2361 48),Z3823,Z5228⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6820 u4 4),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7571,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u51 Z2805 51),Z4168⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z7070,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z2025 u111 111),(R Z7698 u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3152,Z4450⟩,⟨⟨(R Z932 u66 66),(R Z7322 u34 34),(R Z932 u66 66),(R Z932 u66 66)⟩,Z2229,Z3521,Z4668⟩,⟨⟨(R (R (R (R Z1356 u74 74) u89 89) u92 92) u94 94),(R Z7451 u34 34),(R (R (R (R Z1356 u74 74) u89 89) u92 92) u94 94),(R (R (R (R Z1356 u74 74) u89 89) u92 92) u94 94)⟩,(R u48 Z2471 48),Z3866,(R Z6255 u34 34)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6891 u6 6) u34 34),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u116 Z1856 116),(R Z7596 u34 34),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2958,Z4224⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u92 92),(R Z7093 u18 18),(R (R (R Z614 u74 74) u80 80) u92 92),(R (R (R Z614 u74 74) u80 80) u92 92)⟩,⟨(R u112 Z2064 112),(R (R Z7750 u34 34) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3223,Z4510⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z7355 u34 34),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u48 Z2255 48),Z3617,Z4734⟩,⟨⟨(R u32 Z1426 32),(R Z7493 u18 18),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u116 (R u113 Z2552 113) 116),Z3886,(R Z6525 u89 89)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6963 u6 6),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1920,(R Z7628 u119 119),Z1920,Z1920⟩,Z3009,Z4310⟩,⟨⟨Z654,(R (R Z7124 u89 89) u119 119),Z654,Z654⟩,⟨Z2130,(R Z7793 u119 119),Z2130,Z2130⟩,Z3339,Z4554⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R Z7398 u18 18),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2313,Z3680,Z5059⟩,⟨⟨(R u32 Z1523 32),(R (R Z7515 u18 18) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u116 Z2673 116),Z4050,(R Z6735 u4 4)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z6799 u4 4) u18 18),Z187,Z187⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7548 u18 18) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2776,Z4116⟩,⟨⟨(R u10 (R u2 Z474 2) 10),(R (R Z7032 u6 6) u119 119),(R u10 (R u2 Z474 2) 10),(R u10 (R u2 Z474 2) 10)⟩,⟨Z1977,Z7665,Z1977,Z1977⟩,Z3105,Z4398⟩,⟨⟨(R u95 Z764 95),Z7300,(R u95 Z764 95),(R u95 Z764 95)⟩,Z2205,Z3452,Z4626⟩,⟨⟨(R u32 Z1215 32),(R Z7424 u34 34),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2404 48),Z3830,Z5636⟩⟩,⟨⟨⟨Z276,(R (R Z6837 u4 4) u89 89),Z276,Z276⟩,⟨(R (R Z1840 u4 4) u34 34),(R Z7579 u89 89),(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,Z2864,Z4190⟩,⟨⟨Z544,Z7075,Z544,Z544⟩,⟨Z2030,(R Z7704 u89 89),Z2030,Z2030⟩,Z3163,Z4466⟩,⟨⟨Z941,Z7330,Z941,Z941⟩,(R Z2236 u111 111),Z3533,Z4682⟩,⟨⟨Z1369,(R Z7457 u119 119),Z1369,Z1369⟩,(R u113 Z2508 113),Z3871,(R (R Z6361 u18 18) u34 34)⟩⟩,⟨⟨⟨Z310,(R Z6934 u6 6),Z310,Z310⟩,⟨(R u116 Z1860 116),Z7602,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z2971 u50 50) u57 57),Z4232⟩,⟨⟨Z621,Z7100,Z621,Z621⟩,⟨(R u112 Z2071 112),(R (R Z7764 u34 34) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3236 u31 31),Z4520⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7366 u119 119),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R u112 Z2273 112),Z3654,Z4773⟩,⟨⟨Z1483,(R (R Z7501 u18 18) u89 89),Z1483,Z1483⟩,(R u113 Z2556 113),Z3984,(R Z6557 u34 34)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z6970 u6 6),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R Z1945 u34 34),Z7632,(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u51 Z3019 51),Z4326⟩,⟨⟨Z669,(R Z7136 u34 34),Z669,Z669⟩,⟨Z2135,(R Z7813 u119 119),Z2135,Z2135⟩,Z3392,Z4566⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R Z7402 u18 18),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2339,Z3703,Z5066⟩,⟨⟨(R u32 Z1535 32),(R (R Z7522 u18 18) u34 34),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 (R Z2677 u115 115) 116),Z4062,(R (R Z6744 u4 4) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6805 u4 4) u18 18),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1760 u66 66),(R (R Z7561 u18 18) u119 119),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2783,Z4138⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z7056,(R u10 (R u2 Z479 2) 10),(R u10 (R u2 Z479 2) 10)⟩,⟨Z1993,(R Z7683 u119 119),Z1993,Z1993⟩,Z3121,Z4416⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7309 u18 18) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2211,Z3464,Z4638⟩,⟨⟨Z1255,(R Z7430 u119 119),Z1255,Z1255⟩,(R u48 Z2409 48),Z3848,(R Z6065 u6 6)⟩⟩,⟨⟨⟨Z287,(R (R Z6847 u4 4) u34 34),Z287,Z287⟩,⟨Z1845,(R Z7586 u89 89),Z1845,Z1845⟩,(R (R (R Z2890 u88 88) u119 119) u128 128),Z4200⟩,⟨⟨(R Z560 u67 67),(R Z7082 u18 18),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u48 Z2041 48),(R Z7716 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3184,Z4482⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7340,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R Z2241 u111 111),Z3559,Z4692⟩,⟨⟨Z1380,(R Z7470 u119 119),Z1380,Z1380⟩,(R u113 Z2516 113),Z3877,(R Z6409 u34 34)⟩⟩,⟨⟨⟨Z329,(R (R (R Z6949 u6 6) u18 18) u34 34),Z329,Z329⟩,⟨Z1873,(R Z7608 u119 119),Z1873,Z1873⟩,Z2991,Z4246⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7108 u34 34),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z2079,Z7771,Z2079,Z2079⟩,(R u48 (R u32 Z3280 32) 48),Z4530⟩,⟨⟨Z1093,Z7376,Z1093,Z1093⟩,(R u112 Z2280 112),Z3665,Z4922⟩,⟨⟨(R Z1490 u31 31),(R Z7505 u18 18),(R Z1490 u31 31),(R Z1490 u31 31)⟩,(R u51 (R u49 Z2587 49) 51),Z4006,(R (R (R Z6717 u4 4) u6 6) u18 18)⟩⟩,⟨⟨⟨Z386,(R (R Z6987 u6 6) u89 89),Z386,Z386⟩,⟨Z1951,(R Z7641 u89 89),Z1951,Z1951⟩,(R Z3047 u115 115),Z4346⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R Z7148 u119 119),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z2165,(R Z7850 u119 119),Z2165,Z2165⟩,Z3399,Z4582⟩,⟨⟨Z1161,(R Z7408 u18 18),Z1161,Z1161⟩,(R (R Z2343 u110 110) u111 111),Z3756,Z5072⟩,⟨⟨(R u96 (R u95 Z1602 95) 96),(R (R Z7528 u18 18) u34 34),(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,(R u113 Z2713 113),Z4070,(R (R Z6769 u4 4) u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6783 u4 4) u34 34),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u95 Z1607 95) 96),(R (R Z7535 u18 18) u119 119),(R u96 (R u95 Z1607 95) 96),(R u96 (R u95 Z1607 95) 96)⟩,Z2734,Z4084⟩,⟨⟨(R u65 Z443 65),(R (R Z6999 u6 6) u34 34),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1962,(R Z7650 u34 34),Z1962,Z1962⟩,(R Z3077 u52 52),Z4370⟩,⟨⟨Z735,(R Z7169 u119 119),Z735,Z735⟩,(R (R Z2185 u74 74) u110 110),Z3432,Z4598⟩,⟨⟨(R u95 Z1188 95),(R Z7413 u34 34),(R u95 Z1188 95),(R u95 Z1188 95)⟩,(R u48 Z2350 48),Z3762,Z5216⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6814 u4 4) u119 119),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1770,(R Z7568 u34 34),Z1770,Z1770⟩,Z2795,Z4158⟩,⟨⟨Z522,Z7066,Z522,Z522⟩,⟨Z2010,(R (R Z7695 u34 34) u89 89),Z2010,Z2010⟩,Z3141,Z4438⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7317 u18 18),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2223,Z3514,Z4658⟩,⟨⟨(R u10 Z1317 10),(R Z7437 u89 89),(R u10 Z1317 10),(R u10 Z1317 10)⟩,(R u48 Z2462 48),Z3862,(R Z6155 u119 119)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z6880 u4 4) u119 119),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u116 Z1852 116),(R (R Z7593 u34 34) u119 119),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u113 Z2933 113),Z4214⟩,⟨⟨(R Z590 u4 4),(R Z7087 u18 18),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u48 Z2050 48),(R Z7734 u34 34),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z3210 u94 94) u110 110) u128 128),Z4498⟩,⟨⟨(R u116 Z1019 116),(R (R Z7349 u89 89) u119 119),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2249 48),Z3613,Z4718⟩,⟨⟨(R u32 Z1419 32),(R (R Z7490 u18 18) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u116 (R u113 Z2549 113) 116),Z3883,Z6485⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z6960 u6 6) u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1905,Z7617,Z1905,Z1905⟩,Z2999,Z4276⟩,⟨⟨Z650,(R (R Z7118 u34 34) u89 89),Z650,Z650⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7787 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3333,Z4546⟩,⟨⟨Z1128,Z7395,Z1128,Z1128⟩,Z2292,Z3674,Z4935⟩,⟨⟨(R (R Z1517 u89 89) u94 94),(R (R (R Z7512 u18 18) u34 34) u89 89),(R (R Z1517 u89 89) u94 94),(R (R Z1517 u89 89) u94 94)⟩,(R u116 Z2669 116),Z4024,(R (R Z6729 u4 4) u6 6)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R Z6796 u4 4) u18 18) u34 34),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1639 32),(R Z7539 u18 18),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2754,Z4102⟩,⟨⟨(R u10 Z471 10),(R Z7006 u6 6),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1971 u110 110),Z7659,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u116 Z3086 116),Z4386⟩,⟨⟨(R Z749 u31 31),(R Z7297 u34 34),(R Z749 u31 31),(R Z749 u31 31)⟩,Z2198,Z3446,Z4614⟩,⟨⟨(R u32 Z1209 32),(R Z7419 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2362 48),Z3826,Z5261⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6825 u4 4) u119 119),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7574 u119 119),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u51 Z2806 51),Z4174⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7072 u34 34),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z7701 u89 89) u119 119),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z3153,Z4454⟩,⟨⟨(R Z933 u66 66),Z7323,(R Z933 u66 66),(R Z933 u66 66)⟩,Z2230,Z3522,Z4670⟩,⟨⟨(R (R (R Z1358 u74 74) u89 89) u94 94),(R Z7452 u34 34),(R (R (R Z1358 u74 74) u89 89) u94 94),(R (R (R Z1358 u74 74) u89 89) u94 94)⟩,(R u112 Z2481 112),Z3868,Z6257⟩⟩,⟨⟨⟨Z300,(R (R Z6897 u6 6) u119 119),Z300,Z300⟩,⟨Z1857,Z7597,Z1857,Z1857⟩,Z2959,Z4226⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z7096 u89 89),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u112 Z2065 112),(R Z7752 u34 34),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3233 u31 31),Z4514⟩,⟨⟨Z1044,(R (R Z7358 u34 34) u119 119),Z1044,Z1044⟩,(R u48 Z2260 48),Z3618,Z4751⟩,⟨⟨(R u32 Z1430 32),(R (R Z7497 u18 18) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2553 113),Z3976,(R Z6533 u34 34)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6966 u6 6),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1922,(R Z7629 u119 119),Z1922,Z1922⟩,(R u51 Z3016 51),Z4314⟩,⟨⟨Z660,(R Z7125 u89 89),Z660,Z660⟩,⟨Z2131,(R Z7799 u119 119),Z2131,Z2131⟩,Z3384,Z4556⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R Z7399 u18 18),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2314,Z3683,Z5060⟩,⟨⟨(R u32 Z1530 32),(R (R (R Z7518 u18 18) u89 89) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u116 Z2674 116),Z4054,(R (R Z6738 u4 4) u34 34)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z6802 u4 4) u18 18) u119 119),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7549 u18 18),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2780,Z4122⟩,⟨⟨(R u10 Z475 10),Z7053,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1988,Z7666,Z1988,Z1988⟩,Z3108,Z4402⟩,⟨⟨(R u95 Z767 95),Z7305,(R u95 Z767 95),(R u95 Z767 95)⟩,Z2206,Z3460,Z4628⟩,⟨⟨(R u32 Z1218 32),Z7425,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2406 48),Z3831,Z5662⟩⟩,⟨⟨⟨Z277,(R (R Z6839 u4 4) u34 34),Z277,Z277⟩,⟨(R (R (R Z1842 u4 4) u34 34) u52 52),(R Z7581 u89 89),(R (R (R Z1842 u4 4) u34 34) u52 52),(R (R (R Z1842 u4 4) u34 34) u52 52)⟩,(R Z2865 u52 52),Z4194⟩,⟨⟨Z545,(R Z7078 u119 119),Z545,Z545⟩,⟨(R u48 Z2032 48),(R (R Z7708 u89 89) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3179,Z4470⟩,⟨⟨(R u51 Z943 51),(R Z7333 u34 34),(R u51 Z943 51),(R u51 Z943 51)⟩,(R Z2237 u111 111),Z3553,Z4686⟩,⟨⟨Z1374,Z7460,Z1374,Z1374⟩,(R u113 Z2509 113),Z3872,(R Z6365 u18 18)⟩⟩,⟨⟨⟨Z320,(R (R Z6935 u6 6) u89 89),Z320,Z320⟩,⟨(R u116 Z1863 116),Z7603,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2984,Z4234⟩,⟨⟨Z622,(R Z7103 u119 119),Z622,Z622⟩,⟨(R u112 Z2073 112),(R (R Z7765 u34 34) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u95 Z3250 95),Z4522⟩,⟨⟨Z1089,Z7368,Z1089,Z1089⟩,(R u112 Z2274 112),Z3656,Z4777⟩,⟨⟨Z1484,(R (R Z7502 u18 18) u34 34),Z1484,Z1484⟩,(R u113 Z2557 113),Z3994,(R Z6561 u34 34)⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),(R (R Z6971 u6 6) u89 89),(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R (R Z1946 u6 6) u34 34),(R (R Z7633 u34 34) u89 89),(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,Z3031,Z4334⟩,⟨⟨Z670,(R Z7141 u119 119),Z670,Z670⟩,⟨Z2136,Z7817,Z2136,Z2136⟩,Z3393,Z4568⟩,⟨⟨Z1148,(R Z7403 u18 18),Z1148,Z1148⟩,Z2340,Z3704,Z5067⟩,⟨⟨(R u96 (R u95 Z1599 95) 96),(R (R Z7523 u18 18) u34 34),(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,(R u116 (R Z2678 u115 115) 116),Z4064,(R Z6747 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),(R Z6806 u4 4),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1761 u66 66),(R (R Z7562 u18 18) u119 119),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2784,Z4142⟩,⟨⟨(R u10 (R Z482 u9 9) 10),(R Z7057 u89 89),(R u10 (R Z482 u9 9) 10),(R u10 (R Z482 u9 9) 10)⟩,⟨Z1996,(R Z7684 u119 119),Z1996,Z1996⟩,(R (R Z3130 u53 53) u57 57),Z4418⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7310 u18 18) u34 34),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2212,Z3465,Z4642⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7432,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2410 48),Z3854,Z6119⟩⟩,⟨⟨⟨Z288,(R Z6849 u4 4),Z288,Z288⟩,⟨Z1846,(R Z7587 u89 89),Z1846,Z1846⟩,(R u113 Z2921 113),Z4202⟩,⟨⟨(R Z562 u67 67),(R Z7083 u18 18),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u48 Z2044 48),(R (R Z7728 u89 89) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3189,Z4484⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7341,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,Z2242,Z3560,Z4694⟩,⟨⟨(R u95 Z1403 95),Z7473,(R u95 Z1403 95),(R u95 Z1403 95)⟩,(R u113 Z2517 113),Z3878,Z6413⟩⟩,⟨⟨⟨Z330,(R (R Z6950 u6 6) u18 18),Z330,Z330⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7610,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2993,Z4250⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7110,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z2083,(R Z7772 u119 119),Z2083,Z2083⟩,(R u48 (R u32 Z3283 32) 48),Z4532⟩,⟨⟨Z1094,Z7381,Z1094,Z1094⟩,(R u112 Z2281 112),Z3666,Z4923⟩,⟨⟨(R u95 Z1506 95),(R (R Z7508 u18 18) u119 119),(R u95 Z1506 95),(R u95 Z1506 95)⟩,(R u51 (R u49 Z2588 49) 51),Z4010,(R (R Z6718 u4 4) u6 6)⟩⟩,⟨⟨⟨Z392,(R (R Z6990 u6 6) u89 89),Z392,Z392⟩,⟨Z1954,(R Z7643 u34 34),Z1954,Z1954⟩,(R Z3049 u115 115),Z4354⟩,⟨⟨(R (R (R (R Z720 u74 74) u80 80) u94 94) u110 110),Z7151,(R (R (R (R Z720 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z720 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z2170,(R Z7851 u119 119),Z2170,Z2170⟩,Z3412,Z4584⟩,⟨⟨Z1164,(R Z7409 u18 18),Z1164,Z1164⟩,(R (R Z2344 u110 110) u111 111),Z3758,Z5158⟩,⟨⟨(R u96 (R u95 Z1603 95) 96),(R (R Z7529 u18 18) u34 34),(R u96 (R u95 Z1603 95) 96),(R u96 (R u95 Z1603 95) 96)⟩,(R u113 Z2714 113),Z4074,(R Z6770 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6793 u4 4) u18 18),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u95 Z1608 95) 96),(R Z7536 u18 18),(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,Z2748,Z4090⟩,⟨⟨(R u65 Z447 65),(R (R Z7000 u6 6) u34 34),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1963,(R Z7651 u34 34),Z1963,Z1963⟩,(R Z3078 u52 52),Z4374⟩,⟨⟨(R Z745 u31 31),Z7294,(R Z745 u31 31),(R Z745 u31 31)⟩,(R (R Z2187 u74 74) u110 110),Z3434,Z4600⟩,⟨⟨(R (R Z1197 u88 88) u119 119),Z7414,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,(R u48 Z2359 48),Z3763,Z5217⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6816 u4 4),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1796,Z7569,Z1796,Z1796⟩,Z2796,Z4162⟩,⟨⟨Z531,(R Z7068 u18 18),Z531,Z531⟩,⟨Z2016,(R (R Z7696 u34 34) u89 89),Z2016,Z2016⟩,Z3145,Z4442⟩,⟨⟨Z920,(R Z7318 u18 18),Z920,Z920⟩,Z2224,Z3515,Z4662⟩,⟨⟨(R (R (R (R Z1354 u74 74) u89 89) u92 92) u94 94),(R Z7442 u89 89),(R (R (R (R Z1354 u74 74) u89 89) u92 92) u94 94),(R (R (R (R Z1354 u74 74) u89 89) u92 92) u94 94)⟩,(R u48 Z2467 48),Z3863,Z6245⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z6887 u6 6) u18 18),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1853,(R Z7594 u34 34),Z1853,Z1853⟩,(R u113 Z2936 113),Z4218⟩,⟨⟨Z600,(R Z7090 u18 18),Z600,Z600⟩,⟨(R u112 Z2058 112),(R (R Z7737 u34 34) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3211,Z4502⟩,⟨⟨(R u116 Z1025 116),(R Z7350 u89 89),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2253 48),Z3614,Z4722⟩,⟨⟨(R u32 Z1420 32),(R (R Z7491 u18 18) u34 34),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u116 (R u113 Z2550 113) 116),Z3884,(R (R Z6493 u34 34) u89 89)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z6961 u6 6) u34 34),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1918,(R Z7623 u119 119),Z1918,Z1918⟩,Z3005,Z4282⟩,⟨⟨Z651,(R Z7119 u89 89),Z651,Z651⟩,⟨Z2110,(R Z7791 u119 119),Z2110,Z2110⟩,Z3335,Z4548⟩,⟨⟨Z1131,Z7396,Z1131,Z1131⟩,Z2295,Z3675,Z4936⟩,⟨⟨(R u32 Z1520 32),(R (R Z7513 u18 18) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u116 Z2671 116),Z4026,(R Z6732 u4 4)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z6797 u4 4) u18 18),Z184,Z184⟩,⟨(R u32 (R Z1642 u31 31) 32),(R (R Z7542 u18 18) u119 119),(R u32 (R Z1642 u31 31) 32),(R u32 (R Z1642 u31 31) 32)⟩,Z2774,Z4110⟩,⟨⟨(R u10 Z472 10),(R (R Z7012 u6 6) u119 119),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1972 u110 110),Z7660,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u116 Z3092 116),Z4390⟩,⟨⟨Z761,Z7298,Z761,Z761⟩,Z2203,Z3447,Z4618⟩,⟨⟨(R u32 Z1210 32),Z7421,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2363 48),Z3828,Z5436⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z6829 u4 4) u34 34) u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7576,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2807,Z4184⟩,⟨⟨Z541,Z7073,Z541,Z541⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7702 u89 89),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z3157,Z4458⟩,⟨⟨(R Z934 u66 66),Z7325,(R Z934 u66 66),(R Z934 u66 66)⟩,Z2231,Z3524,Z4674⟩,⟨⟨Z1360,Z7453,Z1360,Z1360⟩,(R (R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112) u128 128),Z3869,Z6313⟩⟩,⟨⟨⟨Z308,(R Z6919 u6 6),Z308,Z308⟩,⟨(R u116 Z1858 116),Z7598,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2962,Z4228⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u92 92),(R Z7097 u34 34),(R (R (R Z617 u74 74) u80 80) u92 92),(R (R (R Z617 u74 74) u80 80) u92 92)⟩,⟨(R u112 Z2067 112),(R (R Z7759 u34 34) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3234 u31 31),Z4516⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7359 u34 34),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R u48 Z2261 48),Z3619,Z4769⟩,⟨⟨(R u32 Z1432 32),(R Z7499 u18 18),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2554 113),Z3980,(R Z6541 u34 34)⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),(R (R Z6967 u6 6) u119 119),(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨Z1923,Z7630,Z1923,Z1923⟩,(R u51 Z3017 51),Z4318⟩,⟨⟨Z665,(R (R Z7133 u34 34) u119 119),Z665,Z665⟩,⟨Z2133,Z7801,Z2133,Z2133⟩,Z3386,Z4558⟩,⟨⟨(R Z1144 u88 88),(R (R Z7400 u18 18) u89 89),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2315,Z3699,Z5063⟩,⟨⟨(R u32 Z1532 32),(R (R Z7520 u18 18) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u116 (R Z2675 u115 115) 116),Z4056,(R Z6739 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6803 u4 4) u18 18),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7550 u18 18),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2781,Z4124⟩,⟨⟨(R u10 (R u2 Z477 2) 10),(R Z7054 u18 18),(R u10 (R u2 Z477 2) 10),(R u10 (R u2 Z477 2) 10)⟩,⟨Z1989,(R Z7669 u119 119),Z1989,Z1989⟩,Z3109,Z4406⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7306,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z2207,Z3462,Z4630⟩,⟨⟨(R u32 Z1219 32),Z7426,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2407 48),Z3832,Z5800⟩⟩,⟨⟨⟨Z282,(R (R (R Z6844 u4 4) u34 34) u119 119),Z282,Z282⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z7584 u89 89) u119 119),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,(R Z2866 u52 52),Z4196⟩,⟨⟨Z548,Z7080,Z548,Z548⟩,⟨(R u48 Z2035 48),(R Z7710 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3181,Z4474⟩,⟨⟨(R u51 Z954 51),Z7334,(R u51 Z954 51),(R u51 Z954 51)⟩,(R Z2238 u111 111),Z3555,Z4688⟩,⟨⟨Z1375,Z7466,Z1375,Z1375⟩,(R u113 Z2510 113),Z3874,(R Z6393 u18 18)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6945 u6 6),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u116 Z1864 116),Z7604,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2985,Z4238⟩,⟨⟨Z628,Z7106,Z628,Z628⟩,⟨(R u112 Z2074 112),(R Z7768 u34 34),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),Z4524⟩,⟨⟨Z1090,Z7369,Z1090,Z1090⟩,(R u112 Z2275 112),Z3658,Z4778⟩,⟨⟨Z1485,(R Z7503 u18 18),Z1485,Z1485⟩,(R u113 Z2558 113),Z3998,(R Z6585 u119 119)⟩⟩,⟨⟨⟨Z380,(R Z6977 u6 6),Z380,Z380⟩,⟨(R Z1948 u6 6),(R Z7634 u89 89),(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z3035,Z4338⟩,⟨⟨Z671,Z7143,Z671,Z671⟩,⟨(R u10 Z2146 10),(R Z7828 u119 119),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3395,Z4574⟩,⟨⟨Z1149,(R Z7404 u18 18),Z1149,Z1149⟩,Z2341,Z3706,Z5069⟩,⟨⟨(R u96 (R u95 Z1600 95) 96),(R (R Z7524 u18 18) u34 34),(R u96 (R u95 Z1600 95) 96),(R u96 (R u95 Z1600 95) 96)⟩,(R u116 (R Z2679 u115 115) 116),Z4066,(R Z6766 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),(R (R Z6807 u4 4) u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1762 u66 66),(R Z7565 u18 18),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2785,Z4146⟩,⟨⟨Z512,(R Z7058 u34 34),Z512,Z512⟩,⟨Z2002,Z7685,Z2002,Z2002⟩,(R (R Z3131 u53 53) u57 57),Z4422⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7311 u18 18),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2217,Z3467,Z4646⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7433,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2411 48),Z3859,(R Z6129 u34 34)⟩⟩,⟨⟨⟨Z289,(R (R Z6852 u4 4) u119 119),Z289,Z289⟩,⟨(R u116 Z1847 116),(R Z7588 u34 34),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u113 Z2924 113),Z4206⟩,⟨⟨(R Z563 u67 67),(R (R Z7084 u18 18) u89 89),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u48 Z2045 48),(R (R Z7729 u89 89) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3205 u110 110) u128 128),Z4486⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z7342,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,(R u48 Z2243 48),Z3561,Z4706⟩,⟨⟨(R u95 Z1405 95),(R Z7484 u119 119),(R u95 Z1405 95),(R u95 Z1405 95)⟩,(R u113 Z2519 113),Z3880,(R Z6433 u119 119)⟩⟩,⟨⟨⟨Z335,(R (R Z6951 u6 6) u18 18),Z335,Z335⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7611,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2994,Z4258⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7111,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z2084,Z7775,Z2084,Z2084⟩,(R u48 (R u32 Z3284 32) 48),Z4534⟩,⟨⟨Z1095,Z7382,Z1095,Z1095⟩,(R u112 Z2285 112),Z3668,Z4926⟩,⟨⟨(R u95 Z1507 95),(R Z7509 u18 18),(R u95 Z1507 95),(R u95 Z1507 95)⟩,(R u51 (R u49 Z2589 49) 51),Z4014,(R (R (R Z6721 u4 4) u6 6) u34 34)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z6991 u6 6) u89 89),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1956,(R Z7645 u34 34),Z1956,Z1956⟩,(R Z3051 u115 115),Z4358⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R Z7154 u119 119),(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨Z2176,Z7852,Z2176,Z2176⟩,Z3422,Z4586⟩,⟨⟨Z1167,(R Z7410 u18 18),Z1167,Z1167⟩,(R (R Z2345 u110 110) u111 111),Z3759,Z5163⟩,⟨⟨(R u96 (R u95 Z1604 95) 96),(R (R Z7530 u18 18) u34 34),(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,(R u113 Z2724 113),Z4078,(R (R Z6775 u4 4) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6794 u4 4) u18 18),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u95 Z1624 95),(R Z7537 u18 18),(R u95 Z1624 95),(R u95 Z1624 95)⟩,Z2749,Z4094⟩,⟨⟨(R u65 Z450 65),(R Z7004 u6 6),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1966,(R Z7656 u119 119),Z1966,Z1966⟩,(R u116 Z3080 116),Z4378⟩,⟨⟨(R Z747 u31 31),Z7295,(R Z747 u31 31),(R Z747 u31 31)⟩,(R (R Z2188 u74 74) u110 110),Z3443,Z4602⟩,⟨⟨(R u32 Z1203 32),Z7415,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2360 48),Z3764,Z5223⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6819 u4 4) u34 34),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1812 u115 115),Z7570,(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2797,Z4166⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z7069,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7697 u89 89),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,Z3147,Z4446⟩,⟨⟨Z922,(R Z7321 u89 89),Z922,Z922⟩,Z2225,Z3519,Z4666⟩,⟨⟨(R (R (R Z1355 u89 89) u92 92) u94 94),(R (R Z7449 u34 34) u119 119),(R (R (R Z1355 u89 89) u92 92) u94 94),(R (R (R Z1355 u89 89) u92 92) u94 94)⟩,(R u48 Z2469 48),Z3864,(R Z6253 u34 34)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6888 u6 6),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u116 Z1854 116),(R Z7595 u34 34),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2946,Z4222⟩,⟨⟨(R (R (R Z612 u74 74) u80 80) u92 92),(R (R Z7091 u18 18) u119 119),(R (R (R Z612 u74 74) u80 80) u92 92),(R (R (R Z612 u74 74) u80 80) u92 92)⟩,⟨(R u112 Z2061 112),(R (R Z7744 u34 34) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3222,Z4506⟩,⟨⟨(R u116 Z1031 116),(R Z7351 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u48 Z2254 48),Z3616,Z4726⟩,⟨⟨(R u32 Z1424 32),(R Z7492 u18 18),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u116 (R u113 Z2551 113) 116),Z3885,(R Z6497 u89 89)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6962 u6 6),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1919,(R Z7627 u119 119),Z1919,Z1919⟩,Z3006,Z4302⟩,⟨⟨Z652,(R Z7120 u89 89),Z652,Z652⟩,⟨Z2113,(R Z7792 u119 119),Z2113,Z2113⟩,Z3337,Z4550⟩,⟨⟨Z1140,Z7397,Z1140,Z1140⟩,Z2312,Z3677,Z5057⟩,⟨⟨(R u32 Z1521 32),(R (R Z7514 u18 18) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u116 Z2672 116),Z4034,(R (R Z6734 u4 4) u18 18)⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z6798 u4 4) u18 18),Z185,Z185⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7545 u18 18),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2775,Z4114⟩,⟨⟨(R u10 (R u2 Z473 2) 10),(R Z7029 u6 6),(R u10 (R u2 Z473 2) 10),(R u10 (R u2 Z473 2) 10)⟩,⟨(R Z1974 u110 110),(R Z7663 u119 119),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z3101 u92 92) u128 128),Z4394⟩,⟨⟨(R u95 Z762 95),Z7299,(R u95 Z762 95),(R u95 Z762 95)⟩,Z2204,Z3449,Z4622⟩,⟨⟨(R u32 Z1212 32),Z7422,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2364 48),Z3829,Z5492⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6830 u4 4) u89 89),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1818,(R (R Z7578 u34 34) u89 89),Z1818,Z1818⟩,Z2840,Z4186⟩,⟨⟨Z542,Z7074,Z542,Z542⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7703 u89 89),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3158,Z4462⟩,⟨⟨Z936,(R Z7328 u119 119),Z936,Z936⟩,Z2235,Z3525,Z4678⟩,⟨⟨Z1368,Z7454,Z1368,Z1368⟩,(R u113 Z2507 113),Z3870,(R Z6353 u18 18)⟩⟩,⟨⟨⟨Z309,(R Z6930 u6 6),Z309,Z309⟩,⟨Z1859,(R Z7601 u119 119),Z1859,Z1859⟩,Z2965,Z4230⟩,⟨⟨Z618,Z7099,Z618,Z618⟩,⟨(R u112 Z2070 112),(R (R Z7763 u34 34) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3235 u31 31),Z4518⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7360 u34 34),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R u112 Z2269 112),Z3620,Z4770⟩,⟨⟨Z1466,(R Z7500 u18 18),Z1466,Z1466⟩,(R u113 Z2555 113),Z3982,(R (R Z6553 u34 34) u119 119)⟩⟩,⟨⟨⟨(R Z377 u6 6),(R Z6969 u6 6),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1924,Z7631,Z1924,Z1924⟩,Z3018,Z4322⟩,⟨⟨Z666,(R Z7135 u34 34),Z666,Z666⟩,⟨Z2134,(R Z7808 u119 119),Z2134,Z2134⟩,Z3388,Z4562⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R (R Z7401 u18 18) u34 34),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,Z2338,Z3701,Z5065⟩,⟨⟨(R u32 Z1534 32),(R (R Z7521 u18 18) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 (R Z2676 u115 115) 116),Z4058,(R Z6740 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6804 u4 4) u18 18),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1759,(R Z7551 u18 18),Z1759,Z1759⟩,Z2782,Z4134⟩,⟨⟨(R u10 Z478 10),Z7055,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1990,Z7672,Z1990,Z1990⟩,Z3115,Z4410⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7307 u18 18),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2209,Z3463,Z4634⟩,⟨⟨(R u32 Z1221 32),Z7427,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2408 48),Z3842,(R Z6029 u6 6)⟩⟩,⟨⟨⟨Z283,(R (R Z6846 u4 4) u34 34),Z283,Z283⟩,⟨(R (R (R Z1844 u4 4) u34 34) u52 52),(R Z7585 u89 89),(R (R (R Z1844 u4 4) u34 34) u52 52),(R (R (R Z1844 u4 4) u34 34) u52 52)⟩,(R u116 Z2878 116),Z4198⟩,⟨⟨(R Z559 u67 67),Z7081,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u48 Z2038 48),(R (R Z7714 u89 89) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3182,Z4478⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7339 u119 119),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R Z2240 u111 111),Z3557,Z4690⟩,⟨⟨Z1376,Z7467,Z1376,Z1376⟩,(R u113 Z2515 113),Z3875,Z6401⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z6948 u6 6) u18 18) u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1871,Z7605,Z1871,Z1871⟩,Z2988,Z4242⟩,⟨⟨Z634,(R Z7107 u89 89),Z634,Z634⟩,⟨(R u112 Z2076 112),Z7769,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3274 32) 48),Z4526⟩,⟨⟨Z1091,Z7370,Z1091,Z1091⟩,(R u112 Z2279 112),Z3660,Z4904⟩,⟨⟨Z1486,(R Z7504 u18 18),Z1486,Z1486⟩,(R u51 (R u49 Z2586 49) 51),Z4002,(R Z6697 u119 119)⟩⟩,⟨⟨⟨Z383,(R Z6981 u6 6),Z383,Z383⟩,⟨(R (R Z1950 u6 6) u34 34),(R (R Z7639 u89 89) u119 119),(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,(R Z3046 u115 115),Z4342⟩,⟨⟨(R Z695 u6 6),Z7145,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z2164,Z7832,Z2164,Z2164⟩,Z3397,Z4578⟩,⟨⟨Z1160,(R (R Z7407 u18 18) u119 119),Z1160,Z1160⟩,(R (R Z2342 u110 110) u111 111),Z3719,Z5070⟩,⟨⟨(R u96 (R u95 Z1601 95) 96),(R (R (R Z7527 u18 18) u34 34) u119 119),(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,(R u113 Z2712 113),Z4068,(R (R Z6768 u4 4) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),(R (R Z6808 u4 4) u34 34),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1763 u66 66),(R Z7566 u18 18),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2786,Z4148⟩,⟨⟨Z518,Z7060,Z518,Z518⟩,⟨Z2004,(R (R Z7688 u34 34) u89 89),Z2004,Z2004⟩,Z3133,Z4426⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7313 u18 18),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2218,Z3510,Z4650⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7434 u34 34) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2456 48),Z3860,Z6133⟩⟩,⟨⟨⟨Z293,(R Z6854 u4 4),Z293,Z293⟩,⟨Z1848,(R Z7589 u34 34),Z1848,Z1848⟩,(R u113 Z2927 113),Z4210⟩,⟨⟨(R Z564 u67 67),(R (R Z7085 u18 18) u34 34),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u48 Z2047 48),(R Z7730 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z3207 u94 94) u110 110) u128 128),Z4490⟩,⟨⟨(R (R (R Z1015 u4 4) u18 18) u52 52),(R Z7344 u89 89),(R (R (R Z1015 u4 4) u18 18) u52 52),(R (R (R Z1015 u4 4) u18 18) u52 52)⟩,(R u48 Z2247 48),Z3591,Z4710⟩,⟨⟨Z1406,(R Z7485 u119 119),Z1406,Z1406⟩,(R u113 Z2520 113),Z3881,(R Z6453 u34 34)⟩⟩,⟨⟨⟨Z336,(R (R Z6954 u6 6) u18 18),Z336,Z336⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7614 u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2996,Z4266⟩,⟨⟨Z647,(R Z7114 u119 119),Z647,Z647⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7778 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3324,Z4538⟩,⟨⟨(R (R Z1121 u6 6) u18 18),(R Z7392 u119 119),(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,(R u112 Z2286 112),Z3670,Z4929⟩,⟨⟨(R u95 Z1508 95),(R Z7510 u18 18),(R u95 Z1508 95),(R u95 Z1508 95)⟩,(R u51 (R u49 Z2590 49) 51),Z4018,(R (R Z6722 u4 4) u6 6)⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z6992 u6 6) u34 34),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1957,(R (R Z7648 u34 34) u119 119),Z1957,Z1957⟩,Z3052,Z4362⟩,⟨⟨(R (R (R (R Z723 u74 74) u80 80) u94 94) u110 110),Z7157,(R (R (R (R Z723 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z723 u74 74) u80 80) u94 94) u110 110)⟩,(R Z2183 u110 110),Z3424,Z4590⟩,⟨⟨(R u95 Z1185 95),Z7411,(R u95 Z1185 95),(R u95 Z1185 95)⟩,(R Z2346 u110 110),Z3760,Z5176⟩,⟨⟨(R u96 (R u95 Z1605 95) 96),(R Z7531 u18 18),(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,(R u113 Z2725 113),Z4080,(R Z6777 u4 4)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20383 ok20383)
