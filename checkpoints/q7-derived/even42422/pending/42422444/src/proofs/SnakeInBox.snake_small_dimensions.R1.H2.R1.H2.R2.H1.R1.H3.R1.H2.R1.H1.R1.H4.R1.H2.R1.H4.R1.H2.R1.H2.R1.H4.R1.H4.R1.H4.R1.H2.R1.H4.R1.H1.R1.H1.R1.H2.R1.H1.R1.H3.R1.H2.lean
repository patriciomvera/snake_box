import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34437 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 6862900443329807499280) (lf 134148204101682) (lf 2113540)) (node (lf 11342766245) (lf 7896026211044618059816) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 1098966830100152346) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131093) (lf 7305649321597894688782) (lf 8121131093) (lf 8121131093))) (node (node (lf 9887797121271134789636) (lf 7379454317788934766616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 32439284441139) (lf 8043744286519220420662) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368595) (lf 115459526328402) (lf 14564368595) (lf 14564368595)) (node (lf 1153061709118554302) (lf 891803990382395412) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10182981059645553156100) (lf 7896134288639582126104) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16845873339) (lf 1157503178686709768) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675210) (lf 9224110701968642834440) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 909835981346619414) (lf 3440925) (lf 3440925))) (node (node (lf 17044242358287) (lf 9298140883638609985564) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 88520216379406) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990887) (lf 7453223273088327909388) (lf 1990887) (lf 1990887)) (node (lf 3391829) (lf 945846087204618276) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13356032135) (lf 7896044212248988041232) (lf 945866979670638666) (lf 13356032135)) (node (lf 12483674284) (lf 8043708252224643252268) (lf 12483674284) (lf 12483674284)) (node (lf 131406606491791) (lf 1125990077601628196) (lf 131406606491791) (lf 131406606491791)) (node (lf 1117027414004367540) (lf 909805195020877838) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 43433863667727) (lf 6862972505321892069400) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366442524836) (lf 8043708259921224646714) (lf 103366442524836) (lf 103366442524836)) (node (lf 122609976631495) (lf 6051162634893771505672) (lf 122609976631495) (lf 122609976631495)) (node (lf 3219847) (lf 108858899480596) (lf 3219847) (lf 3219847))) (node (node (lf 118759605141657) (lf 6715326497336932417564) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685107373) (lf 1071945231127920648) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 7453376393276635529224) (lf 14832853197) (lf 14832853197)) (node (lf 3506473) (lf 7305649328194964455450) (lf 3506473) (lf 3506473))) (node (node (lf 999903581619609742) (lf 8043564129339985739806) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 118211393151111) (lf 17247387668) (lf 118211393151111) (lf 118211393151111)) (node (lf 16174882985) (lf 945832893065084940) (lf 16174882985) (lf 16174882985)) (node (lf 3285391) (lf 945846088949710884) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110510650499207) (lf 6420169582758764707864) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 8043708253324154880046) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448521) (lf 108862456250418) (lf 14027448521) (lf 14027448521)) (node (lf 69827377979451) (lf 1125977980356362254) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7600842271574581174410) (lf 9297969744653746339864) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12349530278) (lf 9298276018015710412876) (lf 12349530278) (lf 12349530278)) (node (lf 14564384981) (lf 747672307484491784) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 738675003700232214) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 6641611578635998052380) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 88520081686540) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 639588116256112652) (lf 8523603999) (lf 8523603999)) (node (lf 3506491) (lf 945840589646479386) (lf 3506491) (lf 3506491))) (node (node (lf 99517413531813) (lf 9297978755151535980574) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712329) (lf 141298384551958) (lf 1712329) (lf 1712329)) (node (lf 62129856700463) (lf 1071933684510982156) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408249) (lf 891803992932794406) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10403045515) (lf 6862900447727854010392) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 9298086853637220974644) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 141300532609094) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329366077) (lf 84665750994964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7674638256168252850316) (lf 8043618169236979400728) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9372026969911710318676) (lf 16711622839) (lf 16711622839)) (node (lf 67626072629275) (lf 6051225685288554807304) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277079) (lf 1125990074983677974) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 8043618171436002656284) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 88520215674894) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 747674506507763724) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490121) (lf 9002956948562189631514) (lf 3490121) (lf 3490121))) (node (node (lf 127005338427527) (lf 9150512888952648220702) (lf 127005338427527) (lf 127005338427527)) (node (lf 119860593516682) (lf 141304022384662) (lf 119860593516682) (lf 119860593516682)) (node (lf 1080995317645164718) (lf 78068681195534) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3473789) (lf 9224471006431507546150) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 9799024774) (lf 8043492064049366286352) (lf 1126034055449444402) (lf 9799024774)) (node (lf 97318121808009) (lf 7896107275837910876200) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858300615) (lf 747687708901818404) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566517) (lf 8781388847497343172622) (lf 8389566517) (lf 8389566517))) (node (node (lf 95118293082253) (lf 7895963151853741735960) (lf 95118293082253) (lf 95118293082253)) (node (lf 168229171806259) (lf 9371909859828724056118) (lf 168229171806259) (lf 168229171806259)) (node (lf 16443449557) (lf 1157562557281550418) (lf 16443449557) (lf 16443449557)) (node (lf 2105473) (lf 1071947978161569812) (lf 2105473) (lf 2105473))) (node (node (lf 47832447049751) (lf 9371873814539030609944) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 141296371154952) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 7748380183268449107976) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490079) (lf 945866977925742614) (lf 3490079) (lf 3490079))) (node (node (lf 52228882915343) (lf 6641584558137745408030) (lf 52228882915343) (lf 52228882915343)) (node (lf 1671368) (lf 1125988427059118094) (lf 1671368) (lf 1671368)) (node (lf 958501) (lf 9002749775282748817420) (lf 958501) (lf 958501)) (node (lf 3391835) (lf 1125990074983792676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541129293829) (lf 9298077826646756917264) (lf 1071972167417954386) (lf 22541129293829)) (node (lf 1417261) (lf 9372080991117006307372) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 891803996489564198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523817015) (lf 1098956382189010958) (lf 8523817015) (lf 8523817015))) (node (node (lf 113809185431691) (lf 7822203197156533583896) (lf 113809185431691) (lf 113809185431691)) (node (lf 134153036538020) (lf 9150566947541339553850) (lf 134153036538020) (lf 134153036538020)) (node (lf 118761685926086) (lf 7748263089678137262088) (lf 118761685926086) (lf 118761685926086)) (node (lf 3285391) (lf 945866977925742612) (lf 3285391) (lf 3285391))) (node (node (lf 32437673631771) (lf 7600770212876601507868) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 725157614727577612) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 909801898767892488) (lf 16980353237) (lf 16980353237)) (node (lf 3506477) (lf 8781388854094412939290) (lf 3506477) (lf 3506477))) (node (node (lf 270361) (lf 9371729702649489375262) (lf 270361) (lf 270361)) (node (lf 1035945575462789254) (lf 115459526115348) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131956832010408) (lf 1125976880844259340) (lf 131956832010408) (lf 131956832010408)) (node (lf 3408241) (lf 1071946878650515492) (lf 3408241) (lf 3408241)))) (node (node (node (lf 110511187435657) (lf 7379400274593406222360) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702671) (lf 9150548926545760272430) (lf 11879702671) (lf 11879702671)) (node (lf 16174948557) (lf 115459526115378) (lf 16174948557) (lf 16174948557)) (node (lf 1702429936701104186) (lf 90162369576980) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 9346855575561) (lf 7527091320773662916632) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655861) (lf 8855401038958056620110) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 945830694041583624) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 909811792090447894) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 8043591149838238384156) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 909815644810723340) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 76967290503180) (lf 14967070879) (lf 14967070879)) (node (lf 3440961) (lf 1125984577425653786) (lf 3440961) (lf 3440961))) (node (node (lf 12080971941) (lf 7822257243650597011486) (lf 12080971941) (lf 12080971941)) (node (lf 14027399305) (lf 141300532297750) (lf 14027399305) (lf 14027399305)) (node (lf 1648379043718479918) (lf 78066802130958) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3506553) (lf 7748542329347709157414) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13624369291) (lf 7822131139562495524888) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 8043618185729653817398) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 1157559257941311558) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067245789) (lf 1098962979258581012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14094123155) (lf 7600959361861928157208) (lf 14094123155) (lf 14094123155)) (node (lf 12416524441) (lf 9372081014206750490710) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139091) (lf 7453178234893030866952) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408153) (lf 945847186716147734) (lf 3408153) (lf 3408153))) (node (node (lf 51129237069837) (lf 9371783744745506291740) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 738678859104550926) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 1098955282677153804) (lf 2105567) (lf 2105567)) (node (lf 3244363) (lf 9003083049351756234778) (lf 3244363) (lf 3244363))) (node (node (lf 1035927981128999046) (lf 8043744273325080887326) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12249124504285802504204) (lf 88521021210650) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13577380161132323012656) (lf 1098956382188781582) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3383707) (lf 1071965570347876402) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1409392645) (lf 7600842263873569800208) (lf 945864780647383110) (lf 1409392645)) (node (lf 11342749833) (lf 9372026945722454507560) (lf 11342749833) (lf 11342749833)) (node (lf 122609439695047) (lf 909817295487451172) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664576213) (lf 7305658328797149446158) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918820095555379338) (lf 9297915701458217795608) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 29140480991253) (lf 9150666024534118629430) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 137449758998636) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056881) (lf 111055640870932) (lf 1056881) (lf 1056881))) (node (node (lf 1252047979033116695) (lf 9371909843336049639448) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107771) (lf 1157516372826439688) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 9224119709167897591816) (lf 8389369947) (lf 8389369947)) (node (lf 3211559) (lf 1098993765584617494) (lf 3211559) (lf 3211559))) (node (node (lf 86441664369572614550798358) (lf 7895963155152276619294) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179225630408775) (lf 88521021014036) (lf 179225630408775) (lf 179225630408775)) (node (lf 16040911047) (lf 7453232280287582666764) (lf 16040911047) (lf 16040911047)) (node (lf 3440993) (lf 8781541981979301953572) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134925950981) (lf 9150512881256066826256) (lf 9224471030620763357266) (lf 40134925950981)) (node (lf 90673421238059478307602444) (lf 9150404811357684154414) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965263) (lf 945847192018108454) (lf 7583965263) (lf 7583965263)) (node (lf 205617130815542) (lf 9224263827654508593166) (lf 205617130815542) (lf 205617130815542))) (node (node (lf 113811198713999) (lf 9297942723055982067736) (lf 113811198713999) (lf 113811198713999)) (node (lf 30239992635415) (lf 9372026963314640552008) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 6051171642093026263048) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 1126010965704917012) (lf 3350935) (lf 3350935))) (node (node (lf 1270046982769180699) (lf 8855148809891132719132) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091037) (lf 141296639574028) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 9002956938666584981512) (lf 16980353181) (lf 16980353181)) (node (lf 3195187) (lf 7305658335394219212826) (lf 3195187) (lf 3195187))) (node (node (lf 1319065) (lf 7896017198347805163550) (lf 1319065) (lf 1319065)) (node (lf 1477229061658451976) (lf 141303216979988) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 68727060930637) (lf 9002902897670079692812) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506545) (lf 9224471005331995918372) (lf 3506545) (lf 3506545)))) (node (node (node (lf 900803498022609030) (lf 8043483061248158040088) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745419407) (lf 9372026949020989390894) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 141303619682354) (lf 1728595) (lf 1728595)) (node (lf 1144052860663513306) (lf 111055640641556) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 82208726765350394861289480) (lf 8043600154838469885976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639449) (lf 8855419053356566134862) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 693629111150755848) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 747687700647411734) (lf 3457297) (lf 3457297))) (node (node (lf 120409073901723) (lf 7527091322972686172188) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 141296640294924) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 76969169551372) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 8781541976481743814682) (lf 3547567) (lf 3547567))) (node (node (lf 161631296618535) (lf 9150422816960100646942) (lf 161631296618535) (lf 161631296618535)) (node (lf 181425459003467) (lf 141301337702422) (lf 181425459003467) (lf 181425459003467)) (node (lf 140203907735727) (lf 891790796242714638) (lf 140203907735727) (lf 140203907735727)) (node (lf 3244411) (lf 945847188461338662) (lf 3244411) (lf 3244411)))) (node (node (node (lf 42332338626565) (lf 9150296712871999160344) (lf 42332338626565) (lf 42332338626565)) (node (lf 11879702673) (lf 9371864823832450269238) (lf 11879702673) (lf 11879702673)) (node (lf 1089988771796639890) (lf 141300801044554) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1153060609606779068) (lf 891802890870751252) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 46730922074117) (lf 8855337958876459368472) (lf 46730922074117) (lf 46730922074117)) (node (lf 33539064487963) (lf 9372063014101892137072) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003676356819) (lf 6125057697579801018376) (lf 138003676356819) (lf 138003676356819)) (node (lf 3522841) (lf 1125991174495322134) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 9298077833243826683932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 88520215904270) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 7305604284502109274124) (lf 2105565) (lf 2105565)) (node (lf 3391821) (lf 7453232293481722200100) (lf 3391821) (lf 3391821))) (node (node (lf 22542605918217) (lf 9371927861033094037534) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 909815645750247450) (lf 13758980237) (lf 13758980237)) (node (lf 16846332147) (lf 7305604285601620901902) (lf 16846332147) (lf 16846332147)) (node (lf 3539327) (lf 111057922768946) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 11208302727) (lf 7896026197850478526480) (lf 1098987168515063878) (lf 11208302727)) (node (lf 11745468555) (lf 9371765739143089799212) (lf 11745468555) (lf 11745468555)) (node (lf 122609439694991) (lf 1071946878649925665) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028021) (lf 8781397854696597929998) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 7600833261072361553944) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 9372080996614564446262) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151127) (lf 1126034058066739316) (lf 5839151127) (lf 5839151127)) (node (lf 2105585) (lf 134148203626516) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210760) (lf 6198817663272125448220) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 909815644542287880) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 74774038855688) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 1099009158747635734) (lf 3326247) (lf 3326247))) (node (node (lf 855771900802187406) (lf 6641611579735509680158) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 113812943986823) (lf 141298250317844) (lf 113812943986823) (lf 113812943986823)) (node (lf 16711999689) (lf 9002758782482003574796) (lf 16711999689) (lf 16711999689)) (node (lf 3539297) (lf 909817291930681380) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740061028098951421956) (lf 9298275985030361579536) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11611185293) (lf 9371783754641110941742) (lf 11611185293) (lf 11611185293)) (node (lf 7583965257) (lf 1157555957258895398) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070710125068344) (lf 945833994321805326) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 113811198828687) (lf 7600869289869380583448) (lf 113811198828687) (lf 113811198828687)) (node (lf 3691307031) (lf 9298086866831360507980) (lf 3691307031) (lf 3691307031)) (node (lf 5973385241) (lf 9002650693891923230728) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 130849266565140) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 6862945485923151052828) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 738678858970333196) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 9224470989938833129480) (lf 8523604059) (lf 8523604059)) (node (lf 3326259) (lf 8781397861293667696666) (lf 3326259) (lf 3326259))) (node (node (lf 3557105701) (lf 7896026205547059920926) (lf 3557105701) (lf 3557105701)) (node (lf 13490512009) (lf 88521021014038) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 945832894810177548) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277175) (lf 91266713272358) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9597722763) (lf 6346391613663047041048) (lf 9597722763) (lf 9597722763)) (node (lf 16040452239) (lf 7896026217641687826484) (lf 16040452239) (lf 16040452239)) (node (lf 185823237144659) (lf 1157536168196784198) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144052310303523002) (lf 134148203397140) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 82209907429036952849055752) (lf 7379535382582227583000) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 9372026966613175435342) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905947) (lf 891787497707847688) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 945846087204503574) (lf 3277077) (lf 3277077))) (node (node (lf 8043618172539944263818) (lf 7379535384781250838556) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 1125988426924900364) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 76973061865484) (lf 761945) (lf 761945)) (node (lf 3293511) (lf 909811794372542490) (lf 3293511) (lf 3293511))) (node (node (lf 96218610196615) (lf 7600977379558972555294) (lf 96218610196615) (lf 96218610196615)) (node (lf 119860593524939) (lf 141303216979990) (lf 119860593524939) (lf 119860593524939)) (node (lf 131407143362735) (lf 1071934784021889038) (lf 131407143362735) (lf 131407143362735)) (node (lf 3375485) (lf 1071947978162143270) (lf 3375485) (lf 3375485)))) (node (node (node (lf 42334217805837) (lf 6420223625954293252120) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 9150512902146787754038) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158293) (lf 1098989367538040865) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523833407) (lf 1071946878649925652) (lf 8523833407) (lf 8523833407))) (node (node (lf 46732801187861) (lf 8043699234030272217112) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751533025091634) (lf 137449759055994) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003407855819) (lf 7748371176069194350600) (lf 138003407855819) (lf 138003407855819)) (node (lf 3277083) (lf 7248166934) (lf 3277083) (lf 3277083))) (node (node (lf 990895282853224602) (lf 9298122869240100470812) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105529) (lf 909815644944941070) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 9002704739286475030540) (lf 1777825) (lf 1777825)) (node (lf 3227987) (lf 9002758795676143108132) (lf 3227987) (lf 3227987))) (node (node (lf 10920724719606218129416) (lf 9298275992726942973982) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1695823) (lf 88521021685786) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 9002704740385986658318) (lf 2007157) (lf 2007157)) (node (lf 6862891436130552741904) (lf 115455969345586) (lf 6862891436130552741904) (lf 6862891436130552741904)))))) (node (node (node (node (node (lf 1138823) (lf 7526983229984559317008) (lf 137447141638194) (lf 1138823)) (node (lf 11879653543) (lf 9371765736944066543656) (lf 11879653543) (lf 11879653543)) (node (lf 61028197556239) (lf 1157559254988521498) (lf 61028197556239) (lf 61028197556239)) (node (lf 8121131061) (lf 7453223274187839537166) (lf 8121131061) (lf 8121131061))) (node (node (lf 95117487743115) (lf 7527028270378879615000) (lf 95117487743115) (lf 95117487743115)) (node (lf 1378133375436881971) (lf 8855401025763917086774) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14832804051) (lf 141301337915474) (lf 14832804051) (lf 14832804051)) (node (lf 1153061709118423230) (lf 909818389160312852) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 30238650343447) (lf 8043708241229526974488) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325083) (lf 88519813005320) (lf 12819325083) (lf 12819325083)) (node (lf 8191345281055680184474) (lf 747672308289945608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473693) (lf 108858899480598) (lf 3473693) (lf 3473693))) (node (node (lf 34636696870935) (lf 9371927859933582409756) (lf 34636696870935) (lf 34636696870935)) (node (lf 14295867593) (lf 141296774512654) (lf 14295867593) (lf 14295867593)) (node (lf 1982694) (lf 7748371178268217606156) (lf 1982694) (lf 1982694)) (node (lf 3424597) (lf 90167201644580) (lf 3424597) (lf 3424597)))) (node (node (node (lf 891803995215036551) (lf 8043618164838932889616) (lf 9224317903835385970762) (lf 891803995215036551)) (node (lf 11678351498) (lf 9298140892434703007788) (lf 11678351498) (lf 11678351498)) (node (lf 8781650092566125297862) (lf 1157562554194542628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135041812513849524) (lf 945833992576712718) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1216014782356914191) (lf 7379481339386699038744) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1098981675520925860) (lf 9298086856935755857978) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917878962176198) (lf 6124949611188743929864) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3227907) (lf 1071965570347876372) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320454280) (lf 6862900449926877265948) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 1157555955245629448) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 7748524298456525225992) (lf 16980353243) (lf 16980353243)) (node (lf 3391789) (lf 7453223280784909303834) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 8855220868584682405918) (lf 1318945) (lf 1318945)) (node (lf 1035945575865450695) (lf 108862456250388) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16711753897) (lf 76973062111244) (lf 16711753897) (lf 16711753897)) (node (lf 3309935) (lf 8781596025174830497828) (lf 3309935) (lf 3309935)))) (node (node (node (lf 92919001325703) (lf 6641530511643681980440) (lf 92919001325703) (lf 92919001325703)) (node (lf 61027123585039) (lf 9150512897748741242926) (lf 61027123585039) (lf 61027123585039)) (node (lf 16174948559) (lf 141300532297778) (lf 16174948559) (lf 16174948559)) (node (lf 68727731871803) (lf 9003083042754686468110) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7600842271574581174406) (lf 9371756720948718764056) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 104465954168998) (lf 9372062994310682837068) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564384969) (lf 74770146295816) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 747682203089190934) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 6862972507520915324956) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 141296639819788) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 7748272099076415275020) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 84669643505690) (lf 3350935) (lf 3350935))) (node (node (lf 98967590600869) (lf 7379535385880762466334) (lf 98967590600869) (lf 98967590600869)) (node (lf 1777865) (lf 10804936726) (lf 1777865) (lf 1777865)) (node (lf 69826438094895) (lf 1125976880844734476) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424633) (lf 8781541983078813581350) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1171595) (lf 7379409281792660979736) (lf 1171595) (lf 1171595)) (node (lf 3288702993) (lf 9298122882434240004148) (lf 3288702993) (lf 3288702993)) (node (lf 133605361361107) (lf 1071965573770756166) (lf 133605361361107) (lf 133605361361107)) (node (lf 114852675792889672658288700) (lf 891797393312530452) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7674638256168252850312) (lf 9150422813661565763608) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 9372081013107238862932) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 6125012661583527231496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293463) (lf 91262820859926) (lf 3293463) (lf 3293463))) (node (node (lf 33537051025429) (lf 8855274910680699322396) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564861) (lf 141296773808142) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 76969169567756) (lf 1827037) (lf 1827037)) (node (lf 3539273) (lf 1071941381092376602) (lf 3539273) (lf 3539273))) (node (node (lf 819750800968704134) (lf 9298086841542593069086) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1679437) (lf 738678859909857306) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 891790796242731022) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3506557) (lf 909835981346619442) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 872488965) (lf 9150296708473952649232) (lf 909835983628353606) (lf 872488965)) (node (lf 11879653541) (lf 9150485872852442087464) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967755) (lf 90170758414372) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727329169461) (lf 9002749776382260445198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552868493) (lf 8043537104443686584344) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 9150566945342316298294) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 130852689133676) (lf 16443482325) (lf 16443482325)) (node (lf 1056895) (lf 1098969576328445972) (lf 1056895) (lf 1056895))) (node (node (lf 1252030385236410391) (lf 7896161310237346398232) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1548349) (lf 725164211529007112) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 747672312182259720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178789) (lf 111057922768918) (lf 3178789) (lf 3178789))) (node (node (lf 52231030431771) (lf 6715371534432717832222) (lf 52231030431771) (lf 52231030431771)) (node (lf 1736904) (lf 1157562552718147598) (lf 1736904) (lf 1736904)) (node (lf 1958119) (lf 9224110704167666089996) (lf 1958119) (lf 1958119)) (node (lf 3318163) (lf 7453376408669798318116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133315338245) (lf 9371864802941729341456) (lf 1098993765584830546) (lf 40133315338245)) (node (lf 59926403915789) (lf 7600869301964008489006) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 1157533967026012198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8120885303) (lf 7453376396575170412558) (lf 8120885303) (lf 8120885303))) (node (node (lf 87420906365063) (lf 7895990173451506008088) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098981675520925860) (lf 9298140900131284402234) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122060287959238) (lf 630578721870413832) (lf 122060287959238) (lf 122060287959238)) (node (lf 3293443) (lf 111057922768916) (lf 3293443) (lf 3293443))) (node (node (lf 50029859676187) (lf 7822131141761518780444) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 1157503178955145228) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 8781559980984648679432) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 9002749782979330211866) (lf 3359023) (lf 3359023))) (node (node (lf 270353) (lf 6715425577628246376478) (lf 270353) (lf 270353)) (node (lf 1035945575865442438) (lf 10805411860) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136354878521512) (lf 7748524300655548481548) (lf 136354878521512) (lf 136354878521512)) (node (lf 3441009) (lf 1125990074984267812) (lf 3441009) (lf 3441009)))) (node (node (node (lf 110512261177481) (lf 7526974227183351070744) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040468655) (lf 9371909855430677545006) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 141301337702450) (lf 14027432081) (lf 14027432081)) (node (lf 1702428837122097210) (lf 91262015422484) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 26939175854089) (lf 7600878297068635340824) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655833) (lf 9150548944137946316878) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 74774038609928) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 945840589646282774) (lf 3244303) (lf 3244303))) (node (node (lf 102815008776339) (lf 8855247889082935050268) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325103) (lf 945844441829752844) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 693631310173995020) (lf 14967038159) (lf 14967038159)) (node (lf 3473729) (lf 7453376403172240179226) (lf 3473729) (lf 3473729))) (node (node (lf 12081004709) (lf 7896044219945569435678) (lf 12081004709) (lf 12081004709)) (node (lf 1663051) (lf 111061479538710) (lf 1663051) (lf 1663051)) (node (lf 1648386740299874350) (lf 738668406630416398) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3539321) (lf 909818391442309158) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1663115) (lf 7895918115857467949080) (lf 1663115) (lf 1663115)) (node (lf 7583703057) (lf 9297996782744185028662) (lf 7583703057) (lf 7583703057)) (node (lf 133605361344659) (lf 1126008769299300422) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153060609606975708) (lf 1125984577425457172) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 29139004497941) (lf 7822320290746845429784) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 9372026973210245202010) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139083) (lf 693629116653715464) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424537) (lf 91266713174038) (lf 3424537) (lf 3424537))) (node (node (lf 85835946946058649289785356) (lf 8043681221830785957916) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105535) (lf 1157515273717448718) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 6051225687487578062860) (lf 1826977) (lf 1826977)) (node (lf 3260747) (lf 9224470999834437779482) (lf 3260747) (lf 3260747))) (node (node (lf 1035927981531652230) (lf 8855419026968287068190) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432139) (lf 141297579343898) (lf 14027432139) (lf 14027432139)) (node (lf 13577380161132188794928) (lf 6051225688587089690638) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3441023) (lf 1098987168514752562) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 2483134469) (lf 8043564121643404345360) (lf 9002956972751445442630) (lf 2483134469)) (node (lf 12416524425) (lf 9372080988917983051816) (lf 12416524425) (lf 12416524425)) (node (lf 131405532717255) (lf 909817293339967524) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576181) (lf 7453232281387094294542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918828891648401546) (lf 9371702677753190219800) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 9372026953419035902006) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232641470487) (lf 141304022384748) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105599) (lf 115454224252948) (lf 2105599) (lf 2105599))) (node (node (lf 1253401) (lf 9372026936926361485336) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 88519813251080) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 891787497708077064) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 130849266565142) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572614550798350) (lf 8043537107742221467678) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167279687) (lf 141297579147284) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040911015) (lf 7748380185467472363532) (lf 16040911015) (lf 16040911015)) (node (lf 3473761) (lf 9002902910864219226148) (lf 3473761) (lf 3473761)))) (node (node (node (lf 22541666230281) (lf 9371873810140984098832) (lf 1126034055449444460) (lf 22541666230281)) (node (lf 11879686309) (lf 9371765740242601426990) (lf 11879686309) (lf 11879686309)) (node (lf 5436465169) (lf 1157540564095877158) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 909805197302775822) (lf 2039929) (lf 2039929))) (node (node (lf 96217938911367) (lf 9371729699350954491928) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691405351) (lf 9372081006510169096264) (lf 3691405351) (lf 3691405351)) (node (lf 8120901719) (lf 6124958618387998687240) (lf 8120901719) (lf 8120901719)) (node (lf 3416479) (lf 115455969345556) (lf 3416479) (lf 3416479))) (node (node (lf 1270064574955225115) (lf 9150296715071022415900) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564735) (lf 88520081457164) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1071931485487726600) (lf 1826911) (lf 1826911)) (node (lf 3227955) (lf 7453232287984164061210) (lf 3227955) (lf 3227955))) (node (node (lf 1319057) (lf 8043591150937750011934) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 134151224066068) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930605) (lf 9224263826554996965388) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539313) (lf 891803990382493734) (lf 3539313) (lf 3539313)))) (node (node (node (lf 900812294115631238) (lf 9297861658262689251352) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16040452263) (lf 9298276001523035996206) (lf 16040452263) (lf 16040452263)) (node (lf 50033618231379) (lf 137449758998578) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144052860663513274) (lf 115454224023572) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 82209907356971112272592904) (lf 9150404799263056248856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639541) (lf 9298140911126400680014) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 738665108095549448) (lf 16711884953) (lf 16711884953)) (node (lf 3490065) (lf 90163309215766) (lf 3490065) (lf 3490065))) (node (node (lf 6862900449933387776138) (lf 7896026204447548293148) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292319) (lf 1157555955514064908) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 891789696731086860) (lf 14966972575) (lf 14966972575)) (node (lf 3211591) (lf 9002902905366661087258) (lf 3211591) (lf 3211591))) (node (node (lf 161631833489447) (lf 9297996769550045495326) (lf 161631833489447) (lf 161631833489447)) (node (lf 181425459019851) (lf 10805411862) (lf 181425459019851) (lf 181425459019851)) (node (lf 132507191861423) (lf 909805195020632078) (lf 132507191861423) (lf 132507191861423)) (node (lf 3277179) (lf 8781596026274342125606) (lf 3277179) (lf 3277179)))) (node (node (node (lf 24740957921293) (lf 9297870665461944008728) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 7896134305132256542774) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970819895442) (lf 1071967769371164705) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1153060609204125884) (lf 909817289648668692) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 46732801155093) (lf 9150485864056349065240) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624059232307) (lf 9372081028500401651824) (lf 67624059232307) (lf 67624059232307)) (node (lf 122610245066907) (lf 738665109035188232) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 108856349179926) (lf 3162395) (lf 3162395))) (node (node (lf 85837127663781805736230924) (lf 9371864809538799108124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 141296774037518) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 7453178237092054122508) (lf 1810593) (lf 1810593)) (node (lf 3457357) (lf 7748380198661611896868) (lf 3457357) (lf 3457357))) (node (node (lf 26940786663433) (lf 9150666011339979096094) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432077) (lf 1157536165243994138) (lf 14027432077) (lf 14027432077)) (node (lf 16443662547) (lf 7748326143371455447054) (lf 16443662547) (lf 16443662547)) (node (lf 6715299469142098378768) (lf 1071967769371164722) (lf 6715299469142098378768) (lf 6715299469142098378768))))) (node (node (node (node (lf 13355786375) (lf 9371765723749927010320) (lf 1126008766681940038) (lf 13355786375)) (node (lf 12550774923) (lf 8043618180232095678508) (lf 12550774923) (lf 12550774923)) (node (lf 131405532717199) (lf 1071946879925600292) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641074869) (lf 9002758783581515202574) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 25840603766799) (lf 7895981166252251250712) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 8043681238323460374586) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6376054807) (lf 1157562559563251828) (lf 6376054807) (lf 6376054807)) (node (lf 3162371) (lf 137447141163028) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107194376) (lf 6346391615862070296604) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 945844441561317384) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1071931485487251464) (lf 8389369933) (lf 8389369933)) (node (lf 3408169) (lf 1126030756914511894) (lf 3408169) (lf 3408169))) (node (node (lf 999887088878043278) (lf 6862972508620426952734) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 118210990497927) (lf 91270269943828) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503794345) (lf 9224119711366920847372) (lf 15503794345) (lf 15503794345)) (node (lf 3211631) (lf 8781559996377811468324) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9740205152083120300036) (lf 9372080975723843518480) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12684992653) (lf 7600977388355065577518) (lf 12684992653) (lf 12684992653)) (node (lf 5436416017) (lf 1157559255793827878) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410180837560) (lf 9002956941965119864846) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6420178585566483398790) (lf 7896017195049270280216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 104465954168998) (lf 9298140910026889052236) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901705) (lf 74768267247624) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 134148204101652) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769739) (lf 7379454319987958022172) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341883) (lf 1157515273583230988) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 639588114242846732) (lf 6376087583) (lf 6376087583)) (node (lf 3391797) (lf 9002758790178584969242) (lf 3391797) (lf 3391797))) (node (node (lf 2751766533) (lf 8043600158137004769310) (lf 2751766533) (lf 2751766533)) (node (lf 14027399367) (lf 90170758299670) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 8781596011980690964492) (lf 1957999) (lf 1957999)) (node (lf 3309943) (lf 1098969576328544294) (lf 3309943) (lf 3309943)))) (node (node (node (lf 10403029131) (lf 6420178589958019465240) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 9371765743541136310324) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823505580115) (lf 945864784204152902) (lf 185823505580115) (lf 185823505580115)) (node (lf 2072701) (lf 137447140933652) (lf 2072701) (lf 2072701))) (node (node (lf 79724190736521) (lf 7527109335172172431384) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 9298276019115222040654) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694859) (lf 909801896485765128) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293461) (lf 90167201529878) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 7527109337371195686940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516145) (lf 1157562552583929868) (lf 516145) (lf 516145)) (node (lf 1056861) (lf 1098955282677137420) (lf 1056861) (lf 1056861)) (node (lf 3342663) (lf 9002920919765170602010) (lf 3342663) (lf 3342663))) (node (node (lf 100616656707719) (lf 9371864810638310735902) (lf 100616656707719) (lf 100616656707719)) (node (lf 981897982156300426) (lf 134151224066070) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203773255855) (lf 1098956382188765198) (lf 140203773255855) (lf 140203773255855)) (node (lf 3391869) (lf 1098969576329019430) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9887652997286160605188) (lf 6641584554839210524696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879653521) (lf 9298086854736732602422) (lf 11879653521) (lf 11879653521)) (node (lf 12544200349672429731860) (lf 1098989370558283850) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827243663423) (lf 1098968476816801812) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 46732801122309) (lf 9298077831044803428376) (lf 46732801122309) (lf 46732801122309)) (node (lf 94905178124558541550665754) (lf 725156514947497992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 738665112927502344) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 130849266090006) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615939724) (lf 9371909845535072895004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 1157536164438687758) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 6125057699778824273932) (lf 2105553) (lf 2105553)) (node (lf 3277139) (lf 9224119724561060380708) (lf 3277139) (lf 3277139))) (node (node (lf 97318121824421) (lf 9372080983420424912926) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535523139655) (lf 141297579819034) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389599349) (lf 9224065669270903930894) (lf 8389599349) (lf 8389599349)) (node (lf 7600761199080276983824) (lf 1098993765584617522) (lf 7600761199080276983824) (lf 7600761199080276983824)))))) (node (node (node (node (node (lf 1204359) (lf 7600770206279531741200) (lf 1099009158747635762) (lf 1204359)) (node (lf 12416524455) (lf 8043618178033072422952) (lf 12416524455) (lf 12416524455)) (node (lf 61029271330887) (lf 1125988427864424474) (lf 61029271330887) (lf 61029271330887)) (node (lf 66528305913909) (lf 7748371179367729233934) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95118293049483) (lf 7600815246673852039192) (lf 95118293049483) (lf 95118293049483)) (node (lf 168228903354419) (lf 9150548930943806783542) (lf 168228903354419) (lf 168228903354419)) (node (lf 134705007206611) (lf 1157555960211685458) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445881521099197104318) (lf 945847186716147732) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47830836387863) (lf 9150512885654113337368) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 141296371138568) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675162) (lf 7305658325498614562824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 1071965570347876374) (lf 3490077) (lf 3490077))) (node (node (lf 52228882915351) (lf 9372026939125384740892) (lf 52228882915351) (lf 52228882915351)) (node (lf 14228750536) (lf 1157555955648282638) (lf 14228750536) (lf 14228750536)) (node (lf 958573) (lf 738667311950757900) (lf 958573) (lf 958573)) (node (lf 3490133) (lf 1071946878650040356) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 7600977371862391160848) (lf 1098989367538319434) (lf 1122313)) (node (lf 12483657866) (lf 9372026947921477763116) (lf 12483657866) (lf 12483657866)) (node (lf 8191291231262545068174) (lf 91270270042150) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982617780) (lf 78072573739022) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1216014783430656015) (lf 7527055291976643887128) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 134153036562613) (lf 8043735281518988918842) (lf 134153036562613) (lf 134153036562613)) (node (lf 999917878962176198) (lf 630578717978099720) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3252619) (lf 1098987168514752532) (lf 3252619) (lf 3252619))) (node (node (lf 972878685320454280) (lf 7379409283991684235292) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091067) (lf 1157559253780561928) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 891787500258377736) (lf 14832853149) (lf 14832853149)) (node (lf 3440941) (lf 7748371185964799000602) (lf 3440941) (lf 3440941))) (node (node (lf 270367) (lf 9150368773764572102686) (lf 270367) (lf 270367)) (node (lf 963883583378350214) (lf 141300532297748) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136355549855944) (lf 1071933684510507020) (lf 136355549855944) (lf 136355549855944)) (node (lf 3342703) (lf 9002956954059747770404) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110511187370119) (lf 6715317487938654404632) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567662002190) (lf 9298086850338686091310) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027448465) (lf 111061479538738) (lf 14027448465) (lf 14027448465)) (node (lf 69827243499579) (lf 9224443971639603740686) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7600842271574514024582) (lf 6863008534118911098904) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12752183462) (lf 9372081008709192351820) (lf 12752183462) (lf 12752183462)) (node (lf 16711885015) (lf 891787497707831304) (lf 16711885015) (lf 16711885015)) (node (lf 3195149) (lf 84665750994966) (lf 3195149) (lf 3195149))) (node (node (lf 102814874558603) (lf 7600842270470639566876) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341871) (lf 891801246301208588) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 639588120148426764) (lf 14967070927) (lf 14967070927)) (node (lf 3375425) (lf 1071941381091901466) (lf 3375425) (lf 3375425))) (node (node (lf 98967590600869) (lf 7527109338470707314718) (lf 98967590600869) (lf 98967590600869)) (node (lf 14564270217) (lf 17247387670) (lf 14564270217) (lf 14564270217)) (node (lf 1648386740367253582) (lf 9003083041655174840332) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3449251) (lf 9002902911963730853926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 7526983234382605828120) (lf 13624270987) (lf 13624270987)) (node (lf 7583703085) (lf 9372026952319524274228) (lf 7583703085) (lf 7583703085)) (node (lf 120410819158163) (lf 1157555959406379078) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792889672121417788) (lf 909811792090447892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7674638256168252833928) (lf 9297996766251510611992) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 9150666042126304673878) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357895706) (lf 693629112761401352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326231) (lf 891803990382395414) (lf 3326231) (lf 3326231))) (node (node (lf 51129237069845) (lf 9150422815860589019164) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 725164211931660302) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 945832893064855564) (lf 1827033) (lf 1827033)) (node (lf 3162443) (lf 1098962979259252762) (lf 3162443) (lf 3162443))) (node (node (lf 1035927981531660455) (lf 9371873817837565493278) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928551710733) (lf 747686059164614682) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144045712428351662) (lf 945833992576483342) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539325) (lf 945864778902454322) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1409359877) (lf 9297870661063897497616) (lf 8781560015069509140550) (lf 1409359877)) (node (lf 101716168319113) (lf 9298059825442386935848) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300559) (lf 891802896977936420) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852433461) (lf 9224110705267177717774) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552966797) (lf 8855193843688383250456) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579237) (lf 9298140897932261146678) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269854716114) (lf 141303216980076) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1056893) (lf 1125991174495322132) (lf 1056893) (lf 1056893))) (node (node (lf 1252047977422454807) (lf 8043744270026546003992) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124085) (lf 738678858701897736) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 8781397851398063046664) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 1098989367538040854) (lf 3309861) (lf 3309861))) (node (node (lf 34636696838159) (lf 6862945487022662680606) (lf 34636696838159) (lf 34636696838159)) (node (lf 1736908) (lf 10804707348) (lf 1736908) (lf 1736908)) (node (lf 1892551) (lf 747674507313201164) (lf 1892551) (lf 1892551)) (node (lf 3375457) (lf 7748524313849688014884) (lf 3375457) (lf 3375457)))) (node (node (node (lf 22541666164741) (lf 8043708236831480463376) (lf 1126015363751706706) (lf 22541666164741)) (node (lf 59927477723149) (lf 7600878309163263246382) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 909818394999078950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523538487) (lf 891790798793261070) (lf 8523538487) (lf 8523538487))) (node (node (lf 96216999387271) (lf 8043564126041450856472) (lf 96216999387271) (lf 96216999387271)) (node (lf 1499191) (lf 9371927876426256826426) (lf 1499191) (lf 1499191)) (node (lf 122060220809414) (lf 9002641686692668473352) (lf 122060220809414) (lf 122060220809414)) (node (lf 3318163) (lf 1071967769371164692) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 7895918118056491204636) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 88520081440780) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 9002920909869565952008) (lf 16980353229) (lf 16980353229)) (node (lf 3457327) (lf 9224110711864247484442) (lf 3457327) (lf 3457327))) (node (node (lf 1319071) (lf 6862999530218191224862) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 17247862804) (lf 1646665) (lf 1646665)) (node (lf 136355549610152) (lf 891789699281633292) (lf 136355549610152) (lf 136355549610152)) (node (lf 3457393) (lf 9003083054849314373668) (lf 3457393) (lf 3457393)))) (node (node (node (lf 110512261243017) (lf 7600761203478323494936) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 9371927869829187059758) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948553) (lf 17247862834) (lf 16174948553) (lf 16174948553)) (node (lf 1702429936633724986) (lf 3355623444) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 44531361898505) (lf 7822239225953552613400) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639543) (lf 9298122896727891165262) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 1098953083653881864) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 84669643309078) (lf 3408145) (lf 3408145))) (node (node (lf 120407194820755) (lf 9371756723147742019612) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 1157540562351046668) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 738667307118788620) (lf 17114587351) (lf 17114587351)) (node (lf 3506497) (lf 7748524308352129875994) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 8043618172535514284062) (lf 1368103) (lf 1368103)) (node (lf 1486237360290627659) (lf 141300800765974) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140203907735783) (lf 747675606019375118) (lf 140203907735783) (lf 140203907735783)) (node (lf 3187075) (lf 8781559997477323096102) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155085) (lf 8043492068447412797464) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 9371846809433940754486) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954121427) (lf 1157562556476244038) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1153060609606975676) (lf 747687700647411732) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 46731190542357) (lf 7896107267041817853976) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 9372081016405773746266) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 9002704737087451774984) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473689) (lf 1071947978161569814) (lf 3473689) (lf 3473689))) (node (node (lf 85837127537679366701088780) (lf 7600977378459460927516) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548473) (lf 747686058359308302) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 6125012663782550487052) (lf 1810649) (lf 1810649)) (node (lf 3293515) (lf 747687701452734500) (lf 3293515) (lf 3293515))) (node (node (lf 1384489) (lf 9150566932148176764958) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 891801247240732698) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194321) (lf 6125012664882062114830) (lf 16175194321) (lf 16175194321)) (node (lf 3473791) (lf 1126008766681628722) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 2483200005) (lf 8855220860888101011472) (lf 9224317901636362715206) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 8855220876281263800364) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 113813078204559) (lf 945846092506480676) (lf 113813078204559) (lf 113813078204559)) (node (lf 134706483601589) (lf 7748380186566983991310) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 918828892453707914) (lf 6420241640352802766872) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412501) (lf 9298276005921082507318) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839151175) (lf 1157559260625666158) (lf 5839151175) (lf 5839151175)) (node (lf 2105597) (lf 7248166932) (lf 2105597) (lf 2105597))) (node (node (lf 13745439023113) (lf 9372062965723380514840) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 891801246032773128) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 909801896485994504) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 134148204101654) (lf 3260711) (lf 3260711))) (node (node (lf 86441664369572614550765582) (lf 6862963501421172195358) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167328839) (lf 90170758299668) (lf 179226167328839) (lf 179226167328839)) (node (lf 15503777959) (lf 747674511205515276) (lf 15503777959) (lf 15503777959)) (node (lf 3490145) (lf 9224263839749136498724) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 8043744265628499492880) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686285) (lf 8043618181331607306286) (lf 11879686285) (lf 11879686285)) (node (lf 7583965261) (lf 141298385125414) (lf 7583965261) (lf 7583965261)) (node (lf 8121131097) (lf 9002920913168100835342) (lf 8121131097) (lf 8121131097))) (node (node (lf 113810124955783) (lf 6715425574329711493144) (lf 113810124955783) (lf 113810124955783)) (node (lf 3691405335) (lf 8043708269816829296716) (lf 3691405335) (lf 3691405335)) (node (lf 5973401625) (lf 7305550239107557474312) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 1071972167417741332) (lf 3449251) (lf 3449251))) (node (node (lf 1270064576834273307) (lf 9297870667660967264284) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341815) (lf 141296639590412) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 1098953083654602760) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 7748380193164053757978) (lf 3277107) (lf 3277107))) (node (node (lf 1351717) (lf 8855247890182446678046) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 141303619682324) (lf 14564270279) (lf 14564270279)) (node (lf 62129722466349) (lf 7748542315054057996300) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211639) (lf 909818389160411174) (lf 3211639) (lf 3211639)))) (node (node (node (lf 900812294652502150) (lf 9371648634557661675544) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12819226767) (lf 9372062977818008420398) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846528083) (lf 141304022384690) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144052860663316666) (lf 7247937556) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 82209907429036952849072140) (lf 9297978751853001097240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 9371927887421373104206) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 747672307484508168) (lf 1794139) (lf 1794139)) (node (lf 3522833) (lf 891802890870751254) (lf 3522833) (lf 3522833))) (node (node (lf 8043492070650799079562) (lf 9150404801462079504412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819226783) (lf 1098966829160628236) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 909804095509004300) (lf 17114587295) (lf 17114587295)) (node (lf 3227975) (lf 9224263834251578359834) (lf 3227975) (lf 3227975))) (node (node (lf 161631833538599) (lf 9371783745845017919518) (lf 161631833538599) (lf 161631833538599)) (node (lf 120410416455883) (lf 17247862806) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452495) (lf 945833992576466958) (lf 140203773452495) (lf 140203773452495)) (node (lf 3309947) (lf 9002956955159259398182) (lf 3309947) (lf 3309947)))) (node (node (node (lf 42333143965709) (lf 9371657641756916432920) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 8043708257722201391158) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954113170) (lf 1071967772794011722) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2089087) (lf 945846087204503572) (lf 2089087) (lf 2089087))) (node (node (lf 29139004465157) (lf 9298059816646293913624) (lf 29139004465157) (lf 29139004465157)) (node (lf 67624193450035) (lf 9372081032898448162936) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003676356811) (lf 7305649318299359805448) (lf 138003676356811) (lf 138003676356811)) (node (lf 3195163) (lf 111055640870934) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 8043708243428550230044) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 891801246435426318) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 7748326142271943819276) (lf 1777873) (lf 1777873)) (node (lf 3490125) (lf 747687705345048612) (lf 3490125) (lf 3490125))) (node (node (lf 31338833174537) (lf 9298239963929923944478) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832738445) (lf 945844442769276954) (lf 14832738445) (lf 14832738445)) (node (lf 16846315731) (lf 693632415188598798) (lf 16846315731) (lf 16846315731)) (node (lf 7895891089861657165840) (lf 1098989367538040882) (lf 7895891089861657165840) (lf 7895891089861657165840))))) (node (node (node (node (lf 11208351879) (lf 7527109330774125920272) (lf 9003083073541012045894) (lf 11208351879)) (node (lf 12550791307) (lf 7600977387255553949740) (lf 12550791307) (lf 12550791307)) (node (lf 131406606491847) (lf 1157555957124677668) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135043461982863572) (lf 9224119712466432475150) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 43432789811215) (lf 6641611576436974796824) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025317) (lf 8043699252721969889338) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839052823) (lf 5239505895649074839560) (lf 5839052823) (lf 5839052823)) (node (lf 3187075) (lf 909835981346619412) (lf 3187075) (lf 3187075))) (node (node (lf 101165808427144) (lf 6420178592157042720796) (lf 101165808427144) (lf 101165808427144)) (node (lf 8389107741) (lf 1157540562082611208) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 1098953083654127624) (lf 8389369885) (lf 8389369885)) (node (lf 3424553) (lf 6125057707475405668378) (lf 3424553) (lf 3424553))) (node (node (lf 999903581619609754) (lf 7379481342685233922078) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 127007083520135) (lf 141298384551956) (lf 127007083520135) (lf 127007083520135)) (node (lf 16712081609) (lf 891789696731332620) (lf 16712081609) (lf 16712081609)) (node (lf 3244399) (lf 9002920925262728740900) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9740205152083657170948) (lf 5829873772398985314328) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 846773498580074636) (lf 9371864819434403758126) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 1125991177113255974) (lf 7583965201) (lf 7583965201)) (node (lf 2056315) (lf 1071934784022609934) (lf 2056315) (lf 2056315))) (node (node (lf 7600770206283894702214) (lf 8043591147639215128600) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 104465954168998) (lf 9371927886321861476428) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973286937) (lf 693629111150739464) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 137447141638164) (lf 3383707) (lf 3383707))) (node (node (lf 102815008792731) (lf 8043537106642709839900) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 747686058225090572) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 6051171644292049518604) (lf 8523604047) (lf 8523604047)) (node (lf 3424565) (lf 891797393312727066) (lf 3424565) (lf 3424565))) (node (node (lf 3557072901) (lf 8855256897381701435422) (lf 3557072901) (lf 3557072901)) (node (lf 14564270279) (lf 141298250317846) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574799) (lf 9002956940865608237068) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342711) (lf 7453376409769309945894) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1155211) (lf 6641539518842936737816) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715618958) (lf 8043618184630142189620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 185823505596499) (lf 1157540566243360838) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727732084845) (lf 738675003700232212) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 114908697059469) (lf 7600896311467144855576) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639145) (lf 9372062995410194464846) (lf 12416639145) (lf 12416639145)) (node (lf 50033349713947) (lf 945830694041600008) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326229) (lf 1071946878649925654) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539877081226) (lf 7600896313666168111132) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 499761) (lf 88520215658510) (lf 499761) (lf 499761)) (node (lf 1056857) (lf 693631310174011404) (lf 1056857) (lf 1056857)) (node (lf 3424585) (lf 945840591391571994) (lf 3424585) (lf 3424585))) (node (node (lf 127004935774343) (lf 8043708244528061857822) (lf 127004935774343) (lf 127004935774343)) (node (lf 113263389532298) (lf 141303619682326) (lf 113263389532298) (lf 113263389532298)) (node (lf 1144046262788341966) (lf 738668406630432782) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3416479) (lf 1125991174495895590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9887797112474236461060) (lf 6715371531134182948888) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686377) (lf 9371873831031705026614) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 1157559258209747018) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735135) (lf 1125990074983677972) (lf 8523735135) (lf 8523735135))) (node (node (lf 10182836931263069331460) (lf 9371864807339775852568) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11585104751533025091610) (lf 1157502079175065608) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407855771) (lf 8781388844198808289288) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375389) (lf 134148203626518) (lf 3375389) (lf 3375389))) (node (node (lf 990895282853224588) (lf 8855419025868775440412) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105521) (lf 945844441963970574) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 738667308058443788) (lf 1712289) (lf 1712289)) (node (lf 3293523) (lf 891802890870865956) (lf 3293523) (lf 3293523))) (node (node (lf 101716168335525) (lf 7379508369780556333096) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028331806791) (lf 1071945232335880218) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867093) (lf 6125057700878335901710) (lf 68727597867093) (lf 68727597867093)) (node (lf 8043483056850111528976) (lf 1126015363751493682) (lf 8043483056850111528976) (lf 8043483056850111528976)))))) (node (node (node (node (node (lf 1204363) (lf 7895918111459421437968) (lf 1126030756914511922) (lf 1204363)) (node (lf 11342766217) (lf 7822320299542938452008) (lf 11342766217) (lf 11342766217)) (node (lf 61028197523471) (lf 1157562553523453978) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389566549) (lf 738668411462385678) (lf 8389566549) (lf 8389566549))) (node (node (lf 112710479093899) (lf 7822176175558769311768) (lf 112710479093899) (lf 112710479093899)) (node (lf 168229171789875) (lf 9298122883533751631926) (lf 168229171789875) (lf 168229171789875)) (node (lf 16443416787) (lf 1157559258746617938) (lf 16443416787) (lf 16443416787)) (node (lf 1153061708313116862) (lf 91266713174036) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 47832447000599) (lf 9298086838244058185752) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856923) (lf 88519813021704) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029609626) (lf 7453232278088559411208) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359007) (lf 1098987168514752534) (lf 3359007) (lf 3359007))) (node (node (lf 34636696870927) (lf 9372080982320913285148) (lf 34636696870927) (lf 34636696870927)) (node (lf 14228750536) (lf 1098966829294845966) (lf 14228750536) (lf 14228750536)) (node (lf 892965) (lf 8781388846397831544844) (lf 892965) (lf 892965)) (node (lf 3359067) (lf 1098968476816916516) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13745036271621) (lf 8043699229632225706000) (lf 1126010965705195594) (lf 13745036271621)) (node (lf 12483674250) (lf 9298276000423524368428) (lf 12483674250) (lf 12483674250)) (node (lf 8781587041621250719886) (lf 141298384650278) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523817047) (lf 1071934784022134798) (lf 8523817047) (lf 8523817047))) (node (node (lf 1216014783430770703) (lf 7600842268271616311320) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134152768102564) (lf 8855419042361449857082) (lf 134152768102564) (lf 134152768102564)) (node (lf 122060287959250) (lf 7305541231908302716936) (lf 122060287959250) (lf 122060287959250)) (node (lf 3260675) (lf 1126008766681628692) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 7526983236581629083676) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1125988426656464904) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 7748542312855034740744) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 738675008532152346) (lf 3457325) (lf 3457325))) (node (node (lf 270365) (lf 9297942726354516951070) (lf 270365) (lf 270365)) (node (lf 1035941177416278150) (lf 111061479538708) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355549855912) (lf 1098955282677383180) (lf 136355549855912) (lf 136355549855912)) (node (lf 3375473) (lf 9224317882944665042980) (lf 3375473) (lf 3375473)))) (node (node (node (lf 110512261111943) (lf 6862891440528599253016) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702695) (lf 9371873826633658515502) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 141300800766002) (lf 14027432137) (lf 14027432137)) (node (lf 1702429936701104218) (lf 9224470993237368012814) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1187857) (lf 7379517368183718068248) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 8043744299713359953998) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 909801896485748744) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 891797393312530454) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603019) (lf 8043564128240474112028) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341855) (lf 1157533965281181708) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 9002650696090946486284) (lf 17114587355) (lf 17114587355)) (node (lf 3408193) (lf 1098962979258777626) (lf 3408193) (lf 3408193))) (node (node (lf 11544101029) (lf 7600896314765679738910) (lf 11544101029) (lf 11544101029)) (node (lf 1646729) (lf 108862456250390) (lf 1646729) (lf 1646729)) (node (lf 1648386740367253550) (lf 9224470992137856385036) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3473785) (lf 9224263840848648126502) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1269899) (lf 7600770210677578252312) (lf 1269899) (lf 1269899)) (node (lf 3288670225) (lf 9372080995515052818484) (lf 3288670225) (lf 3288670225)) (node (lf 133604958691475) (lf 1098987171535028294) (lf 133604958691475) (lf 133604958691475)) (node (lf 114852675792886373586534460) (lf 84669643309076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161240211) (lf 9371783742546483036184) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 9372026971011221946454) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439179) (lf 7305604282303086018568) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375385) (lf 909818389160312854) (lf 3375385) (lf 3375385))) (node (node (lf 33537051025421) (lf 9297996768450533867548) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 1157509776159227918) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 76973061881868) (lf 1827025) (lf 1827025)) (node (lf 3195211) (lf 1125984577426128922) (lf 3195211) (lf 3195211))) (node (node (lf 1035923583082487942) (lf 8043735266125826129950) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249052440094493458444) (lf 1157516374034399258) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974385) (lf 78072573509646) (lf 1974385) (lf 1974385)) (node (lf 3359103) (lf 108858899480626) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 2483101701) (lf 7527055287578597376016) (lf 9002920943954426413126) (lf 2483101701)) (node (lf 12416524453) (lf 9371864816135868874792) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 909817289648668705) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641320661) (lf 747675606824828942) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 774704907479523466) (lf 9150341748868272947224) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538661834789) (lf 9371927874227233570870) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 141303619682412) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 108856349179924) (lf 1056889) (lf 1056889))) (node (node (lf 1252047979033067543) (lf 9150548914451132366872) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124061) (lf 747686057956655112) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 9002758780282980319240) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 115455969345558) (lf 3162407) (lf 3162407))) (node (node (lf 52228882882575) (lf 7379454321087469649950) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 17247158292) (lf 1630279) (lf 1630279)) (node (lf 1892519) (lf 7305658327697637818380) (lf 1892519) (lf 1892519)) (node (lf 3408225) (lf 891802893421166628) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852209157) (lf 8855364976076177129488) (lf 9003083080138081812562) (lf 40133852209157)) (node (lf 11068316686594672459788) (lf 7896026214343152943150) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465229) (lf 1157536166049300518) (lf 5436465229) (lf 5436465229)) (node (lf 205616728162358) (lf 9002902898769591320590) (lf 205616728162358) (lf 205616728162358))) (node (node (lf 113809185431687) (lf 9150368770466037219352) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339772796951) (lf 9372026955618059157562) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 639585915219591176) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 1098989367538040852) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 8043492070646436053020) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 76974471151628) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 945830695786921992) (lf 14832738461) (lf 14832738461)) (node (lf 3162419) (lf 747682203894595610) (lf 3162419) (lf 3162419))) (node (node (lf 1319069) (lf 7600869293167915466782) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095304) (lf 130852689133588) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8389533805) (lf 8781541968785162420236) (lf 8389533805) (lf 8389533805)) (node (lf 3482023) (lf 9224443983734231646244) (lf 3482023) (lf 3482023)))) (node (node (node (lf 756688309946753158) (lf 7895909108658213191704) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12819226791) (lf 9298239972726016966702) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 141303216980018) (lf 16174948497) (lf 16174948497)) (node (lf 138005018534075) (lf 108856348950548) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 44531361882121) (lf 7896026202248525037592) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 9371909873022863589454) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 1125974681820758024) (lf 16711885001) (lf 16711885001)) (node (lf 3440913) (lf 1098962979258581014) (lf 3440913) (lf 3440913))) (node (node (lf 102815008776331) (lf 6863008536317934354460) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325179) (lf 88520082161676) (lf 17114325179) (lf 17114325179)) (node (lf 14967038111) (lf 747674506507747340) (lf 14967038111) (lf 14967038111)) (node (lf 3522881) (lf 891797395863027738) (lf 3522881) (lf 3522881))) (node (node (lf 1324087980348211239) (lf 8855274911780210950174) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 181424653697099) (lf 115459526115350) (lf 181424653697099) (lf 181424653697099)) (node (lf 140203907735759) (lf 78068681179150) (lf 140203907735759) (lf 140203907735759)) (node (lf 3219847) (lf 9002920926362240368678) (lf 3219847) (lf 3219847)))) (node (node (node (lf 15944059559941) (lf 8855148807692109463576) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879702697) (lf 7896125297933001785398) (lf 11879702697) (lf 11879702697)) (node (lf 981902380739747986) (lf 945866983227408458) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9445872513900345000124) (lf 90163309215764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29138736029701) (lf 8043681219631762702360) (lf 29138736029701) (lf 29138736029701)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 9224065665972369047560) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 1098969576328445974) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 8043699236229295472668) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548465) (lf 1157516373229092878) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 693631311784656908) (lf 1810641) (lf 1810641)) (node (lf 3342667) (lf 7305658340891777351716) (lf 3342667) (lf 3342667))) (node (node (lf 26940786663461) (lf 9298140884738121613342) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738507) (lf 1157533966220705818) (lf 14832738507) (lf 14832738507)) (node (lf 1153054011731607728) (lf 693632411296284686) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3506559) (lf 945866977925742642) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 9597689991) (lf 9371729694952907980816) (lf 1071965570348187718) (lf 9597689991)) (node (lf 12550791341) (lf 9297942734051098345516) (lf 12550791341) (lf 12550791341)) (node (lf 131406606491851) (lf 141298250907684) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104933028053) (lf 747675610717143054) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 918828892453732493) (lf 7379472332187444281368) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987297813) (lf 9372062982216054931510) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 1157562559160598638) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105593) (lf 130849266090004) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107210772) (lf 9372080980121890029592) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 1157533965012746248) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 945830694041829384) (lf 8389369941) (lf 8389369941)) (node (lf 3309863) (lf 137447141638166) (lf 3309863) (lf 3309863))) (node (node (lf 122608365592731) (lf 8043555122140730982430) (lf 122608365592731) (lf 122608365592731)) (node (lf 118211393167559) (lf 90168610816020) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175128777) (lf 8781397853597086302220) (lf 16175128777) (lf 16175128777)) (node (lf 3514795) (lf 7748542328248197529636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 9372026932528314974224) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992677) (lf 9297996778346138517550) (lf 12684992677) (lf 12684992677)) (node (lf 5436448785) (lf 1071947981584711718) (lf 5436448785) (lf 5436448785)) (node (lf 8121131065) (lf 9224281842053018107918) (lf 8121131065) (lf 8121131065))) (node (node (lf 113811198697607) (lf 7379508360984463310872) (lf 113811198697607) (lf 113811198697607)) (node (lf 4228309015) (lf 8855365009061525962828) (lf 4228309015) (lf 4228309015)) (node (lf 8120901717) (lf 7453124191697502322696) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 1098993765584617492) (lf 3482023) (lf 3482023))) (node (node (lf 1270064576834289691) (lf 9371657643955939688476) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341807) (lf 725164211797442572) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 1125974681821478920) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 747682207786909722) (lf 3309875) (lf 3309875))) (node (node (lf 29139809902597) (lf 7600878300367170224158) (lf 29139809902597) (lf 29139809902597)) (node (lf 1646791) (lf 137449758998548) (lf 1646791) (lf 1646791)) (node (lf 8389500973) (lf 909804097791148044) (lf 8389500973) (lf 8389500973)) (node (lf 3252619) (lf 945847186716246054) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294652559497) (lf 6198817661073102192664) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16040583343) (lf 9372080992216517935150) (lf 16040583343) (lf 16040583343)) (node (lf 1522266157846528083) (lf 909835987185123398) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135045111048782010) (lf 130849265860628) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 82209907429036952849072136) (lf 9371765728147973521432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 9298239990318203011150) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905995) (lf 74770146312200) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178773) (lf 909817289648668694) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539944263826) (lf 9371765730346996776988) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325167) (lf 1157559254048997388) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 945832893064839180) (lf 778321) (lf 778321)) (node (lf 3260743) (lf 7748542322750639390746) (lf 3260743) (lf 3260743))) (node (node (lf 100617059377319) (lf 8043681222930297585694) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 130852689133590) (lf 120410416439435) (lf 120410416439435)) (node (lf 140203773452463) (lf 78072573493262) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342715) (lf 9224317884044176670758) (lf 3342715) (lf 3342715)))) (node (node (node (lf 42334217707533) (lf 6346436649659320827928) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 8855364996966898057270) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1157555959674814538) (lf 1744981) (lf 1744981)) (node (lf 8523833455) (lf 90167201529876) (lf 8523833455) (lf 8523833455))) (node (node (lf 46731190509573) (lf 9371846792941266337816) (lf 46731190509573) (lf 46731190509573)) (node (lf 67623924949019) (lf 88520216551438) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245001371) (lf 7453223270889304653832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 115454224252950) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 8043744272225569259548) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515681) (lf 1157533965415399438) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 693631315676971020) (lf 2105561) (lf 2105561)) (node (lf 3195219) (lf 8781397866791225835556) (lf 3195219) (lf 3195219))) (node (node (lf 10920724719606218145800) (lf 9372026940224896368670) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 990906280989769868) (lf 1157540563290570778) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 137455330025682) (lf 8781343811501069385742) (lf 137455330025682) (lf 137455330025682)) (node (lf 5829873768000938803216) (lf 1126010965704917042) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 13355835527) (lf 7600896307069098344464) (lf 9224444002425929318470) (lf 13355835527)) (node (lf 102266259734666) (lf 9371864818334892130348) (lf 102266259734666) (lf 102266259734666)) (node (lf 131405532684431) (lf 1157559255659610148) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461982863540) (lf 891790796242960398) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 43433863553039) (lf 6715398552731947221016) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859460773) (lf 7896134307331279798330) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 630578716099051528) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 945864778902454292) (lf 3195139) (lf 3195139))) (node (node (lf 118757994471560) (lf 6641539521041959993372) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685107381) (lf 141296371859464) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1125974681821003784) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 738675004639838234) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627843104910) (lf 7600842271570151194654) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127008023109831) (lf 10804936724) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081577) (lf 909804095509250060) (lf 16712081577) (lf 16712081577)) (node (lf 3260783) (lf 9224281854147646013476) (lf 3260783) (lf 3260783)))) (node (node (node (lf 92918464454791) (lf 6198808653873847435288) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 7896134300734210031662) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 1157562554328760358) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979483) (lf 1098956382189486094) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7600842263877932630150) (lf 9150395792063801491480) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12752191671) (lf 9372026965513663807564) (lf 12752191671) (lf 12752191671)) (node (lf 8120901657) (lf 738665108095533064) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 1099009158747635732) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 8043555121041219354652) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 1157516373094875148) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 6124958620587021942796) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 909811792090644506) (lf 3359035) (lf 3359035))) (node (node (lf 10773132750418941878276) (lf 9150404802561591132190) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13490512009) (lf 91270269943830) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574767) (lf 9224317869750525509644) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375481) (lf 7748524314949199642662) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13624254603) (lf 6715326495137909162008) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 9371864822732938641460) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 108862456561734) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329366109) (lf 747682203089190932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 97316511015049) (lf 7896044216647034552344) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639129) (lf 9372081009808703979598) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694811) (lf 74774038626312) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211543) (lf 1098968476816801814) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 7822257242551085383708) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 141296773791758) (lf 466993) (lf 466993)) (node (lf 729121) (lf 738667307118805004) (lf 729121) (lf 729121)) (node (lf 3457353) (lf 8781596019677272358938) (lf 3457353) (lf 3457353))) (node (node (lf 100617059360903) (lf 8855364983772758523934) (lf 100617059360903) (lf 100617059360903)) (node (lf 119860459298954) (lf 137449758998550) (lf 119860459298954) (lf 119860459298954)) (node (lf 1144046262788341934) (lf 747675606019391502) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3441021) (lf 9003083055948826001446) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9887797121270329483268) (lf 6862945483724127797272) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686353) (lf 9371900852629469298742) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230484) (lf 1157562556744679498) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 115457138711704186097745982) (lf 91262820859924) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10182981059645284720644) (lf 7822347312344609701912) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107355) (lf 725157614459142152) (lf 12685107355) (lf 12685107355)) (node (lf 138003407790235) (lf 9002749773083725561864) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391773) (lf 137447141163030) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 9150566931048665137180) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 1157540562485264398) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 7305649320498383061004) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342675) (lf 909817289648783396) (lf 3342675) (lf 3342675))) (node (node (lf 92919941079177) (lf 7379517376979811090472) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 1157555956453589018) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 738668407570071566) (lf 68727597867061) (lf 68727597867061)) (node (lf 6641539514444890226704) (lf 130849266565170) (lf 6641539514444890226704) (lf 6641539514444890226704)))))))
set_option maxRecDepth 524288 in
private def p34437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c641ca8a7d8d621d6a513c75307291cd63e786c880ef01dc34c869314fa289c03b86990d2a1a4c39a86550ca20bbc2c085df047e0acc64ad07b14a531c634c86970b4a169c1d681ed07220744625c7590f161c5a39ac3f9144e07341b58379057a01dc26a8c4b09f20f5c2098c710e69321e2c585a498fb11dc1c64c718d321a5c34a8693056631c4350873105120bbc32985810bbe08fc0ea87170d5a1d6481e839098e31a6434b87110ea6074c1c881ed075a16b239ac0770d321a5c62e82b30e6a294c39886a10b16169c3888b568e6b1a5434982ef0ca617c41138c69047e1cd40ea86a90e29312e03b85710ad22a442814c478ea61a843b383d2944f01dc5138beb8be22a2a5d0c6f307292a462fa8a8b8b16160a53ec58b0bb928ce24a89bf872a255622e86f38ea61a763e787768c031edc3b440778d2a1a4c03b86550ca216042f885f5207e0bbc300877d0d5a1cdc34e858514a6313234eca5318a11806300869d0566314234ec2b30de51806177869d06d607341bc82bd12aa11644df86010de526fe63e8c8e8c030a2439886a10f6a1804317495586e607342b8837f146601ac1ef83e107e205ec4df8955208a300a4dfc6970d262a2c3138a8e92ab1a6434b837d06d6114c53e8627152225542df812b146226fc05c825c94fb1a4c2bb8571091a29fa519c6990d2a1a4c5d090570c4e2a3c5498a7d153217045198217143216cc63884dd17f52e86247857b0ad2108c214801f16851a760e6836b06f20af46278c85192a0acc14487310e6e1a8435687b50efa1a7424c8bd896870edc1d4469d990a1a6434b86950aee15a431784590bfa2a1c2d283b7094501de03b869d0b0617c45134aef87e20e32560cc1d0b0e323234ec0770d3a289e62886f38b0a313234ec5710ad21a74281807709aa160434a86970c3e0a2c30e84770d26194c1b9806b17d6312c177837917420a84513823f044608e45a18161002204d408086f30daf1f3436b4a278b021a5434b861d08ee116c3bd86a90d4e1ddc3508711206a0744141c1ed038d01de34e84d50d2a1a4c62385810ca60bbc03b8a271582321c159828295b7058409a42838b021a5434b861f05160a0c39886a10e221d4c56d4a778b8616fc53b4adb839a0de41b582bd20b12b062c086970d2a2b0422e845b08ee187424a858d18d12b063be86ad0e6e294e1598288944f1a5c34a8c85192a187430f84770516182203bc2ef09aa41f403b858d18ca20e6159849512a11826143894d08b5181e3c5877c80ef15c42b4850305de41f426a80770e6e1ab43be845b08ee1a6434b86950d2618043038aef15ea16f456d80b187aa0e3203bc36b05de15c42b48503039a1a6434b86950d260df414390790c12180c5778af50b7e16f45298adb042e097405883d5144e20e456080770b6a2d448358c16a1031e843bd507d990a07341bc836b057a0acc14487310d421c443a990598d321a5c349858d18ba074c0ea81ed0b5a0eb41c885c10b862a4a623c69d0b0617c4623903ea0af1a6434b8693152e2a442de8a78a0930edc2d24c478566311c64781cd06d60de415e8c7d8d321a5c34a85770ad216941db84a318d2125454185af150d311e15981cd06d60de415e84d50d321a5c39a86a90e2a41225abc1ed03a51cd634b86950e6a1dec142908108b5254622e8289129b1df43c58736928309040ea47658f9e1cc234ec5f509f225046268beb09aa1a744a690530b0a314234ecc470d2e1a545a183e507a21d9434e86d70b0a314430e861f08ee0a2c5d0894b82c2004408049418bea13e434a86930ca6416426a9057128241f42fa84f90d2a1a4c3299059039a135482b8941129625341bc836b057a15c42bd83f706e60dfc0bd8585180631f45ab8bb507ca05844a850818c0a182c54a507f83a61c443508731051141f6158907c942f0ac450b507d8b0a2f7283dc1d5209b40ec3984a17942e0a0a60fc285142f1cc4350871103a5253634b869506f20dcc11c81cb142e0a924a5d0530b0a161c60f4941928231c2385c7cd0e15250617786990d2615c41bf837906e641341f18bfb20f641ac0bd8b51071a121c6478bad054a058414a81cb1296253410b85bf128141ae2b8837f06e6017411c906aa0f7305c8298589191d414e34b869506f20dcc150861ea09b1a5c34a83d10ed21a943518733209a414c647861f05160a1a829c6970d2a0a1c3018609158141360e6857b0ae20dfc1be837306d605e41fb8bad00ba4134111808f04ba036c8298b1ea09b08e48268c16a0f30a4c14346c38f9a1b0a82bcc8d0d2e1a5482b50778f421cd283ac3d120e700043b490718f6e1a8a837c04101c541b606d801700b202fa835c179012929563168a54a0d318ac56e506780b24182832c3ff149f418c1e94a158d321a545278a14a0c71e2c3b65061803e002282fc3ff20bb0f4c82dc395208e1d9a82cc6970d2a285a82bc585142e325282ac5851929293e34c86950b6a16e45274a17890e187250aca170b622852829c00d0001414602c904f802e0022826c0150001412e02c8008a093074c0f685a6a08f1f3c3a950458b0a2fea821cbff18ee137464250418b0a3182515c6970d2a28ac52185ff148940fe6438585190540f61d685a4a0771f3c388503987fe0e5281bc6990d26094c2ef503584722e845a180110001) (ReplayFast.packedGroup 6 0x1a8436f810d02f2440628685250a5621b4434847b8a6a11ea87fc38301250a6619a8298a1b70ddc01290daa1cf1a3c14d873b0d661d1c15b8360833308d40c08127004e00948668199107a06bc873836302f243f629590fb8a5e0e3287cc5a10bbd43de0d7852f011a05ea23dc4b108a6158423d90f58f1e43ce3ee87808f2b1ae43ca8560a1e30d2c430833306a20d5c42f887521df1a2c14c50e78302009c012800f001603340658029024e08d48668199107a06bc42b90e7065205e4295852f0a622cec432887310b20c6c39450ed8732008a392c6950d2e1a64439887110de145c18d85fd096e16cc23f82310f061f143924b3b967602341c650e7804a003c005800d035603340658029004e00ac0938181046a43340cc886310ae20f442e90e721de0c2c196833110b221cc3948865070621a430581cb21da39ea877c1af02f20e04297853104ea21944398859062e1ca2876c5a30c491dd625784c3099e1324435887110d2181428b83f48e53146c2dc823107d21ca43cb8774a1d71d14874c7e90fcd439e006800f0d121a4c34a869710ea21cc43883170bfe0b4c14d873b0d661d1c1b0833b068204c408586f521cb1f3c36f50e38d121a4c34a869710ea21cc438834521c30c5c16990dd8bfe1c0a0ccc025004e049c11a90cd013206b40cc819b06aa0d8c2b1855302f21c9a86cc8a3013e23a2860c6290c5a243a24dcfa709ba3e7a14cc30d05920a041b0849b053142b63ee873aa13b22cc04f8908a11f227c04f88ca931308041db90ac9207227404f88b88e4f210404f884c8e070a6c1b0849b8e761f743a343f58d1e11fc3c086b30f1e126c2b042358302049c0138029019606ac04c800d0016003c11a863d07ea0b1c1b2836d21961c0c42b82e305ba217442f8c210612430a381c36d06ca0ba44c4830913190fd68478181004e00a4006800b001e009448190cd10ae0fd486c46f78ef214a63db86f687eb00940138903030200ac007800b001a00a411a90cd01960fd41b185290542031c0d581811206433442b886302be070404b885907060c64434851902e6156e38186b70e4e08ba294c00f001600340d580cb004e00a442b802b10c60dac1b183330c7a217418a85a310e20b4c84e855b053621cc2fc86050cde14a4434508985a642521fac025004e240c0af80270052215c31e80c7001a003c84283f5047642221facb9517320e0413a827d012e216443783f51cee19c48604235a11e0604093802b004e00a404c800d0016003c012823521c20d9486590dd10ae35340fe8d4ea1c308d48478181004e00a4006800b001e009448190cd10ae43666a690d58402353a860c5b310e542fe2d188709847072c6a64b3b84ea0c9c0e08b3b16720e0211ac15f0302049c01580270052032c0d580c701320034005800f004a4364003808f012208d4163836506da0de486590dd10ae0b8c16e885d10be0c5461090c3042e216c19e909d0ab621cc14d85f92181308618a90d4846b031c0af8007011e001404c8903046a0d9c1b4811d10ae08e410a824f0b1e07ac1a48226846b049c11a823b047242fc10a858f1842160c2fa80e8984330846118380a1bf06c4857857707011cf62d1861c8e0305cc14d87010f8a1cf286cc15f0302049c01580270052032c0638099001a002c007802500ba023c11c90d906ca432c86e885705ba217c15a8e6ea1bb0ddc86dc2e9218d43660af80c700ba023c11c823b046a024409381ab0132240c86d833306d20dac08e885710c6002410a85a303b60774438885f059a427486c8872a1b742fc10a858f219a218c00485a303b60764438885f133a0b3419e909d10e61a5486cc52d218219c4864c5f10b05240e0938099035a066409390c9025a240a86bc1c1064e0a8a4c4c30f058e0b9417482df1312262c86ac281066a434e2ad8298a1a30c9c867c275070143360d8811c92070da404c819b06aa15942a48553215e22b404f8902a19706b40cc50c986d202640cd834d06aa15942a990af1143237404f88a0a18f263c862c4d1023d430e4c682e910c11c1638283610d721d32860c52d0ce5283644890b1141942fe85f81990702215c2bb90aea17f06b40d88856a17b3eec85dc5851f7142e62c78582933b2674858885a9f633ec42c28faa8d3b1a7436f50b787c60f4285ac5851f3142ce2c981e4a16306c42688122a15f06c409146c98d921f3c3b350ad80460022855c69d0e2142a61e890a78c021de2852c78b0fa9428e2c28da2a143124c3aa509fa0761d9a4aac49712aa0e4a84ec31d2129426e053871309271edc3654491892612442b0509987221d4c3508767079d425e3f4873ea12b1a3428e836102e61d1c3ee86fea1271a442f4909186c21eb43d7874aa11f060401380290dc1423602e80908d5304dc37c86a90ed60f4a370c2b90dc1422e3bc87d18f6e1f42844c05d011d421e1db83a2a10b017411c808e8dc3042c37086a90e2a074a841c05f07e202422adc73b0e7a1acc35a87470e020d842ad8172839f073c085907d8e2a41ee3d086e095af1a6434a869315be16fc56b50798ad20dfc1b5814d033928f634c86950d26295c52885b11479312e6258390a0d71e2c3ac46b18e321174358877e8e1f1c2c38750598022411656d800120e21bda81fc17f026d1aae00086ad0d5540f63588718a06b)) (q (ReplayFast.packedGroup 6 0x308c596827507020c840ab86e10e0b15140cd86fd8a3e14841c646e19a9a210c10082ba8967031c0a98765064209d425986a197322e541c04533888e23942a284e387aa1092259c099131112461ab834b06a230821cec8670136229a1c3c74706c10d061ab834b06a2442461041cf8562073c04e88ca86670424465416b866606ac3938903062a05ac37f86b30e8e0d84169909485f70664006800b001e053a0cdc441122a15fa0b6c85f0136227a0a7c0c71cba42146a5413f804a433209dc46f08e217d42834139833200ac01380290196033404c800d0016003c01281ad0d4204fc1b290cb0342153c2a98555029e04f409c813b02da224c444819b059b0b84313888e83bb43ac1b0419b91262224316887c82db0dd41b281ab01320b8c16e82eb184222fc0b6800903b2008c12e839d0b4217720b6c1ab1206423c14c88a0829f02640d68365034215542a785490ac614cc1bc836d0356053c41f889311162224345851308f605b444386fd0dfe1af435987870f1e158424884b309c6223c31e863f221a22420a7c099035a0d940d085550aa6153c2a490cb058e06ac06382e305ba0bac45f814f05ba0bac45f82e30336052c0ee90c1119e0abe31388d283bb230c473829911ad066e03382e302b6085c3b2414f835642743938903211e0c541a0870521a504fe35081ad0056009c0148099004a053c1a98355055e04fc4408879013e22142a98441033604e409d88e5001210ac8598022827f0abc0a7835906aa0d4c1a6836b06661a840d6802b004e032c06681ab0132003401282cd0aa6066c09c813b027e077447b88d91146231c477868b0c8a0bec1c3857f0dc21cfe31488f28dc3132c26288eb08f623b21c3c5390d16110c47885bf0cfe1f9c35e87a70bd10bee295852f070d077622088e50856002487681dd21f10b3601386a1029e0d541a983590056436484e908f0b4618a484442af829e0d641aa8353069a0dac19986a1035a066401580270052032c0d5800d00161b84440883f112621fc43e88790d160c3c04f816b110a1bf437f855308821af4359873f0e8e0d8416682af111e0bec26786450c8215fc445852311211b860a783630d4206b40bf81990056009c0658099001a002c47190cf0aa61b840cd50cf86b20d541a9834d0666433a884c84911ee2364463868b061e05ac37e86ff0d7a1acc39f874706c20b3415788f305f618f4322864111de23d430c85230cdd434615a88ce8dc3009c01480c7001a002c15081c1040221143708d4ea19f06ac84790d9213a2284393868b061e05ac37f86b30e8e0d8416690958b464226482809f115d238e0a7835906aa0d4c1a686a10056009c06581ab01320034005800f108630842a988e29843442447b4915876a1092472c3990011238e220859b0b420edc462c5df085522561db8424908706ac84788a10e4e240c37ac2c91841053e35081ad0056009c01480cb019a06ac0638099001a002c0078025219606842b185690a92153c2a98555029e04e409d813d0dea0ca41c088431102224c4458889110a1a2c23d809f110e21e413690ff02f9210e19483810652082c15046f583561bd443d8893110a21fc004868b013e0a6443c887d03be0aea37ac84303561bd486c910722091bd60d580990dea09bc48188a10532423c15d81db00111bd61c08175131235320a7c099035a06842aa854f0a9215a42b185330d4206640138029019a06ac006800b029e1bd441f889311162224345851308f605b444386fd0dfe1af435987870f1e158424884b309c6223c31e86450c7e186c43f8891063e19ba421c68b117e168c47b46f5801e002c00680cb004e0664350814f1086026486581ad034215a42a985490ace15942b190d103561bd4868838100ce031c422815b01ce353414f848d071a0f841fb470583564274393908f02d60d041578704908b016c0474843813206b40d085530ad206ac18f838104ea1bd613787270dea156e18c855b02d51bd644a809f1131053e04c81ad034215542a785490a661a840cc802b004e00a406580cd03560034005800f221622fc0a7887b107e223c4458889062a1bd20a7c0270d4202640d681a10aaa003c005800d019a032c014802b0332442c45f854f0a9215a429990cb0356031c0a7910f000e211442148bf8d161a3c48a4845a20e089a421c8bd219e0c2c421832f117e0a6446b88d3108a235419d9088917f211c47188c511ce23941698341212922f60038764908722f442188bb117e1bd6289816b09661bd2888c6bb0f31443e007800b001a031c04c90cb035a06842b4814f0a92019c0ad510b813206b40d085550a9e15242b485630a6606ac885887b107e224c4458889062a05ac34585130dfa1bfc23d86bd0d66221c3c3878f0922138c31e86450c7e21fc4488325221b185c337510b813206b40d085550aa615a486581ab018e053c2d190d911ee441c884c68b2209441e0eb82baa20b231c45b829911b1053e0d6814f0eca09d419083808ecb023c61146a1835a026401286a106ca06842b2811e8dbf1d9436f51038d6a1f0a86dc16d0deb158437f87dd0f1d1a860d6811c88f7143c23d42358e0a05aa0ccc02b004e00a406580cd03560264006800f024e060411a819906ca0db41bb90cb21b620f442b82e305ba0bac42e885f10e21a3c14c81310dea) (ReplayFast.packedGroup 6 0x12bc2bb84c3099e13242ad8333027e09bc0d78705119e243c48582c90d1e181414c90e711be0c2c1a0470584de06bc08488d3119a1a3c3b2860508f60e041fa88d10a2a227c4644333920204fc19946f584de1c1437a85a302b204fc0d78841119e243c347829911be0c8c1a583810d2618a448848418212234c3b288410d2620fa420c1af07020d5c41fc62711ad1dd629288428ecb0b4c347830b06620d8446a87470bfe1acc39d829a8deb09bc0d7813f11960b243b285a3120a1a3c14c88dd06460e0434a86f5120d1d961ab834b121243bc46e4705917205642adc8bb021204fc45a4533813606bc0d580990966227429984af0aca15b42bb84c3099e132445588af11521a3c302847b07ea22b428a819b114914ce220809b031a06ac2d188af0d1e0b4c0ac88ab0ab614cc34a88b10deb0c5c86e4533835e14cc2bf455b8a4a14ac456847b115114ce2a88627116508d6012800f001a03340658027005604e4058811d0356217411a826f21e2441c42f90bf016206bc09c8027019606ac006800f0d1e0b4c14c886106460e0434a8873062e17fc873423590ba06bc0d580990966267411a84af0ada130c26784c90eea21ac438886910e61a3c302847b06620fd443681790a2a050c0a3853310c908d642e90e3088206bc0a7886b0b4621c4347823485f743dc4324235846a44042bf42358aa2189c43a414f888206bc2a590fd0afd04760d7811c827f0d44883413b8276140a058c139033200ac0138029019606ac006800b027e0b1c058814f1102263c49d82e505da06344fe82fb1415053e16382e305d20bac45b88631092156c47940b1827e0b1c09c8199004e00a406581ab001a002c01280b1029e215c41f809b031a21e43708235061e0c6443f821710ed1b863478691111e1674446414f86ee4312058c13f06f20ddc16381390332009c06581ab01320034005800f05c60b7417482eb029e1b8437a8d4d0162072a37ac2e905ba0b8c1bc83770356031c04c88450163085c05881568dc306ac0b686e101360cf441e885d05f621c2370c85b10822274457855b831a0bee18a868f0469073e04f809d10b504fe09c81990056009c01480cd035600340058025027e073c440898f127642bc0c784af099a134c5038a0b0a321a3c86d41cf827e04e40cc80270052032c0d580c701320034005800f004a42c442b809b013a21e444281cf05f62cc46a68b2d0392071c3c3832704da055c1a0c34b07010bee007800d004a42c442b8885039e110402d809105f621ec1a0836906d60d2c1a8815710fa151429081090afe130c4444341908a0c9c136800d001e1b8217dc83f001a002c00782fb06960d4443f86f510f90bee422826d107e0034005800f0e0a21fc37a82bf10f9073e5c88e5d172607240e3826d064e0e041a8887d021222240b5c4c302b3152c1cb84aa827f04e40cc802b004e032c0d580c7001a002c007813f05f60564431884901360634451816b1662353459681cf06c60d020e7c26f0ab60e0411b889682d70034007884502d62254248416b90920034005800f0d42085c88388b711b21bd4463415985f604fc09c8027018e0264006800b02d605641b4836b112a073c3c3815706961d920e7c16b018e0bec0ac8895027e0034005800f1a9a0094013802b027212cc1a8823f0052073c6a848a78ea60e4a44ac363108a219e0e082a0908715142bf4159804a009c0158139027e0564259823f02d6003c005800d018e0bec35088451a9a00a46a89107039f073c86a47e789921232259c4b307391a8613a86a082b305ac14582fb027200a40638099001a002c007815906f60df413a88451a9a07ec3c38d4f02ae0bbc50b8d5082b31a844228b31165a0e0418f878702af056400381568f0f110442146a183820c9c3504727969e16145aa416b85f604fc09c8027019606ac04c800d0016003c0b580070fce1e1c1b4836b06960d440ac8867013a22542208545113e0e3437e8726913f15141b58369113d1e1e3f3800f00160034063813f05f605ac45e8275000e04e401380cb03560264883878716622cb41c0832102b202c643386fd013a225422080b08f0f009c06581ab018e0264006800b001e0244223821702b2219c04e8787112922865d585851765225642688b911ba1bd44654867907a217c43086f510b91f9e012800f00160034063813f05f605ac45e8007027200ac013809909660e7422087e706d20dac44a876510cd02c62a280b0912b0264063813905f604fc0b58007004a003c005800d117a009c01584b3073a1f9c1b58369012222540ac8545113f14840cdc3d503352256063816b000e026409c82fb027e0094007800b001a22f4013802b09660e7418187e7888209d4006800b0fce2cc459683810642219e0ac88438a8a1bf4058c0b103351f9e220827501221c140ac87878a8a0f5444a4705801a003c19086e1a10a1a82259c09f013a26720b5c13f05f604e40cc80270196003400584b302d60d2c033815282d70dac1b480990dc2016c0348b2f02d61d9438281568ecb0d246a882b502d91b861b58369013205540a9834f0dc211044728545084a13b4058c0b10e4f13242bf46e182d61a2c84e44b3827e0bec09c80270196031c04c800d0016003c01284b300ce09bc0a987650642262435044b3813212cc02d80691662))) (q (q (ReplayFast.packedGroup 6 0x1a5454c85b116a201d40e78956862701a40044235858e0d0411a42c78d261a5c54b857706fe0de416c839d058d08d63498697152e29fc25b8695153217f434c8a93066216c453885b314321a241be83730c721f0c35a86cf078e0abc592881b04d6189430e83130b0208d411e431380da022c40d81ab06250e7616b82d91406013446b43418d261a64549869515320e0c53885b106630f1c58f4313887a0362185c26b087a17aa17dc3170ccd0b364ab808d02f90b263ee87da858f049446b42af8af60dfc1be808b01c90a6635d86f0846b07042d341db8aee0dfc1bc8120839f15c41bf837302f9070e1b9836b00ee0c220acc5f502b1066e63683ff192d0666030815c831f11740b6c0010ef61e84353416b8f9a1afa0acc6950d26194427e8076829f0eb41c441478e3229f41c94145876e0e9a09fc2b1192904e607380610011047626d845a819b1a4c2a8857e819709d40e08214816315a434988c480570dac2b4819e804f00ac0138029019603340d58099001a003c0128139016206bc08e8379027e051442b8881013a22143708147110e076c25785650ada130c2678889111e042423d887d11160b6c43d860507ea14540cd8882828f11041bc81af0a5613242bf85510a96224c4448109059a21f20a2c13f058e06ac063809905c60b74175814702da02740a788c711d222dc47981090d1e23b4882834102820514475860521ce0c5c47a853102b105162958158828305140a0800882b30db4199414f85d60b741718379058e053c0ac818f02d614cc46788bb121e1814873831311360c3410b88de831f0bac16e82e3058e22e4465890511fe1a3c302829921ce23741898217113105660d7848f021214cc46588b511a612dc30283f50d1e143428a8765119215140cd414f85d60b74171836d0992063c0cc8159119e22ec487868f0532053c46f419985d60b74171836d1172232c482868f0532053c46e418f899214ac17582dd06f206bc08488cb11a611042bf8551107d05b617582dd05c60b1c0d5886310ba217c438868f0532430c0b688690c0a439c189821710b105b61b680c7029f14ac0d7817902fa051410b90fe828f0b7409f81cf02da0e740a3809b0212228c0b588aa828f04fc0e7839d05ba05b417582e306f20db416381ab10c62174438868f0532430c0a38869096e1814873831310b2053c261886b08f60fd4436851502920bea0a7c441029e0b24435847b10d9051e0e7839d08820b740b68379035e14ac264857f029e1544435862d10e904fe0d782e905be051c09f89ff02122824263811e828f0ba40d790c6827f06bc862411d816204e40cc802b004e00a406580cd0356031c04c800d0016003c012813f023a215c440809b031a063c04e8879110a070c0a386890d2a1a5c506888f046a1c9444342358d3222341c188830b622eb20a3c329035e1b8411a888703b615942b684c31112042423d887d11160d44382838104da0abc0a3800903be43b2157c1af027605ec1eb83d5012508d61948441035e14ac264857f02f205f42a5805b1112042443e8351070209b487f41c390f6070c34486950d2e2834870888e838721ec4408441035e1b840e1888703b612bc2b284c3099e2224447810908f6181443e888b07ea0d4428b85151122220c19883d5070210a412682ba83b7221c22082c903b6222c23d88888387220426481c283b711040d7854b21f615fa0e1c881088206bc295857f0a962224084887d06a2076c1c0826d038614ac0d78e5d070605f402d809283b72204185832d066221dc50687290706220a09fc0b1027200ac01380cb035600340078025023a076c431809b031a228c09f82af04690d061d081d900450cce0d78178855f1a64478869511ea0dac35088970b662eb211ac32904de06bc1c0835706a223dc463873f07160ca430d82a4827f09bc0d788b7092204fc1c086890d2a1a5c47a90e111e504fe191833111ea1a3409f910483b70094007800b001a03340658027005604e4058811d035e066411a83290ab60ccc2b2856d0aee130c26784c903b609bc1c0835706a21dd41ab8351055d076e04d81ab013212cc45588af11520424347816d08f622b438281da866702740c781ab018e1bd419986890d2a1a5c1a0884102b2241448388ff0e4b12dc3924841827e1a5c34987750d2e1a4c157c109055e235a299c8cd0212242a1a0c36b16620d045c9433384de0ca40d7838106ae0d442d1833302b22424465862912090cce19481af04de0e041ab83510b4622fc1998441059214cc3b28775919e430448847658212233423d88d08deb063c04d81ab018e12cc0ac88ab0a6622a425886f50d121a5434b88b1115e1c962fe85170ac243d423f46f588820b24456847b0d1e168c457455b8ab604fc42f87250d261a5c37a88748e4b04fc42f826f065206bc1c0835710ea168c37ac62910e1156e0d580c7013212cc2ad85770986133c264886b10e221a4347847b0dea21b20edc1db028e0f5c09d4705865206bc0a181788deb06bc3c3455b8882056443585a310e21a3c299886908f621b4164836b0e4a2cec42c4533865206bc29581790a6605f20edc8e50012076c011453380b60a840e090fe86831a8402d90fe859306bc3ba4235804a003c00680cd0196009c0158139016204740d58099046a063404e85330dea) (ReplayFast.packedGroup 6 0x20dc002800303b6244c09e822f086e10cc21d804915b22ac4472829b142200cc582801904610a6e34c869300060014472857b0ad2011c370859b016e0fc42ef8422827b1a4c34c81db1226097c133826314a2284451281d9027a2c1400d82318e022e3a117c6930d3220dc001869715e2076c48982d9097e01b434a8af306fa0de438d8025006a00cc5588a110e4a085409e8a25012608bc2fe838315c108be34a86930d322bcc18d81b50d2e2bc40ed891305b212fc03686890c721f043598723045d04f6012837906fa1a4c34c803314221c9410a81b50d2e2bc416c84bf0d2a2bcc344813d019629942ff823105351c9634c86930ad20dfc1b5801d03b22d7c0d08a51013627da09ec6950d261a64579857106fe0de41b9831d062e0c444c28a65155e05e4065813d003a07644fb8b5f0136294238dc1a902360364382c6eb0f8a1b3a380c6990d2615dc2b4837906d612ac16186f595ce041c0e746f189c22baa1d0c6b90f090e6e34c86930af60dfc1be83a100360e6c56c80e3156220dc01a809d16011b8634986990af60df41bf80e3106e15a4219843715b201241f884248d9b17e42ff82a514c91afe3cb86ee8d77019400e800882e70c740b942fb8bfe0bea044cc5118760de41b58bdd05760222298c5310f191a8637587c50f2116e635b86d08ab715dc2b4837f06f20dac8578017034114ce38381928a631fa438345178c62143639884c78f9e1ed2259c459129a0a12257c2b5039d124602d802a87eb08440e44083810600221cec6990d2a1a4c1ce83f515e511ee0728836886b1a5c34a869315ea18ac57443f58b6a28a21cec6990d260e721f4c6990d2e16b21cec5b10b722892134c37906d60afa132c309044d08c631c873b0fba1f02024c6990d262afc34a8ac50b5e31340248c170d2608c452f8291175908c61bc8373054106361e3838881130ac40e7404b8d261a6455f8695158a0dcc1be8049047a287c2d98c1706f22eb40258c4c809b1aec36a404b85420a4452f40498096071c11c804880970e24024806d036a1a4c34a8ac50d322afc0448025009620ac0d5826b087a036436686b30e46013452f81c1143e16cc18d8230809b1a4c044804d11fa012c415869715861a5456285ff03190226349869715861a54562837906e602242fc85ff054a297a044c04900da06d434b869315861a54562857b0aee0dfc1be837904ca20ac0718059011225cc04a851d063a070452f82d3073a03ac134439d834e1c02044c37f00921a4c34a8ac50d322afc2bb83790112287c2d98b1f024a2eb447e811517a90996024857106fe0dcc06382650382025c049805b02f10996349857706fe0de452f8269031b1a4c06380490ae20dfc1b9818d01d625cc0bc805b0472024a0c6c6970d262b0c25f82d30d2a2b1418b8699157e10f413581ab009201b40da86890ad20dfc1b5829b0e761acc36686e90e8e035408b8361013206340d089da84870a6c85686e880931a4c2b8837f06e60124132817d12e50126349869715861a5456285fb0d321a5c2d3858b0d262b0c50782d70b5a0f5c0da86930d2a2b141b9857106fe05f44b9831d0a3a069c2bb8379009220ac1218025006609a609288fc84871a643498abf087a09a434a8ac50d120df41b581f90e361c7435986b50fb61b3c3a487ab0cce035c1b085e90132090c12e8a3c80931a643498abf04d21a5c56186890af60dfc1be80e5004a01240fc88fd0e3e12fc35b87c70c710996349839d14be1a545628699157e15ec1bf837d0382084450f80e504ca20aa1ebc6990d2e163c10085a6873b1a5c3498ac30d2a2b1434c837906d60a2c2ff83d7191e187c62685810b4e08041ce8c3487af1a4c34a8ac50d3216bc55f439d857a0d7615981ce86831bfc3ee86e886631adc3d642af86f20dcc2fc82aa84cb057c11485b300e6025c5a842358c720ec43e387af0ebd073e34c86970d2a1a4c3448a9915262a5c0e78a6d087212ec1578a1904ca16cc2f587ab0d6a1d741d8823500da1a4c0ed88d7039e29b42bd837f06fa009401a80e5103508d634986991526073c53684390d2e2a5c34a8a99055e28642d9868904ca17ac3d486b30e4608d464785ff14b60c6c1bc837304620b360da82aa855f1a4c11a8697152e073c34a8a9906f20dcc15785ff14b60aac34c8697038216b2157c6930d2e2a5c0ed88d705b208d434c8a93039e29b425d84390d2a2a643448c8f0c7216c43e38a710d6e1d7c1d8869303b6235c0e78a6d004a00d4157881a858f08440e342358d261a645498697152e073c53684bb08721a5454c86890aee0dfc1bc85f9046a286413285b30bd61eac35a87c30c720b6409088d6846b1a5c34a8699039e16942c0861f0b5a0de41b98866839f1a4c34c8a93058e29c421a8695153216c428d8697152e1a241bc8373039e01b41f487710ee61acc35b87a90fc217ac1ae826504d2199c50c8a030bf217fc52d81c10555073e34982c714e208d4012857b06fe0df407281cf10350b1e16382cd191e0e0c34986970d2a15dc2b4861d0be6320c1db8c610946125454442cd8d261a5c54b8695153217f41c18a7e858f1a4c34c8a930d2a2a642d98a19058e08d40128697152e1a242bb857106fe0de41b9838314fe17f425b85170c721f04359878108fe049446b80ed0599073e34986991526)) (q (ReplayFast.packedGroup 6 0x27dc2bb810515ce0abe22f84a682831c04489408980822cd404486930d3201041b9837d028208f4512822b1779022634986990282022435987db0d2a2bcc18e851d0d2e2bc434482fb0cce0abc53242d3802e06420b9c06b001105060a083c702e50646031800882e7050410883e882831a6434980890d66064457086ff02e60504349869906fe0de42bb8125122603ac532857b06fa0104072883715620fa416981c100e628920b9c6930d3215ec1be837f0082039441b869515e614740d3817300ea012c1c18ab10d261a642bd837d06fe010407288370aee0de40928b05006a244a0c8c6930d321e0434a8af30a3a1a5c57885fd096e11fc34c86930aee0dfc1bc80ed03210b4e34986990af60df41bf804101ca20dc2bb837915fa00d40c8c125122505061eb86930d3215ec1be837f0082039441b80890d661dc437f869515e60c7428e81a70ae215a41c1804900ea10dc0b88b3f07ce049c03b83cb16b6141c37840898d2a1a4c34c8af3063a069c020869715e215ec1bf837d0dd21f040448a6503b6244c25f82d90232045c01280ed01ca2b8441b8033006a28445588141036a0704512807304c60e0c02484370e510506344837906e60aac2fc863881131ba434986990d2e2bc404481db122502ae344863881130b4c0d384bf01d6045a020c6950d261a64579869715e201b40ed8913035212fc16c808914ca171c19e85c70d261a6405589f70082076c48981a90ae20dfc1b98179024e016c0a0831700122abc3ec814306721af457587070a76064218bc6950d261a64579869715e2022453285ff062e0104344805b02820024557814315d6144432186628b8f1a4c34c80ab13ee076c489837906d614ce08182bf039d146e3d7871e811302241bc837307ae0a82248c6970d2a121c2f9861c827b1f1437540ab86f20dac15f81cf0156010409e8008867b261428e80eb02e60d0408b422f8e920d8209ec6930d2e1a6457885770ad20dfc1b5862b15ce129c073819c81570dfc02c849081130104349869903b6244c1bc8373015601740048089054a034634c86970d2a1a4c2bb856906f20dac06882bb0c3a073c0838ae708c2129a044c6990d2e1a543498a65027a1a54349869915e61a5c57885ff011104f630f80d18d321a4c2bb856906f20dac2f982c3094e1bd2055c0ab015b1a6434b858d209102ae34986970d322bc40ed891305b212fc0d4869515e61a241bc83730156009408c86ef0d721f2436686388157017434986990ad20dac1bf80ab034227dc5b18bc9178215ec1be80e3015a20dc11f825d013a162c63840ab97822f24068823f027a02ac11c8259038e2f640f681d10e261a943ce85c6827b026402086930d2e1a6457881db12260b6425f81a900da009406d8119106e013c02886eb03da0eb435a81d10d9e1c5c06986ad08661d641c840d180b21a4c34c8a51015a026434986970d322bc40ed891305b212fc0d4806d004a036c08c88370dd6097c35a86cf01a102b60558239044502ae5848bc10d321a4c1be8379042a2ef40f88a1080831a4c34c8003027a00fc00f80ad015e2b642f1804117922f641ff8bcd0446022c1ee40418d261a6409e81db122600fc05589f7003a0de41b581030d6d00fe34b86990af60dfc1be80e3008200fc2d6413d8d261a6434b837d06d620dc117813d002e006c00c8047067a2944643825c867b1a4c34c856906d60dfc0d089f703b6244c04d870116c50c6e34c86930af602c42f1413d8d261a6441b81db122608c409e8ab1006a0c6c19e839b8d321a5c643433d96022c5c34c86930af615a42158b23080e2b6218dc01d0e022c2209ec22f027a1a4c34c88370d2e2bc40ed891305b212fc0d4869515e61a242b8837f06f20dcc1cd8099003a146c56c8433067a294405989f70a7e0c6c1ad8263144a032c53285ff01d618e44c287bf02f21af4093853286371a4c34c81db122606a4036837906d6035418d833f0d6d0cf6349869903b6244c0d4806d06f20dac12f80d506360cf435bc2c3039d146e1cd801d013208bc349869903b6244c41b813d0d2e2bc416c84bf035201b434a8af30d1202d405b89f714a20d0c12f831b01aa03442ab8437022a01240ca83830e0e2b8435e85fd0f7e18e218dc6930d2e1a6457882d9097e06a434a8af30d120de436786d10d6a1adc3e1874b0c720d842ff831b14ca032c512439b8d261a640ed8913106e08bc118857b0b36000c2b4837d06f21b841cd842501620fc40ec8093047208521cdc22f0d261a6441b869715e2076c48984bf035201b434a8af30d122b6414d8a510bc6027c12f8b8516ee035420283ff0da22dec35b83f10f26012428d856085371a64349837d06d607642ee825c8463001400186990d261a5c2b4837f06d6007c0d089f70b1a0e6c2d28ae711ca041456c809d16c508be3498699106e001400181db122606a40368a110066099c11783e904621ad436780d901a210cc04c8ad911ca1b82118c26700661a4c34b869915e20b6425f81a90dd61c7408c823103ee07343804231800a000c34c86930ad20dfc1b588e5003e2b6458081a1013a27da117c6930d3220dc508826703b6244c019869715e20b6425f81a900da005c00d8019045e036436786b50dd61c0408c422f8d261a6434b857b0ad210cc56c842b0b16169a09ec6930d32) (q (ReplayFast.packedGroup 6 0x9ac0d5803501b20ec436a87510ec5010e02186950d26021c0a189fb010a00220a1c37f0ad20dac0d040878d2a1a4c11a8ab30af60df41bf804501c620ec18b86950d260dfc2bb85710ad20de41b9812502f2245c0738143006a12342528aed163a2b8c2298ae8810b1a4c34a857b06fa0dfc02280e3107601042b4805f010a021c2128a29158a2b7c2da8230846b010c02285770af6076c349869506fa0dfc071883b0ad20de41b58125160a2d7c5d289170066011c5098bb103422e3c2cd831b13f6040c8838a9883b70c5c34a869306fe15dc2b8837906e604940bc891700b6002407387e7054a2b8c0798a6681630c5c34a869306f20dcc4c380ed01d62b8c53383830556070404b4045878e0112023c6950d2615ec2b485bb080e10ac56f40458d261a540ed89171566009434c86970b5a084402286950d261a5c57a82d9062e0104344837906e60aac533804704690116349869503b6245c2b4836b06fe06844fd80451779011e34a86930ad20dac1bf81a113f60a5c5c780458d2a1a4c2bb8569073d010e34a86930ad20dac1bf80b1034227ec0d28019003600940208697008a2acc21c86990d1215ec1be803f0b5a20ec021826b122e0a6c2f485bb08560974023429b8d2a1a4c34b8af505b212ec02084390aee15a43d687b10f5e1e5c376876102320ebc24e839c81631a54349804515660dfc2bd85770ad20df41bc836b01c620ec05880210246068448b89fb006a2c0404d839b04ba295a058c6930d2a15ec1be837f01c620ec02286990d2e15a41b585ad073610ac02381d904b9011e34a869315be010452b85c10681011634c86950d2615ec2b4843710760a6c1fc8399084a10d4022858b08f602c2022c29b086a16ec1cc80410d261a5421b883b087a09ac0d5869715ea1a241bf85770ad20dac0128047008a0684509891713f60b5c25f85e90f5a1ebc376839f023111ee11f84370d321a5c1be83790b4e076410a847b08fa12dc6388b1101922cfa25bcb1701922d1a23ec00304720fc4049447b96ee31c45b743418d2a1a4c56f869914ae178c04f8b8485371a543498adf08f60d0421b883b0d320dfc2bb856906f20dac09181a1122e27ec04e8b01170a00cc2f18a130b360a6a23dc341008210c43498695086e20ec13581ab0d120dfc2b4836b004a06844fd809d0bd2035c3d8845f8f2e1b4a21bc37f0af60df483743418d2a1a4c02085770ad20df41b585bb0b82295c12e81df00420d0221ac57b0ad20e6421543e984d610f406a43e786fe15ec1be80e5002e03821cfc105073b12ac5744317873a0edc248831685f71a5434982fa873b1a54349869706f215dc34c856906d616942c6858f057a0d0654c84ab086908d621c84bb04690cf62f99052862f1a5434985770ad2129417dc269086a2a6203cc079009105c61dc838882df0ee402a40ab8156260c4b4812f126d02ae05589d502562ab20a2c58d0b05050616b80d1a12217aa067c3b900a502ae096812913e102262c6814480970edc1c540418d321a4c2b8837f06e60104025817d1309012e02086930d3215ec1bf837d06f20dcc1b580890096039486f883712260cf4024807515fa04545984079873a2d42025c0cf008215ec2b8804b062e069c34a86930d322bcc28e831d004a05bc57082fb015605c40ed89130d2e2bc425f82d9028203ac5328089008215ec1bf837d06e601d403c8837144a038400b823d00c6070400480d104a209a40f143178d2a1a4c34c8af30a3a0c74012816f15c20bec0ed89130d2e2bc425f82d9062e050219ec571019e01042bd83f680970fdc02540ab8d2a1a4c34c8af30a3a0c74012816f15c20bec0ed89130d2e2bc425f82d9028202ac2fc831781d629941bc8373054902ae37f86b30f821a4c34c81db12261a5c57884bf05b202aa0a0c1a702810bee34c86930aee15a41bf837906d6049c0ce89f702560bec575416f819e1a54349869915e60c7428e869715e21a242bb85710ad20dfc1bc836b0bfa12dc0b78127033a27dc0958aeb0a0e140c31e84510cc61f7c35a878308fa03b418b416f8d261a5c34c8af10d2a2bcc18e851d0aee0dfc1bc8317096e069c16c80ed0283046c1a0816e819f05041f386990d26033c57584fb00d2022419e86990d2615dc2b4837f06f20dac00480170036068425289f715ce041418b433d8d321a4c2bb837f06f20dac83c8121067a27da0a0c6990d26033c575808906fa0de41b9836b21be244c0a090790a6627da118c09d17050506349869906fa0dac1b983790112437c489857b06fe0104072883707ce033c57584fb00d215dc2b48009046212940a08ae7020a27da067c3e700d21a4c34c85770ad20dfc1b580cf0a6e14ec29a8ad913ee2b9c0d080b5082a12940738008819f135406741418ad20dac1bf81a10d321a4c2ad801f003a0502067c3e700d2049c1f0839f00821a64349857706fe0de40908b31019e244a1cfc0890d321a4c2bb856906fe0de41b98121122603ac0768a6515c20a9430a8583090e09a40e7810715ce0e7c25243e781121a64349856906fe0de41b5819d13ee076c19ec5331225033e34986970d322bc416c84bf0d2a2bcc18e851d034e0104344857b06fe0df40b786ff0d661ba43c7811b0ac20094067847a85f70bec18bc12112250bee349869906d615a4044837f033a) (ReplayFast.packedGroup 6 0xdac1bc82bd0d2a325c61c8c4f190a0acc24a81cf150e190431f895082830d741b58379057a15ec2bb8569028208fc2f580e70956114c29881cf0846187c33b843718fd187e1b58379057a114c0e78695192e30e46278431150e190464a45eb828208fc1b58379057a17ac22985810d2e1a540e78677187e31540ea87110f9e1cc4142828b0c3e326c2c28c9286bb0dac1bc82bd18ca31b4615835d188518ae3aa86770f6e1e742e5461587f211f2308c1d50c0b1aac38b45eb992e30e46278bff07cf0acc17b8c9482830dac1bc82bd005616042bd85770ad20df41b98223044e0c2407384ab08a614c423a842302a2052406080c507ce005c11c808b042a05042f5843118c917ae2bd85690846073c3139056886312745ec4141839e1a6434b86950d122a1c5398a2f150a2a0c4dc895314de2804218834504c2069418e85b10281166e2ad859a87371a64349839b147d178e5c5858b09c5171e11f8c948b8329cc3148aca8b6b1a6434b8ae50c522a0a2cdcc5d09322f222adc495093a2f4229ac49708f9114e2298bc1056a309a299c64d21161172298c58109f611d2271c36b06f20af45c28b6f16e60d7633b835c896f31b434c85770ad212ac5f0849d056a2a0a257c49d08fb0e5423dc0010ea61f3c34f44618f9e229a229c2b305722f1221cc6770b9510de0cd8c55086b31b42bb856909562f8424e82b514e508d634b8693046910be33b84ae87372b3c2df8ac8846b08d41cd86290c4e28ba1cdc6930d2e08d40e7862b14950e663e7879a867b40d40ea431b891e0e52151cc350566313210dc695039e29a431f8a6a84331914321804280f3286c3208a228093004403f402b8af615a4031806b00560c6c214402b80d6019c10c80770056163c617402b8d26160434a82190ca6087434c85e300c601ac02e806700ee086c1cc857b0ae20fdc1bf802b06fa0384024817b05462d445a98079142a100c2df882e854701741be837f0af6018c070806700561a4c2c086950432194c10e806b0ae2086c1fb8077073201240bd83e50b1e30d20bdc80f104a028440140498d26160434a82190ca6087434c85e300c601ac02e806700ee086c1cc857b0ae20fdc1bf802b02f62d445a98049080610d450a417b8d26160434a82190ca6087434c85e300c601ac02e806700ee086c1cc857b0ae20fdc2b486510a060dfc015837302f6032415181c7067a100c1cd809b147601d44a2433d987207fc59142a38d321a4c2f1837906e60cf4151842f191a323c2018a2b086b026c1cd442f87ca4154024c40300910e662bd857107ee15a45958b7b16de2e0c2c9859507ca10a45c28b7707fe012210cc58b00d615c403385690a0e0dfc031802b06e601740bd837d0af60384349842904322fcc63f8b7b18ee0e6410e839d8cee02aa1ccc6990d260e641ce8c2f0482205440885bd102d0e76349859518b2101c33b883287331a64349839d013a027c4d185bd13510866035857100ce15a4283837f00c600ac02e837d0af603841b582190732100c2008bff192e3194270859504ba0ebe1cf88090142204a1cfc09d013e26821ccc69306fa0dac5c28b6717160ffc2708b770b2a097433b80410b82293210cc06b0ad2018c2bd84290ae2019c283837f00560dcc02e817b06fa038434a869304322ffc5a98b85192e1384569897515aa20b44ee864100e6026c5508a21042e290210cc06b0ae2019c2b4850706fe018c015837300ba05ec1be857b01c20e645c58c07073e086410d839b073a207c09487fa873f2d6c2bd857107ee324c1f28048873b0e6c04d8945025629021cdc6990d2627944ef85bf133d0e66033839909c2136c5fb849118060e6c021865d17f50e6e34a86450c7e2b5c551821d14890e6634c86950d262b445698ad50b7e1904520821d15410d0634b8693008617ec56e404980921a6434a8ab70b7a28742d98ab88637164421243178302029c00090710d95069e0d380ed05aa046a17dc6110b050b5e13b80e08537151c3434235946229545244231887e138a0edc4470a4215fa0cac6910bd105f634a82e70c3218ea0bcc1af02f9051e18e86648287158c2b383f6824b130c2a584410afd048e0d2842f014215842988194810f0a4c14b8e8e810b0b6425f85610d42045a021c04300c6021404380088163051c0e940878d261a541bf8379008615dc00b8123122e0074056856906d60aec54c8087020e0e72043cbc505662f02042c0b1062e1a54349869715ea0de41b98bb5010e2b8c30280848163001434a869306fe15dc2b8837906e602c41e38125122e021c57180ed130e076c0be4087862e15dc2b8808681630c5c2bb85710716021e246846105f5011612882268087010c1db8044808f0b5c0fc404580861a6434b858d0b49010e18b86950d260dfc2bd85770ae20df41bc8373008a038c41d8043024a05f448b8987008e03ac042c2a514cd011e5988b0501922d7a021c6950d260dfc2b4836b008606844fd40438d2a1a4c021806d0af60df41bf804501c620ec34b8af5008215dc1bc8125122e021455980870066284c2cd80b116be2e9404d809d008e31c45d890371739021e02286930d2a15ec1be837f01c620ec021857700821a5c57a806d06f2049448b808515661a645808b17160a026c04e80470162295c56f8b230bb2169a042c4bf087a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c3d087530d4e0e4c00083ad001e16b41038b228a6301ac01586cd008a0ab417789510512135439883e10f9e0fe45134437843201dc13484370dfe15ec2b484230e3110de03b86cb085d01de2bb8569094610bc10c857b06f20dac15e843718ca310c61582b300ee073c29884230ae30e6c82b85bd0c4e16d221bc437085e0dac1bc82bd0aee15a425182190d321a5c34a859b08a6073c5428a87150615c426a85c1187230cc2de8a328ae31a5434986550ca20c1c2f880770bf630ea21bc42f0c7a00ac34c86970e0e16942d383ad03da166c22980b0885f10bc10c85e2886b08f4111442f843215ec2b4837906d61acc21584370ae20afc2178c9718aa2e2c2038434885f08641eb85690af610ac560857709460de41b582bf0b361bac37a840716e610bc5b145718ad215ec10c842b0aee128c1bc836b0ae21bfc38845718ae215a4280857709461ab45c246b384d210de2bb85690946086434c837906d610dc15e8733187e315435c82b3039e1acc5414733843215dc2b484a3086e0dac1bc82bd08a619dc0e7419b987e3154159819a8e53018c128801d0189011603180448e4b01ac113472387c20544062471f8c9e160a38cc5690aee128c1bc836b0e230afc1cd46cb84321a5434986b7190a09a45c286b5137e135436590428e0f15ec10c8569084600ac2bb837906d630e46178c3f07fe0af41cd84a30d7b17d42c1439b8d7a1a5c349839a88d700ac23585828e031934852876c8dff1ad41ff8b7a8deb1a543498acd153e1904567446988d2160a377c9cb153e027441046eb80d615dc2b484a3043215ec177826908560f8426a86770d262b3c203853316fd09a601582690d991b4e35380008d9b094400e81ea896f073c5f084b7093a1aca0cdc1cf192e1a6434b857b0ad2108c63f8a7703361baa314c2b3189d177603180c487cf03240524235a08e1cc210cc02b206e0f9c314802b206e0f9c61586930d3208d42ee83f90d2a30cc36983950ea61f3c398877708ba116426a847704321b2e18386548433309c01586970d2a30fc10c8287051618942fb85828c5300ac2c185f3186a161461d43e7846a15ec349802b0d3217742b485df04b2109411f83f9206e0de41b582bd0a620f9c6368c430566075438b87110f161f3c3be87310c5213ec10d82ef192918a615981cf0d2e1a5462e8a530432190422e8627152914c634a8693060e170432a43e7805631c211ac02b0d261a642ef82590bba08fc1fc90370d2e08d45b78c2b17ce16941d683910eaa1edc36580a703022f0211ac02b0d261a642ef823f0bba0fe4638807704690dfe26f845a846b31b462183e717dd070e84d81d4828312741ca403f89be1172015c58d0b1e08d40a08099005615ec2b4837d06d6162c215825d044e00fc35a86cd0546070a01fc02b028202641b5837d0b16097411385690af610ac11a837f0a62039c183835d034200fa020c71907a61d0c3b7403f86d60de415e86bd072a1d643c5871706d60de415e814101320df412e8159008207b434c86970d2600fc37886ef0c5229dc0e98c38807f050404c802b007e0022298c36b06f20af4015814101320df42c5825d044e15a42bd842b038630ac29886bd20b51bc64f2809b10651bbe4f0809b10611af634b86930d7a41a40e746bd8c4e18b453c40418b1e0102351c6a3000101060a0809906fa0dac35e80408dd71bbc19e40418b1a01040a080990af615a41bc836b0dd6162c21586cd057a0562375c0410056089c11a8141013215ec2b4837906d60af40e1858b0856056435a82a389f60f820acca2d0d2e1a4c52386291485010601582270282026434c86970af615a41bc836b0b1616342d6842b075a0af40ac8c2b18721b3456b83910ea61f3c3b38531060e30fc33b8041039e16bc15145318b021a54349837306d60c2432886eb09aa0f4c617415986d60de415e86970d3216b41d6858d0b160bbc11a814102b209040e1835d189e0acc298848f07261d4c3e7873114a514c60e7823501ce15a42bd8141013210ac34b85310d6a29cc377c62714f11bae11a85810d2a1a4c27c86508dc30e5431787570dab1e843dc46d18f421f4a11ac58d0469170627f8076846b163c11a439b8b822b3a11ac14101320dac1be858b04ba15a41bc82bd0aee128c368835d073610dc369824104691b46015814101320dac1be858b04ba089c18386d103861b321cdc09906d60df412e85690af610ac2bb84a306ba10dc203839a8d731ae463646d18b021a543498651060e13540e186d118551b36615840718711ad636686b518c91b4e615849518651b465198c328d9b100c2038c588d7b162c12e46b9892a3222356c5690af602642158c9718ca31dc35b84010d591ade632849519091ad62008c768283163c2c681408ca7039c28044e389c62e2a10dc21b04321a540e7821b0c822a320a0c1410d26160434a8653060e01dc6138c2b0ca21354177858b0d6a13e4619849508a6254235acc39184e30ac61783ff07a61da43db873308a60a22359c5bf0b7a0cf2356c6950d262b34567863f158d1a9662581d48c5718ac1ca46a18f6e1e72332c4db0bd741cc1e945e398ca31b46308677008616bc020455b89c20f4a0a0c5e30d3215dc2b4837906d60af42c5835d0282128c21b84530ab6073c54186770b7a16fc19e8c3e886f) (ReplayFast.packedGroup 6 0x7223f3c58f0fcd203e24c82b90221200e24a83928fd3149c1fb47e78402079a0eec1dd0cd91f7e15c87068fbb083c14e81c88fb7112c16b47cd89321f323ecc211077e16a23e9c021003e37f23e2d07308f61f123e7c49d0e0d1f3615a87068f8f0f8c3ce47c587fe40e427883d28f870ffc0a047c1878e1e9a3dfd0770da51ee62fa847308e2127c27446518cb21944192843085c30b84216469388021a4a3dbc3d10f6b0f8c1c642c588da123c3ba42c1858a0d9416046938d260e423d7c23f03a91eb62c28ede8f5704bc05347a7890e0e2a3d0c487009513c626a848f0f310bae175842c89d313a4278857e8f3b0edc1c4479b890e0e323ccc5f508e91e5e10281e68f270034369479185160a123c7c3ff079e1d9c82390388f1b1124229478b8886114a3c4c3d30f0b429c22d4783a0ee0a223c0c5851c151df6248877f08b211dc3bdc4910eb61dd61c983ad07151dce23b87628ee316147c9476d82aa06bc0bb857e8ed310b42d6476588f2116235ac4dd0d691d8e0b684588ec300843a8475f878e0e2a3aec3b907151d661d983a68e8b0ffc81c87550c021d141e7471987fe12543a287188ea7123c3a8c58d16851d3e00786aa8e9b0ae40ea474b87f205fc062474989aa0f4a338c6d50ce11d1e26e86790eee1de4823860107261a241e846b987f21ae23a2c3e30e211d0633587408e871be41c5473f8b0a3de239dc38b07121304293857e8e731314216473385260a12396c4590e570eb423b838a8e47004435541cf89ba073a38fc1ed03d11c762008719a0b60f3a388c389071a0eb423b83930e131bcc22c4707822a003437fc10f20f61b4a37dc6ab0e6e0a1237cc47708b11bd624886eb8ede0f3a372c00d09211b8e16e82be8dbb0a740fe81c88db70a1407984588db31f0416486628d97003435546c7819201fa360c49509323b5235cc6750bc91ade26e83a707520fe424786b587a6429c33c46b389ba42a433c46af865e10c2356c479052a12ca353c1ed00a91a7e064800b0d4615c403f469b8452072a34cc5912191048e1a181228d2f1e543f7469585de19c22f1c5e309451a4e1e78689875a0f8c1c4446188c211aa343c0fb01e21a1614286df021d1a0e1dc801b00a11a061f283ce8cff0a2431d876e8cf3137422e467388020e52338c63108ba19d426a86588cdf01a4391408583520212151c0690545069e25c81a6828f1a340a346398d1e18e2336c68b0cfd034e0d580d281b306ac06c40d58356035208dc1a90235045e0d48116823306a408c46638d1a198a333c68d0ccd19ae3cb870889231d0c248463b8e861ce2314c7430dc9189e3a186dc8c3f1e2c37d45ef8f161b8a2f4c78b0db5178e3d7872c8b831f143ae45b58fba1e222bdc7a10df115de3d086d88ae31edc36345698f9e1b022b0c7990ac114c63c9856089c71e442b044b78f1e15821b0c74d06c1128e3a5836080031a6c00044918d5e0002235c69f0001064e0d2819281af06ac06b42318a8a08c214dc69305350b5e0d982d687d306ac1f4430b8d220c2a065c2e3019511a617190d681cb06cc07240e38366038a070c1b301c106860d681a0833b06b40ce44538d3217ba08fc1b1023d04860d8812088631a54339442f8d261a1a216c6970c75067e0d6819e884f1a4c34243fb8d261a0a1ebc6930d010e6e34a867086fb1a5433743798d2a19b21b9c6950cd50dae03583e086bb1f1438e434186c21584888874e84d3161c81042658e8a0d8210dc3610ea21d3a10cc591083e007c1d541cf87a2116c0cdc3e318f905661e990a708b901de24a84db137d010e2168567084d00ae03b802b0d7a01dc10c815918ca31b433b8043092231a432e8c6082b305640e7806b00ee15a42bd8219033610ac1ee837d07ae0dcc1b582a30612166c11241cf86f20dac15f85690af608640cd842b0aee12ac0e786ff0735073e2b4857b08560d045c2419b84d2056610c835d00ee08642bd856906fa0dcc1b5815900d6066c215825d054609920cdc15900d601dc015821b07c211a40cd821b08a60dac1bc82bd0ae2073a10dc36b02b201ac03b8373043613ec1848227016e11ac004421b8aee15a4255815900d601dc1ef802b0d321a5c1b9836b04360c24073846f0706169210dc19b06d60de415e84530436315425b8c3e84c308fc113419b843230e4217802b0d321a5c2d285a7075a07b421880b082b315ec10c8569084601dc015837d06d6098412e84e30d6a066c0ac8469043215ec2b4842306d60de413082bd09c60d0635a839a82b30dac1bc82bd07f610bc01581590cee09041a08c3b086f17cc2c1442f8c5230e21fdc695039e29ec31f8a7483370dac1bc82bd033509862bd82190ad2108c2bb84ab085e31dc64b836b06f20af461c8629039e19e404c86890736187c21883fb0b6a09842f482450f4e1fa4395442f86d60de415e84530736073c1ff867718fd01de2178077005641048648c6880ef01dc1eb85310b8210dc2038b6b0b0e2e0a21bc437085e01ac2b4857b0432170421583e100ee00ac251871f00561a6434b822703ae169a251c5c10ad215ec10c842b0aee128c1cd45c1886e01ac21780770056094402282230e3e0f5c1be837307be166e1f8823c8a6310dc035807707ae086434c86970af615a46278c850d6e3074298842b07c2135422e87770ef6)) (q (ReplayFast.packedGroup 6 0x22a41ef8a310afe0e22380c2f709c2156c33b8700956728e41c04ab186ae175c2174aaf84da08f2556c52510b52a8e12881e6953f0fec5f5842e8a9f153c0ce4a99811a14ba54bc27701c9122e244848b07012a5612c82269277100c120893a95270ea422083aa85430c9c1504a8d87be10fc1f04a878a420fda542c6d30aee41dc541c10114ff04b4143488f8772223a53ec4030bd515562aa83fa94f7095412482a887b70fc41ed49698692072c4b481c8918f0ffc4639038906f0ed41c5407f887e17d441b85f50f3201fc2394a7989020e2a53bc4db08b6422c325474186c60c1450c8a1285fb007c05e419386720bf43a0819294eb16341db85a8829f053c1c8471f855a1c7c0df4a7385de0a1a2f0c59304a61782538c49912a129be24b82b10d5929b624b82b112a129ae1d681ed0b55299e2c28bd294cb15e42b9848d0709297e0d981ad14b7007c20a80bc94af2df427d8b6494ab0ddc1b8837b06d220c427d8b3694a30a441434a4d982a161c6404a4b835a06bc0aa8bb8949304f41174a478a820d1c0c94a45863a198a171c2df03d1030e17182db03d1030606080030185290e0a9852502f128fe1df801b074d1fd640381030fe91c16200847c895b09ac21e819482330b6425f81190e0a035a254c4ad0aca12a251ec3f1071128e626484c1075128de29285049463019420a83dc945f106c1ee4897892e11620ffc1ff0032163c3f381c9112e28b60f4835105b600aa515c05d04720892511ca23145328a420184071fc528a67f984011fd1289e291839a943f08cc50f4a25844a089c11b8233049e0aa2511ce271c3e0ffc7104a2184020b9c0e44a1f846e163c100821703ca0d240e482db055127f611c8223044a23c44fe4a1986ae0d3c3924a17899e132c1c54a1586ae220a509c6550cb217c42184a0380d627dc0e581c7044a0c7c5014325864a0892508c06b1417282c4d14a0f8a860e0426184c107152836092854b071613041c04a0b871a0f7c1c484c90a8a147c22083809413268c1b583a70756263e2a1898e93fb08e444d89e513fa072a3c4c4db0f112236446866293ff000c1128223038e072c4fb831f13fd27f618f89fc940f0c1c0ad4a039156088c4ffc34b13fb09bc154452f8a5e05e24fbc1cb05c6071a106c20d0391279611c889b05c6072a483c021120d276e00e859304b607aa4dfc201038d26a601083aa934701ac1ee499f89b61172441c551110521ee2ca887a807b045401e415989b605624b9c06304a200742c989730089267627c8798932f089c190822284f3091c13e827903ce000c11149958b2617924c7c4c303b5262620183d2930f094c4454301860208924c2c3ef076a0e024c1c06b0b2a0084392897383ce088c1a4896985ba24b24abc227125a088a4a2c54f034124ee1e986c9014d24de02e823c833f094c2c98937033e0d340d0419f84a6164c49b8905044e0d4c0cf49378aa615542f2419f80ce067a496c27506420aa248bc4e10c992456100858f0b55189e22d86270efd242e00e890a922306cc0d880191221244e5c68161177124460ff804e921f06cc0d6890b84a202ea484c497137d24060d981ad036224043fa809d10d5241e2ca83a6920b094c2c98227000607aa481c111072a1b16314875a80ff13042a58380807701fc01d85690d8923fe27c83de82a30d342a48151033923f6158888690b70cb419942af89820aba2afc5590aba157c320833b10b523de1138223064209dc11e48f5865e0e6a269c4d30241165e1cd859711e7432421846138c26160a478c05d04460d2c11248378a42149c23947b9812a024413b80e2805700ac41b473b80561cea3b6c02b0ed91e1e01587b889d300ac27441db8056076a092c02b024915fe0158786870300ac2bf42a980560e02153c2a906da0a9a316c62d0b9523be26a83f907c123b626a836a91d7090464a48e9917e27ba473c12b12cd23963df828891c728dc51c863f14691fb63f6819491bf0fe41c848dd882a0f8246cc3470cd9213e4968103109d235e874866c91ab039c27e815491a7246c4cb812d1329233606d805091930c1c11248c789c2311a462c3ff2131230e15882848f070eb41c840ad85de1e0a015c0ad005522fe5558129130122f626e845a917300840f448b782fe08fc06248b38cee14ca458c017027122be00c8008915b01a427d83de915701ac11248a980be0fc41ee48a7875a227a451c6610681227e2009098913b00841d4489b8472071a44cc2b30679033e00d80ce912f07fc0e3481383da204a44ac181014d224e15f81e8912309040e8488f80360ea2446c2c9096d222e0338307044d221e30281d2910b002c35547ed86621fb2441c5db085d0d7e0d5853109c616e409e80d706be046a440c51f0a0d21fe032800884e709cc229487b804207aa43cc4c909820e8a43bc47b072121d613880e490e318cc317486987fe0f3a433c23505092196089805490c71264383485f8b8618c242dc66305920e1a42cc01102c2212604088458ae21a8a421c4fd01ce1e62420c2b5051120fe114828282671b4c2bd8132907706740624837864e09b41c048338b220e9a418cb4d16960e02417cbf717ea0e02415c2b3050920862c28c008fbf12743ef481f85ca206e2668120902f112440ac27908a5204e14581c890231b5438a47918f22) (ReplayFast.packedGroup 6 0x97c55085d31469059e2be837b08a606cc41181ad139a068c29e85cf146a2a8412f853f08660d020b2c54111b1058e36c8638822f0dc42b9839b01972fac21840858362034c47080d7155212fc16c813d035e25840d98823035a27340d183710ae609ac21e8085117e0e6c21885f102ca045c18a831902c6059c52e8a1b0e3600940198a052172032a0b2c1ad139a06bc1a3865f0155045e0c2843d04d60d041b0816502d2117c35f83e90302045a0c2c26b0309021613584bf05b20c740428185831606240c2836108be1afc1ce4085863a147421e826b097e0b641a08561030e060c02683e902c2021206bc13d01a606c447081af0366208c0d689cd00f215e41bb833101ae0b5416582d1140a29a452e859f127e2a9c055843d0a8210b40d888e1035e25840d689cd034617e430d8619154a22fc28c84b9111904f606981ad139a01e40d783710afa15cc1bd86910d161a3457c8aa7015622fc22985cd11e5035e069839f0662035c0d888e1035e25840d98823035a273403c81a306e215cc1bd8361070e08bc22f86bf04c60b241ae8a9b06be281401981a7154a04f421888bf0b3a14740a381f9154e06d421e85b301b2286c036823c86bf034c1cf833101ae0d7a1cfc1ad139a06bc1a3833f015624fc5344331835e034c4b081ad139a0dc42b98315063a297419888be86bf06c447081af12c206cc41181a306c2098c2d18a9a84c71afc22f84bd11cd04f62fc8617117e147433140d78366208c133826b140a167c55340d380f206cc0d681a301a6098c094830f1012035c2ae8559097212f425f89e713ae27b409e835f073e086c133826b132616844f5439f835a0b542d1899286bf15e41bb81ad0fca10b42fc861711d10cd62bc856b06ee0da40beca9f085904f60d681af066a0cec4dd893f0155035e0d68263025206cc404830f01a601e41bb81a3035e0dc409e89930066099c16a817d0156035c4f58691087a0d7c19a89bb127e27b41cf871b01b203ac36789b322060d7431c80470bf20b321cfc2d504ce00cc0d681af06e20dec036807302c2234c08d823d0dda06d428d804686bf0b54133803306c21ff422f886c81af06cc0d68809034615f41bd84530b9e14f44ee80c1134210cc1cf833715ee035a0bec0d305aa06cc0d681291012099c019830f034615f41bd868b06761ff410d836102c21fc422f80d90aae10f433689eb0b76114a09ec1ad04c604a406980790d1e04f416582d905a226ec4f689b30b3e05f44f543318c3210c20bec1ad035e04a449f80ab0366202421e830f0af2068c0be82e106be27bc2fc86630fc21f8c19887950cfa12b249fc5790ad60da454f82e0827b098c09481ad027a0cdc19a89a11376075e0eb893d86ee0da415e47cb8ad60da4217469786e215cc2e8c65f086114f62be837b0ba2114a09ec26302521a3c0d981ad101201e40d181af06e215f42b9837b027a097c13589a113d6114c2d085bb0ba617444eb89dd0156284c21d853d073619b41af8696827b098c094868f036606b4404830f01a6068c1178361027a117c47389d70f96168c4f648e98cc627ba3e5c263025206b406981b31012068c347830f045e04f41b0845f11ce275c2d089eb04361f943e583710ae623a421885f90c7123a6131830f025201e40d681af06be27bc0a386630bfe16cc2fc89b308d2234a473c0350876238e08d886d82c20362347c1ad0d221a3c4f5859f13d91ff601982671492046a131c1af04c626043d9c57306e20e6c21885f10cb2197e2b58369153d098e0d681af125e0ce40d987fd01a615f432d83110f6625fc16c84bf0cbe1954436826304be09ac49f894712fa174440a486d897e0b6434681af06ee068c1b8821b0f9618e42fc85ff054a252232fc1af035a01e42b5836919220fec05581ad035e24bc2a0868d03661ff40d1886d12fa09ac21e821b06821f2c32f863890db06b40d7892f0a821a340d987fd034615f41bd84530b7619b43f587ef0fe2440c10d863904be197c4a387950ba610cc4ba47b38cb6034c3d9865500f206bc0d987fd035a24bc4288b27006a00cc4b585a3127921464288861878e06cc0d8805090a3005c5c4818117bd211e02b8033164d1ece32d85790ad60ddc1b483fb085a17c432b40798ad60da431e83fb00f117ee0d981ad100209ac4e745b9835a06bc4e8812b12c914c60d681af11cd128e0d681af0362211c0958860873b0fa40b0811686bf04a428e89ee81a706b40d781b110da04a442840798ae60dc431e839b036606b40d181af0afa06c4055868b11d22b0c4e688231556258447085410a3a0e74251826304d6099c12f8079154e281447188150b3e16842e98aa915362a8425f803508760274298835f0b72058406944a3835e25842b983710c7a0e6c555851d063a06b44e68541068e06c447081b310461a2c0d184a304361f2c3d98aa70bf62aa42ce8a9b087612f41a045fb8ae60dc431e839b155606c447084bf0bf618e23d9c1a304361ecc0d984ad1045128e0d689cd0a8206c447081b310461a2c0d182d505b22814554859f154e10f42d1819515361ec425e8794873b06b40d7839c81af035c2dc84a291d306b40d786450c8223a2561c1ad035e18fc473c8e713a52b062b5857d00c601ac2144abf836606bc1b8837b211a08f255ccbf1166e0f945fc4ab787e2))) (q (q (ReplayFast.packedGroup 6 0x35c2c584ad0f621e54288850f126a046449540d58ad60da421780d90bf2035406981af010a013409781b3035a04b43fb8047126210f41358691036220f403c81a306e215cc0558a1306760e6c49a85110622198c3f187e50b1e16343ca821b187a31ac25a84bd05aa0b2c05840d981a606bc042804d025e06cc0d6812d0fee011c498843d04d61a440d8883d0af20ddc1b8857308621f2c49a80ab0a220c4419d80d9097e10b449940d581a606bc042804d025e06cc0d6812d0fee011c498843d04d61a440d8883d00f20dc42b980d5086224d428883110f9602ac32a833b192216c449380d9097212f44958383124903660d681b1035e20f42bc81a306820b2c16c892105c224ca06bc1af035a06c441e84bf066a24ca06ac0d3035e0214026812f036606b409687f7008e24c421e826b0d2206c441e8079034617e406a89350a220c4433187e30f2a12e425f892b1266186c19a891f01560b442af40d58ae60dc4864839a81a702140d781ad0ad60da429c80ab085e06bc042804d025a04bc0d68537125214e405583710ae617540698311061a24d448f86130861034e0268085025e04b40d681af0a7202ac29b89290bb6247419b85bb036220f419a893305b206cc3fb8047126202de21e826b0346424a023c085009a04b409781ad035e15f41bd8453008e14e429b80ab0b9e24a2023c085009a04bc09680d3016e06b40d7857d06f6114c08b89350622144434681b30fee06c441e807903461e5427187e30e4217043318047124a00d41d840478bf206b40d7857d06f6114c08b893503661fdc0d8883d06ee0dc42ce85a1126624642ff803304ce011c166891e81a706b40d881af107a12f425f89250b3a24ca05bc04d035a0214097812d035e15f41bd8453022e24d4188868d0b7606cc3fb81b1107a01e40d18557086610ec494892501ae174c2ce80ab123a24cc19d825f05b20772026c08500f206cc0d681a3035e0dc42be857306f6128c06989231002036405b85b905b201342ab843d086610ec4e789c71386114c06b85d30b2e16ec055899b0a620d1412f831d03b9013604284a3016e16e425f82d901b206b40d780d31246144c0d9880100f2068c2be837b01aa02ac29c87950ac21fbc0268299027a114c2dd866d06b6239c0a389c3006616844c6413d810a128c05b85b9097e068c0d681af01a6248c28980d901aa02ac29c87950f621f2416c81b31002273c31c8585061503562b58369085e036404284a3016e16e425f81ad035e034c4918513034604f42b08299009a1e543e482d9036620040be89c702c614f408b899b0c7214c412f809f0bfa239c06a89c90306270a0b1c1ad01a616ec06c8085094602dc2dc84bf035e248c28981a3027a1e543d8816282fb16ec06c8085094602dc2dc84bf035a06bc06989230a26068c09e87950f62035c0b1c9cf0bf606520a3c299009a238a09ec0d3035a021429b89c701ae15ac1b4842f01a617ec0d689cf010a128c05b85b9097e0b640d789230a2606cc40080790b76162c08b84ad0a621ec43d4831d08be0b240b181470bf217f42ff85b10b6627244d689c5027a234a06bc57d06f6173c22940b781b206b40698085035e05f405b80d70a720cd405540d9835a034c0d783710ae61a2c34680ab0ba2274a05bc1ad01a606bc04284a300f212e425e89c913860cd405581830b3a17ec0d689cf066a05f40d9880106e215cc1bd83690362168c4c6803305aa0364367845f06ba1ec40fb8195039a16ec2df85bd1336271c12e80b71426013c5934183835a06cc40081af124601d41c189c482fb06b40d98801087a10ec4e7859d1385035e04281ad035e034c491851303461e5425b87e321e602140d681af01a6248c28984a300f215e41bb80d70bf210b209ec1ad036620041bb8371027a01b406c8033055607044c6413d86e20dec11e81c1070616a206bc1ad035e248c1b88573148a274c2188617139203b423f40d386e215cc06b80d314260e6a069c1b3035e021409587f9027a258c21e826b035a035c055868b01a614ec2518079034614c432a8511192205f42dc82d9097e0d043ca86610f9218e20bec1b3035e1fe44288b27006a00cc4ac85a3127105a63f6866c82cf0dc42b98a12827b06b40d780d701561a2c06981b3010a04ac3fc853b094601e42be837b0362114c2dd81170cda14c432a87eb0fde1fc42888c91220604f42dc859f0b3a211c49c413d836606bc3fc81a305b212fc31c87950cc210cc10d895d04be174c4a140d781a606cc0d7808502561fe429d80790af20ddc0d681a30afa0dec06b896308a614f42e685cf022e250c4ae80c1027a14c412f809b08662e045c4868d17d610b45c385b90c6a18dc45140d7810a15e42b5837706d21f2c06b817d0b71035e2dd81b3035e04ac3fc843d04d61a4429d84a3034612fc06b81af0a22045c4b3413d835e0dc42b985110a1e259c4af811985f610c206bc7950f620652069c1b3035e021409587f9094606b41ad8347030e060c1a1833f0156250c4a7853d127e258c2dc843d023200cc0eb8938810b06b40d780d3139a021455380d7068e0d0c055853d1469035e0d780d312c206b44e6857d06f602145538453022e22fc18e851d0b7606c447080d7155212fc16c813d0366208c03c81a302ce02ac2a0866d0fde1fc43ca821b0866) (ReplayFast.packedGroup 6 0x3460d580d085b3016c3b642d580be2ada166c3b313090b2603588f682cf10fc0b342bd80161b1a157c98310f50a6600e8aa284d70f0c53c426780ca296a131c05f07b5097e4b989da845f150c157422d80c6243a10dc063121507fe129899483f316343ec41f7803605ba0eec32d1531075e0318a948383019452f41a78b2a26a20d1c58d147d06561ac85548317165444e4189922207fa0c3c0671191061617684d2830714b447a417d80a205ee174812082d301ac1ef416788820e220b1c40704820cf20a3c50b0ac6142209ec49d072504663508712822f0fac1c4844107b903ae08d847f21e61ba2068c26b087a0342065c495016f13740c740ab92961b5c000409d80be0f7a042c4950e2101e64418654809f06cc0d689dd105a026c520404d88360f82024c6770c61011e0d981af210500ee02681ad035e055c0238bf9036602dc03c80cb010a161c5f18389031a0edc8428049075a2c2c5f68b37001600ec35584910e2e1d6c0278390810b032c0d681af02ae011c05b807903660dc42b98229012e2cdc042807312de256c04e863d0c860e6c4b8409d809a032c0d681af02ae011c05b8079036608a404b8b37010a01cc4b7853b12b62fe411683710ae630140c98a13013a0894110896d0bb62b02042c1ad035e055c0238bf9019606cc1148097166e08b405580b700f201342b583710afa15cc40e88270a7603ac6028193010a195c04c842508621a6421440eb83660dc42b9863d0c860e6c4144085809a06b40d78157008e02dc03c80cb0366209c29d881d17f208a404b8b37045a02ac2b583710ae630140c98a130cae05ec08c8430809f0fe40d6809d010a2d9439481d117c9012602381ad035e055c05b8bf10366421459b80cb015601e4026856b06e215cc0d881170092013c46d88f9109614ec075830f180a064c5098657013610c4452811995624322024c011108a012208bc047035a06bc0ab8b9081d70dc42b981b10c7a190c1cd88fa809f07b40d981b100662c2c0278003000a005c00d8a4b16ca2fb4082871c819706b40d78157008e2fe405b81b30afa15cc06583f681af00545c840ab835a06bc0ab804717f202ac0d681af02ae011c07580d7180103ae2b5836907f6011c0d681af02ae30142b98371073602dc03c8bf117f20ddc0d9857d06f617cc41784db01d6161c5f1908507ee2a743208aba81d7011c0d681af02ae2fa407580b700f20ddc2be857306d22af41fb805d044e094c5f282bd05662a3a075c1ad035e055c0238bf9016e2fc42b5837706e215f42b9837b06d2114c5fe842f14260e6c602867701ae30042f9882f09b62bac2d78aec81af06b40d78157008e03562c28bf8816f06b40d78157008e2fe41b5806b07be03544108bf911561c9406b8be504a22d9405b83e3045208e44888b370d3e2c2a06bc37b0e4a08fc1fc806b06ee0dc41b481cd04ba297c5f680d7075a0e2c23b8487105e125406cc7090729035e35282b317d10356392823f06d60fe40d681af02ae011c5fc85d90826094c5f68be50b0620841bb837106f60da42f9882f17d2034e24a889880f306cc0d783e31572025c8428abe809b01e434b804c8197421405bc58717c5013602681ad035e055c0238bf90cae02ae2f8882080f3059c026c1ad035e055c0238c05019606b40d78157008e30142b98371073601e4026856b06d227bc4e98645061e27ec21385bb015602dc17a8be8816f06b40d980b7101902ae0d881ad10e60b2c16c89c1127e27e2042c23f036606b41fc808480f3011c0d681af02ae06cc1b8857d0ae60dec03c839b180a02ac22980d313de274c406864513f614f42e780d5010a269a069c1ad00f2011c0d78157180a032e2b583690196273431f83fb13a9032e2b581ad06d2190c32083fb13e102ae4e789eb0c8627d203cc16700f2013402381ad035e055c1b885730362032c05580d510de277c4fa85d501a610c206ac1ad0b9e045c4f140ab835a06bc0ab857906ee0dc432d86570be210b460080ab0b9e27842ff82a5135d032e3e5816680f3011c0d681af02ae0dc42b9807914260fe40d981ad0afa0dec06a84530a7a03045b280cb101a027c4d340cb86e215cc06540d5835a0dc42b985d113e90216060808481a7184c4da80eb172101e62b583690cb61954217865b0caa0fe402381ad035e055c2bc83770366195c2f88be9085a01e45b280c10a7a096c5f2893d056626f203cc1ad035e055c0238c0106ee06b41b88079015614f44d285ff054a2662055c377035a0dc44f985ff054a26d203cc377036606b41b8809f101617fc15287fe809b011c0d681af02ae06cc2be837b124624bc3fb804d1262114c08b89350c86301432a853d0b9e02aa026c1ad035e24bc4918157008e15ac1b4804d0f6624d43218c05085e1952026c1af036606b43fb804702ae0dc42b9804d126a0e6c0b380790bae1754055c91d018224a4042c09f16c901e62b98371086206bc0d681b1107a184c17d891f125603cc5c8404d8bce06b40d7892f1246055c0238bf90af20ddc32d86430b66301448d86570b0217c42168c01126617fc48f84690b4d011e0d981ad035e01e4042804d025e04b43fb8047126209ac21e80d301aa16ec06b80ab067605a206bc0d50b76034c0d78085009a04bc0d981ad025a1fdc0238931087a1a440d183710ae6)) (q (ReplayFast.packedGroup 6 0x9961678264919309fc07048c38466071a45fc5f3000a224423848bb8be611ca45ac2850e62411c09e48b38122111405787b8914b045400680fe914717cc24384708a3f147c260854307012246448838a8c8f136c323489d951a03341f048998c3616aa449c98f07de04941f04891871a263c239488d89be19b2441c26d11050f9e24983e686630cc42af471b8fa20c72348c8fd10261afa29fc7170e6e1c6c0ea43ab8b1a0eaa091c53f024510ee2c7843a81a31a44068462380c6188a0b7c58d02dd0bb603282ec807b003401e434780320d1a25ac59309691a3e034868e8abf01a42af425f8b1a223a116c25f003a08b2029c0db002e014a381c1f503e61c0a441c15d06aa0972440c4d502b9064600e819090e7125c2a04809839620240e3486f84a6164c0f346e38d9a0a6402283490dc5092e12582a88e27181415887e70e260752226c44d102921b617789048a1b0ac424b86d3031e14343f343ed8b1e4322103c58f040e0fb2311c58f0c451ba602e86e890cb0984420485d80c608921d5c065082a007c1d5420d853a083242dc3f901b118ce3ab875b20ee10f681e882b087a294a311c22d04a2011414c8223060a0814496450da0f604bc08842438c4618741458633050a143431741a5892a069422c87770efe40ec31d843d1055046e121811a8fef18bc1d686330b5510f614582810fed06a626d8838834b125421e8a52821706940d4810a84fb112413e468d8d161a34324485189b60ffc48443bf85620efa425c5ab04fb09f422947b1892a0acc3d8845882db05b42fc4315862a1172423c49511651bb62c786ec8cb741dc368865b050d211622880e88cb7196c325483d856a29c2417c2b509321f22414c58f040e0a6214dca19053516ce2c985b286630cc444548278e2e2242411c6770c8d208624c818e903b13741e9480d8d3a1162331c6630449202e3df8a5290130a2c0f68c1e90030bbc529435b87c60d6a3ffc2b5093212ca3fec60512811bde37b8ada8ff30acc4a047f796ae07223f8c115021d1fb635587170e6e0efa3f5c5c101fd1e160c0813686b713743c2835a8fcf0ac4472432986520a923f2c4dd0bd51f86372877e8fb3049c07442fb86d215cc1b8830905f51f2e26d8a7c8f9306043d4c7a90da50eae1d382ed07551ece26f82f70cdb060433686d28f63181c2dc47a9a0f60442367c4d50d9d1e5636a80488edb126421e88408e5f0c2401d472185ee0a22176c1c1082a0bb4518471b85121c4e11f82ef0e491c266f782b912810efe0e988130509061611c81ca82df08441df818502dd0eee1dd8452830b06142d546f3882a068a376c7e70402072451681c68dd70ae40e940c3818600aa374c9fd047210ca14fc237053e072a32dc65b0516188a308c2b10c211b6614a8f928d9f0f8c0b446c785de0a2235fc2b10df51a9618f82a48bbb0a5414242198bba086234bc6051121168e2d1828882fb05f4029468f89fe0f7a198ca1509fe0cc2337c109051119b62bd81368bbb00140eb8259083e052c2ee40a787f2029a331c22305de171a330c2b10b71197e15889408c8b0f840d383dc8a9f1c5c39b831884330014003841f03ae086412c80c5069a153a31cc2ef108114e60028007083614e20d3c3d5120e263c0d34637856a012231ac22b0d3d18660ee81568c2f10042f546139dee039c76245ff880241722feced901ce3b022fdc0ef021d17e624b86788bcf044409782888bb7039c73a45d98922100437545d78ede21a22e8c2ef03ad15860c085608b9f154c0ce45cd897e1bcc44b45c18dae1cba196c32d044916fe0eb8259083619ba2dcc7170e6e16e22dec479112d16e600383188b670ab425a45b184ea08f2051c7350145168e09b861f0e6d167e26484cd1199167627c83e089c7001c27183e08b2f127415a8902862f101c12083168ac31274088455f89fe0f822aec1ed10c9155628881810aa914e629c83e08ab341f440745578a22044405081d48aab4284051454188fa23bc0c742cb821a0444165811a8a7b1d6c3bf83368a77044c07f453983ae09640a880c48a6f19d40ff4517856a145a298c29501fd0536002800707aa053405e451d89222a143bf845a8a3708a4285417b81b600140bd451989ba06aa0bdc8cd02f6014a271c005000e036c27185490179138e002800709c5144e11f906c8a23125c1ca450b84b2088a284c4971742225a271c0db20da02f4269c3550339115e26e84910efe115a25fc497072512d612981ea895b12541ca44a38a8a2202234c65d14ed05be002816e886706bc0d9808e86530ca4193843306de0ca419380e3011d117e32e864a887b253422c443b86ce0dd4101889288670254225808e88630d24154442f90b6024a1f6c01903d10fa652c89ab020a22d21edc3b11362040c45d43b18212041c42e439f87fe1c021cec35503410d761ae8ddb052238a21c3c2ad03c90c0602e830086c3094c4cb435f84520bbc455435d85260a5c6e7435b89ba0f421acc69d021d0d1e1038054868b147c29383de86870a4c4614341852620aa19fc05f08160fb41ee4337872a23bc22e407f89f223fc03f83e0866b137483a4331860e196218ec6750c990c6614481d504c30bbc130431587f223b2180c23b06010c2e17b84df12a10bee282803a85db263c1f042e1892e1d8a0d5c16d08b5) (q (ReplayFast.packedGroup 6 0x1c60d981ad0436013c5e581c1178e01bc599807100e700445c640718d561c5c5df81b3035a01c41fc80c1047e0ebc0ea407194ce2f6c43b847d075a1e9c2e3406f809e011c5e5404f879615ac0d981ad035e15f42b982fd16c2109c5e38425080201bc5ef8071009e141c280806701ce054c0788b3307ee20944b6809b00e628ec10b8a1c81e306bc5e981b3210a161c5dd404f8afa15cc027803a80df0bf45b08427178e10041e7876b21021dbc1e5856b0afa10940d681af036201bc01d84d5043a2ee403388d5179e116c2488b8d01e203dc426421d80de00ec1e5856b0ae6049c378850280df0bf45b08427178e10041e5856b0afa10942b983071772176403786f10a06013e0278ab5043a085c21983f68de30bf45b08427178e299c5ed889f0d970eb43d3412ba10a2cca037c3cb036606bc26a812b00de2ccc5c69085002a2eea213c42700e22f7c53386b117b5109e17e8a6717b60f443b3876b073241dc21386b18b1a4322213c3cb14ce2f6c2138003000a16342c185f312160bea213cbdf16c20f2c2b5857d06d21ac45eb8429084e100c0d981ad0cee1bc421c46b194ce2f6c2b583770ae60da42c885830be62f0c15f8501096a00ec4008bbe85fb06cc0d6802900c62f7c03886b1003e0bf405e80bb17ae0fe411f83cd0ece0e6421c46b180522f7c03880630796108c00b8b0707a21dbc3728b8c80e3135427084db17722f3c073893280df01b40d7857d0ae601bc03883f712d90b0e0d681af058500a603180288cfb0a543df42c389f601a40aa40418b1a43242bc857300961af424640298052005c43040298052007c019c58d0af215ac3a886bd094d00a60208029036606b410d85790ad612ac35887170e6e1eec365803302530ae415a8c2480671b2c31e81b3035a086c1bb8369058602640d7803305de089c0eb823f03aa309461b849d0c620a144dc89530cfa0c34094819280670ddc1b482c3036606c424e88411032233c612803303a51b2e0d981ad04362efc36581d5047e089c4008bc28d9706cc0d6821b075d1ac6020882d0d55171e24a849d179d0c6e24e8bb880530104014831b0e2d00a65e381b3035a086c6148c4105620ddc1b482bb0b8e074c39b80290d55171e432874c86371b2c5d14041960e06b435881b304362c3c58982b10636135427c8b1900822c542e380c107f2417424e8b068b8f06cc0d6821b161e08fc12c81d51642419438b44238ad606cc0d6857d017a108c05d4041836606b400f80bd01760fe411f804103a90c6e58381b3035a086c5878b1305621ac401d82ef05121cc4823903b06362c5400f85c701750c6e0d981ad03aa08fc05d80c1000a0fe418d87988d632c1c0d981ad04362c3c1bb836903622c6c358803b05de0c1c15d8b1316160ac4144863b11a22c640e08b15092e14f2468c2890e6e181c26e86790b46041446846b1836606b410d8b0f160e135435884ff11162c4c58c890b04b20014590890f149e1982358c4d5163606cc0d6821b161e2c1c2b585730a06070458a86b105de29b458946b1960e070458a8497036606b410d8b0f09aa089c11f894f0d6207524a7cb0705622c4a4a5c1b3035e4214606858718bd252600a8b02905b002c007800d036606bc59690851729201630281d08ff7100c40e412b836606b40d787fb100a04ac416442384b2108a4a3cb69002a2d7248fc1ad035e247a4a1cb5909b62d2a49fcbed174605845a2409f8016124204dc09b013e276248ec91d185924f614886fa927317d485c49358bea164c2c14933835a06bc033815492632c0c0058b2c925f06cc0d7857d0ae60e2484283f692570bbc3df46c7831e1aac26a87370d8e00ea494c4d50075249e177803b09aa063a3dfc7bf050d0bee2b582fa924b00340088afa924700442484921988a2e9c14a8c7a923f01840aa47f3963204545d34027804e11f2016c2010b1e0792014c1b3036200b401487f2923b10045b64919923a315c48c8c62923b10042038c74923700143a842fd836606b420f82fc875f2efc1598bc2809f06cc0d683af009d24661ff840316e9243e0d981ad07f2100c05e8afe921715ac0d681af0ae605540a983070a01241e5ae8a7d175d166e1b8837b0b3523ee24b818e91f30d745b448f7824e039c52b8a550d3e2c6a47ac21100ad096e2b581b3035a15f400e80bb017a096c21148f389aa0bbc01d48ef8176030400f842290ff005c43f48ed8a4e1232474c54b094d239e362839288630de45138431073516d67098e1907fe3842272c4e5202a13847a644e589ba136c7aa44b7896e16d4272452b80be00220bcc1790a5e14ac1c64121824213341c548e384e2088a464c44f119108261198209038d238623b875e91b7126422c4485912e1cac25f4431890a22ea16dc2db086119be337818e8fd711e414a87eb0bb9189e23c862712951e7e21c86770f3d0866031821900110fa61ed83e8849b0f042d44203849a080c0f2425794fe116a125c257049523662c982790bbd126e24d8f2d1e4a136c791449b8936138426f8f968ba73ebc79484e11f35110e559842a84e7110c2e9827291a714841ea8506919b01ac111479f8c9a1b443cf46fd919a051a196c067065a054a282c6fd0a09233628285211345230e2b684aa83f707ec46142cf8176173c05f4265861a09920f1c01d03c5) (ReplayFast.packedGroup 6 0x1aac094c737108103b606b818e81ab035c0c78b1a80e3035c2b5857d01aa03b462b842516ea12443b787d707a62464635803501ae011c033807118820bbc32687e70cea07fc61440ed808e00d4076806700e20bbc06b86ab0e6e04a44208c44825304c430081b103661a0c06b80470d561cdc1e983f9025221045894129808e1c1c397812881db00d4033807105de035c0238ba7173e241c35587e70e6e2e6c14480210b65035601a804101ce011c0d981ad0362018406a80ed0d06007c3f9872d017904c606b86a281db011c5d1811505a62c5206ac03500c2035c02380d504b630a437f82b118810356020801f0ea200d403081b3035a007c05e80e7123e08bc1cb838a808315ac2b98501008101d606b818f1751010602385790ad60ddc0d683690362129c48689e902060afc54040358ad60dc42b98369006a0aec03a8041035e06cc84180d5168a035c02386a30a5200d4635856b06d20fec1b88573036224fc5d1839b18be161c60685cd162a045442a88530c8218fc56d40d5808e01d406b849d08c20eb423e83f9035e06cc84180350ad60dac26a86fd0f4e1c9c01a80d51932161464840d5806a15cc1b8839b114215ac1b4803507f615e402084ab01ae06bc0b0904512f619044bc4075806a0bec0208bed0636035c23083ad0f4e035460040358af215ac02084ab01ae01d401a8bed063603b430a813a81db01d4035803500822fb418d80d70a822fd201ac0290af215ac02084ab00ea06bc0d99083075e0fa41f3804703020f2c31e80d7035a06c4248849d026211ac3bf847d08c21f2443590e507f20adc15a813b07c21354336803502c203b422c837a806b0c3c0d681b3100e06c44358035097a011c16586e7212e0be21f4c075035e06cc84183e70af215ac02084ab0006011c1d781810366035c0d681b1093a20b43e4886b100e0eb415a803500a22c4a1d7c04700ea15e42b580410956035c5ba849d08d61b4c23e904721020fe409d8b7d08b211dc02382ab893a1dd209dc99d09f2001c1f040758082035c0238075075e0f8c014813b05562dd45bc8b81093a124423083350eb60eb45be87a70b0a20c2155c0d7008e010409d846b21ca1aac39b813109221dbc3ad856b0afa10942bc84ab0556315c1e8812d10823102155c04701ae06cc0d681b10ac2127409e814105721fd43828901075a247401a8b190032014209dc041008e2fb45f88b65093a1c7203ac0d7008e115c2359047027a01d41d6892e80eb115c023849d0052035c020813b08d6411c03a84870af215ac2558377035a0dc41b481b105560afc1f489210ce623e2418c047093a31ec3398b8688af00a41f3413b80ea11dc02080d7008e04ec62d8bed18ae126422b413b808e127406b846b0da6411c840813b08b219cc0148b7c8277116463740758af215ac02084ab0276140c02381b3035e20c462d8bed18ae2d1424c84dd0d6620d403a89769063011c06b877b893a1dea416c0d7008e209624e84608a0717d423643e78082035c5f6893f02622dd209dc5790ad6010425585730276140c2be83f707cd1ed63928aaf115501061b883690f6a00ec02083088f6b15ac2b987b50a0e140c40cc5f50289200615a80468f6b16343da856b0af213e425385830be20edc53283d507451ed617d84638096118c0a2472f80420222396c3f901ae17aa0cdc335033614621bdc377036606bc1b8837b06d231bc84188308ca70ffc2ad443389b60f421f3c4650719035e06b87b50032218215dc5070e5d035e1bb8369057620643da8861000a06bc0d9865321060f9c04c856b0afa06c4341842500ba1cb402381ad0866060406b815509aa20046048c0d181610042ff82b1020a232a400c0150b0e2eaa219c819035e06cc329908307ce02642b5857d03621ed434184250e5a011c0d68801002a2e6c5d18433173d206639681af0366194c8418c11002a2e9a06bc72d01ae2f8a400c047035a30246068c0b0867100415889b687cf1cb421989470ca6016412c83e70f6b1cb44168949161910ce32981af0366420c2b585730f6a016421980291002085c01d80710a0d20062b581b3035a15f447747b5928e1cb632981af03664212378c403079d194e32986f10022004c5ca46f18ca62ce400a8b2c8ca7173449289308b9b06cc0d883c711e9171e23b85cc884f0a541f440fd822a1e4c2bb80fc87cf06cc0d68017017504c602386d30af604c21d7c1b3035e423217ec1ad035e019c46a890a8263060409888f302550b0e26d9074843b138483a41c180ca28ba099cc5b01ee2fb2095c181026501ce033807320e6025e62983d1035a06bc26a84db02aa039c6244073808e1f9c61e9075035a06bc26a84db02aa039c61840718ad606b40d785730076194c0a9406f8cee2a22027c3e70d45011e0238bcb009e0f8c0d981af00de2f4c55f83e5025501be02783e3036606bc04b8b3307ca2f4a023c04f07c6299c5ed879b008e2ccc0398bcf0da6420402783e300de11dc22d84d502d101be3da804f80de2ccc038804f04562f4a07bc0e70585026e129822280e32eec0278229137e2f0c5df83af1011013e0388b6100de2ccc03981b30362026c5838683178e1244000875b0efe1b0c040804f179e171c078c72d1005013e5338bdb00de2ccc0278bcb0be6121c16284fb1225026e037869f1665)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224a16cc02908850b5e01486ec834f00a40d342d58052191203fc02900fd0b36014848a859700a416a42bb8052289215bc02914f50abe0148968855300a450f42a18052255a141c0291259099e0148a0e845f00a44ff421b8052283210bc0291405081e0148a1083b700a416641b3805228220d8c029055d06be0148a0a805700a401541ad80521cea0a6c0290f0d04ce01484e8826300a40ed41258052049207bc0290afd033601480cc81db00a41c040d780520aa2039c029012e022403a800300e5025e1d983eb0711023e014801f00ca0e94039c51f07c101c63a690ab08b1016e40788b70e990136103834705be206a023c065009901060458a968077125438e403581c20b5c47140339fba16147f040298afa06bc0d681b30ad615e406b80350052016c04883e30066039c16c84d509221dbc1e88029006a016c0d981af01220f8c841808f035a00cc46a80d701ce12443b780970d561cdc0a982ef04722e9c5288c10806700d40d781b30052420c02d809107c6035c248876f0066025c183803b09aa0f44622403380e206bc0d98029006a016c0478239008e01cc01982b100822e6c1488c088067035c355873700e2011c3638289092e0bbc4948032808300d40d781b30052420c02d808f01220f8c0d682ad05020104019894b09aa21ec10b815680e700d40d781b30052016c04780d70d561cdc038837704720a8402381ad03621bec14383b1124d01c60d781b3005200d402d808f04722932014c03500e201a42b980290afa0fda020c38f0ad615f401a84511216001421184250af21294023849701ae12443b786ab0e6e06b40d781b100e60c1c020809705c21b1c143884f01f22e9c26d8bb6812f025c01a407381ae011c0d981ad0076272c37784d50cde2dc2038c573005215f41fb804700e2035c35587370e2e00a41f18035036606b40d780f700e60bbc01d815309aa053411780ed115608a42cd88f7077e24446184073806a03dc023807101ae1aac39b82cb00e6011a038c0290afa15cc03883f6812f025c6224071806a06b40d7803309aa0554073813100520f8c09380d7036606c410d813319021a0c1338b1b00e22df4064846b0d3e18d42b48229182a0a0c01c421b806a06b40d7803309aa055400280d70d56124439b877f06d6086c48d848f072e1d0a10dc1ad035e00d401984d502ae0bbc06b80470ad606cc2be8c4105121f9c1568c29096a086c215425b89aa41d2098c03501ae011c0d981ad035e019c5a0813101ee039c15b8b488263035c0238b4b04b604c45a48b4b006a06b40d784d509b6055c1838b58826300d45a0804701ae06b40d781310066135435581570e6e18e2098c0351696011c033807381ae21ca014c035024e00a4039803302620aec0768a54857700d40148b4100ce035c02381b3035a06bc5a482bb12160ade0a982b705de2ca410d87e716790aee0148b4900e600cc1c7803500ce001421182bb165104c60398033005200d403381ad035e055407380ed169501ce014803500ce06b40d784d502ae05540b4830701ce250c5a44029826200a401984d50f3a0be2014c1b3035a04c410d802900e6035c023856b0ae60e3c17c84d50a0208bc076871318610be601a8067123e05a4002842281db011c24b80ec826301cc06b804702622df412d8035035a06bc26a815702d20c1c5bc84db171104c601a807301ae011c0d681af02621aac39b82bb006613540ab82ef060e0be426d884118a50be601a81ad035e00cc26a815705de01cc02382cb9082312215dc0d709221d6c200814e826300d406b804702620c1c347803b18de135412dc8fb006504c601a80d7008e06b40d78131006613540ab816905de04ec622413181ae011c248877f026213540b48c6f071a125c37c41318262268c1fc825a845f011c6248497045d096e06b847d093a011a098c04718de125c0204073806a019c06b81ad035e03dc073893302a6135417786ab092201cc39b876f04b604c415b82870f36248215bc03501ce24cc26a803301ae185a098c033188a10041e94073836606b410d8047006a039c0d7806702a60bbc07b80d700e631143f38c2c80e700d4073893309aa019c0988601035a06bc46a81b30436054c17780d700e60f941e980351266135401981ad03660fe41ff80c104b2322a12dc03501ce24cc26a80f701ae2de4248876f07a20f945c04071806a039c0238ba9022a2c6a019c03300e2310406b8491006601c43bf8ba30576315c3b7848f056e0b2c62d847904b50b2e5d18035008e0ddc0d6837106d206c407388a318ce0a9415f8426856f00cc0388ba301ae1b4c2bb82b7091e00d4298845b18ce316c07388a2857700cc0388047006a049c24c8132856f00cc0388035024e035c023810718820adc09984910df61dfc22d80f317450ade0198071008e310408380d718ae12443558ba30efe1dbc39b85dd04b7319c85b838d0f3611dc22d8c5a80e301c424780030ea1035624780758b1a421a038c48f00e21d4401a81af091e06b400281550b1a0edc1d183d5071101c601a81ad035e1d4c002890b08c60552019c035006603dc0d98047036201c434180d5045e200412d811500e9096e06b86ff008d08be06b818f189101c6019803501ee08ba019c03500ce06b403881af11aa0bf40028033045f035c0c78c5a8277) (ReplayFast.packedGroup 6 0xa6e2c08873000e17f47c68f251516163c2548fa31ee63e04160849d05720cc47d3859b0cee0fe4544829b07c122ce2e184a29097212c02283f9114f0bbc11a48a58c6e1eec26385ef11430e5c08742e385c6433228ec00d0a39227620b80ec9127003c0098ca485c70ba41714891802a3a42447c4dd09be3fda444c4990cf121f61f8868e8dbf1b7c420487b80221b4a3c9c499056a044212bc3e500220cd2080c25702011a9e35386ea859f001400380db059e0d3405d45a58f2615dc452427d8b5609f42d2484b86d61ca40a880449067212c2d2436d86ea0db411e852186f20892273c4e701d906761a9819c8a0f14840a1850686030fdc293875e80b301641138301056d0dee44783b906f5147e241851e90030ad441940b389fa02ca220c05f0881062e267818a8147002c0514357846e0d5a047c415011d086600f82188cd7000c459462381ce19aa2e6c5f50b99091e12388d88407163c10142dd803a188a0f3c59303cd0a0e16e8282883f107c400419f845a067a381c1f10e0521ce00283a78b1a0e9a01bd047006e0e4a435c005000e0964062410d8efe043424848658b0e3562430c5871d55216e2c38dd683cf001400384b504a6026c0f387970506089a01bd03b21ca043c01b81d28a0316147ce410d801e00343bb8497021a1404737410d821a215e00282d6821b1ddc24b800d021a002c6a7800f0dd239b2086c00d207643948238005000e0e4c1ca8031005e0fe40e981d1021a0ac411f817f014203146e74501a1ca411c1c982b5005e043a161c3e5058509c613888f104b90f56290854507aa140407388d288c7161c70b416588c60592427c295109d21562c4900e90a7161c66543c9879203b2043c6d91fd6021c7be484f85223eb2199c36f066521360f6842688af115c24c849d1f7d20d61598ef690670acc76147998b0e3baa36cc6d905220a4c75246d98db239c23c3cff90b0e3e02279c5871df113ae099879884870ad412144098a8a13ac20480ec84cf1e1c27980ec8437081c1f583ef04ce086c1b5483189ba29f2416c4f907b11b1e00286c707511bde26f86f706fd203e0c6875f078e0b1c1fa82110116203640f8056900f09640318223008202fa400c01f10650b3e00b805901b60b3a07ec00d01f91fd615981d28fe716341db85a50996012a334c66907ed058e24e82b902c5195611286550a5a1aba327c0470c9e075a1d3c3b7074d134e05e84d3017d1a6e00383708167019c183888b0012057405983551289113e2278e4e8d173b7c76982951c91113e24a8e5287cf0acc72641c587ce071219dce751d6e0a4c74942658d160cec46b826484ff113c13f858b08a504c609884f50285020634d80808cdb0fac0764441915228f457784410cd91fbe24388ba80ff019403f478788ea11cc310c4a107a7120c07640f585ee13841e9876b0ede15ec83b8135050e03d4248409181222ab404944b98b021882075c4b901d501c624c80708eeb10341ee43a787520dee1bd83a68aa70ea447483a6873b154c05c839c835b11240d6475380be13a23a1c499101a203a39dc52701d91cbe23b804a8e5b125422c472789aa17fa37eccfb0b0a33fa37cc4070b351bbe83590630d25028e06480a308d51bb603288dc8dcf078c0d042db863e0b6a1abc23301ae0d3c1ab82268db7133c21643bb8b1a16ac1dd85a684df09bc1ba836705411b1e2a581ac8d07097c3af817103461304293854b02ce03b2337c05f00fd0d6e23b835a81570044055466d859a0e0c27a83de8b830a142e088a4809b0f1c026875e807b072c0e3828b03da2294395803c846b050411a88408cd713ec1f883eb07de01a424080ed064614be2a982a2864705740aa83230a5d048609080548c971d0403c464593ee092c111464180d601fa31fc30703ad185603484ff140d182e1fc855e8b9b13e4239414f84c60fc41fc814e8b67002c369423184620e322cdc141093a1d5c36a8636831715d4262818b08550de6184834b04450c961bc832f064915fe14882951e5515f62c38f4e8af3161c7b245738b0e35da2b5c5891fd515a60f885478566109a2a0c2b30df514c626180ec85070d2414144558a8e1402084c60708a9041e190830501ad04161e1838a8083112c0204103820e040c444810910f9040e08181051401041e4c88857020e262a294c31f0696035a1a8d07721021b44143845b0c16192a061c0210b2a079c45c81c9038e0d44061451f822e145e24080ec80f3157c44584ff060e01e2274c3f1035d134624084d10715129615c849d021d0be624382f88947145c420448b888203b2238c3c700a9118e3f7866b148d115e77284951dd1110e17b87be884f0a4460f4425878603b2211c4eb07bd0fa675782911fe90f9e1b7837505490ec60c0909a825700440b0812a875f0ac40ea907d02210cb617f832c872f1cc43bb86da81e312543988737208e181c078438195de22a423b885a852f0a5c6798cff052a32fa14bc3811a3a0a5c661438185260a44666437b8a960e2421f81ac86ef11c4251847486e317cc24380288107006c163821102de020c06743699eb2161c791434788020562014c02908e10c6e1c6838b07c6229a187c007000a02fa17ed03503a100a60148890818700a4061424b8052092a17dc02911390be601488be85b700a416d42df8052)) (q (ReplayFast.packedGroup 6 0x231679383698b0a0da245ac1b90df522662c38f3690e33d742c28f608c6721c447b45c1891e1e3a1b4d0c91e55030e0618f4b06d218cc2e0820103923b241458f3f116a1cac3ff40c386d218cc10080c2903f126440847958f2a1d5a408c811009102c624b82b101611fb624b82b1096518ce31987ed0b823ccc79f81a50d063d2a400c29109651fb679186330b821d7c34184771e961cb43bf8491002a3992319c7ed06d1069631981a48fdb33a43f68f5b10023d2c73285c30b8120062e0804b08ee3b2424c87630dd2002c6b947ed9e7e3ccc2e087ed03da1fd438b906b0c0e06947a5804b08ee236c76447ed9e6617040e4828b10561cc482381a51e960edc025858d113106960d2872b100507e624c82b90fe241f437540a985661fb2041c2110346020c0fc80cf015223222e0c8010b823d5c3c8c3f50ebe207c48045c19e7e20042e08f4b19d223147998ec9056a127473287f121ca08043988790918b20046748f3f0b823d2c1598ec9093a00dc39883bf0e2e17bc4624901842206341e3880f0286145c22580568d8b1b143f848019e463cfc40085c11e963d5c3d38e65075a0a4476488b5856a22d247cc2f905ad23de823903b072629ac0e944a5822a12922e0c5c11e7d20062c48f5a8b833d5c025868308ee121c1d38ce91cca3d6c01082951002170476448c58fe239921e4c3c507911326243879b07160f8c1d688c480a3133426480508e7717d41fb848709020bec328443f887e1cea2a1c2910f7d14c62a1853091eb290c0ae43e785720f9a126c5ed049923ce2c38d2491e316247a348ef8b123a62476c587200523a624c8005000e411c872903b072a0fe402d48e38096237e1f1847707a22376853811c91b31d84044848f07f2056246bd04d0bb923561b7825c913b017c048440b88162272206c2f7050d046e206811a85e30bc482548d3934605a42a2840b05990dde4d180f702d1099e241862109d6099c1bb83a2876b0ed41c245178a4e145a45fc581097222fc30e415182a20daa468c48109cd0e6e0c1839b0656072a465cea71cc60bdc74748bf86560e6a45dc4870be611b245bc2b10b8122ce50b866c90eb006c00446a5839627dc352483b87e201a4073832287a713041e942a18542088c4cb836704790ece250849f0a9620ec1d983889077128424f854b0c420e3215ec2290579148e291861c905b3c3469681151d5d20463dd85ef0fe115be2b78575091a0bb61d9838a811f025c00f80650dda1054176808f0a8613fc454875d01c919b62c683b71065122e2a58483105a122c1c444d38d361e6c16f87a681cb134c072887506ce20ea2a5c3ef0cd910264d1840902d10f662a1854b07b11dd60328774896f143c25b43bd8c7621021d4c58d15260ef41d445ff892e17fa34ec45d0d3a1fc23edc0110026002c65f44e789de139a3a1c2b90e861d323eccd49002639223b4c2b90dd61d0e408863088270ae43e443bd877a03b2039c3b70716104c0394727871623b41c447078eaa1de42424529856614fa124c4950ce500ae1248255005614a442e46a7893a231a056c23f0eae02b411345c3801a167624a84790ec5149620080768a3f01ac25ec4950a7911c645187ef091e1c9a1d8c2410762197a22ac18107bb125c088438389aa416211dc23b00ba08921b6c08b0fb50cbe1978aae818b0184062433191521034178429b80d6011c0e0841b03ae09640a88223008203020cac19502a60574292845482c7101c43b411783021d0a066c0cd053611443ec40cd90e6001400380cd1da639bc7be81170b16163c7c28f6d02c6127415c8dff05e235f4391801108c21bfc3838717075a044c3538cf285e3001c5778a3d11520d14264811b883203b2066c0cd0236163c7b9411b800e046c57783f108ca0f7a08dc873019a046c2c78e6d1da235ec15a849d0e4600442308737075a17741c584871ef1046e2c78f6e819b21cc0668f8d1ce20acc098853f0e4635fa066c00702360acc0ea823f019a162c7d1853f044e41ac17782f11b061c8c724849d11660502178ca3d11520eb446f40cd82361fd40f6829b0b02001c08b80cd071a0e2c1f782df08da13bc21240cd800e045c15981270b02147c24384650902120c1f083df019a194420b83f10706001c331836d102a1da2098caef07e211940b4411b8536162c38a907714a60bdc159871720d6001c098814102360fe47d1859d1f5d04c638a90770e2e41ac0038e490e46177417883ad07860e441fc83e107ba22a40988d8a85e328f41c58d83090e362208dc71520ee294c17882b3050a1b5438b85ef20d604f4252849d028212f416886310c5e170c308860301de00bc08d429b90e60cc42fe829b0b16163c0738f291e3a3c7c7908e5d057211c438b871520d641dc09e8285075a1e9c2bf4471857212741cb874d0e62411c263885f02810cc64398005000e0cc4790858f1e3a125429e80f10c5240f41cb8e6f1da60ae425286eb0fe2044c0f6847119c10e5e003831985660c62198c58f10e6001400386c106623df47698e6f1eda0ae429e8629207a12943f881d3022633cc0f68470866321cc360858f0b1622dc7c88f6f1ce23b541598581066214fc7ca85ef0c6e043c2638396916f21cc360858f000e22dc736853d070222e64918d7a916f21cc3608007056614f481e863b0631) (ReplayFast.packedGroup 6 0x35bc00986ab0e2e1c247a2432f845a3cf203cc32f00f108b622888c9066620cc22888c905e208b4486483388a202ba116c87f031a1d7c1e3822d019a0fac1f7883321921236265848c815f122c05747818f02381a464c8c9113202ba496c3370a512326057858105e22324245492580060e9a464c4410d062432285ce0100e63822057c127119202bc28549139b0e004473c490d8fb632840068d4c866f181c8358495066d23262c0850b8a160bc47c088c59afa1cb42488865802239ba338c0cd0b05142e1788f7d074b142c20483a4888335fc0088e708667049c0574271811609c2178c441024e02bc220805f024e0cca057c05f07e222a40b3809d05e202bc048433387e222a40b3809d0846227433880e38f720ccc071467187e2027427a805f084619c2271c4e320a11cee00a84908d2b046c1b5444188821a54245801510c91a56220873a845b162c116444188821a5403280130dda2314245832a918b1a54220889380260194413c49109791dd614885408ddb11ec413469588821a5437687750916005403582b30a7e41ac4138d568eeb01ac6d08775104e224c23d46ed8d2a1bb444cc529100741ac303872a8ddb1cb424880151aa11a5634a801300d612443ad882710061bb234ac01300d612443ad8803104e122c009846b21ca1a52413c4f90bea23fc1e982c49007004c28fc4910a3d1f3e2c38e248eeb17d40c683d30ebd1db62c38e948e77161c6d146518bea0f4e1f5852709f20f4c003873a8a9b161c75943d389f21fbc4ce83d30a9a1942396c77f0eb61cae401872b0e59104e24e84128ddb122c71146959dee0ae42b0427184e2088a220c69508821b3628583a48d2b10242204415801e161c65544098aea01cc45943a58a961022047c6ed09ea1054518801f011e076c1d24671879228f2212c05f07e21092327d0c90b4316242c39018888311042d0861d8026177a302c3c9071110963ba84248bbf161c6d6442582d2108c1c484f5084916862c3848b1fcd11062c48587088240622c0ca3d07e222a407b809c8a63387c1a48d128a47161c7f345218b0e38b2285c41109ea0daa272c5871c71134e302874c89171aac294443b8b0e404221cc4d311750b7e1c582df08d90f662c4901c86a70f64245434f8b123fea1a4c1f10e9e209a195c5871ff108b632785828443018c285420585721d3438a8581210219c20c1c05d115d030e08485810186163c2c5858d0306081444c81090306030c2c0858f0b161634102858d0afa162c06185871ec6161c1ff8f5d092a40e43ad903d092a08843af8ceb1e8607c43fa422188ee0362102cf1d1e4a3c847948205092a40e43ab907721021b5478f82b30d2a294a10fc2410871060e10f8221021215e42c0869b090e1e9c2cc84b90c3a1e6c19581830a41087e084858d1e42030c2c58f2907fe088479684511e3e166c2fe821f12150886084858f0186088444c80c3021208b41104299914623243f7422d8b0e15e4243890d0ebe07c467542219216162c2c78f1d0b1a3c8472e8f2907fe121c3af8f1f19c20acc00686ab0b7213c210fc581090e1e9c3f788a3078216642918530840b3cb47928f21121e3ca2084c913118a0424061804d124a081410f892d045a094c1108003132e089c177830906920d3c0f285df0b420e2c23b83531d8e1db47a6422d845a161c14c84011ece01dc7af859b1d950d4e2c38df51ece14947ae42999bf637dc4878df2845b339c7a884e51be2003c53e421f843e08144928109045a244a110c253087612d43cb82bf06c60d241138937044108b602680c30b12161c3e784871bea0c6c7a7421f840a2494084804d01863c846708deb0802397400684af1d8108164928109118a030c102822d1262161c7b38f631eba243c7a742058212244c3668299040a018c1168251003a249402688c501860afc1a48353043e02ec020879b0af23cb47908f2907fe24ce2cd8ec092633cb47908f25125a243c1168f28925f050424a8eca925b3cb47908deb0a4a3c92489c9131e3d231649288c502121af406190c9009a0b742c48f611ea637e46768495001e1c123e7cecf056a1f3a494c1430a2d249e24a818e8f9f3d4c6768ecf0f9e39a2492c109124700841d34921892e0d1a278c47d09e217aa48fcf43056a3b3248ec2b50df524661c5848902f50c76177831c9227161c7a14911803e0e9a483d06b2071218e00f80889003161c73347f385220a122ebc4910bad042608488991e39042648387f31232030c48f88011222042424a857c8213244c26d85870372218c3af847702121cdc4158f4290c7339448e894d105520067a48f55056612544318cef0ebe11dc4008e6a923f1a0c48f891319ca32f4148882b0e6e181c4cf849919a1247e4318cee923b339c24a899e91bf1d7c46f818c923712543be49198fe615e447b84870ebe244c6728cbd0566005449e491383e224462c3890d9cce151c7a1486383e23d242a38e6a9073162467647f3920e243479680c309b63c7c3f98f210a4a20e44878deb05de075c79447f385661a0c6708e5d10c63b02175ca7520921fcc175490f87fe01da486cf27121a1614795490d886e3c92485cf2b0b0a3c9a1bdc01b06f5241e48088c485fb125417e4901a19215e62c4857891ef161c7ae48c989aa123c82f414d85da0532319c4c70c65))) (q (q (ReplayFast.packedGroup 6 0x3a3a067c0cf03de17d418b834391fa06e42a04317828a378a0f7c8731c3d033e3978a91019e21cc7f440cf8d46124c120840306921a5c44a80a503da335c0678ef2814f045c0808a9100ca029c0f780151ba6394475687fb1d2107be03281170202029c2398a9109e23bd418b8ff2814f07bc053801510e63a720f7c8191c55029e54886a3092615ac7f181ef1dea029c7f9426987fe2072133c0f11055068e39b8717072d029e0d181810482029a08bc26907a6003c1338117068604021e9c267022e040403283d3002600546578dd31a7606341358a9107c60fcc6ec85c109d50f4e08b8267020209a41a1c7c50b0e1aac39b8de71c4a38f41a18beb1c7d0cce6ec87751c4d09a6032811708e5099e0808065022e099c0a681f1001e1aac2c48e2f0e2e00945f581d3056611d2133c11702020194133814d1969099e08b810100ca05343af848707a5045e1348267001e005408b810100ca331c2c48471199909a60328101022e099c00a800f029a3312133c10100ca099c1998269152215aa199c10104ce09a4080811715220cca0f7c1ef1a290cce0328ff300ca0d2468a4267822e040403282670a62053454884910ede17d41ec848f066633641a48f048a630534298456b88d640ec3fc856a8a6334841a48589201a2fac807426782020194298814d8b1a17d41db814d090e1204175826708921e72298c101022e2a4423ac5311fd10f6623a88a309aa26241ec4893a07a18ec18c47f588d640ec15988b50fe9097e24788a2822f224c00a825f022e04042fa88ff08020e6441b8a8b1cad0e6620082b3048232540e18399025e1d9c4c448ff84ca1f643418a8b1d451f6620183b084cb1f641328e4e9127097c08b8893020123de14886be912709a4397c87d0bea0514397487d88d640ec3fc472f85661bec1488a911d45097e08b810100ca17d412f8013002a355402e88751d3a2a2c397425f84be13c620984f08ad71dd4756425f8bea097c0a28f0084bf11ac81d865f0666123c12f8a91201913c63ba8e50822f0404032811709e210042b580151c9a0604272456b84d213c674880151dea0c5c5488ff289cb127415c890284d31004278411782021a0c3af84870ad5040608b84e5022e0404007806510fa224c65b8269196a232624a81b70cf1224e08b810100ca00541ad8dd290fb045c08080151b9d1bb62c28e24822f040400781170dda20ce2c38d2e8ddb20cc08b8101002a019443e86ec9123162475b487d9d52100472988378302165a419c101022e005474946ed802a1a0c74f4117822e1bb4384c40109ba28ca376c06502021bb400784248ddb040408b86ed0e111fee20383b08e5f3ab420383b11ca11c26032889102011bb624a81b711c21162339c5891e19045e08b8269022e040400788f306b706341ad875e836f1dfc31d877720761fd40db882a8c5b16147f342698f3a0d6c02541178202003c03282690d06012c23b811719b509a6690875f08ee045c780426580ba21d2080c10109ca099403281010d9a09a21ccc2410802411c81d83990ce618b44a046cd892213663ad876f0d250406132810100ca032c239410180ca0994337863d0d9a04021a0c5871fe1040626c86ab0e6e0d0463c81008d9b18f42568beb1fe631cc08044d99fea167474844ad89221d6c20384ac82031aac3dd87370e2e125449384d9020119be26e86168627100440e42658626099402e866f0d6215ce2c385728cdf3f94328c6ab0c2b1c5c39b83188ae7162481540cf818e033a23ec5870b1238fa189c26500ca0c4c1a9858d00ca43242c3858920490c4e355819b0e6e1c5c7f1805d06310996132843b0d06161c7fc8d2f03e21aac38b87f484cb0994189852088e7161c719431380ca161c1a98e3284cb019413286ab0e6e1c5c34186b106a60c4c0f885870fea3fc2212c5871a51099603286ab0e6e109442a85df04ca3f9c1a09018884b2fac23984251b5d11ce248876f0ff609047f186111e0110968068265202d0f4e2c48e2e86a71cbc28c43139a2a0d04696426587ca0cd20f7c3491fe5040615987f90fea294c415863103de0992047c2910201019604783130cde1af403280cc824b17d427c800711fe04941f0433385621f22189c065011e17d427c867108ea11cc26083d306a50bc6203847c85bf3e942c28fa0811f023c2128581011d02be00b829a811f023c0328d8305be01940478079015e3c9216fc0111ce90196032887d066502d619180b5062501962b9806505be0bc404788f6817313fc347855f017201e216fc4f90bea23fc1f08a8d0832145c16f45738b020cce03c82f1011e15cc199857d8bea13e41b58169024b19441f7838b024a11b2199c3331ae915ce1788d6f002615cc0478f4100d61bb22b9c2f1011e3d0427c81691e7a194441b86cc81730c1c4458187017202340ab422d8d1e18540468186811f1d4c04740f781ee28f20ccc2ef0331023e03c822d011e15cc78f4557856214f429f8629207a41ac2ab4573913201e4116808f1e4235ac78f857300161a0c67045738e263b02047c079011d0cbe2c38f02811f023c197822d112615ca047c32f045a023c2be432f80f21c24197822d113235ba384c0130a3e0cbe197822d00f20e946b883338026122a197c32f00f31a3c1f784ff1116061c3a08078865f0cbc039822d1d8a) (ReplayFast.packedGroup 6 0x6b20f7c2f903dd06b61db81ad0f390bb62c682eb0cda1e2c1ba842c84e701d43ce841d0a2e012a132c5871fb907be3a88089090e12841768428836f161c7dc41a3893203be34384b308b203bc1ac417b881e1d620b2c00d19e501c611f8070829b00140bd41018eae411c83d88a0819f126415886bf0dfe03cc3b140b381ce02ca05ec4770a75029e03182268073045401c405989321da40b280ce80a7029c0a680bd00b2068c0098015001e04040db80e7060e014a0dbc1b7000e03a454883330c2a04ce8359063026506de002887303de3312080c059034602f40328265056206dc061888b047e04040ea42658346003c00a8013029a099405341a3829a068c02c4265800a352465d80db0ebe0f1c2cf817c848b178c12241ef84ca354a0bdc59f02f501660f780bd029a029c02c826b05fa2a44248875b0ede04cc139405980b20caa029cd5719920f1c02942fd802600540078d51040a330a132c0db0ebe0f1c028817a840b0f1c0bd41ef829a0746439852282670ffc43486890721016605e814d014e01940e881ef0266081406183071116075c11f80590ebe11dc038413383de07440a680bd014e019409980c3111608fc4398e8f1fd611e403841ef83a207ba102c8e90eee17e20e8c4f3029a432405e80a700ca04cc061830703a2222a099c005000e04ca0f7c5891df904ce24c86790d6a1ddc1fc90e52076016a05ec14d014e019409981ef000a001c159887310aa16e4331906b0bde19cc24e8141027a04441fc83ad02fe0e241c580bd0896149c04583f683a312640e8413384ca01940a6820503de17c400282b30b7241ac2f482fd07a6121c135838b058a0f0409942fd8ebe0f1c23b84871d52005414884270aba03fa132c0650d620992102c1ef029a019410290c90427099c3d8828b08ee12e42cc838a840b21cc13241d1847e08120a6c14d014e02cc032821305fa104c0e888910b1215a469841d1814e053418381d7030e02cc445806504260bf42098475045208fc0e883f288eb007c2c683b705d6154c40b8a3907090fce1f985890ad234b2209c1870452222c11f830703ae02cc358841303a215342c385691a5d074623a8493002a0a442c381d101a634ca249c5871d72034e1ff80d288eb045c2c384738ad23492209c8610b0e15a469441d183e2074438781be85fb0534053806180c2413a109c14d014e0c1c0eb80b300c20194827821305f901662c48d1d00b2401217ec0b3069e018482788ef0b1234740f881f91df9084e445823f0d62148c1a0832b0b0e34647ff805983e20ffc17e405380b2084c02943f38b123aba1ecc4970ef908560dc81d2818b08fc0bf80c4829b029c10a814d002a003c03183d905a6002417c858919990f66031800f209e20ca0a6c065014e018c1ec814d07e62a44053806308261f1435587170e6e0c64139441380ca029c031865106810fce35587170e6e0c6429143d9814e085435587370e2e018c18c832a87a73fbc69382b303e2109c75443538b123afa132c5872015085603280c3014e08541a9826511922444007835b19b206de0db888884cb0d4c03280a7001e004c00a826487771aac38b873700c60c621a9c7f5042909ce2c38ffe84cb35548288cc6842b029c10a8013002a003c6a890511985085603280c3042a137449384dd06a62084779421580ca029c77a86ab0e2e1bac0f882d31a29070e2c683b70d6d029e132821504ca019405380c30386039c1398e231baa23dc6f2427384ca01940e187f5000a37846e783a70922387c3bf85350b7a288c5f58e2884cb019405380c30386039c13280150a9a00543b68005074e003c00a81b704e6393c66288e111b5099603280a70186070c13281a30c261aac38b888b047e1d32132c065014e030c0e183d310e609921ccc013002a355a0d1c6ab03450996355871709221d6c445823f04ca09243a68ef284cb1cb47f141c387b2070c10ac01510b5070e1ec821500ca029c061826504e600540e180b31d5109ce0db872b20d60eea132c26507b2003c00a8065014e030c1398399029a33221ccc0b31a4509ce1ec801500ca029c06181cd0d0609cc74f4265842a0f640078015036e0994662804b08ee236c65d42658ebe11dc46d826483870e6420082b303aa070c38b817f20c6019c183874902b90f6610a83d380ca029c06186ab07771c5c15981d5073308fc445439782fe2202059c0b3108509ce27e8a9104e108563e78065014e030c10a800f002a3a446618067111621d411f8e8f0dde1c5c1f381d484db161c1cb4215842a161c5f58396842b07bc03280a701860734033888b030e09c413684d504ba0d9410a8a230bd508562c688750d6208541dd86db0e7216a413983a2872f162480043178b1238a2138c067060e222c441818683df01941a041178b0e3a82080c71520ee06f414240cf8ab21baa053c117000a001c03281cd02022a4405380cf03de004c00a800f062e0ccc1cc8d3b195e09ac1e3838904e205f2199c5871d710c5e1c78a231b9e393474b8cc3078e0e2412083e3112a1b2443441ef819e029c0808a9100ca07bc18b833306930ffc2eb868910ed0c5e43e84130eea395a0f7c38f1522288c36684af1bc1033e053811702022a44067801503de0c5c1a487d910e637421a4c005074e3a8a18bc005074e393a0f7c005074e)) (q (ReplayFast.packedGroup 6 0x12a4003833103320ad443082c1056a125c29e903d0c760a241778725047e09540ea83d700de3dea0ecc1d91c923b6c7d385fd0cee0bdc18483771c0a0fc42038d8310f61c8c36887a30c9216bc2e24309800e0cc46c18199002219447b941d983b220ca13ec23d0e4a0d9c18441d983b20ddc1f8804d082a246a12ec4b31235077e20384b3104d076619881991065033608283c3019a132c13e4199800a001c1288045059202ec187814b069a173a0cac4070f01051e035836306de09744cb412f8a7a036431d860d050d040e0278d6a805f1c640178103025e3e5c15a849d07fe1f0c37082350eaa1d5c177860120ee1b5414286310c0619d47d285f10e921962097c4970c7a0ad40a383ff080a0ff40b98c13181e018c827819119ee3dc444980370eb61dfc3de8731097e1edc44b845d0c5e210425d83af025e12da0a3c9090b2e08d409782ef0186019c0a3417387fe101c701414792120e5c2cb41038206044e7d38f9707fe166a081c38f0952125c15a810302262024160806302e6126c0a38a8082e70b0424b81731f3e3dec1ff890909ca08d426a817f033105ce15a838f095219dc1bc8a8905de0652089c103101201141778379046a0ffc7cf4103880e166c3a28f9e805f1c6442a8065045a00bc018cf731e4a212c7028407106d00be116806500d6125c29e86290c7600c415a8f1d021e15842f38dfd12aa208443f802f19e100c603588af092e14f431d8629071e12a415a87931082212c087817f05de044c392836902e615842f381d903be32c44aa88210062040a1b4c22d02e63c9c0f0836890ab215438c485f8c6e0cdc3dd485580d6217c15a885510c33e9c7b9849d0092224c3de4855856a01ac24b853d207a18ec14482ef0e4a08fc0ea8f7b0616215242fc85f1f4e166c42584071c09217e03584970a7a18a437182b510aa0c2c2b08e0c90ab125c035853d0c7618a442083370f260bbc3dd817f0e4a22ac31b8f2d07020cb455746e38b1e1b8a069ced101a63b5a38cc8551db21c6476b4855906601ac4578173003a3b646698ddd092a0bc400585811abd211e11f8229119908b611680789087137c17b8846907711dc18d483390663b6241aced91dc2243c76b48099012380a419c06b125a3b42415c9a306d613dc2a5481f819a43221cfc39f1dad0de624e837882331fe408c821e90373774706859b1bfd206624a862a90230dc437b45ff89ba17fa405c00d1cf106b624e81ac9013243c70647fb8e8a3b4a3fac00d07b11f8685a8f9c8fb71f842de47d9801a0d2209cc01d0271013e005804e8f930d6c06147c78f8e34023a2c4970e891bd61f280110de91a2643b86890de91f1e0068e7c8f6f125442f83948efb002c3be471585ee1c523d8c4070a691eb624a80488f433e1c2c28f828ed30ac425f849702011d8e07384fb0fdd1d662c28fa88ea31eb476d474d893a3b4a2e3ca3d15de0eb42e347399b0a16146c4462b880e0904315421f880e087a2cec0110b391cbe008877c8e2b137c82c470f802236222acc4fb054622b41fc86230ab20e5237bcfa90b0a3eb236dc73f1ee919e633986788d93047426d86b788ee1eda33cc679001e1ad62f68697809611dc3ce83e309221d8c3b7848f079e0fe403a4687856a207a33cc683074e008466a816f198117b633c85ed0cff249432845ed803e17b434186138c2633e233cc01f0bda248c7b945ed8bda19ce0dd87f48bdb007c2f6800f12461b4c83d867307f201d42478ee9056a1fc474246738bda003c248876f0f8e0f3a331c5871fa117b634185ec8c431cdc539461581460e5c2f54613801a39d22f6c01f106513c63fc909f0de10146028817c88970ee400d848902fa112c27845e385221ffa2e0c575089605f2067c2b3093203bc06740a7856e029a2c6c2f70ded13ae2c38fca887b18ec21e43a9856a20d477442ed88061c020d6c2b9102105ee2c38d36803f06b410c87a1035a007c1d4858d02f50a4e149829109d505ee0bd82ed0111128e33b891682f7007c0bd43798cee128a1a5c06b119a22ac1a588d506f1168e005869081ab0fe406a459f9b6e0044755459985ee202a2b6c0111cd905be00a816e8ad741dc43d455d85ee04ea2acc48f08dd154e36d85a68a770a4422144a185223a0a24fc4a1093d14c672d80151dc114b60c084e1127513f627e800d0022329227eccc3001635420b2c1651986003c7374165802a0592279cd4f00163302278c0e106ea09ec40d81f6882b24343ed841489d70a547bc42939cda0a4c74544b9897232c400a8cae8973003c0068dca896712cc0078013193912ce658800b1a7912860068011193d127e65d800b1a91124e688800b1b3511d6669800d1c9106ee15981bb037a307a224ccf1001a39b221ac00f002a333a214ce7b0b0a39da20ec2f709c2168a1d1c2b3101106b63d0858d035909ce77c85851df909863f382610c2106b613983b7035a103c175879d0746112417643a98ada159424f83a887a7265c21a427385d6012c13985ed07a509ce17585ed04e5104e15a87c882df0a4448e408382de006c04180088767112418041ad876606b21bbc3770711103e2ba88b285d7163417543f387d60e321e9c4810c410e6e296839a86b313ec41d418b8aca062a17ec3ef0719014e0da805283df0bdc33f855a835b16340f782eb0942) (q (ReplayFast.packedGroup 6 0x3b747c28639008902b600e806f1f363e140138faf015a044c0738e7912263ca476e800d05ee03d467e83f908023824836823f04a204fc7bb4113803a204401340b9901633f2056c01d1f0a3ebc0378f9b004e02b40738e791e52174c76e82f70c2e03d43f38e090da60fe47bb857b207e1ca2056c01d015a38240378f9b004e11c47d6801d0eb102b600e8f851f5e01bc01380ad1e52174c17b86d320ee103473c884f090e17cc32d40ad803a018c8278cfd01323e147d78c19183602e47bb8edd0c221f9c47e82f305ea07cc0fa824480df009c03785f50ce21902037c01d004e066437b403784a2018c0ec83d2805f127431b401d804e044c017801d006e13243d0803700de04cc39b87170992001c2fa80ac817f09ac1e3817c815b42e405f83191da101be01b813309921cdc38b800705ba0c6436d4037826239cc0068cf71f3204c42c287c11f3900760568139003a17d41b8803702820174037414186e210a40088738806f12e437790b90e2e1fe4224401d80c6413c0048475003a1124158849d006d02b60988f9902620dc4280402f8226009c01780ac82730a643d0406f915e01bc05fc7810dde1c5c32f86da80df0a643a8402f879602fc0178f8902ca39bc0088d7d00ba01bc0738ed30d4e030a037c8af0e9a01ba017c0bf07fe0f2c01780e70186051c41b881a805f0ffc1e58299005e04e4061402f80ce0a641ff8141115e3ec42cd802e828305042cd8474828314c415a8140817f0f2c05f80c303223e243a688c683230f2c05f80c307fe132409c4147873e3b8209cc7011f6102fe09c88b1035a0592056c0ad033a009c1c7806b033205443d08199032a02fc78f89331e5902b605681471f3e3dfc17b83791dad051e056802703321e8405fc1991f620bdc1bc8750815b009c05680c31f3e04e40a38f70815b009c0cc80ad017e3e240c88f1e817f02fc48541738716111c543411382260d2401380b30262030c7bf81df02e6380c41b8ed683bf009c0988ed700c6098416e8f7082631904098812482270d2408941d9808a0c0c031825104460dd413a82bf03c506b607383ff005e0ad42cd81419a0239f40a0849d0d8900be76d8ed11dc20acc0178585091e228c76f41939ef60ac477041138226064c0cecf7f1f3e05cc2cd8ed683270e3c013806b02a206640c987a08333121c2f9843905fa0e2c1f9858309de03b426788be8327064c0ca859b0ea1064e7968ee11c1a1274209415189f60a8c4568a8d085614bc1ac4113815a044c7bf8f9f028e16640614147804e22c467b81471dad044e1dd8f890cee3b4c089849d0e860fe411f88a90e4a0b240a880c083230a8c76983f90225040600284870f3610e417e838b07e60f5427783c901c903c624385f30fde228c17e858309de12ac26288be817f018c073855911261d6a056c0ad0dc63db2056c027015a3e7c7b880b901860bdc1bc839e817304e401340ad8dc63dec0568f1d05ee0de476840ad85463b441fc859a806f0ffc81c80ad067900be3ca9038804f009c7d18f85006e3e6c76e80b9004e3e1476e8fa3005e02fc7bb82b1092e23a473c877702021caa05fc0271f463b747c282b501e20a241778044806f00bc0138fa31dba125c00382b501e212f41428629092217ec73c402f804e3e8c7c2802f1f363b7401b80b99c12125c15a8249020239e201bcedd092e3e1404c8063209e33f40c88f77056200dc398877705120a142fc899f08ba0c347948faf09ae064c445823f075d00be0138fa31f0a01ac0178e091dba125c05c85571eed02e603588af19fa125c03582b5097a18a43f88e78805f009c7c28fa3005e22647bb402f90963b72013c02f004e3e040ce8f811da602e46ff837707e235f443287b0817302e419880071f12066405f8f6c8173019405c8f6c817f0ae419b87bb0f59009e0178f81005e02fc013819d8ff63dfa013c06b00ca08b47b68f1f115e33cc7698497033a37fc20380270aa9067603286bb1ed902fe05f8f808227127415c8795028102fe05f81131da5051e0d68e7282273e244288f7e819b3e7c7d586811b1502fe76980bf00d60cdc3dd8f891eda0ae43d640bf9da6125c1c0806b115e33cc3be8d7c80df3db43158dfe8063125c42f402f805e00c403780bf1f2e03347b982b3026616e2066cfa10b0a163c8648fa4817f01bc00380bf0e0e125c38886010d420f8c06683ff04d20f3406184d5060e222c11f85cb0cea03ee32a85f10cb102fe05f80cd01a70ffc26e82690ece1dac823908108b611dc3c1838a819b3e642c28f9d2192163c1098f70817f030c76d888b047e034c2c2858f21923b7a037c06f022620d203cc2b5114901be41a82b5092e01bc4288255207101be24b8f9f0c6e200c3dd4031805e01bc03280bf01720ddc1f8807901f6360c70280311c9200440b183ad103e033439340fb80de03ec05f412f856a158207dc0b906ee0fc41f7800707da0334026854b04ba13d420382fb0caa0bbc003849501e214f406c812f050e39ec07d849081730cc405c40bf80ca3dd440f873e817302e4002800704a2011446682c9132e02ec05f8305047a1064137819d0dcd01be0ec806f028e3e9c37c8e04828f0ddc1f88007092e14f431d81df056a051c14482ef0f69077e24b837707e2001c02681df056a14442cd8255820239f2037c38f03b2) (ReplayFast.packedGroup 6 0xbb606a8e7885bb248c2c7864e85b313247ff42d585221692164c291150509ee2918f7c84eb003c66742698b12161c8194261846a3b82056c0ad1f21097e2f990b880df01bc7be425d8b0e409212ac9350039091606a8fa8845b00540078cc884270ffc34041f78b2643220fac2910e3e1fca0f9c4f50d29078e15a88670f85077e06a8fa283b703547d741d983223e520d9c0150a8506c600983d8835b03e47c041a7855a24f20cec587204d065624c8ef48327161c75e41918b0e406a0c5c88f124d05f624e84af0e961ea20bbc58719bd05d62c38f0a828f125c34e41418b0e40b209cc291081900860108f90826b12743fb813c8257239c3f841138aa616a2081c58701a904062c485871e2903c615a8f1681ab16ec010407f801a29f2022c4db0bd603540c7403781b6110400c852a8043011400f801d01e2380401b8f7d004201fc7b7806502063e2a078c045003e007403f8f6f006e0b4c00f8f7d0ebe0f1c243814d010e11042a04037803a011400f80db1efa01fc7b780f1008a007c01b407f808a24e4010407180fe0cc40924045808a1a0c00e8045004204047c58f8d009a3dbc1ad875f1e423b5423b80711115040e0c683e309e10406022801d004201940268f6e808b011401086b101db15bc1db804b0e4e132c3364045803a3df47c6801d19ea39c43e68ed4806f00747be80db0042018c16e86511edd008600e8021003e3df47ca8037008a3c8417b80ed1c0201347b788eb05623b52076c01d0042007c7be8045006e20a47b7801d003e3e5479082f71ce203b47c58ed501ea0ac43f383f9192a144c2204045806e0074010801f1efa39c40228e0100ce04047b780e7003e0dc47c98ed50cbe0ac446b410181ce22ba022c02101ce018401bc01d0042007c7be80db006e3dbc022801f003a03c670082410c223b52022c01d0042007c7be80db006e3dbc7ca80451e420bdc0788f8b09221f5c25140f1803a008400f8f7d006e3dbc02280ed803a007c0318f8f0b0a3e4c2438aef020203c2022c01f003a33d406d804480fb1dc47c7404581ce007400f8e711daa1afc15881150db2097c37f404380ce007c0a840378042007c00e8cf50dc6380406d8f951efa00dc79082f70da641dc20686d9090e17cc32d84d509c204cc7c540378042007c00e8cf50dc6380406d8f951efa039c03380371f16010c53e84030d56135439b87ef054e021c14382ef0c8618540ad8a611afe05dc0ba837c806f007c27d8132804300dc341802101da01147c08e6f1f1205940898dff1e3e3dfc26f84910efe0dfc23b8aef1afa04ac769404581da00dc010807d018603e408180c3003a248c09c8135008a038209cce030972066a09ac831011239ca081c7c71c1a20c47cf407d81da00dc01081031cea3e9c67c8e051e4a003417b86d30d4615ec2b8807d0596360a03ec00d02c2032456d86cf00f9022617b84df09221aac369877f0e6e15ec044837e820700dc076813502060bdc16584150272372c4468e488273105409c8715091635ea09cc2f709be01ac0d882d5047e0fe43cf4103804200dc0768ce11bd6040c1a58f1d0452090409c89a307f2013c1658d6a82730f8c1f8869f1ad5040e03581b105aa0b2c11f83f9020504d63e38e0d079605040a340f98bda3e5a076c911006d022607c8134806f008400e8e711efa3e547c68f21011200dc70080ed05da3e2a076c37707e203b207cc0f9081900de7908f8d006e018c8278f8d1ce20cc4076cd7f11c2163201bc35b1f1500860108683004200747ca8f8d006e11040768f8b0272380420188e10f1104e6030875f078e0532076c3f102d213b427b8604806f00747be801d00ce3b5402682611edd008601b808901da05943e385ed09b611d40108449122212e44c4909f0cbd008601b808901da05942f687c700422362076c089006e03b4488811281db00dc35a8089803a39c47be8f8d003a3e5467a86871da900de00e803701c2105416580da806f00dc09c80891efe33cc6ff80ed1eda0b2c1208d7d009e0fe4204882a811304e401b817d1f2e02247b987131db105f609c8037124605f47398f9f19ee1a1c76b417d82fa33c43898cd282fb05f40c581910d0e0ad43fe8e6c8323122c768418b9b961a1c6ee417d9c1a051e7bd81930ff903b60108595012e0b2c0d881b308220e740a384ed034e03b416c83b4828f104404b806702d20c8c0ed86c6828300842ca8e0d1f3e340416581b10366362c11f83f9009d04e64888037803a3e2c00e8f9519ea3e3473880371c0204cc27b813f027235fa09fc8a902ce10aa09cc01d1c0204cc26a887b21021b4422d847707e610ac41189a307c63e3c2db869e826705a41b583e307e20fe46bf869f108e013a01bc01d1efa33d47c680371ede3b54158853f0bde1b043f840378ea600da089cf811f121f2c6ff40e19f1639cc341800d19ed036e738800d19e9006e00d809707720b2c1c5838900a2112c070872704f613340fb40898042025c3b080890cda10440c584a6808b12e4224852d08e9009e8398652803b009c00e8f8500de3e6c05680b31e523b740228e09080220da022c01d004e044c02289131cf2003467e80bf800a036c05f4045803a044c76e8f850d5601143308f76808b00740138edd1f0a02b40598f2908d643943558737008a04bc7044045803a))))) (q (q (q (ReplayFast.packedGroup 6 0x28e047804f006e028c06180f109221dbc3ad85870d263aaa078c58901e214ec14886ab0e6e000c37d8287055a0bbc113890503c205bc8648f1a81e30a4435587370df60a1c15682ef120a05bc78c40a38146200414886fb0b0e247a051c04f000a1624051813106e204b429d82688147013c2c48003011e028c078812d8b0e3aea078c37701e20fc4129809b06c207dc13e40f19d6a20bc72b40a3852214ec05183ed05221bec15a810081471bec2c380f0811f00dc027808f014504263699077081a09a207fc00506e200143698589025a41dc72381391bb5028e00280a506e211f2047c037009e028c0618005011e04241b886d30aee058c1d684910ede16241c5838908ee0f8c378882d1d5e0fa407f410982c60eb4248876f05e212541c5838908ee0f8c3788ea905aa3c22047c005011e0dc4002858902a21f14696408f8da615dc0b183ad0d561cdc248876f0efe0e2c1c4847707c61bc4663808f1a4d028e01b838f021204fc0988199012215e42038589020206040518d5b0a76371a09fc13f080e0bc42359047125d04fe2dd838f0922058c3ad83ad02ee04fc04884f5029d05de20384ad06ee0e2c23b81771aae0b546b2417787c6028c31a81811e1d04260848131033220e40a8c5891a7214ec6664109880e0424664816f19b9042629a8176814b161c71c83d91bcd013e046810910b6013c0528593050612d40358304814b0424400858f009e0bdc355873705120ab408481eb047e0292068c4010ab5029601b86ab0e6e1034147828d08d61cd424887a50b0e3ae420385c90b96029433d80d082130424027413b8b0e37d2099c4e115b50426369800120ee1c2c09c858f02660422027c04f086a013c0c9813b034e12d209dc04f006e04ec6fd8e450da60004248857720ee1c2c3b7858f026638dc1ff886910ee17ac1f183ad070a11dc164413b809e00dc2c7846b0e6a1aac39b870d052204cc08485870df60a1c15681eb047e409c20087ab0c2d04ce14886fb050e0ab417781e9115607b411481be809f013c046c015001e214a027c04f10b6013c046858f0b0e1af471c412d9c6a1f14721408d8b1e1144148804f006e0e3c37d8589055a07ac12790cb05c643242548de9054e0f6a027c037009e164c14184b500d60ab435580c30e6e1ccc49e808d0e6e1ccc33790c91d5d013e2c7804e811b1af48648eb6809f013c04682910d7a432419d408d8b121af486486fb056a3c42027c037011a013c2c78900809f163c36985770d561cdc248877f0cde0bbc027812d1ca2023c23c90c91e1904b6369907b092e23ec22a82f1025a0a0469580fd1d59013e35587370e1a114407488ab0e4a08a411f81f50b1214ac8648ccd06a6356c203804e811b114407480370266023429580c2826700dc099858f21920544148813b050e15ac6ae41518b1239a209dc291050e1cdc83b860710f616f46bc4133806e02363378451071e12443558737050e0a444178e51089e01ac29e4037811a00dc00c8191124604ea046c19112463c8401b801903063e547be8021011a02b602e8282811b0bdc01082a11f16138404640378322248c06d8191124600dc7c68f7d0266019c35587370042094c11382ef050e097c36c40378322248c0c18e01006e3e2c09980671f2a036c26d87cb0bd61aac0ff80ac8277019c1418020826706440c189231f2a00dc7c58f7d1c023c8417b84e11daa06043c286a90c3e0fe420187d5015a14dc326408d9ce2008482c82f3050500de491819119ea38047be81331f1a00dc07388ad011a0f8c6bf800b1daa1a7c1af813a806f064449181831f2a3df47908151000a3b5401b855c82a306444918150826706444918cf503063b547008133012213546bf800b104105460358151004105560af815483ff1f541fc825303fe0c7411341919246148c4918521009a064415f89230306161c80d8ea10b0e3494007853b0186039c1b885a0823f134408f411d89b612443bf876f0d6e04720c8c04d03210a0e129886f096a026c14182268323064415f892303063a9c2c485871d3a0bec0078d2485f70bec35587d51d3e12443b7877f09b6267c08e85eb07a212c41fc851503fe11fc33a83a10c8e19343f183110ccd0bee74f87cb1d4506460c882bf1246161c80590110522005435587cb0df61cdc80b82ad10da294217ac48715dd0afe0c1892301220afa0a8c253013612d443782830e4905261f888ac811b017c046409180be0fc44548149013a22b411888d1088a02420a4c05f07e222a407b88af0a56054404e866b0a8a052409f82530e49054602f83f1115203dc457852b013a19ac2a28a36811b054445684fb033e026c0468154857f013449182f50bbd080e1ba82bf04050bd649182f50b0e168412f901085eb01ac2c38191124634943a787bb05f6026c11482f506ed0bee491901705f63c0a0c8c92303060642150c59300d6094c437879705410c1608482ad05ee239217dc4990c6d0bd61f1869e85bb035467e41838306248c16e83ed1fd50b762c48f7c8307060c16e887303ce008205cc0d5017103de00388a907e203dc1ef418385ba060a179c05d1afd060e491818312723e320c1c92305e63e2c73880210b26094c864888b010e3e4c790847909ba14743138cf5030635fa179c923004200dc2c9825321921aac39280870c41) (ReplayFast.packedGroup 6 0x2b403284f91eea10e439f40ad8122066400c86db015a0244294858101a1038e1bb826b07d6152c27380d9882e0daa068c4290e461ce2056c01d151617cc3d0409181223e6400e85851f3a028e2f98a8a8123028c00c801d1522024436d80910dde0acc38b873714a60c641428fb108520bdc033857e81473dfc04887a0813b2a2c00e4091890e0c6a03dca91003901a626d8532809f0074010404d81aa3b7201bc5870b123aea018c54903410066018804d003200dc00e80a30f41006602680311f02013c00c8ed31bfe00dc00e806900f63dfc0a885ff130e3c7a03dc031009a3e04027801919e601a40058d7d006e0e3c06c809080d300dc018804d1f023b4c24b8dff00d21c147bf40698a3e00da027c037006201346ff801d009e01a47bf80c30bfe3b4a026c04d013a01ec25c409d80f600c404e80031bba006465880ad05f2382c0688e0d1c0e0c946e582a7023e04c2068c07b006237740568255006d02b6018807b006e0f64702409d809a00c403d80d11c0a01ec0188cb1006e027400e80ad1a7a038c4428e0d0e6e053a068c03100f602747018037003a01a4061816d1bb90276078807b006e00c400e838f013a381449a809101a1027601b8031003a094c39282ef00f6000c04e8ddc81e300c401b804f003902761de84bc80f7013401880f1013a04bc03d8037003a017405681e704a60d8411382f908620bbc0aa8475054e047c09d84010469055601b8031003a04bc02e81e700f603c41b08431015a0be404e82a7023e1b3409dccf71f3e3b5c7cc8e731f3a04c608a865d052a2302097c12f006203c403d80e7006e00742c9819f04a6019c196809b044e08f41818279048e17842a883fa825f027406180f1082a00dc018801d04a6164c35584910e6e1dbc09782f7029e0a2400182ad06c2026c2d881e4825f362c7cf808d1f55027603d8037006200741c7812f07e20cfc454809d11a208c2097c07b01e2034601b8031003a01ac068825306c209f404d40f180f6038e01b803104a901ee01880e30c2604bc071807b026203c2052c401014903c601b803101e2003409d41518802125c0ac87c68277017400e8253044e0bbc73984010a4a0982098c58100f504be07180310c2600dc03d80d90062007402e898704a6030c11382ef0e123b5c36f812e81e3340467b892119a5038e03d8031006e04ec2c086cd1f2d036601b8031003a0fc402f833f0d1e108c071407b882a01ea066c45d08b2135423b80c982620f7a052c4951076036203dc03100f602940668d83006e00c435186010191033601b840100621a8c30083cb0cca0332052c03700f600c43518601014a360c064c08d1f41029603d8037006200741e589870cde030a03dc03101e202947cf8f971b0233dc44280c90e6e00dc3518571006200740f3819f029e000c04d8ed704521ecc47d807b018613540aa414f806e00c400e8069096a030c1568720826304141f084170a9503c601b8031003a07dc0528f971b0239cc2ce8f9c814b00c401b801d0d561cdc2c9806b04a60d8404d8725047a0bbc1378387051102362008680809f01ac1414031809a0234018804f0f9d01a60338282809f00dc03480a5009e053c01b8069014a00c407881f7065610042c38665200503c601b803101e101a60528031009e01a43b1834080d300c41a0832b006e013c03488268213101c29a8ef881e30cac2c384ad1ffd00c62c3803102620294027803701e2039c34d8dd705220a640848e3c81e300c4098804f006e03c42c381511c723904033825309b6089c6f3816385de20f20a8c5871c7238f472088511bcd03c601880a50262161c0fb8037069238f2018c131014a013c01885870ec638ca018c131014a161c1f68e33009e019c2c38037071e024471c80311c7a094c1b0809b044e0c0c078403180ce161c72080311bcd053e073847082630294098804f027f039c1b84131806e1b3409d80a5006e013c1f680670b0e04fc1298227060604c4810413f87da161c8169029080e166c787413b923600da098c09b06c200dc1c7809101e3080c11e40a588fa162401b80a50d9a0972052c04f014a034627d804302d2067c1ac40a58ae6162401b804f00d2161c248853d092e3c52047c589011d013e0278165009e029406880f104be3d02078c0a5006e147c06140d1809e23c4052c04f006e029406880f11c42032c71182f90d360a0c1a48e2681e3034401b804f01fe01ac4138e2281a3013c18b40a5809e00dc078813102761a6c17c8283092202943b78ff301a2053a09dc4910ede04ec06883ed0cde3ff209dc38f1fde04ec51481f7031504ee7f785351de904c60788131009e00dc09d8589027d053e49c9006827f12443b78ff5200a03445489008827700dc2c483491fe904c6027834f006e013c2488131027612443ad82490b863a4209dc4910ede0c4c7fa41318eb634541248d1681e303c4027803701fe161c28f8ff881ff04c40cc40f1809e09b2071c0e3085e1ee2052c6cb02c5028e2c98436811f161c69a404f811a023c0278005006e028c05280c301e20dc41ae800301fe0426129892b044d03c60788dc91baa05b46e940f18da641dc14880030b1203c437d8139050e0ab41778227120a07848648e4481e338d471d816d1bd10296051813b009e028c0028037014a04c41b8835d0211)) (q (ReplayFast.packedGroup 6 0x152c1078a17078616b2071d0a314de16146b3404389aa0a341b5402f8292010c8098dbd1ff602040358207042e0fbc1f182290d5e21647b08263206202d481788930f7a00bc78840b58bee2a2a021c0810afa067c0d180e30086081c10b809107c608a442c8f6b1ed237e408c8f528123081c048826b07d6139c34a404380d6039c27d88ad054602d402140e38306038a0d1cdc70436081c04882b304d609241f5854b09ce35e406c836b05ee371408d88eb1a8d067e0408da70436081c10b83e3049208a442c8f46815f02bc2df4149829207840cf8081040e085c1f783e304521abc140885904c621c20cfc081038a01ac2c2902d0bee2a2c44990290f7a00bc7874149829218b415985dd0e6e1c8c13c4149810215f40a4857d0436081c10b809104d60f8c1f582490452152c27380d906d6046c0cf88590b0a3d8c7b381191be9067e11185850346067a0a4c081040e024413583eb0a96139c06c836b02361bb42c2900302923ffc3d1821e84c713fc32540e584d2039206cc4ef01b1092607384fb0c4611ba123c18513ca0ca2040c6e90101058626d86088103058404082470492004434881511e0d09260a88db0848f05447f5408181020584124824704ab004405442499ff6369c11dc0111235058604081610b0a092411d869102a21614781424982a23f9a0b0c58502c20204054823b8022003465582a1060206320b0c0810b0a09246d140818dd20202097c6911e0502ce0c289e5025e0a92040c0b3010202a43c882988167020414a85410f220034008825481030204055c23903961a944f2823b054902061318ff51b4e40041f2801104e602cc1648f4708ee0584055800105161b0c0404273a0020f940089009043a3d1c008801f1fd60b547148401095e09ca16ac01f1fd622c468e87df1df90b2600f838b071a050c2238a8707ee230c2814263803e18b42c282630f223462131c7df1df105263918da281bb2bbc240814901220fc408d826311a2037444e423f82de41ac3038485047d0afe2c28ea482ab344c0aa8d9c855b00340088ca6853300340088cac8497092c14c8cc882430484130428d87f210ac1c885650519027e372809f1aa50a862ba83c10e4d0a66125801119510546025879d02a21fa2147ce550b0a396211fc23f1d6d0a361d68726850f00440058cca850316146dc427d8022002c66642798b0a36b2134c38d07160f142a5426184220b1c1fa83c7031a1d7c1b6880c84bb35c40d28d7481df0ac424b80ee80f3126403c42558b0a32aa125c00d0016355a124c59d1ff1091e0d28dbc847f161475942358b0a3a52118c5851d41088e2c28dc082ab3fb47f28fe702aa3f8a105c48706e21e6c1c581250286080e2238a8707ee230c45d41ff8a960416166810483ef237421941f58f161e344d141f3856241fa0f5c067046e0bfc11241e98562153a0acc063056e089c0ac8222820f041c05341e78e2e1eba0f2c43d097906fe2b181be83c3404c2c29010838b16147fc41bf8aca07ca08fc2b1023d03ee083835709ea03ea0d6c24b0bc9069e119820b038905760cb815c834704646e141a18aca1064415402b8056088a0cfc5811a89047e29f8497023d064600583d8824308441e380170241062e24a874683070a6c29c82d2830324240bbc6b90a6505be38b8737077d05b67f5881902d9057603584f7060605720b6c585200905a612580670c8a089c0acc2330606035a0aac00b0585006e379801a82a3007c2b7408f811e1bf207cc01f01f1053e23e87808073003401c40f7856a068a078c61d0881038619880f6817306d433c40ad80fa3dca048c48305f901f637180188043008403e8e05003e380400e80a3012101f601080ad00fa380400e8beb012102b600c80211bfa038405680b881c3008470680d50a16380c09e8e008173380c44c8dfe815b008403e8e010042383426d81310972249a03ec07d0042024406a86991c110246010878080fb0084706838f01aa142c09e8e028043024401080ad1f1a077c03981ac804302b400c802101aa3ddc7b7859100fa0dec224407d9ede03547bb80730d2e3dc2010c0ad00fa02e40708beb0041038673880211f2a03847c58f7d0a521c8c6bf8aef07e2234a070c11d0262036a05cc0e101aa03c434180b881e33e14076c0ed0e263b72076c6971f35038603e8beb00e603b40568f7f01c219fa076c6970d0604f43e3407d815a01f407880650fc2024407680910b221a0c1db879d00961c9c1f1847710f20fe41e7876b0ede42042488459093211d2098c4db11bd03c67d8813101e204f626d88e30f3904ee06a8fac82631f84078807301aa1bda078c07d015b024400c801d015a03c45f58f731f023e9c0988f970dde1c5c39b82b3063202840338f2482630acc29f906b02620eb409e8ed8826328f473a87231b0503c6052801901e23dc424a8019070235ec2b6891a81e3029407880ad0be20272097c2ff0475047e303906b062a0e52078c0f11efe160446240f191323e7c24a82b30616030c03380d0815b024416f80190db6029405680650fc10346449872c819b159420b882a815b006436d87a1015a0344035801d0ea20ac424b854f0c0e0332068c0ad0fc214947d840ad85be024604880ad0be6007c5458020815b024400f807c81430bdc0f7841d01423252048c0190122) (q (ReplayFast.packedGroup 6 0x8a40d241a78d1e13fc2af83071116061c1ce8618834b0f8c42c41a38ea615f405a819f871e3ba46b084570e5e392a05acee50d06007c77480b51dce1a5c66a800d1c9502d604b80731dd6161405a8eee832f342c2c28d0e82e7161470d41598b12055e2c38fda828b161c7e04143a0e61bc203cc1b500fa06dc03c81b500fa050c05c84ea8287161c0da807d1f82161c0da807d1fb2161c03c81b500fa3f2c0da807d0b0e050c22b89070e6e051414282911d0d051615a8eea828706d42c484c90526078c777407980f206d403e81b680f306d403e8145036a01f40a1801f0cc6161c1d28e871dd601e47ee41458b0e3f620a1c1b500fa04ee0a185890b0e04ea0a1c5871d0e3f0400a851e82773f4407f8fda825f008400f82191f45041e01781da820b00bc09d40fb802600546ac40e58b0e008206ec6eb207a1cb2055c0dd01ce001400380470836070423284ef07d6039204fc2b90d56079c0be40818e1e39ea017c6e9005d00ee20d84e2805f050c040803b005e081c02183eb020d020601d80ab005e03ec10382170102010c0ee8233046e04140a28041015e1f7406b809f025e226415988cb11d637420a2c02f0076010c0828e8f1d363a4c02084950c56373a082c03b00d63a8c74b81e51d6902ae01d80ab00e6041401740ab815600ec01780fb04aa051207dc2170466081c03587dd01f602ba0a2c03b040e085c0ee823704660fac01780810156010c3ee80af020e035c04f81451b5636cc6b882ad01110516017803b010205ca021c217046e081c1f783eb00d61f741ab8042815702ac0a1c02f0076046e0398105812e02d2060c1710eba1bcc22540b5828a012c307866c815700ec0178207042e1f741f78233046e035c05780ab09ea1d02055c02f0076020410b820703ba08dc11987dd01ae02bc04f83eb07de01ac1ab8043020e13f411483e3008202ac6ce88591e7902ae017803b010202ac42c891b1e8102be1f581fe815736946a08da1103236a2021c58b035a105c082840a8083085c11b82330fba035c10383ef07d6010c15b81070e4a01041a680c10832041408d40a9842e08dc10383eb03420564166854b053a285c312409f89ee065c181815680870a6c43f8047083602bc0218504810315f40cc403b8dd2050c374809f00763a4474e802f01020694754403b8dd2050c01d809f005e02ac6a980b5198a002c05440ab815600ec01780b502e70694097c24b015100ee374809f005e00ec03a8e8e8077027c74a8d5107ca00bc0b98e93092a00ec3c786b31b9e3a5c0978e6082e7028c2648e9682df07e477a409f8dd2027c0a1c02f00eb007c025879d0912050c253843f00e9041e163821107ea1d7c1e38815020d027e374809e82ab1f740f58168825f1f74050409f813e04bc805812f013e167c7f88155034a40820aac47b02e504be0aa809f1fce36b4008812e82ab055404f81a50476368a0aac09f02aa05bc01790111b5a0dc43cd801101ce0f8c7a78f0311fa20fc42c416f805e09540b74173805e17cc3cd848702e60b120b7cdb9014613246e04155813e3f9c0178ff901460b62050c221046e05a204fc0a1013e00bc05a82ad0151051e0318146820f186c2d640a1813e02ac0508255020d051e015811f846609bc0e34107834a36d2015c063005608dc08340a1813e0954050402b8056072a050c0ab013e06940508d651b7605bc83587c2814300bc3ee8beb1b7e0acc1d1823702d2097405481ef0142107412583f91a8605fc031886b209d029e11b8158813f00bc05580a7013e038e3ee8120813f36747f183e51fca00bc6898155013e17c412b876f1e7a0f440338187060e135432c87dd06ad029e01780b5014e02ac008891b1a2e1f7c77b40a7805e029c05ac21107ea06343af83c70c360ecc2d640a79b3e02ac6d0802f194a13f43ee819b1ade02d46d48187060e029411b80a71a8102d626d8d630572051a055c02f01031e6c243814304060e2a017c02f016a0202048c05d048d02063748151005f02ac01780811d4200bc15f8081810200bc0718e9901223adc08f8e588123356c10383ef012204242b284ef06d6046c1304091840e085c11483e3199a1a7c0488dda81c700bc071858502db3a5408f8e5481c7081c1f7821b005e038c2c28eb31d2a09240848e670aca03642778eb906d60fe408d8dd70762395202bc21107ea0f1c09082e705ca16b42d5827f00ad04261f5851704d1038e103821b005e16147598e951ab20a1c2be82491d7a399c17b87e71ca90206040802f1d4a038c3c88e99047e0a3a071c081005e356c13e8e990d220a3a040c02f0462020401781a5046902060408585005e1e447594081805e02042c28ccb1ab2168c72a4081846a00be374802f010202d603981a703ea0baa021c54910d500be01780431b6200440548fea808700bc02182550c59010e13c802f805e010c0718081040e0f8c10b822910b2226410b820707de1abc22881a720023d1c13180b520121e340a4816d1c51038e040802f1b4e047c6b440438102085c114820707c600bc23c80e3002221640848a6f0b0a3b3410b820707de1abc22882a1034e098c05a878d029212440d5875b00850426040820707c6085c114885900220fbc35781a708a216147a18263016a3ffc3c6814902121bb20a4c217046e081c0d081590233) (ReplayFast.packedGroup 6 0x7fc0fa89bf0b1e08042d382a914420aea107c19b00e9082e00b81e58b0a3f020ecc5851f8211dc006877a825f04bc7c6417d82fa13ca0e7c00f0211072e00781c7802e06662c28e8682fb00340088ca2827f16147ec412584c2063406a83e3002a050a07fca210b4d009e85e800f801e18f42f98487003e009c05180ff024a1e9c45188bb071a039c03c804f073605f428341258f36028c013800f0c7a17cc243801f027e04942b185670f4e01e4027839b07ee05f639e889a827f130c3d34125803e12aa013c5f31516003c243801f027e1d7c092801f090e1d7c09f802f009e003c07f87a701860eb43398165104a3bec0138ef4824b00bc027863d0a4604940f888f2824b00bc02781250a8e393a092c2b103e6109c46540a7864e0c7c1124071822e39c2007c25f001d006616b807c801f029c0078e8d0f823444006801f1f8e3bc4243877a801f029c3e086cb0f360f8c0078227024a227c00f800f00e200645488fc2824b003c092817c80e3003c09282f900e2003c11382f90de21dbc107801f09923a043728d04824b121c2e682f5024905f617c8071841e01d2007c20b0dd2121c1c5879b07c601c41d685f3003e01f403a800f0eb61dbc1e884d508da123c5f5822b07260512007c07d001e3a0439d8f6e801f05f42488015001e33020beced108922092053c01f005e029c0298a91009d029e00f802f03b205f405384870ebe333c0e387751a3d05f6053802f090e1d7c68040a7805e029c73e87df1dc1029e0128487038e06643cd838b07c60eb4230848f1176135483a8eb10ad23fda050cfd10142029c7e98e8500ea0f9400889110bae3efa053c0a7042d055e3748d930d461244300875b02ae072c10b828b00ea1efc177822f10ba0e9c02f86931f7d055e0ab8075034a3a120abcfd104520f9442c8e8482a716147e8411f8b1208aa084c585002f04240ab8fd5003e3f140a98075002e017c3748d99023e13620abc15300ea055c0f286a3092218043bf817d1f8a1a0c68781cf1e7608ec3648fe0839f1dfc0a981cf00e908ee00b805f02a601d41838187145608a46cc869f07ca3f6a0f2c15702fa3f143418d0f00161ba46cc417d82a601d400b80a500bd055e7dd815300ea005c02f8f79017202947e240179dde055c00b81d682af055c7e2815300ea07946cc8fdf1fb6084c3b7811f823e124200bc25902ae3f140f28d9900c63eec11d8d0f002e3a2c00882b502f908ee17781e51b323eec442812884470b3c82741e58dd204220abceef0d06343c00f8fd51f761f34745415382ae3de40f28d0f040e085c1f8815307c608cc6cc869f00be060c0fa81491e76055c7bc86e91b320694745410982123f6a0f2cfdb00ae04220a9c22903ca085c7bc411f80223a2a084c5871ef1036606c818302120dda03ac0f71b22047c7de806d00ea054207bc0f71f923ed43748f71023e3ef411d804b04463b9a08fc0f71f92047c683872d0486124208fc05709d63dc207bc1531f9503ce07b82b5092e0b8437d80f30dfd00ae031811f0fba00aa121c00d1d05054e7da85871ee2007c7de81530b0a3f3c2f984870f360e6c773849d0485054e12381531d0600540068f71101e341a0a9c1531dce12443ad801f1f7a121c155424782a6082e00f820a848b12a486841538b0a3f3a018c15b0062054a11fc23f1f7a100c7e1423f880e10047e6423b89423ed2118c079045700747b741dd805e21d468441c98aea10b448a4173893208fa02fce1701ca37340e48cb3001a05cc02f8e1303ba2fac1158e110b6a1a22115cdcd039232cc006805f1c2608ac34b8e1483bb08ac70a8e1d1c2e37340e48cb3001a017c70982c30461017e1158e1503ba017c69f81c91966002c48d89251c2107760ee84e91a7d077611d81dd0313046c0c4423b8016072465941dd9c2208ac48d8e148393098411d4189812e01cc0ee414f8b0a053c072802f11f208aa095c49d056a04aa0a7c14f005e386c0c48cb9039200346ed41c9829e00bc70d820103920a2c6f4891d1c5108fe15a86848457383c70b82271c3a08ac6f682f7003e38442c28e1b014638641bc8dde8457039c115423b88c6008211ac6e9004108ae1b8817382e6385a00cc8f90031089e49c82270bea007c708822b000e377c707823509f22a341f083f9047e10ac2a8823a847f0fe435e84f9003e089c70885f50baa08ee4538658846b2a441138e131c32089c6e6801f1c220d2400a8011004208c63748d3e8457089c1158e1b17d6386400f8e11090e13242e68e128457089c2c28e16844f00bc0298020844711dc3ff421f80420a6c0f1421b91163e2210acfc9005e014c7cb420f85ae0062101c2e505d207220ffc06b013701f404d82530552089a0f7c3450919079e374857c83cb3f6c1158d9880cb00bc03241e381aa3dda0f0c6330e6105ee01782b100420854142407b82f60784017805300f50786029802f003a00842c580632192034416f417b82f607840178053048a014c2c286b102090786029802f009e05ee01780530b7605ec0178053004208642c28beb1f2505ee0108f8f04323ea2083c3b7020e1a0c0bd83b7020e07842b488ec83c30edc0c9810683bb0bac336845306ea103c21641c7802a071a083c02f020e107c01041db843200820e3c05304e9071679d81ad8b0a3cda0d2c217040e)))) (q (q (ReplayFast.packedGroup 6 0x1ddc1fc81bd21ca40ec02d802080a300bc73880531d4d00ee1c483e3071611dc00283a7006a0064158802f004e07dc01d804d0df6005406d80f1029a0082026c0350522021c0278beb1f2900ee01a8027003203bc1ec4037803206c40134035812600dc0db8037003200d4013803b0b0e34640f880dc8077074401bc035000a0e9c01b802708a200640108f7d19e6125c00e810d01d214e412c845d1efe136c10d4035800a0e9c01b827b0ebe0f1c0028037000e014401a8021003a0964110814d01be265c11e40358ebe0f1c002818d006a1704293858707ee06341f1875f006a00640138497078e05347f8871d1c4900d60c683eb01c2009c228875f078e00141d38037000e03a402880350306068403782cd04d900de00c8027012600bc00283a71f663ee42c280170fba39fc09087f51a05009e01d8027005e0134073801f003200140038037009e00847be8e6f04b2075c04f81650022088c6be403781a200da01dc03b006f009c017804d001e00da01dc081004f024c02681cb004e013404a80e7003e02ec046804f19e200ec5488f7a8077008478e82f7014e01d401d8047070635ea053c2f7004203d427083f920b235ec12c906c811b02a4053808c81fb1ba4072408d811a1e44071c6e902f9023607180750f2212443b780071a161ba465183e5011a084c42c805f0a363432053c0e30032029c0f386e91a22328c17b8723025103e62c28d0a814f03e400880a7039e3652053c00f014d03e6071821107ea0a2c0e7889b0afa110c7ee40bb804e01340078017003e0a5405d801881cb16146ca40e3801e039c0e240bb83b21692013c04d0126009a053c007030a279405382a48153007c05480b5839e3f02054c01f000a001c14182d7009d025604a8005000e0a0c03c4095809a01e42c480a3002d013604a804d015202ec05a40bf9f1a00bc7df40bb812602044398fbe816b03a40498e85005e176a054c04d016902560498fb71d2600bc05d8f80809b013404a8f8101763a4a04ac095009a03a42a685da812b020402680931d0a02ec056404d812600bc742800505ae3f44084804d1fa202547e9838f01d2069c37482071b260e6c00880a900be115c17840959fa601d41ff86890dea0252026c04d02aa03a2026c005009a0b5c0a9404d800a0132055c07301f1020600c82b1005e034404081df011e0a2439884c72076411c2c580ab19f20dec7c681d303da04d2055c0d1005e0354097801905620a2439890e50949023e2e88020810300bc00c801f001e02ac36c82950fbe00bc00f804f0042003c00c82b1052e02fc040808f110d02ae017801f009e008400c82b1050a038c398800d2076074c047c1ed0156003c047826b0b1609340c6875f040a24a2068c0bb01a2039400780190562109c0f881ed052200540da82850e6e17a402a808e81cb003c0da807d02b1038e35f801881a302ec05ec00f04d902ee19580bb036a01f433140bb80320ac421381f103da0a4400a82850e6e161c2f48d2f00ab00141e3875f017a015205ac58710e64042052cfef05223aa2045c81d0ed6420441d88bc808300543b6402b80560102042c0210306013a026c2d7002d00660428845000a001c045801905063bac0e78ee88033022c0268079003a006400280b505ae01d47748e4b0f221f6466a408b810a013401780e9001e022c080801c81170214074804d000a2a2c0458467071a0e2c3af831b07c60eb484c83f9100e053c6f3408b805e013400c80e31dad021609380e7010a3c3c04980fd005e161c2fe4085809a006400280851e16022c052801d005e0b5c03a40a5803202140ba408b8032001400382831dce00bc2c38ed6810b0134002800701163be4042828301a23baa042c08b1df200140528f1700f6021411240a5809a022c4878f1281170134052808b016a00bc11340b5800a01e477682d70039022e00280070506022c01781550211022e002800701ca08840eb82590c7e0c84177814b10d602ec0b3842104ee08f4045838d08ee0b342c38ed31dc21a2c0b040a5816a01342dd80a50207243c77f40a5809a222c0528de104a23b8c0178053003902d602685bb016a222c03d8079003a040c128802b0211040e374804d0206098426c849f0921040e00282d71bbd02d62dd804d0b0e0074487802f000a0b5c778404d800a013401780b4809b040c02681db1da9040e00283a7065d038e00c80071dea1624786800f01a23c2205ac2d70169006e00780168033006c00c8ef9044a19cc76d401b803200140714019800a00642c280e1003600bc05a8017001e067a00dc5850036161c0108edf0382011c05580e909ee02ba00dc01b001e040c2c280930036003c08180170b0e0412081c0051e263c542c480d501c700bc042c2d71dd5006e0028019020604b400d802f1dd23bb477880b51dd612544218e4b1d86161400b80e319aa003404280af05e2068402f401b8206068c76d8eeb1e1e3954148856904ce337c00d8f02844f161c00e41a38b0e0132081cefb1df2024c771802f020504b6032812d044e001416b81a2844f01f4768422580fa3baa096c1b500fa1e6207ecec301ce3ba2024c2b9093a012201bc0370851031e01780c70b1210a2063c02f025a39ea04ac00d1b26203c684409390ae01f201cc093012a031c0af8039102603f20ffc1fb00d6) (ReplayFast.packedGroup 6 0xa542d28eea805700cc01f801f00a208c401f80d90055014602b802b80a200ac01986e90032087a028c03f003e00cc03580871f8236540468f3709f622b4151805107f23ee40bf85971dd50236019803f1d0e003c0d280170b123dd2043c033039e00fe0158033007e1d4c6c94005800a0772018c0050061020600288f480e7001430a4061800a0182038c00520c101be002827080b700148274051800a0c8a014c00500510136002887e809700141694009800a0022021c00502b500fe01580331d0a00ac019806b009602b4021803f009a3cd40d782170452205c0a4805f0d3e015c684404d8056012c0d280ac808700ac02580ad005600cc7e885850086005a025c02b0066198a015c0330055011e0fe858f01fd00ce0ff807c805700cc0238017005642ea023c00500d6085c11982370dd206bc0158d8d0fba02bc06b8e7f02ba0694797402b88a201ac0158073012e012c336811b03dd00ae019802b1f8204240028217046608dc03581af0dd2363c3ee80af01ae3a040ae81a51e6100fe1f1820680570014019802b10fe0982015c00500d600241c78023006601ac0d7821707c608a401981830dd201ac0d782170056205c6b081491d862164725402b800a00ac24b838f00d600cc0048217046606bc37480570046060c0fa8149007e06fc08c8146807f005c00981c505ee137c01f83510ef21f4422f8d950b66342a015c03308a200ac002838f00d600cc0048261004500ce019807900e604ea019c0210306078a00cc5890b0e005c0078fd0802700cc00980191f8d00ee11f85b4806f08b43094035857601f2013c7d301320082009cfd71de2009c0098d9b101e3a343fa8d10802700d40098f7a806b064403740138322344424b80130ee61d7a00cc9250032062403a4019800a006400f8fd710ea124c34b4033801e00ca013cfdd0b0e3dea00cc00520ce099411a4007860e1ba42f886690cad001600283a70076024c01a802708a20064003801708ae00dc15a86ac806f024c01d81c7000f011c00c803b012600dc00283a71a0a3a0408a80070c7a009c01a84510582115c25482b502e6233c02682032199011e0038beb004e114400c80e9006e00ec049803500a2225c23b838b075a011c686812b1d11011e013801908a203a40038beb00a2225c23b838b075a00ec04984bf0eb6011c3a28074808f00dc01d8093008e01560be849080a300640138497006e001c01d80930eee04348238d0d207214443058074806f001c00283a70076024c013845100321d7c23b805700a2125c44b8777208e01545f5822b01d214442c383f9006e36547ec855f207203da02ac027003200d43af847700ae00ec04982930ffd014602b8005074e00ec04980511edd001e00283a70076024c02a8071000e3dbc02b8d04800f024c01d8007002e016c02a8035004e114400c8497010201d4043818d078e1d7c02b83ef0e4e3dd414982a706e6130432e8a62810f00ec0498071000e065a040c071012600ec003801701f2016c098802680e3024c01d8007002e009c00c8071092e04343b2819880e3024c01d8007002e00141d381e4800f00141d3803b012600d401384510032020401280070fba43340388e81022a0b0422b824480e3009c00c8081004a016c01d8093092e04344cf80750b8e01c2003c05b00aa00141d3803b0126009c00c8f6f04560434003408180b6015400283a70076024c0408f6f045600846788007078e1dfc48c88b91cd9020602d8005074e00ec049802708a200643ee81211a0a03a4040807510a205546864081803200ec0498005074e1f740908d05004e011c038c17d07b101be02b8d1080b7024c01d805b0032009c00283a71f8e03cc01a405b812600ec746405580aa00ec0498027003200d4028805b112e11dc3af8d1107160eb40958e8c80b7024c01d805500a200d40138019021a34443af84770bc63a3202ac03b012601540ac40078032009c24b803b0126001c02d405580aa014202dc897133e117423b807509aa032202ac03b00f2024c013845100aa01d40c18377015e03340744055804e006401d8079092e024c01a834709b6017c0b181d680a3024c00283a700760512023c0270b8e006201dc035004e011c00c80510ed200141d382b100761fcc00a82910b0e109c39b81ed03e217a402a8d24807700d40138047003201443b48005074e00bc02d8cf5078e021401d405b805e00141d3804f006a009c023801900a21da41588115001a1fac7c98beb1f2a1b0401a8019056200bc01387f121ca1ddc4cf80851f150146023802708a200640748035056200bc028849700b602c41c989550eae143c83d907702160f74087828505120ce4168860d03720c340758b970e05014600283a7005e01c2023c02708a200640748005074e00d4158802f075a0e2c1c4847700b600ec1f58051050a021c16684f7008e1fcc08b4051805e00141d383ad0076009c1c584770e6e1144074805b147a03c435540478042011c027403b804e114400c80e9071611dc02d8005074e00d4158802f00763a747c587f3002a0a4439b88b70bd234844268054807700141d3803b00a1016e01a80190562009c0028497112e14243bb877f07f2439481d863b02220754062817a80a30e241f1838b08ee009c00c802f006a001400381f700a21fb444b850907b2)) (q (ReplayFast.packedGroup 6 0x16c01788f319e900260c180068007000c004800f0201000e000800300161afc05e80088017000c000800908d606e481d86ea8007002400a80028013002c2f98001005e0274004400b801600040178021001200740eb82ef00c6004415881f303d20a240f6906b0e62131c2c5813480230004017875080170004017800f0f41002600f8001005e013c7c7858501463e4a003c007000a0004004800b0022161c1d585691fcd0046000802f0756013a005c009000200bc0108005001a15a401780210b0e3ffc712824109a63be2004c007000200bc00580210b0e1d4c004826d1a3203047f3400b809a002c2c382dc80170eac6924009800a000401780090041001e0028007000200bc00e8009802a122a003c009001e001c000802f06560072004c001005e0074002826d002a122c000400780022264000802f003a01ac032858720063ffc19b87bb00923be2002c001005e0bb40038587000a05b40028001005e0bb42c38eb91d420b2c1d580fb1bae0f9c3fe4005800200bc17685871d56000c000802f05da1534000802f05da161c74a8001005e0bb42c38001005e0bb405c8009000a243c7504005800a0002004c001005e0ccc176400780060004017854d05d9001602981928007003c0638001800e0004004800300090026000800703f61b7400580110012035c127802c80130a7c00340038012000c04d800080230b6c157400b8002001c36e8009000600d2004c009000d001600289be80130b5c000400780fa0002002c0050402163c089844d03922052002c0471442113448a4001800e00140058001071e00ac03a800900be10041188077003500260038009000a00041c7802b00ea005c7b6822b0c7e075c00982ef09b6004200bc009000a0004015807500f2162c31f81d704b2004c177879909b6125c0c040078dd2001c00b817c800f00140058009005601d424880250ede11dc1c6838b07c6111c2198a87000e004a00bc00b0012019c104820d002e004c0f583071116035c1aa80808013001400c800900523ce200cc019000a00ac107401980321ba40028001071e00ac03a800902fa012c02f803b01150026005800900372fac009400980120064374817d002f0014000802b002e01d200cc005000200ac03a818b0185005e025852500bd004641e8ed080130014015811d00e9001600d8009002200146c9401180223a12002c6e9000900260048063004d002600d8fb70012005c00c8022804f017c000802b0d9a01d2011c001071e006c01186ab04621cdc0eb82ef07520a2200cc001003600ac03a805b1dd2017c20084ae802f006c01580751fa21ba46c983e5003600ac0ab8f35000201d400b85d900bd005e00d86e91b26002c3ee80a08017006c0058153002d002e00580170032009a014c001005601d43a28ec2804f06b4000802b00ea034c09f400b8032056400b800b00423c740eb822105de00ac03a84dd0b0a00a46bd90591cd9002e00b8001004e03f4005891a804f00640158075004e066c02b8ce2804f015c0714019802e066400c806d02b2005c008800108f20094010806119e21f6c768402580ce00ac03a81ab09aa136c0098187060e08dc0194019802e039400b801908f20564000838f005601d4059822b00423dd40eb863f05de11a4009401982b200640598e6c8033039400b4001804a000400c80270b0e00940008019004e00ac03a80b91f71006600c802b000200c4061807503860092018c067001100660008005803600640564001804a1a0c012891100be000400d802b00ea1ba40028e8502fa20c472f805f005601d420185bb0cca00fc53e4005804a000400d8e85004a1ba4000802b00ea3a240be80310336397a000c6e9005601d4002891100be010c341805102fa1a8c00080390ae205ac36b803d1b2e01fc3e5803f89aa01bc009403d805601d401f8fd91dda0f9415e803c807f019c015807508061f2c01f807280a300ac488868300be010c03a805100aa00440a18d0c80ab020c6514051805601d41f181711a160f946514039805601d400684910ede00e402883e51b2e20c46b640519fb220c479b40398de20cd479c4005803600146c98011005601d40218fd31222017c24884030ede1a047e840058086006c7e9802b00ea017411c800500e2003402f80011dd205ac0a183e30071010e02882190036162c374837b1b26342412580430026015400d802b00ea0f947e8405580be006c3748d93005601d410e869f1e6a08a403381eb0c89010e374802b00850146374802b00ea04f4009804397d60542018c6e9005601d410c806703d605a40bc8365027a00c401fc307002500ce0bc8042804b006c01580751f7e3a047e080250026161c7b786e91b1e0044161402584162fac01280791edd00967e0801b1f7e3a0401580750dd2363c00883e500663cc40338187060e009412d804280670044015833500e90096114815f1091006e00f80b50036003c00b8589007e0094015807500be008404880328037006c00780170b12161401f802503ae088417780291d0e3ee40be867c807f006c01f80a3002e16140258d0a807f00fc2f980170b0a162401082611a1500fe545801a805308e47ba401b8036007c08f813f005217d4009802b00ea0ffc2c28fb90b363baa019c05509b100a602b802908ee16147dc8d0b1d0e) (q (ReplayFast.packedGroup 5 0x161c0448eaa801b002400282f70006137c000800b0a1a146405b83350fca1aac36987bf096214543ea857b03721a3409b81231009002e00081bb001300240208009000200bc010806300b60592004c003000a0004017800b0042002406a8f7f1f0a086406580068017000c0008053001600340078023000d003e001800f0001003600680071236000a006c00100a600140018189111e06540c7400b800a000c00080530012223c00587e507f2218c003858711f63be2005c0090681000e001800d0002002c00b848b0025005e0018001005e0e6401b804b0041004e001800b000a0004017801300f61b4c2bd80171cea077c6c18fa7011e04ca00bc003000201ec0a08003000a0004355873702720d0c729401380060004002802f039a3e5c10a9023014a110a005c003000200bc3c3800300ba000401780130042016c01b8650800b00140058003001b0004017878680170014005800d00061532006c0030002002c1598005052215a42c382850e6240ec00680170ae638e44a080192051005e0018d2e801b000c031805b1a5d002e001800105660014017802103be39d479280ab03ae018400382ef19f20a2439890e5094a3b62002c001005e001400581bb0042005c025800d019e334a005c0410039001600281890a3e001a002c00100360074029801f000a009400385871fe2008c00581f103f2040c77d40258036009400e401f8036007400f802586820004029813d020e000200fc01b003a001c00f83410047125438287ce803f001c00085bb003a014c04c81d704b2002c17781f10046007c0b78e908047000402c8efe803f12542c580770d7201a200ec001005e008406a8f1f00123e147bf858b0c7e08640eb82591f12001c17784db00ee12540bb401b8026000401780d5003603b4027401b800200bc01080630432224c3968006802f00040178021002a39cc002807b0432075c73e800705de06a200ac0010312226400340138ce60002008c053020d003e0228106800f004c00a80070b0e402c00880170262005c00a8001000e00bc008801300a6003c002901f024a38c200bc0170026161c000801508e6001200bc5230025005600985230002004c00b8569002a161c69280198b16160c000875f078e183c2d581ed0a8d005e08b8012802b1684009c001005e02147c580111efa01ec7ca84db009e00840eb82ef107a3b52008c0030002073421d80be801f01843e4400b8006002c031805b1a2d002e004800b00c6016c017842519ed002e031800b001e016c0178cf300a6347a007c49500c6136c03b890f07f2016c68d845d0b16075c12c85e50ef20bbc38d400b80c6) (ReplayFast.packedGroup 2 0x401780050042000c004800b000e013c2c581d705de0acc24a81e114a5002e000802f000a24440104005800a000c00a8008800b000c0058007001a04f42c38009000a003417b81b31d550036005800700220002005c00b000600140cd800d0002014c0ce400d801a000c00280090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34437 : (runProg 6 (evenMask 217) (s34437,get4 s34437 0) p34437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h59 h66 h74 h75 h85 h89 h98 h116 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u52 := (R u116 Z2628 116)
  have u123 := (R u59 Z2999 59)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34437 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4773,(R (R Z7724 u89 89) u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1019 116),Z5357,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1990,Z6338,Z1990,Z1990⟩,⟨(R u50 Z2960 50),Z7086,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R Z272 u5 5),Z4942,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1255,Z5693,Z1255,Z1255⟩,⟨(R u98 Z2164 98),(R Z6634 u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3259 u123 123),(R Z7218 u74 74),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z484 u9 9),Z5030,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u85 Z1501 85),Z5960,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2342,Z6805,Z2342,Z2342⟩,⟨Z3454,(R Z7362 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z735,Z5185,Z735,Z735⟩,⟨(R u96 Z1658 96),(R Z6150 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2512 113),Z6951,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3708,(R Z7515 u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4853,(R Z7798 u118 118),(R u65 Z130 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5483,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2023,Z6398,Z2023,Z2023⟩,⟨(R Z2996 u114 114),(R Z7120 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z320,Z4968,Z320,Z320⟩,⟨(R (R Z1354 u74 74) u89 89),Z5727,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2226,Z6717,Z2226,Z2226⟩,⟨Z3320,(R (R Z7260 u74 74) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5061,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1547 96),Z6014,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),Z6848,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3514,Z7402,Z3514,Z3514⟩⟩,⟨⟨(R Z775 u75 75),Z5230,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1809,(R (R Z6192 u74 74) u89 89),Z1809,Z1809⟩,⟨(R u116 Z2673 116),(R Z6985 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3823,(R Z7547 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z174,Z4907,Z174,Z174⟩,⟨Z1167,Z5561,Z1167,Z1167⟩,⟨(R u112 Z2061 112),(R Z6498 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3109,(R Z7166 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z350,Z4989,Z350,Z350⟩,⟨(R (R (R Z1410 u75 75) u89 89) u123 123),Z5814,(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R (R Z1410 u75 75) u89 89) u123 123)⟩,⟨(R u112 Z2269 112),(R Z6751 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3352,(R Z7293 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z650,Z5102,Z650,Z650⟩,⟨(R u32 Z1579 32),(R Z6058 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R Z6890 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3595,(R Z7437 u89 89),Z3595,Z3595⟩⟩,⟨⟨Z920,Z5256,Z920,Z920⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6244 u75 75),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2797,(R Z7027 u118 118),Z2797,Z2797⟩,⟨Z3859,(R Z7600 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4926,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1210 32),Z5630,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2113,(R Z6584 u118 118),Z2113,Z2113⟩,⟨Z3176,(R (R Z7191 u74 74) u89 89),Z3176,Z3176⟩⟩,⟨⟨Z403,Z5007,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5849,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2315,Z6779,Z2315,Z2315⟩,⟨Z3427,(R Z7319 u75 75),Z3427,Z3427⟩⟩,⟨⟨Z676,Z5143,Z676,Z676⟩,⟨(R u32 Z1642 32),(R Z6106 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R Z6919 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3658,Z7471,Z3658,Z3658⟩⟩,⟨⟨Z981,Z5289,Z981,Z981⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6292 u75 75),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2836 u117 117),(R (R Z7057 u75 75) u89 89),(R Z2836 u117 117),(R Z2836 u117 117)⟩,⟨Z3877,Z7631,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4779,(R Z7731 u89 89),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1027,Z5376,Z1027,Z1027⟩,⟨Z2004,Z6350,Z2004,Z2004⟩,⟨(R u50 Z2964 50),Z7091,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z287,Z4946,Z287,Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5697,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2176 98),Z6652,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3264,(R Z7223 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z531,Z5035,Z531,Z531⟩,⟨(R Z1515 u89 89),(R Z5968 u75 75),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2346,Z6811,Z2346,Z2346⟩,⟨Z3465,(R Z7370 u75 75),Z3465,Z3465⟩⟩,⟨⟨Z739,Z5195,Z739,Z739⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6166,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6956,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3735,(R Z7521 u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z153,Z4874,(R Z7823 u118 118),Z153⟩,⟨Z1095,Z5508,Z1095,Z1095⟩,⟨Z2027,Z6414,Z2027,Z2027⟩,⟨(R u59 Z3006 59),(R Z7125 u89 89),(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨Z330,Z4972,Z330,Z330⟩,⟨(R (R Z1358 u74 74) u89 89),Z5744,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2239 u75 75) u123 123),Z6724,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨Z3324,(R Z7265 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z621,Z5065,Z621,Z621⟩,⟨(R u96 Z1557 96),Z6030,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R Z6858 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3533,Z7407,Z3533,Z3533⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5234,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1815 u97 97),(R Z6206 u74 74),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6991 u89 89),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3827,(R Z7557 u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z185,Z4911,Z185,Z185⟩,⟨(R u85 Z1177 85),Z5574,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2070 112),(R Z6506 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7174 u74 74) u75 75),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z354,Z4993,Z354,Z354⟩,⟨(R u32 Z1414 32),Z5824,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),(R Z6757 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3384,(R Z7299 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z654,Z5122,Z654,Z654⟩,⟨(R u96 Z1599 96),Z6070,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),(R (R Z6901 u74 74) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3616,(R Z7443 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5261,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u116 Z1863 116),(R Z6260 u75 75),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7037 u74 74) u75 75),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3863,Z7605,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4930,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),Z5658,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2121,Z6592,Z2121,Z2121⟩,⟨Z3190,(R Z7199 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z5013,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1456 96),Z5862,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2327,Z6785,Z2327,Z2327⟩,⟨Z3433,(R Z7325 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z680,Z5147,Z680,Z680⟩,⟨(R u96 Z1646 96),Z6114,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),(R Z6929 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3665,Z7483,Z3665,Z3665⟩⟩,⟨⟨(R Z986 u81 81),Z5298,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1950 u34 34),(R Z6306 u89 89),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2865 u52 52),(R Z7065 u75 75),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3881,(R Z7701 u89 89),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4818,(R Z7777 u118 118),(R u1 Z40 1)⟩,⟨(R u116 Z1031 116),Z5414,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2014,Z6370,Z2014,Z2014⟩,⟨Z2978,Z7098,Z2978,Z2978⟩⟩,⟨⟨(R Z295 u66 66),Z4950,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1315,Z5702,Z1315,Z1315⟩,⟨Z2193,(R Z6686 u118 118),Z2193,Z2193⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7240 u74 74) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5046,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5980,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),Z6817,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3500,(R Z7380 u75 75),Z3500,Z3500⟩⟩,⟨⟨Z747,Z5202,Z747,Z747⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6174 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2613 113),Z6963,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3760,Z7535,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z157,Z4880,Z7831,Z157⟩,⟨Z1121,Z5529,Z1121,Z1121⟩,⟨(R u48 Z2038 48),Z6422,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),Z7144,(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩⟩,⟨⟨Z336,Z4977,Z336,Z336⟩,⟨Z1374,Z5785,Z1374,Z1374⟩,⟨(R u48 Z2243 48),Z6734,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R Z7271 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5069,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),(R Z6036 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),Z6866,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3555,Z7414,Z3555,Z3555⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5241,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6220 u74 74),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2748,Z7006,Z2748,Z2748⟩,⟨Z3831,Z7565,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4916,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1186 85),Z5583,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2083,(R Z6524 u89 89),Z2083,Z2083⟩,⟨(R Z3152 u117 117),(R (R Z7180 u74 74) u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z374,Z4997,Z374,Z374⟩,⟨(R u32 Z1425 32),Z5828,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R Z6764 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3395,(R Z7307 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z660,Z5129,Z660,Z660⟩,⟨(R u96 Z1603 96),(R Z6084 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),(R (R Z6906 u74 74) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3620,Z7457,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5265,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6268 u75 75),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2822,(R Z7044 u74 74),Z2822,Z2822⟩,⟨Z3869,(R Z7613 u118 118),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z260,Z4934,Z260,Z260⟩,⟨(R u96 Z1235 96),Z5679,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2133 u97 97),(R Z6612 u118 118),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3208 u118 118),(R Z7206 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z474,Z5017,Z474,Z474⟩,⟨Z1472,Z5870,Z1472,Z1472⟩,⟨Z2333,Z6793,Z2333,Z2333⟩,⟨Z3439,(R Z7331 u75 75),Z3439,Z3439⟩⟩,⟨⟨Z695,Z5163,Z695,Z695⟩,⟨(R u96 Z1650 96),(R Z6126 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),Z6937,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3672,Z7493,Z3672,Z3672⟩⟩,⟨⟨Z992,Z5306,Z992,Z992⟩,⟨(R u98 Z1957 98),Z6318,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2924 113),Z7073,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3886,(R (R Z7707 u89 89) u118 118),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4843,(R Z7788 u118 118),(R u65 Z117 65)⟩,⟨(R u85 Z1071 85),Z5453,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z2018,Z6385,Z2018,Z2018⟩,⟨Z2985,Z7103,Z2985,Z2985⟩⟩,⟨⟨Z300,Z4958,Z300,Z300⟩,⟨Z1328,Z5707,Z1328,Z1328⟩,⟨(R u59 Z2205 59),Z6706,(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7245 u74 74) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z590,Z5057,Z590,Z590⟩,⟨(R u32 Z1533 32),Z5998,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R (R Z6834 u89 89) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3506,(R Z7392 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R Z771 u75 75),Z5222,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1798,(R Z6180 u74 74),Z1798,Z1798⟩,⟨(R u116 Z2662 116),Z6968,(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3764,(R Z7541 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4901,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u85 Z1127 85),Z5541,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2047 48),Z6436,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3078 u52 52),(R Z7153 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z346,Z4983,Z346,Z346⟩,⟨(R u59 Z1380 59),Z5794,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R u48 Z2255 48),Z6745,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R (R Z7283 u74 74) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z645,Z5077,Z645,Z645⟩,⟨(R u32 Z1575 32),Z6046,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),Z6882,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3561,Z7419,Z3561,Z3561⟩⟩,⟨⟨(R u50 Z898 50),Z5252,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u98 Z1848 98),(R Z6234 u75 75),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2754,(R Z7017 u118 118),Z2754,Z2754⟩,⟨Z3855,(R (R Z7583 u89 89) u118 118),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4922,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 Z1190 85),Z5592,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6572,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3157 u117 117),(R (R Z7185 u74 74) u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z379,Z5002,Z379,Z379⟩,⟨(R u32 Z1432 32),Z5834,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2308,(R Z6770 u75 75),Z2308,Z2308⟩,⟨Z3417,(R Z7313 u75 75),Z3417,Z3417⟩⟩,⟨⟨Z668,Z5138,Z668,Z668⟩,⟨(R u96 Z1608 96),Z6098,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R (R Z6912 u74 74) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3649,(R Z7463 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z968,Z5277,Z968,Z968⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6280 u75 75),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2832,(R Z7049 u74 74),Z2832,Z2832⟩,⟨Z3873,(R Z7623 u118 118),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z267,Z4938,Z267,Z267⟩,⟨(R u96 Z1242 96),Z5684,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2146,Z6617,Z2146,Z2146⟩,⟨(R u59 Z3224 59),(R Z7211 u74 74),(R u59 Z3224 59),(R u59 Z3224 59)⟩⟩,⟨⟨Z478,Z5024,Z478,Z478⟩,⟨(R Z1488 u21 21),Z5951,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2338,Z6799,Z2338,Z2338⟩,⟨Z3446,(R (R (R Z7348 u75 75) u89 89) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R Z720 u74 74),Z5181,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1654 96),Z6138,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),Z6943,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3701,Z7498,Z3701,Z3701⟩⟩,⟨⟨(R Z1015 u52 52),Z5310,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1977,(R Z6330 u118 118),Z1977,Z1977⟩,⟨Z2946,Z7079,Z2946,Z2946⟩,⟨Z4757,(R (R Z7713 u89 89) u118 118),Z4757,Z4757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4775,(R (R Z7726 u89 89) u118 118),(R u65 Z24 65)⟩,⟨(R u116 Z1022 116),Z5362,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1993,Z6340,Z1993,Z1993⟩,⟨(R u50 Z2961 50),Z7087,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z276,Z4943,Z276,Z276⟩,⟨(R (R Z1275 u9 9) u17 17),Z5694,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u98 Z2167 98),(R Z6636 u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3260 u123 123),(R Z7219 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z518,Z5031,Z518,Z518⟩,⟨(R u85 Z1506 85),(R Z5962 u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2343,(R Z6807 u89 89),Z2343,Z2343⟩,⟨Z3455,(R (R Z7365 u75 75) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z736,Z5186,Z736,Z736⟩,⟨(R u98 Z1749 98),(R Z6152 u118 118),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6952,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3710,(R (R Z7517 u89 89) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4854,Z7802,(R Z139 u75 75)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5501,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z2024,Z6400,Z2024,Z2024⟩,⟨(R Z2997 u114 114),(R Z7121 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4969,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1355 u89 89),Z5730,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2236 u123 123),Z6718,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3321,(R Z7261 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z616 u75 75),Z5062,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1548 96),Z6016,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),Z6849,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3528,Z7403,Z3528,Z3528⟩⟩,⟨⟨Z777,Z5231,Z777,Z777⟩,⟨(R Z1812 u97 97),(R Z6198 u74 74),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2674 116),(R (R Z6987 u89 89) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3824,Z7548,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z175,Z4908,Z175,Z175⟩,⟨Z1168,Z5563,Z1168,Z1168⟩,⟨(R u112 Z2064 112),(R Z6500 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3115,Z7167,Z3115,Z3115⟩⟩,⟨⟨Z351,Z4990,Z351,Z351⟩,⟨(R (R Z1411 u75 75) u123 123),Z5815,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u112 Z2273 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3372,(R Z7294 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z651,Z5104,Z651,Z651⟩,⟨(R u32 Z1580 32),(R Z6060 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),Z6894,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3613,(R (R Z7439 u89 89) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5258,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u116 (R u98 Z1858 98) 116),(R (R Z6250 u75 75) u89 89),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨Z2807,(R Z7030 u118 118),Z2807,Z2807⟩,⟨Z3860,Z7601,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4927,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u32 Z1215 32),Z5641,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2115,Z6586,Z2115,Z2115⟩,⟨Z3181,(R Z7193 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z404,Z5009,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5852,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2318,Z6780,Z2318,Z2318⟩,⟨Z3428,(R (R Z7321 u75 75) u89 89),Z3428,Z3428⟩⟩,⟨⟨Z677,Z5144,Z677,Z677⟩,⟨(R u96 Z1643 96),(R Z6108 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R (R Z6921 u75 75) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3660,(R Z7479 u118 118),Z3660,Z3660⟩⟩,⟨⟨(R Z983 u81 81),Z5290,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1924,Z6294,Z1924,Z1924⟩,⟨(R Z2837 u117 117),(R Z7059 u75 75),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3878,(R Z7697 u89 89),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4781,(R Z7771 u118 118),(R u1 Z36 1)⟩,⟨(R u116 Z1028 116),Z5379,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2006,(R Z6358 u89 89),Z2006,Z2006⟩,⟨Z2965,Z7092,Z2965,Z2965⟩⟩,⟨⟨Z289,Z4947,Z289,Z289⟩,⟨Z1307,Z5699,Z1307,Z1307⟩,⟨(R u98 Z2179 98),(R Z6674 u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7224 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5036,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1519,Z5970,Z1519,Z1519⟩,⟨Z2347,(R Z6813 u118 118),Z2347,Z2347⟩,⟨Z3488,(R (R Z7372 u75 75) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z740,Z5196,Z740,Z740⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6168,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6958,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3756,Z7531,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z154,Z4875,(R Z7824 u118 118),Z154⟩,⟨Z1114,Z5513,Z1114,Z1114⟩,⟨Z2028,Z6416,Z2028,Z2028⟩,⟨(R u59 Z3009 59),Z7137,(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨Z331,Z4973,Z331,Z331⟩,⟨(R Z1359 u74 74),Z5745,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2240 u75 75) u123 123),(R Z6726 u118 118),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3325,(R (R Z7267 u74 74) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z622,Z5066,Z622,Z622⟩,⟨(R u96 Z1558 96),Z6032,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),Z6859,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3536,Z7408,Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5235,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1817 u97 97),(R (R Z6214 u74 74) u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7002,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3828,(R Z7560 u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z186,Z4912,Z186,Z186⟩,⟨(R u85 Z1178 85),Z5576,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2071 112),(R Z6508 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7175 u74 74) u75 75),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z359,Z4994,Z359,Z359⟩,⟨(R u32 Z1419 32),Z5825,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3385,(R Z7300 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z656,Z5123,Z656,Z656⟩,⟨(R u96 Z1600 96),Z6074,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),(R Z6902 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3617,Z7453,Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5262,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1871,(R Z6262 u75 75),Z1871,Z1871⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7039 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3864,(R Z7607 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z4931,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1221 32),Z5661,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2128,Z6598,Z2128,Z2128⟩,⟨(R Z3205 u118 118),(R Z7201 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z471,Z5014,Z471,Z471⟩,⟨(R u96 Z1457 96),Z5865,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2329,(R Z6788 u118 118),Z2329,Z2329⟩,⟨Z3434,(R (R Z7327 u75 75) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z692,Z5152,Z692,Z692⟩,⟨(R u96 Z1647 96),Z6116,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),Z6932,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3666,Z7487,Z3666,Z3666⟩⟩,⟨⟨(R Z988 u81 81),Z5303,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1951 98),(R Z6308 u89 89),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2866 u52 52),Z7068,(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3883,(R Z7702 u89 89),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4821,Z7779,(R u1 Z41 1)⟩,⟨(R u116 Z1035 116),Z5417,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2015,Z6371,Z2015,Z2015⟩,⟨Z2979,Z7099,Z2979,Z2979⟩⟩,⟨⟨(R Z296 u66 66),Z4951,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1316,Z5704,Z1316,Z1316⟩,⟨Z2202,(R Z6688 u118 118),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7241 u74 74) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z565,Z5053,Z565,Z565⟩,⟨(R u32 Z1530 32),(R Z5986 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2352 48),(R Z6830 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3501,(R (R Z7388 u75 75) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z748,Z5203,Z748,Z748⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6176 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2614 113),Z6964,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3761,Z7536,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z158,Z4882,(R Z7847 u118 118),Z158⟩,⟨(R u85 Z1122 85),Z5531,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2039 48),Z6424,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R Z7147 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z343,Z4978,Z343,Z343⟩,⟨(R u59 Z1375 59),Z5788,(R u59 Z1375 59),(R u59 Z1375 59)⟩,⟨(R u48 Z2248 48),Z6735,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3331,(R (R Z7273 u74 74) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5070,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1572,(R Z6038 u75 75),Z1572,Z1572⟩,⟨Z2401,(R Z6874 u118 118),Z2401,Z2401⟩,⟨Z3557,Z7415,Z3557,Z3557⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5242,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1845 98),(R Z6222 u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2749,Z7008,Z2749,Z2749⟩,⟨Z3832,(R Z7579 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4919,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 Z1187 85),Z5584,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2084,(R Z6530 u89 89),Z2084,Z2084⟩,⟨(R Z3153 u117 117),(R (R Z7181 u74 74) u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z375,Z4999,Z375,Z375⟩,⟨(R u32 Z1426 32),Z5830,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),(R Z6765 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3397,(R (R Z7309 u75 75) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z665,Z5132,Z665,Z665⟩,⟨(R u96 Z1604 96),Z6088,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R Z6908 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3644,Z7458,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5266,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6274 u75 75) u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2823,(R Z7045 u74 74),Z2823,Z2823⟩,⟨Z3870,Z7614,Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z261,Z4935,Z261,Z261⟩,⟨(R u96 Z1236 96),Z5681,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2134 u97 97),Z6613,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3210 u118 118),(R Z7207 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z475,Z5018,Z475,Z475⟩,⟨Z1473,Z5871,Z1473,Z1473⟩,⟨Z2334,(R Z6795 u89 89),Z2334,Z2334⟩,⟨Z3441,(R (R Z7344 u75 75) u89 89),Z3441,Z3441⟩⟩,⟨⟨Z697,Z5164,Z697,Z697⟩,⟨(R u96 Z1651 96),(R Z6128 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),Z6938,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3675,Z7494,Z3675,Z3675⟩⟩,⟨⟨Z995,Z5307,Z995,Z995⟩,⟨(R u98 Z1963 98),Z6320,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2927 113),Z7075,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4739,(R Z7708 u89 89),Z4739,Z4739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4848,(R Z7790 u118 118),(R u65 Z118 65)⟩,⟨(R u85 Z1076 85),Z5459,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z2019,Z6387,Z2019,Z2019⟩,⟨Z2988,Z7104,Z2988,Z2988⟩⟩,⟨⟨Z308,Z4960,Z308,Z308⟩,⟨Z1333,Z5712,Z1333,Z1333⟩,⟨(R u59 Z2208 59),Z6708,(R u59 Z2208 59),(R u59 Z2208 59)⟩,⟨Z3317,(R (R Z7247 u74 74) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z591,Z5058,Z591,Z591⟩,⟨(R u32 Z1534 32),Z6002,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),(R Z6835 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3509,(R Z7394 u75 75),Z3509,Z3509⟩⟩,⟨⟨(R Z772 u75 75),Z5224,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1800,(R Z6182 u74 74),Z1800,Z1800⟩,⟨(R u116 Z2664 116),Z6970,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3820,Z7542,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4903,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u85 Z1129 85),Z5551,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2048 48),Z6440,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3101 u123 123),Z7155,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z347,Z4985,Z347,Z347⟩,⟨(R (R Z1407 u75 75) u89 89),Z5809,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z6748 u74 74) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,(R (R Z7284 u74 74) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z646,Z5078,Z646,Z646⟩,⟨(R u32 Z1576 32),Z6048,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R Z6884 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3564,Z7420,Z3564,Z3564⟩⟩,⟨⟨(R u50 Z899 50),Z5253,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u116 Z1850 116),(R Z6238 u75 75),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2787,Z7018,Z2787,Z2787⟩,⟨Z3856,(R Z7585 u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4923,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1193,Z5597,Z1193,Z1193⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6574,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3158,(R (R Z7187 u74 74) u75 75),Z3158,Z3158⟩⟩,⟨⟨Z380,Z5003,Z380,Z380⟩,⟨(R u96 Z1440 96),Z5835,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2312,(R Z6771 u75 75),Z2312,Z2312⟩,⟨Z3418,(R (R Z7315 u75 75) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z669,Z5139,Z669,Z669⟩,⟨(R u32 Z1629 32),Z6100,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2463 48),(R Z6914 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3651,Z7465,Z3651,Z3651⟩⟩,⟨⟨Z970,Z5284,Z970,Z970⟩,⟨(R Z1919 u97 97),(R Z6282 u75 75),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2833,(R Z7050 u74 74),Z2833,Z2833⟩,⟨Z3874,(R Z7624 u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4939,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1244 96),Z5685,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2158 u34 34),Z6618,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3226,(R Z7212 u74 74),Z3226,Z3226⟩⟩,⟨⟨Z479,Z5027,Z479,Z479⟩,⟨Z1489,Z5954,Z1489,Z1489⟩,⟨Z2339,(R Z6801 u118 118),Z2339,Z2339⟩,⟨Z3447,(R (R Z7349 u75 75) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z721,Z5182,Z721,Z721⟩,⟨(R u96 Z1655 96),Z6140,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),Z6946,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3703,Z7500,Z3703,Z3703⟩⟩,⟨⟨Z1016,Z5312,Z1016,Z1016⟩,⟨Z1978,(R Z6332 u118 118),Z1978,Z1978⟩,⟨(R u50 Z2957 50),Z7081,(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z4760,(R Z7715 u89 89),Z4760,Z4760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4776,(R Z7727 u89 89),(R u65 Z25 65)⟩,⟨(R u116 Z1024 116),Z5368,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1994,Z6346,Z1994,Z1994⟩,⟨Z2962,Z7088,Z2962,Z2962⟩⟩,⟨⟨Z281,Z4944,Z281,Z281⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5695,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2168,Z6640,Z2168,Z2168⟩,⟨Z3261,(R Z7220 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z519,Z5033,Z519,Z519⟩,⟨(R u85 Z1507 85),(R Z5964 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2344,Z6809,Z2344,Z2344⟩,⟨Z3456,(R Z7366 u75 75),Z3456,Z3456⟩⟩,⟨⟨Z737,Z5189,Z737,Z737⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6156,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6954 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3713,(R Z7518 u89 89),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,Z4868,(R Z7809 u118 118),Z141⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5505,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z2025,(R Z6406 u89 89),Z2025,Z2025⟩,⟨(R Z2998 u114 114),(R (R Z7123 u89 89) u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4970,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5733,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2237 u75 75),(R Z6720 u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3322,(R Z7262 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R Z617 u74 74),Z5063,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1549 96),Z6020,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R Z6851 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3530,Z7404,Z3530,Z3530⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5232,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1813 u97 97),(R Z6200 u74 74),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6988 u89 89),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3825,Z7549,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z176,Z4909,Z176,Z176⟩,⟨(R Z1172 u21 21),Z5564,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2065 112),(R Z6502 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3121,Z7169,Z3121,Z3121⟩⟩,⟨⟨Z352,Z4991,Z352,Z352⟩,⟨(R (R (R Z1412 u75 75) u89 89) u123 123),Z5816,(R (R (R Z1412 u75 75) u89 89) u123 123),(R (R (R Z1412 u75 75) u89 89) u123 123)⟩,⟨(R u112 Z2274 112),(R Z6755 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3373,(R (R Z7296 u75 75) u89 89),Z3373,Z3373⟩⟩,⟨⟨Z652,Z5107,Z652,Z652⟩,⟨(R u32 Z1581 32),Z6066,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),(R Z6896 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3614,(R Z7440 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5259,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u98 Z1859 98),(R (R Z6252 u75 75) u89 89),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7031,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3861,Z7602,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4928,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z5649,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2116,Z6588,Z2116,Z2116⟩,⟨Z3182,(R Z7194 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z405,Z5010,Z405,Z405⟩,⟨(R u96 Z1451 96),Z5857,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2319,(R Z6782 u89 89),Z2319,Z2319⟩,⟨Z3430,(R Z7323 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z678,Z5145,Z678,Z678⟩,⟨(R u96 Z1644 96),Z6110,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R Z6925 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3661,(R Z7480 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R Z984 u81 81),Z5291,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1934,Z6298,Z1934,Z1934⟩,⟨(R Z2839 u117 117),(R Z7061 u75 75),(R Z2839 u117 117),(R Z2839 u117 117)⟩,⟨Z3879,(R Z7698 u89 89),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4782,Z7772,(R u1 Z37 1)⟩,⟨Z1029,Z5380,Z1029,Z1029⟩,⟨Z2007,Z6366,Z2007,Z2007⟩,⟨(R u50 Z2966 50),Z7094,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z293,Z4948,Z293,Z293⟩,⟨Z1309,Z5700,Z1309,Z1309⟩,⟨(R Z2185 u74 74),(R Z6676 u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7226 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5042,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5974,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2348,Z6814,Z2348,Z2348⟩,⟨Z3495,(R Z7374 u75 75),Z3495,Z3495⟩⟩,⟨⟨Z741,Z5197,Z741,Z741⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z6170 u74 74) u75 75),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6960 u89 89),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3758,Z7532,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z155,Z4878,(R Z7826 u118 118),Z155⟩,⟨Z1115,Z5524,Z1115,Z1115⟩,⟨Z2029,Z6418,Z2029,Z2029⟩,⟨(R u59 Z3018 59),(R Z7140 u118 118),(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨Z332,Z4974,Z332,Z332⟩,⟨Z1360,Z5746,Z1360,Z1360⟩,⟨(R (R Z2241 u75 75) u123 123),Z6728,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨Z3326,(R Z7268 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z628,Z5067,Z628,Z628⟩,⟨(R u96 Z1559 96),(R Z6034 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),Z6860,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3540,Z7410,Z3540,Z3540⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5236,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,(R (R Z6216 u74 74) u118 118),Z1818,Z1818⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7004 u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3829,Z7561,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z187,Z4913,Z187,Z187⟩,⟨Z1181,Z5580,Z1181,Z1181⟩,⟨(R u112 Z2073 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7177 u74 74) u75 75) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z360,Z4995,Z360,Z360⟩,⟨(R u32 Z1420 32),Z5826,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R Z6761 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3393,(R (R Z7302 u75 75) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z657,Z5126,Z657,Z657⟩,⟨(R u96 Z1601 96),Z6076,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),(R Z6903 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3618,Z7454,Z3618,Z3618⟩⟩,⟨⟨Z936,Z5263,Z936,Z936⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6264 u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2818,(R Z7040 u74 74),Z2818,Z2818⟩,⟨Z3866,Z7608,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z247,Z4932,Z247,Z247⟩,⟨(R u96 Z1229 96),Z5671,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u97 97),Z6600,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3206 u118 118),(R Z7202 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z472,Z5015,Z472,Z472⟩,⟨(R u96 Z1458 96),Z5868,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2330,Z6790,Z2330,Z2330⟩,⟨Z3436,(R Z7328 u75 75),Z3436,Z3436⟩⟩,⟨⟨Z693,Z5157,Z693,Z693⟩,⟨(R u96 Z1648 96),Z6118,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),Z6933,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3668,(R Z7490 u89 89),Z3668,Z3668⟩⟩,⟨⟨Z989,Z5304,Z989,Z989⟩,⟨Z1954,Z6314,Z1954,Z1954⟩,⟨(R u116 Z2872 116),Z7069,(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3884,(R Z7704 u89 89),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4822,Z7781,(R u1 Z43 1)⟩,⟨Z1036,Z5427,Z1036,Z1036⟩,⟨Z2016,Z6374,Z2016,Z2016⟩,⟨Z2982,Z7100,Z2982,Z2982⟩⟩,⟨⟨(R Z298 u66 66),Z4952,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1317,Z5705,Z1317,Z1317⟩,⟨(R u59 Z2203 59),Z6692,(R u59 Z2203 59),(R u59 Z2203 59)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z567,Z5055,Z567,Z567⟩,⟨(R u32 Z1531 32),Z5994,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),(R Z6831 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3503,(R (R Z7389 u75 75) u118 118),Z3503,Z3503⟩⟩,⟨⟨Z749,Z5211,Z749,Z749⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6178 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2617 113),(R Z6966 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3762,Z7538,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,Z4889,Z159,Z159⟩,⟨(R u85 Z1124 85),Z5537,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2044 48),(R Z6432 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u59 Z3055 59),Z7149,(R u59 Z3055 59),(R u59 Z3055 59)⟩⟩,⟨⟨Z344,Z4979,Z344,Z344⟩,⟨(R u59 Z1376 59),Z5791,(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨(R u48 Z2249 48),Z6739,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,(R Z7274 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5071,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6040 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R Z6875 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3559,Z7416,Z3559,Z3559⟩⟩,⟨⟨Z883,Z5243,Z883,Z883⟩,⟨(R u98 Z1846 98),(R Z6224 u74 74),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2750,Z7009,Z2750,Z2750⟩,⟨Z3852,(R Z7580 u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4920,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 Z1188 85),Z5585,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6532 u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3155 u117 117),(R (R (R Z7183 u74 74) u75 75) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z377,Z5000,Z377,Z377⟩,⟨(R u32 Z1430 32),Z5831,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R Z6766 u75 75),Z2295,Z2295⟩,⟨Z3399,(R Z7311 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z666,Z5135,Z666,Z666⟩,⟨(R u96 Z1606 96),Z6090,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),(R Z6909 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3645,Z7460,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5267,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1899,(R (R Z6276 u75 75) u118 118),Z1899,Z1899⟩,⟨Z2830,(R Z7046 u74 74),Z2830,Z2830⟩,⟨Z3871,Z7615,Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z262,Z4936,Z262,Z262⟩,⟨(R u96 Z1238 96),Z5682,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2135 u97 97),Z6614,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3211,(R Z7208 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z476,Z5019,Z476,Z476⟩,⟨Z1479,Z5872,Z1479,Z1479⟩,⟨Z2335,Z6797,Z2335,Z2335⟩,⟨Z3443,(R (R Z7345 u75 75) u89 89),Z3443,Z3443⟩⟩,⟨⟨Z705,Z5167,Z705,Z705⟩,⟨(R u96 Z1652 96),Z6134,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),Z6939,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3677,(R Z7496 u118 118),Z3677,Z3677⟩⟩,⟨⟨Z997,Z5308,Z997,Z997⟩,⟨(R u98 Z1968 98),Z6322,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2936 113),(R Z7077 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4745,(R Z7709 u89 89),Z4745,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4850,Z7791,(R u65 Z126 65)⟩,⟨(R u85 Z1082 85),Z5473,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z2020,Z6388,Z2020,Z2020⟩,⟨(R Z2993 u114 114),Z7106,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z309,Z4966,Z309,Z309⟩,⟨Z1348,Z5720,Z1348,Z1348⟩,⟨(R u59 Z2209 59),Z6713,(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨Z3318,(R Z7257 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5059,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1535 32),Z6004,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z6836 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3510,Z7398,Z3510,Z3510⟩⟩,⟨⟨(R Z773 u75 75),Z5225,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1801,(R Z6184 u74 74),Z1801,Z1801⟩,⟨(R u116 Z2671 116),(R Z6983 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3821,Z7543,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4904,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1147 u118 118),Z5558,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2050 48),Z6446,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3105,(R Z7163 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z348,Z4986,Z348,Z348⟩,⟨(R (R Z1408 u89 89) u123 123),Z5810,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2260 48),(R Z6749 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3341,(R (R Z7286 u74 74) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z647,Z5083,Z647,Z647⟩,⟨(R u32 Z1577 32),Z6050,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),Z6887,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3566,(R Z7435 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R u50 Z903 50),Z5254,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u116 Z1852 116),(R Z6240 u75 75),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2795,Z7019,Z2795,Z2795⟩,⟨Z3857,Z7597,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4924,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1199,Z5603,Z1199,Z1199⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6576,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3163,(R Z7188 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z383,Z5004,Z383,Z383⟩,⟨(R u96 Z1444 96),Z5836,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2313,(R Z6772 u75 75),Z2313,Z2313⟩,⟨Z3420,(R Z7316 u75 75),Z3420,Z3420⟩⟩,⟨⟨Z670,Z5140,Z670,Z670⟩,⟨(R u32 Z1633 32),(R Z6102 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2466 48),(R Z6917 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3654,(R Z7469 u118 118),Z3654,Z3654⟩⟩,⟨⟨Z972,Z5287,Z972,Z972⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6284 u75 75),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z2834 u117 117),(R Z7054 u75 75),(R Z2834 u117 117),(R Z2834 u117 117)⟩,⟨Z3875,(R Z7626 u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4940,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1245 96),Z5686,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2159,Z6620,Z2159,Z2159⟩,⟨(R u59 Z3228 59),(R Z7214 u74 74),(R u59 Z3228 59),(R u59 Z3228 59)⟩⟩,⟨⟨(R Z480 u9 9),Z5028,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1490 u21 21),Z5956,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2340,Z6802,Z2340,Z2340⟩,⟨Z3451,(R (R Z7350 u75 75) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R Z723 u74 74),Z5183,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1656 96),Z6142,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),(R Z6948 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3704,(R Z7513 u89 89),Z3704,Z3704⟩⟩,⟨⟨Z1017,Z5342,Z1017,Z1017⟩,⟨Z1983,Z6334,Z1983,Z1983⟩,⟨Z2958,Z7082,Z2958,Z2958⟩,⟨Z4763,(R Z7717 u89 89),Z4763,Z4763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4778,(R Z7729 u89 89),(R u65 Z28 65)⟩,⟨(R u116 Z1025 116),Z5375,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1996,Z6348,Z1996,Z1996⟩,⟨(R u50 Z2963 50),(R Z7090 u118 118),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z282,Z4945,Z282,Z282⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5696,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2170 98),Z6644,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3262 u123 123),(R (R Z7222 u74 74) u118 118),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z522,Z5034,Z522,Z522⟩,⟨(R u85 Z1512 85),(R Z5966 u75 75),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2345,Z6810,Z2345,Z2345⟩,⟨Z3460,(R Z7367 u75 75),Z3460,Z3460⟩⟩,⟨⟨Z738,Z5192,Z738,Z738⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6158,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6955,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3733,(R Z7519 u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z152,Z4871,(R Z7811 u118 118),Z152⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5506,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z2026,(R Z6408 u89 89),Z2026,Z2026⟩,⟨(R u59 Z3005 59),(R Z7124 u89 89),(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4971,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5743,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2238 u75 75) u123 123),Z6722,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3323,(R Z7264 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z618,Z5064,Z618,Z618⟩,⟨(R u96 Z1556 96),Z6026,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z6856,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3531,(R Z7406 u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5233,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1814 u97 97),(R Z6202 u74 74),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6989 u89 89),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3826,Z7551,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z177,Z4910,Z177,Z177⟩,⟨(R u85 Z1175 85),Z5565,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2067 112),(R Z6504 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7171,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z353,Z4992,Z353,Z353⟩,⟨Z1413,Z5823,Z1413,Z1413⟩,⟨(R u112 Z2275 112),(R Z6756 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3375,(R Z7298 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z653,Z5110,Z653,Z653⟩,⟨(R u32 Z1582 32),Z6068,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),Z6898,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3615,(R Z7441 u89 89),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5260,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6258 u75 75),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7035,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3862,Z7604,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z4929,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u32 Z1218 32),Z5652,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2119,Z6590,Z2119,Z2119⟩,⟨Z3184,(R (R Z7197 u74 74) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z450 65),Z5011,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1452 96),Z5859,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2326,Z6784,Z2326,Z2326⟩,⟨Z3432,(R Z7324 u75 75),Z3432,Z3432⟩⟩,⟨⟨Z679,Z5146,Z679,Z679⟩,⟨(R u96 Z1645 96),Z6112,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),(R (R Z6927 u75 75) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3663,(R Z7482 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R Z985 u81 81),Z5293,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1946 u34 34),Z6300,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2840,(R (R Z7063 u75 75) u118 118),Z2840,Z2840⟩,⟨Z3880,(R (R Z7700 u89 89) u118 118),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4817,Z7773,(R u1 Z38 1)⟩,⟨(R u116 Z1030 116),Z5389,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2010,Z6369,Z2010,Z2010⟩,⟨Z2975,(R Z7096 u89 89),Z2975,Z2975⟩⟩,⟨⟨(R Z294 u66 66),Z4949,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1312,Z5701,Z1312,Z1312⟩,⟨Z2189,(R Z6680 u118 118),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7239 u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5044,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5978,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),Z6815,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3498,(R (R Z7378 u75 75) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z742,Z5198,Z742,Z742⟩,⟨Z1765,(R (R Z6172 u74 74) u75 75),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6962,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3759,(R Z7534 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z156,Z4879,Z7827,Z156⟩,⟨(R Z1116 u21 21),Z5526,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2032 48),Z6420,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),Z7142,(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩⟩,⟨⟨Z333,Z4976,Z333,Z333⟩,⟨Z1363,Z5749,Z1363,Z1363⟩,⟨Z2242,(R Z6731 u74 74),Z2242,Z2242⟩,⟨Z3327,(R Z7269 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z634,Z5068,Z634,Z634⟩,⟨(R u96 Z1560 96),(R Z6035 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),(R Z6864 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3553,(R Z7412 u89 89),Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5239,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1843 u52 52),(R Z6218 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 Z2745 50),Z7005,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3830,Z7563,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4915,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1185 85),Z5582,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2076 112),(R Z6520 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3150,(R (R Z7179 u74 74) u75 75),Z3150,Z3150⟩⟩,⟨⟨Z366,Z4996,Z366,Z366⟩,⟨(R u32 Z1424 32),Z5827,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),(R Z6763 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3394,(R Z7304 u75 75),Z3394,Z3394⟩⟩,⟨⟨Z658,Z5127,Z658,Z658⟩,⟨(R u96 Z1602 96),(R Z6082 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2434 112),(R Z6904 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3619,(R Z7456 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5264,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6266 u75 75),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2821,(R (R Z7042 u74 74) u89 89),Z2821,Z2821⟩,⟨Z3868,Z7609,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z258,Z4933,Z258,Z258⟩,⟨(R u96 Z1232 96),Z5674,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2131 u97 97),Z6602,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3207,(R (R Z7204 u74 74) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z473,Z5016,Z473,Z473⟩,⟨Z1466,Z5869,Z1466,Z1466⟩,⟨Z2332,Z6792,Z2332,Z2332⟩,⟨Z3437,(R Z7329 u75 75),Z3437,Z3437⟩⟩,⟨⟨Z694,Z5160,Z694,Z694⟩,⟨(R u96 Z1649 96),Z6120,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R Z6935 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3670,Z7492,Z3670,Z3670⟩⟩,⟨⟨Z990,Z5305,Z990,Z990⟩,⟨(R u98 Z1955 98),Z6316,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2890 u118 118),(R Z7071 u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3885,(R Z7705 u89 89),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4825,(R Z7787 u118 118),(R u65 Z115 65)⟩,⟨(R u85 Z1070 85),Z5429,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2017,(R Z6384 u118 118),Z2017,Z2017⟩,⟨Z2984,(R Z7102 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z299 u66 66),Z4956,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1327,Z5706,Z1327,Z1327⟩,⟨Z2204,Z6700,Z2204,Z2204⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7244 u74 74) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z588,Z5056,Z588,Z588⟩,⟨(R u32 Z1532 32),Z5996,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),(R Z6832 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3505,(R (R Z7391 u75 75) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z766,Z5217,Z766,Z766⟩,⟨Z1796,(R Z6179 u74 74),Z1796,Z1796⟩,⟨(R u116 Z2660 116),Z6967,(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3763,Z7539,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z161,Z4900,Z161,Z161⟩,⟨(R u85 Z1126 85),Z5540,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2045 48),Z6434,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u59 Z3056 59),Z7151,(R u59 Z3056 59),(R u59 Z3056 59)⟩⟩,⟨⟨Z345,Z4981,Z345,Z345⟩,⟨(R u59 Z1379 59),Z5792,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨(R u48 Z2254 48),Z6740,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,(R Z7275 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5072,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z6042,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),(R Z6877 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,(R Z7418 u118 118),Z3560,Z3560⟩⟩,⟨⟨Z897,Z5250,Z897,Z897⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6230 u74 74),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u50 Z2752 50),(R Z7011 u118 118),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3854,(R Z7581 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4921,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 Z1189 85),Z5586,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6570,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3156 u117 117),(R (R Z7184 u74 74) u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z378,Z5001,Z378,Z378⟩,⟨(R u32 Z1431 32),Z5833,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2306,(R (R Z6768 u75 75) u89 89),Z2306,Z2306⟩,⟨Z3412,(R Z7312 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z667,Z5137,Z667,Z667⟩,⟨(R u96 Z1607 96),Z6092,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R Z6910 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3647,Z7461,Z3647,Z3647⟩⟩,⟨⟨Z967,Z5272,Z967,Z967⟩,⟨Z1912,(R Z6278 u75 75),Z1912,Z1912⟩,⟨Z2831,(R (R Z7048 u74 74) u118 118),Z2831,Z2831⟩,⟨Z3872,Z7617,Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z263,Z4937,Z263,Z263⟩,⟨(R u96 Z1241 96),Z5683,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z6616,Z2136,Z2136⟩,⟨(R u59 Z3222 59),(R (R Z7210 u74 74) u118 118),(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩,⟨⟨Z477,Z5020,Z477,Z477⟩,⟨Z1485,Z5883,Z1485,Z1485⟩,⟨Z2336,Z6798,Z2336,Z2336⟩,⟨Z3445,(R (R Z7346 u75 75) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z706,Z5178,Z706,Z706⟩,⟨(R u96 Z1653 96),Z6136,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R Z6941 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3699,Z7497,Z3699,Z3699⟩⟩,⟨⟨(R Z1014 u52 52),Z5309,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1974 u118 118),Z6324,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2942 u89 89) u123 123),Z7078,(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩,⟨Z4751,(R Z7711 u89 89),Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4851,Z7793,(R u65 Z127 65)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5480,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z2022,Z6392,Z2022,Z2022⟩,⟨(R Z2994 u114 114),(R Z7119 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z310,Z4967,Z310,Z310⟩,⟨Z1351,Z5726,Z1351,Z1351⟩,⟨Z2217,(R Z6715 u75 75),Z2217,Z2217⟩,⟨Z3319,(R Z7258 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5060,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1546 96),(R Z6012 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R Z6838 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3512,(R Z7400 u89 89),Z3512,Z3512⟩⟩,⟨⟨Z774,Z5227,Z774,Z774⟩,⟨Z1808,(R (R Z6190 u74 74) u89 89),Z1808,Z1808⟩,⟨(R u116 Z2672 116),(R Z6984 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3822,Z7545,Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z173,Z4905,Z173,Z173⟩,⟨Z1148,Z5560,Z1148,Z1148⟩,⟨(R u112 Z2058 112),Z6448,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3108,(R Z7164 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z349,Z4988,Z349,Z349⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),Z5813,(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,⟨(R u48 Z2261 48),(R Z6750 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3351,(R Z7287 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z648,Z5097,Z648,Z648⟩,⟨(R u32 Z1578 32),Z6052,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),Z6888,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3589,(R Z7436 u89 89),Z3589,Z3589⟩⟩,⟨⟨(R Z904 u17 17),Z5255,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u116 Z1854 116),(R Z6242 u75 75),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2796,Z7021,Z2796,Z2796⟩,⟨Z3858,Z7598,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4925,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1209 32),Z5624,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R Z6582 u118 118),Z2110,Z2110⟩,⟨Z3175,(R Z7189 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z385,Z5006,Z385,Z385⟩,⟨(R u96 Z1445 96),Z5837,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2314,(R (R Z6774 u75 75) u118 118),Z2314,Z2314⟩,⟨Z3424,(R Z7317 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z671,Z5141,Z671,Z671⟩,⟨(R u32 Z1636 32),(R Z6104 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2467 48),(R Z6918 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3656,Z7470,Z3656,Z3656⟩⟩,⟨⟨Z979,Z5288,Z979,Z979⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6290 u75 75),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z2835 u117 117),(R Z7055 u75 75),(R Z2835 u117 117),(R Z2835 u117 117)⟩,⟨Z3876,Z7627,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4941,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1247 96),Z5692,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2162 u34 34),Z6628,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3235,(R (R Z7216 u74 74) u89 89),Z3235,Z3235⟩⟩,⟨⟨(R Z483 u9 9),Z5029,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u85 Z1500 85),Z5958,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2341,Z6803,Z2341,Z2341⟩,⟨Z3452,(R (R Z7352 u75 75) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z724,Z5184,Z724,Z724⟩,⟨(R u96 Z1657 96),Z6144,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),Z6950,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3706,(R Z7514 u89 89),Z3706,Z3706⟩⟩,⟨⟨Z1018,Z5353,Z1018,Z1018⟩,⟨Z1989,Z6336,Z1989,Z1989⟩,⟨Z2959,(R Z7084 u89 89),Z2959,Z2959⟩,⟨Z4771,(R (R Z7723 u89 89) u118 118),Z4771,Z4771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34437 ok34437)
