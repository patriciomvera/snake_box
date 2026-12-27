import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s10392 : Store4 := (node (node (node (node (node (lf 1204363) (lf 8255266859) (lf 909820588183601174) (lf 1204363)) (node (lf 15944730714125) (lf 3522875) (lf 4698177574) (lf 15944730714125)) (node (lf 32439015923739) (lf 74769206788104) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728595) (lf 78069889155086) (lf 1728595) (lf 1728595))) (node (node (lf 10403029131) (lf 1675407238955171892) (lf 137447141326870) (lf 10403029131)) (node (lf 160531650773029) (lf 3359067) (lf 135247849914406) (lf 160531650773029)) (node (lf 1515697) (lf 9224137723566407106568) (lf 1515697) (lf 1515697)) (node (lf 52232641470535) (lf 765693303332192276) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 918820095555379338) (lf 140204578889967) (lf 945840589646643226) (lf 918820095555379338)) (node (lf 33538124898341) (lf 3449251) (lf 115456506216518) (lf 33538124898341)) (node (lf 57729259970569) (lf 666609715228344332) (lf 57729259970569) (lf 57729259970569)) (node (lf 138003676356819) (lf 81371645640724) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 86321931657363) (lf 3473689) (lf 115454224416804) (lf 86321931657363)) (node (lf 64324987412517) (lf 7379535397975390371892) (lf 64324987412517) (lf 64324987412517)) (node (lf 12249052440094493458444) (lf 76969169698828) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17114587355) (lf 115454224138262) (lf 17114587355) (lf 17114587355)))) (node (node (node (lf 581641) (lf 2072781) (lf 4563812374) (lf 581641)) (node (lf 121506572181645) (lf 3260741) (lf 135247849619494) (lf 121506572181645)) (node (lf 138001528610987) (lf 74773770190856) (lf 138001528610987) (lf 138001528610987)) (node (lf 120410819158163) (lf 78068681326606) (lf 120410819158163) (lf 120410819158163))) (node (node (lf 11476787339) (lf 139654554370230) (lf 115455700910102) (lf 11476787339)) (node (lf 3691323431) (lf 3228003) (lf 909820588183830570) (lf 3691323431)) (node (lf 178126521466949) (lf 1071931485487398920) (lf 178126521466949) (lf 178126521466949)) (node (lf 135804653068499) (lf 945837291111366676) (lf 135804653068499) (lf 135804653068499))) (node (node (lf 927828394321764490) (lf 2105585) (lf 111055640772644) (lf 927828394321764490)) (node (lf 11611234445) (lf 3391869) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 76968230043660) (lf 1663051) (lf 1663051)) (node (lf 6241869901) (lf 765696601867108374) (lf 6241869901) (lf 6241869901))) (node (node (lf 3691192343) (lf 3195173) (lf 111058459639844) (lf 3691192343)) (node (lf 12617949332) (lf 9298113875234985246772) (lf 12617949332) (lf 12617949332)) (node (lf 52232104534087) (lf 76973598883852) (lf 52232104534087) (lf 52232104534087)) (node (lf 1827033) (lf 93461307244566) (lf 1827033) (lf 1827033)))) (node (node (node (lf 319511) (lf 138554572898476) (lf 4698177558) (lf 319511)) (node (lf 999903581619609754) (lf 3162443) (lf 130849266253862) (lf 999903581619609754)) (node (lf 8389107741) (lf 74769341120520) (lf 8389107741) (lf 8389107741)) (node (lf 1744981) (lf 945833992576614414) (lf 1744981) (lf 1744981))) (node (node (lf 13624500363) (lf 140754200232120) (lf 130849669234710) (lf 13624500363)) (node (lf 1342130966160048171) (lf 3285391) (lf 909820591002435626) (lf 1342130966160048171)) (node (lf 1468220762757857351) (lf 945830696323792904) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16711885015) (lf 81367216209940) (lf 16711885015) (lf 16711885015))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7784939556) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 3383707) (lf 11879702673) (lf 11879702673)) (node (lf 120410416455883) (lf 76970511745036) (lf 120410416455883) (lf 120410416455883)) (node (lf 14832853197) (lf 945840589646282774) (lf 14832853197) (lf 14832853197))) (node (node (lf 101715094446217) (lf 3162411) (lf 909820588183601190) (lf 101715094446217)) (node (lf 3825655833) (lf 17247551510) (lf 3825655833) (lf 3825655833)) (node (lf 999913480378728590) (lf 76972793839628) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9445732885817342951584) (lf 111055640772630) (lf 9445732885817342951584) (lf 9445732885817342951584)))) (node (node (node (lf 109961364504713) (lf 139654017433774) (lf 111055641034774) (lf 109961364504713)) (node (lf 1319069) (lf 3162451) (lf 111058459639846) (lf 1319069)) (node (lf 12819325087) (lf 74774575628296) (lf 12819325087) (lf 12819325087)) (node (lf 64327135043605) (lf 909805197034340366) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 42334217805837) (lf 139654890217658) (lf 84667093270554) (lf 42334217805837)) (node (lf 95669055742090) (lf 3309941) (lf 130849266253892) (lf 95669055742090)) (node (lf 57729259987013) (lf 639588115450806284) (lf 57729259987013) (lf 57729259987013)) (node (lf 50033349713947) (lf 81370840088596) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 14161240211) (lf 3293461) (lf 93465468026916) (lf 14161240211)) (node (lf 168228903354419) (lf 7822194192156302082076) (lf 168228903354419) (lf 168228903354419)) (node (lf 1679437) (lf 693631310979350540) (lf 1679437) (lf 1679437)) (node (lf 14832803997) (lf 93461307228182) (lf 14832803997) (lf 14832803997))) (node (node (lf 1270064576834273307) (lf 3277107) (lf 111055640870950) (lf 1270064576834273307)) (node (lf 12416622761) (lf 666607513118081032) (lf 12416622761) (lf 12416622761)) (node (lf 14027448465) (lf 666610812726706190) (lf 14027448465) (lf 14027448465)) (node (lf 8255299691) (lf 7784939542) (lf 8255299691) (lf 8255299691))))) (node (node (node (node (lf 1196170) (lf 7181262891) (lf 945849385739436054) (lf 1196170)) (node (lf 51129237069845) (lf 3350935) (lf 115454224400422) (lf 51129237069845)) (node (lf 67623924949035) (lf 74770146312200) (lf 67623924949035) (lf 67623924949035)) (node (lf 185823237144659) (lf 78070023372814) (lf 185823237144659) (lf 185823237144659))) (node (node (lf 11476770955) (lf 136905775308983) (lf 945866977925742614) (lf 11476770955)) (node (lf 160532187643941) (lf 3318163) (lf 1126030756914511910) (lf 160532187643941)) (node (lf 9445588753034933305504) (lf 74771354501128) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 65426781003847) (lf 81367216078868) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 918828891648401546) (lf 1056893) (lf 909811794104107034) (lf 918828891648401546)) (node (lf 24741897609229) (lf 3187075) (lf 130849669234758) (lf 24741897609229)) (node (lf 14497218761) (lf 666609717644263436) (lf 14497218761) (lf 14497218761)) (node (lf 138003407855819) (lf 945837291111759892) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 810733705035423890) (lf 3326235) (lf 130849266253860) (lf 810733705035423890)) (node (lf 64324987412501) (lf 7822320306140008218676) (lf 64324987412501) (lf 64324987412501)) (node (lf 13758980237) (lf 76970377658380) (lf 13758980237) (lf 13758980237)) (node (lf 14967070879) (lf 6979616790) (lf 14967070879) (lf 14967070879)))) (node (node (node (lf 188431) (lf 2072749) (lf 4698030102) (lf 188431)) (node (lf 6936696433977169445004) (lf 3293509) (lf 111055641034790) (lf 6936696433977169445004)) (node (lf 138001260044443) (lf 74774575497224) (lf 138001260044443) (lf 138001260044443)) (node (lf 117661972979858) (lf 78069889286158) (lf 117661972979858) (lf 117661972979858))) (node (node (lf 13624270987) (lf 66528440393833) (lf 1071972167417741334) (lf 13624270987)) (node (lf 1384489) (lf 3260771) (lf 945849385739665450) (lf 1384489)) (node (lf 5302198343) (lf 74774575874056) (lf 5302198343) (lf 5302198343)) (node (lf 8120901657) (lf 81370839957524) (lf 8120901657) (lf 8120901657))) (node (node (lf 927837190414786698) (lf 3187075) (lf 115454224154660) (lf 927837190414786698)) (node (lf 131403519221931) (lf 3416479) (lf 131403519221931) (lf 131403519221931)) (node (lf 58829979623499) (lf 76968364261388) (lf 58829979623499) (lf 58829979623499)) (node (lf 6241869853) (lf 84665750994966) (lf 6241869853) (lf 6241869853))) (node (node (lf 5838921751) (lf 3260709) (lf 1071972167417741348) (lf 5838921751)) (node (lf 1499191) (lf 10804838422) (lf 1499191) (lf 1499191)) (node (lf 61028197556295) (lf 1107962482066243596) (lf 61028197556295) (lf 61028197556295)) (node (lf 1827025) (lf 3355754518) (lf 1827025) (lf 1827025)))) (node (node (node (lf 581655) (lf 132507191861423) (lf 115454224400406) (lf 581655)) (node (lf 270365) (lf 3244363) (lf 7785201702) (lf 270365)) (node (lf 12685107357) (lf 74771354386440) (lf 12685107357) (lf 12685107357)) (node (lf 64327135158341) (lf 78072305205262) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 24740957921293) (lf 67627146502203) (lf 84664945770522) (lf 24740957921293)) (node (lf 1342130966965354539) (lf 3482023) (lf 93466273841194) (lf 1342130966965354539)) (node (lf 1646665) (lf 1071931485487693832) (lf 1646665) (lf 1646665)) (node (lf 16711885013) (lf 81368424169492) (lf 16711885013) (lf 16711885013))) (node (node (lf 7674638256168252833928) (lf 3178765) (lf 137447141064740) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 7822122127965194256400) (lf 16174686383) (lf 16174686383)) (node (lf 113263389532298) (lf 945832893064855564) (lf 113263389532298) (lf 113263389532298)) (node (lf 16980353243) (lf 84669374873622) (lf 16980353243) (lf 16980353243))) (node (node (lf 972878685320454292) (lf 3244331) (lf 93465468026918) (lf 972878685320454292)) (node (lf 3825541145) (lf 10805100582) (lf 3825541145) (lf 3825541145)) (node (lf 14027448525) (lf 76973599145996) (lf 14027448525) (lf 14027448525)) (node (lf 2900074) (lf 115454224154646) (lf 2900074) (lf 2900074)))) (node (node (node (lf 109962438246537) (lf 16175194321) (lf 115454224416790) (lf 109962438246537)) (node (lf 1319065) (lf 3277139) (lf 115455700910118) (lf 1319065)) (node (lf 12819226783) (lf 765686708007419912) (lf 12819226783) (lf 12819226783)) (node (lf 118761551708308) (lf 693635708220522516) (lf 118761551708308) (lf 118761551708308))) (node (node (lf 1207006484530167821) (lf 138555311210682) (lf 84669374971930) (lf 1207006484530167821)) (node (lf 102266125508746) (lf 3342709) (lf 111058459639878) (lf 102266125508746)) (node (lf 40136939708425) (lf 666609712141336588) (lf 40136939708425) (lf 40136939708425)) (node (lf 67626072629275) (lf 81371645394964) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 1220629) (lf 3326229) (lf 115454224252964) (lf 1220629)) (node (lf 168229171789875) (lf 7822338307344378200092) (lf 168229171789875) (lf 168229171789875)) (node (lf 44535388921925) (lf 76968364376076) (lf 44535388921925) (lf 44535388921925)) (node (lf 6376087639) (lf 4563697686) (lf 6376087639) (lf 6376087639))) (node (node (lf 120407060603027) (lf 3309875) (lf 115454224252966) (lf 120407060603027)) (node (lf 12416524441) (lf 666607514191822856) (lf 12416524441) (lf 12416524441)) (node (lf 14027432081) (lf 666610817961197582) (lf 14027432081) (lf 14027432081)) (node (lf 7449960523) (lf 137447141064726) (lf 7449960523) (lf 7449960523))))) (node (node (node (node (lf 188425) (lf 2072817) (lf 93465468026902) (lf 188425)) (node (lf 85837127663781805736280076) (lf 3547567) (lf 6979878950) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 74771354271752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 185823505580115) (lf 78073110380558) (lf 185823505580115) (lf 185823505580115))) (node (node (lf 13624254603) (lf 139654621749462) (lf 111057654333462) (lf 13624254603)) (node (lf 160532187676709) (lf 3440993) (lf 135247850012710) (lf 160532187676709)) (node (lf 178125984563269) (lf 1071931485487251464) (lf 178125984563269) (lf 178125984563269)) (node (lf 47834326425623) (lf 81368558256148) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 918828892453707914) (lf 1056889) (lf 4563714084) (lf 918828892453707914)) (node (lf 11879686315) (lf 3219847) (lf 945866979402203210) (lf 11879686315)) (node (lf 13960290440) (lf 666609718449569804) (lf 13960290440) (lf 13960290440)) (node (lf 138003407790235) (lf 81371645935636) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 954862087250813074) (lf 3391773) (lf 7785201700) (lf 954862087250813074)) (node (lf 64324987297813) (lf 7822338320538517733428) (lf 64324987297813) (lf 64324987297813)) (node (lf 990906280989769868) (lf 76970511876108) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 14967038159) (lf 130849265975318) (lf 14967038159) (lf 14967038159)))) (node (node (node (lf 319503) (lf 1679533) (lf 115454224252950) (lf 319503)) (node (lf 8117414157133615939732) (lf 3342661) (lf 115454224416806) (lf 8117414157133615939732)) (node (lf 1126003273486385306) (lf 693629113969360904) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 119860996235410) (lf 78070023503886) (lf 119860996235410) (lf 119860996235410))) (node (node (lf 11476885643) (lf 113643749955258445145505848) (lf 115456506216470) (lf 11476885643)) (node (lf 57727112241189) (lf 3309923) (lf 93466273562666) (lf 57727112241189)) (node (lf 5839069255) (lf 909801898499457032) (lf 5839069255) (lf 5839069255)) (node (lf 14564384981) (lf 81371645263892) (lf 14564384981) (lf 14564384981))) (node (node (lf 927837191354310794) (lf 3252619) (lf 6979633188) (lf 927837191354310794)) (node (lf 131404458746027) (lf 3441021) (lf 131404458746027) (lf 131404458746027)) (node (lf 1486246156383649867) (lf 76969169567756) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 6241755165) (lf 84667093172246) (lf 6241755165) (lf 6241755165))) (node (node (lf 1253401) (lf 3309861) (lf 7785480228) (lf 1253401)) (node (lf 30239992635415) (lf 17247289366) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912858300559) (lf 76973598982156) (lf 114912858300559) (lf 114912858300559)) (node (lf 1810649) (lf 4563714070) (lf 1810649) (lf 1810649)))) (node (node (node (lf 581671) (lf 139654084813006) (lf 7785185302) (lf 581671)) (node (lf 270361) (lf 3293515) (lf 135247849635878) (lf 270361)) (node (lf 12684992669) (lf 74770146443272) (lf 12684992669) (lf 12684992669)) (node (lf 46734814781461) (lf 78073110511630) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 42333143965709) (lf 139105067032763) (lf 945840589646364698) (lf 42333143965709)) (node (lf 102816082665643) (lf 3178869) (lf 4698177586) (lf 102816082665643)) (node (lf 44535120453701) (lf 74774576168968) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711885001) (lf 81368558387220) (lf 16711885001) (lf 16711885001))) (node (node (lf 10403094675) (lf 3326221) (lf 93463186325540) (lf 10403094675)) (node (lf 11879686289) (lf 7822194185559232315408) (lf 11879686289) (lf 11879686289)) (node (lf 119860459298954) (lf 76972793446412) (lf 119860459298954) (lf 119860459298954)) (node (lf 14832853149) (lf 84670180179990) (lf 14832853149) (lf 14832853149))) (node (node (lf 1269787) (lf 3326251) (lf 4563812390) (lf 1269787)) (node (lf 8120639513) (lf 17247551526) (lf 8120639513) (lf 8120639513)) (node (lf 14027448521) (lf 909804097522712588) (lf 14027448521) (lf 14027448521)) (node (lf 66528037642313) (lf 6979633174) (lf 66528037642313) (lf 66528037642313)))) (node (node (node (lf 109962438312073) (lf 1153054011731607728) (lf 6979895318) (lf 109962438312073)) (node (lf 1319057) (lf 3293523) (lf 115456506216486) (lf 1319057)) (node (lf 1564861) (lf 7748398197666958622728) (lf 1564861) (lf 1564861)) (node (lf 120960574963860) (lf 81366276554772) (lf 120960574963860) (lf 120960574963860))) (node (node (lf 112711552868493) (lf 139654822838458) (lf 1107970178647638042) (lf 112711552868493)) (node (lf 102266259726474) (lf 3252619) (lf 115455700910150) (lf 102266259726474)) (node (lf 57729796874309) (lf 666609713080860684) (lf 57729796874309) (lf 57729796874309)) (node (lf 104576584825608357357895706) (lf 1107966880112754708) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1243039680132481045) (lf 3408153) (lf 4698177572) (lf 1243039680132481045)) (node (lf 1482805) (lf 7822230229749414133804) (lf 1482805) (lf 1482805)) (node (lf 51132458688581) (lf 76969169682444) (lf 51132458688581) (lf 51132458688581)) (node (lf 14967070935) (lf 4697915414) (lf 14967070935) (lf 14967070935))) (node (node (lf 120409073901723) (lf 3326259) (lf 6979731494) (lf 120409073901723)) (node (lf 1531963) (lf 8781316786604770230280) (lf 1531963) (lf 1531963)) (node (lf 14027399313) (lf 78067741671438) (lf 14027399313) (lf 14027399313)) (node (lf 7449960491) (lf 93463052107798) (lf 7449960491) (lf 7449960491))))) (node (node (node (node (lf 319497) (lf 1974445) (lf 93466273333270) (lf 319497)) (node (lf 86322065875085) (lf 3178821) (lf 7785185318) (lf 86322065875085)) (node (lf 138001394393259) (lf 945830694041600008) (lf 138001394393259) (lf 138001394393259)) (node (lf 185823505596499) (lf 78067876003854) (lf 185823505596499) (lf 185823505596499))) (node (node (lf 10403045515) (lf 136356019486902) (lf 111058459639830) (lf 10403045515)) (node (lf 3154452519) (lf 3162467) (lf 93463186538538) (lf 3154452519)) (node (lf 178126521434181) (lf 945830694041976840) (lf 178126521434181) (lf 178126521434181)) (node (lf 135804250415315) (lf 909808493555531796) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 113811198713999) (lf 2105593) (lf 4697931812) (lf 113811198713999)) (node (lf 12684992683) (lf 3375485) (lf 111058459885642) (lf 12684992683)) (node (lf 14497161352) (lf 693631310174011404) (lf 14497161352) (lf 14497161352)) (node (lf 8191345281055680184474) (lf 84664945688598) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 954862087519248530) (lf 3178789) (lf 111057654333476) (lf 954862087519248530)) (node (lf 12349513876) (lf 8855392017465150701620) (lf 12349513876) (lf 12349513876)) (node (lf 1695823) (lf 76972793577484) (lf 1695823) (lf 1695823)) (node (lf 106390194915959185433296928) (lf 7784923158) (lf 106390194915959185433296928) (lf 106390194915959185433296928)))) (node (node (node (lf 581647) (lf 16980222125) (lf 7785037846) (lf 581647)) (node (lf 8117414157133615939724) (lf 3211591) (lf 6979895334) (lf 8117414157133615939724)) (node (lf 1126004372998013082) (lf 693629117190586376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 119861130453138) (lf 909805195020779534) (lf 119861130453138) (lf 119861130453138))) (node (node (lf 13624369291) (lf 1153058410315055288) (lf 7785480214) (lf 13624369291)) (node (lf 58827831877675) (lf 3342691) (lf 909820590197129258) (lf 58827831877675)) (node (lf 5839118407) (lf 8781596009781667708936) (lf 5839118407) (lf 5839118407)) (node (lf 14564384969) (lf 81366410887188) (lf 14564384969) (lf 14564384969))) (node (node (lf 79724190736521) (lf 3350935) (lf 130849265991716) (lf 79724190736521)) (node (lf 131403384971407) (lf 3539325) (lf 131403384971407) (lf 131403384971407)) (node (lf 1486246157188972619) (lf 76970377527308) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8389369885) (lf 909811792090447894) (lf 8389369885) (lf 8389369885))) (node (node (lf 84628054252200188107210760) (lf 3326245) (lf 93463186325542) (lf 84628054252200188107210760)) (node (lf 93696104730989123407757334) (lf 10805100566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131405532717199) (lf 76973599129612) (lf 131405532717199) (lf 131405532717199)) (node (lf 1777873) (lf 4697931798) (lf 1777873) (lf 1777873)))) (node (node (node (lf 92369178460297) (lf 139654084812974) (lf 135247849619478) (lf 92369178460297)) (node (lf 1319071) (lf 3457357) (lf 137447141326886) (lf 1319071)) (node (lf 4228341815) (lf 74771488620552) (lf 4228341815) (lf 4228341815)) (node (lf 64327135158293) (lf 1107963581577871374) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 42334217707533) (lf 139654890217690) (lf 84666959052826) (lf 42334217707533)) (node (lf 102816082649227) (lf 3277173) (lf 115454224416818) (lf 102816082649227)) (node (lf 48933166964805) (lf 1071931485890396168) (lf 48933166964805) (lf 48933166964805)) (node (lf 1794139) (lf 945837291111497748) (lf 1794139) (lf 1794139))) (node (node (lf 14161191059) (lf 3277077) (lf 945849385739436068) (lf 14161191059)) (node (lf 16174686353) (lf 7822338300747308433424) (lf 16174686353) (lf 16174686353)) (node (lf 119860593516682) (lf 76973598752780) (lf 119860593516682) (lf 119860593516682)) (node (lf 14832804045) (lf 2550431766) (lf 14832804045) (lf 14832804045))) (node (node (lf 50031738724379) (lf 3162419) (lf 4698030118) (lf 50031738724379)) (node (lf 16711622839) (lf 639585916427550728) (lf 16711622839) (lf 16711622839)) (node (lf 16174948559) (lf 76973599424524) (lf 16174948559) (lf 16174948559)) (node (lf 66527500509225) (lf 130849265991702) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 9597722763) (lf 1675405039931916340) (lf 7785201686) (lf 9597722763)) (node (lf 1315079681447624741) (lf 3342675) (lf 7785480230) (lf 1315079681447624741)) (node (lf 1548473) (lf 765686711228645384) (lf 1548473) (lf 1548473)) (node (lf 48934106587207) (lf 81366410772500) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 112711552966797) (lf 14020102025499227422780) (lf 84667093516314) (lf 112711552966797)) (node (lf 1417261) (lf 3424633) (lf 1071972167417741382) (lf 1417261)) (node (lf 57730333745221) (lf 666609714020384780) (lf 57730333745221) (lf 57730333745221)) (node (lf 138003542139091) (lf 81368558485524) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 1243039680132513813) (lf 3424537) (lf 111055641034788) (lf 1243039680132513813)) (node (lf 29140480991253) (lf 7822338316140471222316) (lf 29140480991253) (lf 29140480991253)) (node (lf 42336231399437) (lf 76973598867468) (lf 42336231399437) (lf 42336231399437)) (node (lf 14967070927) (lf 111055640756246) (lf 14967070927) (lf 14967070927))) (node (node (lf 1286173) (lf 3359031) (lf 135247849472038) (lf 1286173)) (node (lf 34638576115755) (lf 666607519426314248) (lf 34638576115755) (lf 34638576115755)) (node (lf 16174948497) (lf 78067875889166) (lf 16174948497) (lf 16174948497)) (node (lf 8255266891) (lf 93463186325526) (lf 8255266891) (lf 8255266891))))))
set_option maxRecDepth 524288 in
private def p10392 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x116c21a846b08ae07f4157810104c601e204fc025036e075404f80a104da134414e8187034a10c420381fd054d027e1ed83e501c2027c134826d04d60a3c14e82790262061c06c81a501d6089c20b43e5802610221edc19309e107560ea83d980260f9a0eac1d503260f6a0eac025036e0614009829d07ca134c1ec401f803e07b4027816300f70004012807b0081007e0f68163009e000401281d5003d149e09d8212860f004c1ef4073832a049a024c04903d607a40a1804f0a32006e039801a845f08bc09442c58012004c18341d583aa01020d5c0110901012600080488237000407281aa812300241854049809e0b14024811b012113860ca800109c102360098380807f023401f81d5004914960fb82a68a4704042674521848208da10ac215040a08da28dc28d024d144610a82050471021e051808704d5011603f804489e702fc07e851081a7034c09341f789a2132410e80a3024e07dc10f44dd8372040426e44e385320a7c268838784fa075a1bec1f30516146c0e1c1b709c5043e0e18119021e055a0f6c4f307060e320cec38700220df20cdc19d03da066a277c0ad027213ba28fc4d104f205ca28ec1010579145e06d84dd04f606dc14584e389c60552279c01509cf004c1bf438380220e0a270c15302ae05640db84e0859f0aac27982cd836e05640aa42478332039426b82af09e6091c13781590357017c273807f017e011204ac0950355025e0008096850b080c0a641f1839e0a120c8c029032106c60d881f0805b00b428b428182b2054a039c0fb00e50946166825f00dd00960128154848b0a04167422d804a058c0aa41ab848a03d40d58251045913ae13f80ee81ab068c275405381aa014a0c8c0cf0179019e0c8806689a707f40f941d781be05ce05280db017e03f405d410f82e6075c0c7810f03190ad60ca818482a3030c26c80a5048e09aa04ec241042902660d280ed0569025e04e8097013201040a8804883cf134c06d415d81be036a068c17901a1056e0ad815d03cd13e60c182ed89be049a15fc16f02a508c60d28182845f096c14640d181a2011c028422382be0492083c139024d03de07b8230818f031c08380ba8427066409341ad84b60a7a069c4df0309026e0bb821301a6026a087c1ad03ca043a0f1c241044904660e1815480fb04640f1807d0121007e00f804f05ea010408a808c83e3088c11741d783a2075c0c641bf85da06fa091c2ed09f1047617682be821f0bb40f8410d85da048a074c10d023a043a073c0e9023e039a098c1a30261031606280b885730a2c15c44ef89de049a28dc1970555146602780188a2f042c05d451583720612128c25103cd021e13c80d88043008404380448a2700ac0264511806202ea287c28b024d143608584ca8047032401180b88527057c149428783220a1c09344cd899a0362285c02d021602f2284c02502c6054a178c0c305e113b609c84ec8a0f064c110450583260eea1fbc01307ed13fe00a84fe8857004c215450380221232280c48d09ff004c1f9422f81ee08ba1a4c0110691070600a84b8837f06fc0e081f087b7004c1ed44fb82d60a4a1f1c01307c50c060098009060113ae0cb818284ab095414644db80220f72168c44700260f5a161c22b043d0ade10f821d04ed0ad60cb80e309b50ace26980d88563004c1f542ad89020a9600983ec81bb037405242a38372061a150c02f09d50a1612184fa8507008427b422d848a08b2042c093010901be04a806e847f090c11f4281850a0a0213ec28304f9098e141826284b70a0c12d42558506095212cc2a304b10a5e159829684af0b44150424985620ada123c2b104ad087616182b483e70ab40f941e7854a079a0bec09d02f9014e04e8052811b02640464051813a0142045c0990115023e04c808e8123025c048409b84920872039c09b00e508c61238230845f091c11744cb8046132a27ec03102ad0bd600f804f00850bc60dd80a085db0bc417682f489d713f40ab42ed85e20bb2265c0c90175027e070809e84cf07ec26541bb83e613ac133414f83fe06ec0a744fd80fa0132059c0c301650bb600982ec855f0abc0f94147827204920a2c14503de051a0bec17d00a113ee088823e89f306bc0f2817503e10efe07080e5077d13c62788126858300a4001425f8582097a27bc055000509fe168827e89eb00ac00144e980aa13a226dc18309b60362277c4ef014513ce1438128854f0a9c0f9429383e60a4c0a644f189de0282165c02300050b2616582c8849707cc12582a689df09b4145c2a3051513b6092828783e60a1c275c2c3054d13a6013800289cf039405242bf813207540ef81f084a3094415f44e583d205c213ac241045109961658264849f093c13a426f849e09ba271c1590251092e1258267014913860c2812909bf132414c44dd81b6136c0c2429d85460a72155c1f3030a0aac14dc2b10535136e14e82a304f51366040805e89af0aac0f944d581c20af4269c0a504ee13461618266899f0af4266c4cd03e50af607080da84a70b0c1294293857a0a4a266c2ab04f30ac413c427384e602ca126c24d029d132e0f9816b055a053c14ac2a305290936126829285230a44264c2c3050d0b1600f804f00950aa600f8002851f0b14147424d849a0aa40f9427383e609cc15ec2bd05510bc6008801505e1) (ReplayFast.packedGroup 6 0xf52039c3e300db013c0268123033204640cc80df0122023412c828b052a0aec02f805d0a4e049c0948221043e024c0e78111026e057c12180f5002601bc12e825f059209940ad81f1010a05a40a7404f803e0c1c027804d003e037c03684b1033213bc238406d82720684030c1990155013e030804d003e131c25784670332038c0468091051a0964293812700ba04cc03684c5065a016400c844309b2003c1ba804f07310186026819500ee018409c8013024e0a34144828b04b609f414d824903e6060c0ff819f002a00241fc80e300be017406c850703e203c41284061809a0654030807308b203ac04c809f046101ce03983e280c301340ca800108da12cc271811d00c101de0268195003e000404a8139024e0a34144828b04b609f414d824903e60ad409a80e300be036406d85070222045c119807703e209140824135896201842344095809a007c26384af08ce01ce071819500020234271806100f20a3415d80d5056a060c09a82590252087c0ed81c9012a0172026c04d00e601340098015030e0eda09dc39b00ea01640be407380ae13fa026c04d00e6004c1d080550792101c09d84df02ad01ce00f8144809b06240d28013009a041c144828b053602440ab8015075e015403941a5802600541fa4189803e06240d0810700260a2c04883de8343007c00984268313007c2638193084a08c414e809108cd055e0c9851482a708bc26c415180260fc20a2c013080101ce00a843280c3065403d851a803f030400f80610026055c0a2834d00e6016402b83cb074603940a88199081101ce0398013081a05160ab801300c201cc00f80e1031201640a280c3014a0054135827902a60af20a2c0e1028a0d1c08082bd04ee0d3c1aa819903ed062600980730826055c070801300c201cc00f835301860acc052800904da09ac12c828b04f2092415e8101020605f40cc805f00ba049c11080f1026e09440f841578026055c207416d84aa00ea0abc01300c201cc0b680c3085a016402b8157014a09ac13c80db02020f520b6c013003e0d5a030c013011605b40098123002a061c030801501c206641fa80eb0272010c28d418780ae0e7a0bec3a900aa0f420b6c07309fd05161a9805706750456120823c80e7060403981138026022e00a83ea803b022c08981150175005e00b817d003904c600a82a481a70644067816f054101ce03980c1802600541eb407381a601cc02a814500260a2c09880c3001e005406080e1014a09ac13c80db02a704041e340c1800210bc20a83d5070a051c080815902a605bc06084308263007c0b6834f020e0d5a079c1010186079a060c1fd04e501ce0698145002601cc00a808303fa003c061829d05160004073819b0182037c0798197030a0b740db820d02a903ce24f8415026210c40b784e0818303041d581070765030600083c1078a0dec218814702de0a02041c0c3054e134405280df073d01ce069814500260a741458259003e061c100819b03120404004807301c20af413b84d1043a029405180c10342065c0c1805d00be08840cf80f30106094411f41a18682041c1a14073868a0ddc039836e8313039c00f814900020cec06f8357032e060c02f81850342072c0db81bd02aa095c10482c703e20ba20c3c01f0002061c1a0834503260b3a0c3c01f000200541b18369032a0df20a2c26d028a030c052801301c201320a2c14500aa09ec00f801506b2040400982bd06ad05b60098354828b05b400a814482e7037c1a2416d84da030c052801301c2055e06f83ac828b007c096c0130695034e09680d28277041c20240d380260ff4202840701c2064c069412d825a0a2c009801507ea0fe408383ec82630e140838380825b0244091c015012d01ce09c8072823b04b40c141078326041a08cc01301d7037c20280d389de0fa2055c50f012102860ca807b09c60a340e182b4813f00042718472807f002401f409780260fe2048c0e1008309b413d8040811b037c0214089801e023203dc26f070d01e613d826d03ad018600a83ec804b00940ab404d802a0fe200fc00f003d011e1d6828307a9010e137827d008100fe009830a803f058c00f40258322033c03e804c803f010c0f6801f004a002401f8057064d00fe000815302de00fc023832b06260ca4000832300460c9c18d808900b2133c080830c804b00240a2802500ae0b12012c3010002054c0b78025007e039c023802300f201ec044806106620cd417f831f00b2046409c80df061e03a408082e0811307e40fe832102320c7203dc013060501e61978337064a0ccc17e818901c204e40cc82e280c30004030824705f101860708001048e133407682fa8087007c021801300120c12021c025036e004c02180d303260242021c013027604e41844041800205ca01fc00100f6010c0208115007d007e000801f00ae0a0c0f6804f02c600940a982f5008201e40db816f017e018428c8017026602ac064808908c2130425f84b7095603840fe824a8113022404b84c3095a02840fe81ba812f0f6c25a843f094e04c425c408988ca11742318455032607f41554079809e0a0c02b8001004a054c17a8041036e025c0b3816d02de02fc03f80610112047428c8017026606d409180ab0192027c0758078826304040fe84ce81d7028421584d1054e07f4009840280f3)) (q (ReplayFast.packedGroup 6 0x58c28484cb0046032411a807c81db007c15440ad815a03a2075c01107fd03a60068382817300a406780b881bb078404d40ab840a05dc055823680ff007c03f401b8036005400883cc803710e400983c68033006c00c40c5862e003c17b40bd82d60a4a04dc22501ee08a203ec09b042100e6074807d09f900de0b68124806700cc169803705b500ce019803905ad021e043834d00220d82056c01f09e9029606e82b9009d021e043836900220d5a043c0c5014a02f404380ad06c9021e05e80c501c2021c1a880ed06c9031600a812c817b0d241ad40a586ce00441aa407f811a090404e81a7042a086c055401f8002007c2088001003e06aa032c17500c901ae0bb821880a7014c07580a506b9019e0e881c703d60592024c38906fe01241c5405381d6038c070833c809701ac05e80c50212014a01ec0cf005202e401e804a8077094c264803b025201fc03340ef888a113409c844681d70d7c0b9836c81cf096c15d40dd8272084a04cc139013102360f182750362023407b406f832601ba06cc1ef09c902be01880ae81af082c11c40cd8482085a01ec17b0079032e0d4818e81630714085823a814b039419f408f81860292031c11f01f2018a035c08f00d502be047810e8157023c0df4053811e043201ec03d00a502860b5814e813f00ac15f409181860372047c08f012102660ca84f8806b0b6401a82d48127080c058409185e6004c175408f802a0044177408d8366062a032c1af028501460bf805080c7018c03281d9011d01ae066806a8117022c2418487032e0eca045c08b0a0a0eda045c199032a1272028c0d700a10216237801307d100be01780928093004c024406b81960432024c0490022123c0358492810700c400080028087064c01880e10086013614f828d009901de007837e80df04e40d184f880db118c0fd845e80c3068c0c1405f8022108202ec01507d1016e008840a80b3020c2054055892207e424b404f83320b0a022c19305da055a021c26f04fa029427980da80830e4400583f28003007c021800100820e9402a83cd081601141ff8101083a0f7420f819301c2018402f4045803e010c0008041074a102c02a83cd07ba107c0c98091053a013c0ab84188083106c02b83a48003007c021805d00b206540c0805b0002102c20e83dd083e039c0cd80df03ee09dc14c82bd056a03f40db804107fe040c210823b04120554172806d02961062020c01f0086017420583dd01be01640ca800100820284022828b083202641a84059879a016420d405d8086007c02e840a80c3000428b405f80be07dc13b8299057a055c03b405f895a137425d405d8086007c20e8043003e017c0a483dd083e037c0cc805d03ee0ffc13b851c80bf016c021801f08320f7420f83bf033201d40fb835104ee011415e810107fd011600084cb019203f406d827b04b20a2c02f8045025101760718199008602340488061051a0aec12c813d027e0504094821f09b2017402f81cd01ea01bc0b0829704c1010e02180aa80eb03940cc815f02a5010e021808a80db06640728524808701b40218011015e038404f801f00ea015c23783b502020664042848e815f004400f80af00b210e2057c09f00eb007c246406983321362021c06d00ea004406c805701220964021828d01c2007c057819909b204a40ac806904ee13440fb811b06e1036604f801f0a0501d6036809f003e036402c807481b3010c15d80e1003e0004220805501ce066c1e184bd00c206640fb821f04ee07d406d82e701fa081c05d404582b20112057c01f0769027e04f80ab803e012204fc01100da007c04f847700d7064c07081f704ee0a64035409f803e123a04cc15f02510256288823903be074c0e3406b830601ac06c4093838a0552021c0e1008501a602e806901b101b600f806c8117007c041c01108ed01de08084a880eb004421c406d8022124a027c00105160a74026c129059a0612024c011088d011e008846e804b00040b78024803f004c045801f026100fe0c383f2803f013401f80470272004c024801f0332038c093828d05120a2c12d827d049207cc02f805d01b603641618221040203c407f81f1002a13ac163401f803e013c1ef8203054e13240834049802600fc1f3404787c600fe026801f008e01b402d80df0026020c101807700ea148c217824b017e030c1ab800f007e0e1402482f502ce05641428291028d01de026801f008e01b400980830406037c03b81990a4a10a402c83d28107037c0418101084a109c0cc8085857a07dc13b4083884601641e7406d808e013400f801300da080c0418101010a015c267842c810b020c080801f00da080c26783ac810704ec02b817c80db0e9c02b8422808f013402380df032a01b409c8127051a0a2c137827d03e6029405780da80db0134023801300b60004217806d04060054041824706cd01b60098084808f013400f80130126011c0c980e103ee09dc15382bd040604040364047884e080c276815f00e6011c1ab4093885e064c070842509ba0eac02a83d2810b007c2124073837207cc126829d025e0a8a036c3a700aa0f3a027c39d00ae0f82026c04d009e01cc03683d9027206640718127051a0a24145825b04fa09240f9805f00ba036406d82c3044207fc0f8811701e20b1c13f8013002a03ba03bc42d00b2) (ReplayFast.packedGroup 5 0x2ea03bc241005201ac05b80950229013e040808b00ee06442658073009e022203bc0fd017a01da040c50b019e03e428580cf0101026618883150106031405c8191017e03f426a8318810b016c010406d818201b2041c069010a080c015c02b021101ee03d849680570ab40008003010600ac0404083800213d407c4081801e139a037c207019901a600a805b09b501860c880f70171013e02783bb076e0ee403783bc809f020409c8127051a0a2412d829b0492013c25280610939013e041804f00d20daa041c0e501e101a602780690879020621d849b093e0d9c22684a101aa03940d6806880ef022c039808101d201dc06d827b04b20a2c093813908760ee424f806906cd020623a847b076211fc040847c80ef121c24483b3090a08ac071806280e711dc21c8481091e125424983b506ca038c0734055807e0126273838c8087012401fc00f01b9008607d80ff0042042401f8055090202bc24680430925015604182a4807f008401f848b00aa00c4082403f8042054401f81f900f500fe01880eb01c2025a010c0ff004200fc1f7803f03f6028201fc03f03f6052400983ed07e6029c0398098807f02c4009818103f60fb407a803f00ed02c600983f4807f037c01f402181fe02c401083ef0143002c0834021816201ec0f982950142006c27d8159004204b40af82a480430abc13e84cb019203f401084cf02ba0eea084c151091501de075802900ed041e1c68029020b124c07080ea814f0fc4053834a8207003c1c440ff87ee124207dc2b108ed03e61c680dd80160fba03dc01307f501e6240800f0715013601880e90116037403c807b04b201341b184d9086d03761dd80430765032e0b785128137026c06540d9802210840ff8418813707a40ee80dc80d70904035821901b205c40f2809a80bf005402f4025804a0b0206bc24101ad03de05f80fd03cd039e02780e700d10266286801a8077057c01d40818346026201bc08102be00da07ac13903f6099c0db8287031903c604f82d080c70adc06d401780c6005a075c2a70a3e135a074c0e901be03aa057c01f015d02a60ce800d015103ae071845081d30ebc07083ba80c703ec03140bd803e0b2a058c1ff03f6128a054c00b07ad024e06184d480b7007c02d82c1005d016e00a80a90126016c07580b101c20dcc154802e81270054054809301d502c610180a2815302b400a80b0814f07ec05e405b802a016a051c2af01461332049c0c304060abc178824f014e024a051c26f0152028a035c24100d60332058c0110831027e00a84da805f0054074402d805e00b410780b0807b05bc01e809e815b0054056407d845a))) (q (q (ReplayFast.packedGroup 4 0x3c00080d30322033c0b780390195000600b80830052000c01180010381005e0fc8083001e005c0108452802f003c0fc805e801f003c0568083001e0064057807d005a00c401280a9004200740208079002e013401b40178002005a012c025004203c200cc083001e0c44010803d0189003e041800f003200cc0108448806707ec011c085089d0066007805b00d9003e0348083001e006402b82c100a90076063804a8033020400d80190039005e0908071002d007607784450892112c02284508033140402180b9032202fc07e806100020b02007c0830132007400c80810036008c05f80b900f200dc074800f0926123c1da849500e6066411584cb01fa018a007c00f07260de41ca80a5072d008e01980230996033c07e80a9006a00de0818476806b03a40f3403380e600cc0c880fd006a013c0288053006e018623a84d5090d014e1d884d50775014623c84d50931013e029806106c100de03a80370272127a01ac0ef088a11241ad8037075d00ce054800f01120e3c19c837900ea0e5200cc241003e01fc046809b00ca069c05580cd019e05c40bc8018803b013c00f8081059601dc045819b003a00cc05c80cf00dd00ce03b806b010e025405a80350a42019c1088051006500d60438209040a02740688033806600d416f409581ae) (ReplayFast.packedGroup 3 0x5400680ed07d600641f6834b01be003c136808e801b00340f64003800600540108023003e005c001401f803e107a011c01f0815008604f8002803f0044001c0550052000a00ec01f0039000e00f8002801f057c1458295044604ac007400d801a00fa00bc0e1002d007606184d1012200ea002c005076a037c23b400980120b4404983648033009c27b839e8003000405940178002028a007c0010299002604b8492800f002c0088048800b092c000c005000e000400483ee800b00140004007800e0006000800f009200fc007c02f000300040078017002a036200bc0170002042200bc00f03fe01a403d40018106)) (q (ReplayFast.packedGroup 2 0x13a40024007800203b4003400f80220002001c00d0002000c023400d8026000600b8001002a00aa000c0010006017400b4001802e005400c801f002e0f5c1cf800f001a03b400d834b020200741388000803300641eb80df002e003c00680ed003603cc1a5401f87da006600a801787de016c1ee400f8026) (ReplayFast.packedGroup 1 0x1800100b1000e0898001801a003c2238003001e00340008007001601241b280050872040400440058186))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10392 : (runProg 5 (evenMask 217) (s10392,get4 s10392 0) p10392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h75 h83 h89 h99 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s10392 := ⟨⟨⟨⟨⟨(R u65 Z28 65),(R u49 Z2699 49),(R Z7335 u75 75),(R u65 Z28 65)⟩,⟨Z676,Z3596,(R (R (R Z7588 u83 83) u98 98) u99 99),Z676⟩,⟨Z1483,(R (R Z6765 u75 75) u82 82),Z1483,Z1483⟩,⟨Z2083,(R (R Z7058 u75 75) u98 98),Z2083,Z2083⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z2971 u50 50) u57 57),(R (R Z7369 u75 75) u99 99),(R u65 Z225 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3733,(R (R Z7621 u83 83) u116 116),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z6828,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2200,(R Z7176 u75 75),Z2200,Z2200⟩⟩,⟨⟨(R Z295 u66 66),Z3248,(R Z7454 u99 99),(R Z295 u66 66)⟩,⟨Z1100,Z3861,(R (R Z7779 u99 99) u122 122),Z1100⟩,⟨Z1834,(R Z6907 u98 98),Z1834,Z1834⟩,⟨Z2333,(R (R Z7254 u98 98) u122 122),Z2333,Z2333⟩⟩,⟨⟨Z486,Z3436,(R (R Z7532 u82 82) u99 99),Z486⟩,⟨Z1316,Z5598,Z1316,Z1316⟩,⟨(R Z1948 u54 54),(R (R Z6960 u83 83) u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u112 Z2430 112),(R (R Z7313 u75 75) u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R u118 (R u114 Z2777 114) 118),(R (R (R Z7343 u75 75) u89 89) u98 98),(R u3 (R u1 Z92 1) 3)⟩,⟨Z715,Z3637,(R (R Z7595 u83 83) u98 98),Z715⟩,⟨Z1507,(R (R Z6773 u75 75) u116 116),Z1507,Z1507⟩,⟨Z2116,(R (R Z7096 u83 83) u89 89),Z2116,Z2116⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3051 u115 115) u121 121),(R (R Z7377 u75 75) u116 116),(R u65 Z232 65)⟩,⟨(R u3 Z944 3),Z3769,(R Z7652 u99 99),(R u3 Z944 3)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6844 u98 98),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2227,(R Z7181 u75 75),Z2227,Z2227⟩⟩,⟨⟨(R Z348 u67 67),(R u112 (R u96 Z3310 96) 112),(R (R Z7493 u82 82) u83 83),(R Z348 u67 67)⟩,⟨(R u118 Z1131 118),Z3874,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1871,(R (R Z6918 u75 75) u82 82),Z1871,Z1871⟩,⟨(R u48 Z2350 48),(R Z7295 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u3 Z520 3),Z3489,(R (R Z7543 u82 82) u122 122),(R u3 Z520 3)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z5636,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨Z1988,(R (R Z6968 u83 83) u122 122),Z1988,Z1988⟩,⟨(R u112 Z2473 112),(R (R Z7320 u75 75) u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R u118 (R Z2784 u117 117) 118),(R (R (R Z7353 u75 75) u98 98) u99 99),(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z773 u75 75),Z3661,(R (R Z7601 u83 83) u99 99),(R Z773 u75 75)⟩,⟨(R u32 Z1535 32),(R (R Z6793 u82 82) u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2136,(R Z7100 u83 83),Z2136,Z2136⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3104 u116 116) u122 122),(R (R Z7392 u75 75) u122 122),(R u65 Z239 65)⟩,⟨(R (R Z1065 u5 5) u17 17),Z3823,(R Z7664 u122 122),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6866 u122 122),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2274 112),(R (R Z7216 u83 83) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨Z403,Z3333,(R (R (R Z7498 u82 82) u83 83) u122 122),Z403⟩,⟨(R u96 Z1235 96),Z3881,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1899,(R (R Z6923 u75 75) u99 99),Z1899,Z1899⟩,⟨(R u112 Z2376 112),(R Z7300 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z605,Z3517,(R Z7570 u83 83),Z605⟩,⟨(R u32 Z1419 32),(R (R Z6260 u75 75) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2025 u99 99),(R (R Z7003 u99 99) u116 116),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u112 Z2487 112),(R (R Z7324 u75 75) u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z2839 u115 115) u117 117),(R (R Z7362 u75 75) u99 99),(R (R Z189 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z819 96) 112),Z3697,(R (R Z7609 u83 83) u122 122),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1601 96),(R (R Z6815 u83 83) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2156,(R Z7146 u116 116),Z2156,Z2156⟩⟩,⟨⟨Z267,(R (R Z3153 u117 117) u121 121),(R (R Z7414 u83 83) u99 99),Z267⟩,⟨(R (R Z1091 u81 81) u117 117),Z3848,(R (R Z7737 u98 98) u99 99),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1821,(R Z6888 u83 83),Z1821,Z1821⟩,⟨Z2313,(R (R Z7221 u83 83) u116 116),Z2313,Z2313⟩⟩,⟨⟨(R u65 Z450 65),Z3418,(R (R Z7506 u82 82) u116 116),(R u65 Z450 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5095,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1924,(R Z6933 u83 83),Z1924,Z1924⟩,⟨(R u112 Z2387 112),(R (R Z7308 u75 75) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3559,(R (R Z7580 u83 83) u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1450 96),(R Z6748 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2065 112),(R Z7040 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2692 49),(R (R (R Z7329 u75 75) u83 83) u122 122),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R u49 Z2700 49),(R Z7336 u75 75),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z678,Z3613,(R (R Z7590 u83 83) u98 98),Z678⟩,⟨Z1484,(R (R Z6768 u75 75) u89 89),Z1484,Z1484⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7059 u75 75) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R u65 Z226 65),Z3035,(R Z7370 u75 75),(R u65 Z226 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3756,(R Z7629 u83 83),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),(R (R Z6829 u89 89) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2203,(R (R Z7177 u75 75) u89 89),Z2203,Z2203⟩⟩,⟨⟨(R Z296 u66 66),(R u48 (R u32 Z3280 32) 48),(R Z7462 u116 116),(R Z296 u66 66)⟩,⟨Z1101,Z3866,(R (R Z7791 u99 99) u122 122),Z1101⟩,⟨(R (R (R Z1865 u98 98) u99 99) u116 116),(R Z6911 u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116)⟩,⟨Z2338,(R Z7258 u99 99),Z2338,Z2338⟩⟩,⟨⟨(R Z506 u66 66),Z3449,(R (R Z7535 u82 82) u99 99),(R Z506 u66 66)⟩,⟨Z1317,Z5610,Z1317,Z1317⟩,⟨(R u118 Z1960 118),(R (R Z6961 u83 83) u98 98),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u112 Z2431 112),(R (R (R Z7314 u75 75) u82 82) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R u118 (R u114 Z2778 114) 118),(R (R (R Z7344 u75 75) u89 89) u99 99),(R u3 (R u1 Z99 1) 3)⟩,⟨Z718,Z3639,(R (R Z7597 u83 83) u99 99),Z718⟩,⟨Z1512,(R (R Z6776 u75 75) u122 122),Z1512,Z1512⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7097 u83 83) u98 98),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩⟩,⟨⟨(R u65 Z233 65),Z3054,(R Z7379 u75 75),(R u65 Z233 65)⟩,⟨Z989,Z3771,(R Z7653 u99 99),Z989⟩,⟨(R u3 Z1772 3),(R (R Z6845 u98 98) u122 122),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2261 48),(R (R Z7182 u75 75) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3318,(R (R Z7494 u82 82) u83 83),(R Z349 u67 67)⟩,⟨Z1178,Z3875,Z1178,Z1178⟩,⟨Z1879,(R (R Z6919 u75 75) u83 83),Z1879,Z1879⟩,⟨(R u48 Z2352 48),(R (R Z7296 u75 75) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R u3 Z532 3),Z3493,(R Z7548 u82 82),(R u3 Z532 3)⟩,⟨Z1360,(R (R Z6242 u75 75) u83 83),Z1360,Z1360⟩,⟨Z1989,(R Z6969 u83 83),Z1989,Z1989⟩,⟨(R u112 Z2474 112),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z2823,(R (R Z7355 u75 75) u98 98),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u48 (R u32 Z793 32) 48),Z3665,(R (R (R Z7602 u83 83) u99 99) u122 122),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1548 96),(R (R Z6796 u82 82) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2144,(R (R Z7101 u83 83) u116 116),Z2144,Z2144⟩⟩,⟨⟨Z261,Z3125,(R (R Z7398 u82 82) u83 83),Z261⟩,⟨(R (R Z1067 u5 5) u17 17),Z3830,(R (R Z7675 u116 116) u122 122),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1818,(R Z6870 u116 116),Z1818,Z1818⟩,⟨(R u112 Z2280 112),(R (R Z7217 u83 83) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨Z405,Z3372,(R (R Z7500 u82 82) u83 83),Z405⟩,⟨(R u96 Z1236 96),Z4761,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6925 u75 75),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u112 Z2377 112),(R (R Z7301 u75 75) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z614 u75 75),Z3521,(R (R Z7572 u83 83) u116 116),(R Z614 u75 75)⟩,⟨(R u32 Z1430 32),(R (R Z6414 u83 83) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2058 112),(R (R Z7006 u99 99) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7325 u75 75) u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u118 Z2869 118),(R (R Z7363 u75 75) u99 99),(R (R Z190 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z822 96) 112),Z3703,(R (R Z7612 u83 83) u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),(R Z6819 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7173 u75 75),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z3156 u117 117) u121 121),(R (R Z7417 u83 83) u116 116),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1093 u81 81) u117 117),Z3849,(R (R Z7773 u99 99) u122 122),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1822,(R Z6901 u75 75),Z1822,Z1822⟩,⟨Z2315,(R (R Z7224 u83 83) u122 122),Z2315,Z2315⟩⟩,⟨⟨Z459,Z3420,(R (R Z7515 u82 82) u89 89),Z459⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5158,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1925,(R (R Z6946 u82 82) u83 83),Z1925,Z1925⟩,⟨(R u48 Z2402 48),(R (R (R Z7310 u75 75) u82 82) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z651,Z3560,(R (R Z7581 u83 83) u89 89),Z651⟩,⟨(R u96 Z1456 96),(R Z6751 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2071 112),(R Z7050 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2693 49),(R (R Z7331 u75 75) u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R u118 (R u114 Z2771 114) 118),(R (R Z7337 u75 75) u116 116),(R u3 (R u1 Z90 1) 3)⟩,⟨Z695,Z3620,(R (R (R Z7591 u83 83) u98 98) u116 116),Z695⟩,⟨Z1490,(R (R Z6769 u75 75) u98 98),Z1490,Z1490⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7065 u75 75) u122 122),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3046 u115 115) u121 121),(R (R Z7371 u75 75) u116 116),(R u65 Z227 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3760,(R (R Z7630 u83 83) u122 122),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6835 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2204,(R (R Z7179 u75 75) u99 99),Z2204,Z2204⟩⟩,⟨⟨(R Z298 u66 66),(R u48 (R u32 Z3283 32) 48),(R (R (R Z7491 u82 82) u83 83) u98 98),(R Z298 u66 66)⟩,⟨(R u118 Z1125 118),Z3868,(R Z7797 u116 116),(R u118 Z1125 118)⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),(R Z6914 u122 122),(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,⟨Z2341,(R (R Z7280 u116 116) u122 122),Z2341,Z2341⟩⟩,⟨⟨(R Z509 u66 66),Z3452,(R (R (R Z7536 u82 82) u99 99) u122 122),(R Z509 u66 66)⟩,⟨Z1327,Z5618,Z1327,Z1327⟩,⟨(R Z1972 u98 98),(R (R Z6962 u83 83) u99 99),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u112 Z2432 112),(R (R Z7316 u75 75) u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R u118 (R u114 Z2779 114) 118),(R (R Z7346 u75 75) u89 89),(R u3 (R u1 Z100 1) 3)⟩,⟨Z720,Z3641,(R (R Z7598 u83 83) u99 99),Z720⟩,⟨(R Z1517 u89 89),(R Z6783 u98 98),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7098 u83 83) u99 99),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩⟩,⟨⟨(R u65 Z237 65),Z3077,(R (R Z7380 u75 75) u122 122),(R u65 Z237 65)⟩,⟨Z993,Z3773,(R (R Z7657 u99 99) u122 122),Z993⟩,⟨(R u3 Z1774 3),(R Z6857 u116 116),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2269 112),(R (R Z7185 u75 75) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3322,(R (R (R Z7495 u82 82) u83 83) u116 116),(R Z352 u67 67)⟩,⟨Z1189,Z3876,Z1189,Z1189⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6921 u75 75) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u48 Z2363 48),(R (R Z7298 u75 75) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z565,Z3495,(R (R (R Z7554 u82 82) u116 116) u122 122),Z565⟩,⟨Z1374,(R (R Z6244 u75 75) u83 83),Z1374,Z1374⟩,⟨Z2007,(R (R Z6989 u89 89) u122 122),Z2007,Z2007⟩,⟨(R u112 Z2477 112),(R (R (R Z7322 u75 75) u83 83) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R Z2834 u115 115) u117 117),(R (R (R Z7359 u75 75) u98 98) u122 122),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u48 (R u32 Z796 32) 48),Z3668,(R (R Z7603 u83 83) u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1559 96),(R (R Z6807 u83 83) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2145,(R (R Z7104 u83 83) u122 122),Z2145,Z2145⟩⟩,⟨⟨Z262,Z3141,(R Z7404 u82 82),Z262⟩,⟨Z1070,Z3842,(R (R (R Z7688 u89 89) u98 98) u99 99),Z1070⟩,⟨Z1819,(R (R Z6871 u116 116) u122 122),Z1819,Z1819⟩,⟨(R u112 Z2285 112),(R (R Z7218 u83 83) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨(R u65 Z437 65),Z3380,(R (R Z7503 u82 82) u99 99),(R u65 Z437 65)⟩,⟨(R u96 Z1241 96),Z4806,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6926 u75 75) u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u112 Z2378 112),(R (R Z7304 u75 75) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z618,Z3525,(R (R (R Z7578 u83 83) u89 89) u98 98),Z618⟩,⟨(R u32 Z1432 32),(R (R Z6416 u83 83) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2061 112),(R Z7010 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2645,(R (R (R Z7326 u75 75) u83 83) u116 116),Z2645,Z2645⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z2891 u116 116),(R (R (R Z7364 u75 75) u99 99) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z823 96) 112),Z3704,(R (R Z7615 u83 83) u122 122),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1643 96),Z6822,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z7174 u75 75) u82 82),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩⟩,⟨⟨Z289,(R (R Z3157 u117 117) u121 121),(R Z7421 u83 83),Z289⟩,⟨(R (R Z1094 u81 81) u117 117),Z3854,(R (R Z7776 u99 99) u116 116),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1830,(R Z6903 u82 82),Z1830,Z1830⟩,⟨Z2319,(R Z7225 u83 83),Z2319,Z2319⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3433,(R (R (R Z7522 u82 82) u98 98) u99 99),(R (R Z483 u2 2) u9 9)⟩,⟨Z1307,Z5436,Z1307,Z1307⟩,⟨Z1929,(R (R Z6948 u82 82) u89 89),Z1929,Z1929⟩,⟨(R u112 Z2428 112),(R (R (R Z7311 u75 75) u82 82) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z660,Z3561,(R (R (R Z7582 u83 83) u89 89) u116 116),Z660⟩,⟨Z1466,Z6760,Z1466,Z1466⟩,⟨(R u112 Z2074 112),(R (R Z7054 u75 75) u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u49 Z2694 49),(R (R Z7333 u75 75) u98 98),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R u118 (R u114 Z2773 114) 118),(R (R Z7340 u75 75) u122 122),(R u3 (R u1 Z91 1) 3)⟩,⟨Z702,Z3632,(R (R (R Z7594 u83 83) u98 98) u122 122),Z702⟩,⟨Z1501,(R Z6772 u75 75),Z1501,Z1501⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7082 u82 82) u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z3049 u115 115) u121 121),(R (R Z7374 u75 75) u122 122),(R u65 Z231 65)⟩,⟨(R u3 Z942 3),Z3765,(R (R Z7643 u98 98) u99 99),(R u3 Z942 3)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6841 u98 98),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2218,(R Z7180 u75 75),Z2218,Z2218⟩⟩,⟨⟨Z336,(R u112 (R u96 Z3309 96) 112),(R (R (R Z7492 u82 82) u83 83) u99 99),Z336⟩,⟨(R u118 Z1130 118),Z3873,(R (R Z7805 u116 116) u122 122),(R u118 Z1130 118)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u116 116),(R Z6917 u75 75),(R (R (R Z1868 u98 98) u99 99) u116 116),(R (R (R Z1868 u98 98) u99 99) u116 116)⟩,⟨Z2343,(R (R Z7294 u75 75) u83 83),Z2343,Z2343⟩⟩,⟨⟨(R Z510 u66 66),Z3488,(R (R Z7540 u82 82) u116 116),(R Z510 u66 66)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z5634,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨Z1977,(R (R Z6965 u83 83) u116 116),Z1977,Z1977⟩,⟨(R u48 Z2471 48),(R (R (R Z7317 u75 75) u82 82) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R u118 Z2780 118),(R (R (R Z7350 u75 75) u89 89) u122 122),(R u3 (R u1 Z101 1) 3)⟩,⟨Z721,Z3644,(R (R (R Z7599 u83 83) u99 99) u116 116),Z721⟩,⟨(R Z1518 u89 89),(R Z6790 u122 122),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7099 u83 83),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3101 u122 122),(R (R (R Z7385 u75 75) u116 116) u122 122),(R u65 Z238 65)⟩,⟨Z1051,Z3774,(R Z7661 u116 116),Z1051⟩,⟨(R u3 Z1783 3),Z6865,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2273 112),(R (R Z7202 u82 82) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z380,Z3328,(R (R Z7497 u82 82) u83 83),Z380⟩,⟨Z1190,Z3879,Z1190,Z1190⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6922 u75 75) u98 98),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u48 Z2364 48),(R Z7299 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z590,Z3496,(R (R Z7569 u83 83) u99 99),Z590⟩,⟨Z1385,(R (R Z6258 u75 75) u99 99),Z1385,Z1385⟩,⟨Z2019,(R (R Z6998 u98 98) u122 122),Z2019,Z2019⟩,⟨(R u112 Z2481 112),(R (R (R Z7323 u75 75) u83 83) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z2835 u115 115) u117 117),(R (R Z7360 u75 75) u98 98),(R (R Z188 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z813 96) 112),Z3675,(R (R Z7604 u83 83) u99 99),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1573 32),(R (R Z6809 u83 83) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2146,(R Z7105 u83 83),Z2146,Z2146⟩⟩,⟨⟨Z263,(R (R Z3152 u117 117) u121 121),(R (R Z7413 u83 83) u98 98),Z263⟩,⟨Z1082,Z3847,(R (R Z7698 u89 89) u99 99),Z1082⟩,⟨Z1820,(R Z6878 u122 122),Z1820,Z1820⟩,⟨Z2295,(R Z7220 u83 83),Z2295,Z2295⟩⟩,⟨⟨(R u65 Z441 65),Z3417,(R Z7505 u82 82),(R u65 Z441 65)⟩,⟨(R u96 Z1247 96),Z4869,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6929 u75 75) u122 122),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u112 Z2385 112),(R (R (R Z7307 u75 75) u82 82) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z628,Z3553,(R (R (R Z7579 u83 83) u89 89) u99 99),Z628⟩,⟨(R u96 Z1446 96),(R Z6735 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2064 112),(R (R Z7024 u116 116) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2648,(R (R Z7328 u75 75) u83 83),Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z2970 u50 50) u57 57),(R (R (R Z7367 u75 75) u99 99) u122 122),(R u65 Z221 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z3706,(R (R (R Z7620 u83 83) u116 116) u122 122),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),(R Z6826 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2191,(R (R Z7175 u75 75) u83 83),Z2191,Z2191⟩⟩,⟨⟨Z293,(R Z3182 u54 54),(R (R Z7444 u98 98) u99 99),Z293⟩,⟨Z1095,Z3860,(R Z7778 u99 99),Z1095⟩,⟨Z1832,(R Z6906 u89 89),Z1832,Z1832⟩,⟨Z2327,(R (R Z7239 u89 89) u99 99),Z2327,Z2327⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3434,(R (R Z7531 u82 82) u99 99),(R (R Z484 u2 2) u9 9)⟩,⟨Z1315,Z5474,Z1315,Z1315⟩,⟨Z1931,(R (R Z6956 u82 82) u122 122),Z1931,Z1931⟩,⟨(R u112 Z2429 112),(R (R Z7312 u75 75) u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z671,Z3572,(R (R Z7586 u83 83) u89 89),Z671⟩,⟨Z1477,(R Z6761 u122 122),Z1477,Z1477⟩,⟨(R u112 Z2076 112),(R (R Z7055 u75 75) u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2698 49),(R (R Z7334 u75 75) u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10392 ok10392)
