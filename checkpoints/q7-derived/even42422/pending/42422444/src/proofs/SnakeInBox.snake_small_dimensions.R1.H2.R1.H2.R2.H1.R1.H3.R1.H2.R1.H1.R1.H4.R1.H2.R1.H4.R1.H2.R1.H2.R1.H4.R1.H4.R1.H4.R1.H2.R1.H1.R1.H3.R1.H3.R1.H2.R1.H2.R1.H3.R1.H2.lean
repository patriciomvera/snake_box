import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s35516 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3359067) (lf 2113540) (lf 2113540)) (node (lf 25841409253391) (lf 7527055302971760164908) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104534031) (lf 93466273333281) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057873101) (lf 8560054946807259938842) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1450129) (lf 927848737299611694) (lf 1450129) (lf 1450129)) (node (lf 1499287) (lf 9298239976024551850036) (lf 1499287) (lf 1499287)) (node (lf 972894631594852500) (lf 909811792090447886) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958547) (lf 909817292467552292) (lf 958547) (lf 958547))) (node (node (lf 837756402579759242) (lf 9372026936926361485336) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325111) (lf 10805583988) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 7453160227091591118868) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 945849388021465130) (lf 1056893) (lf 1056893))) (node (node (lf 161631833538599) (lf 7600842271570151194654) (lf 161631833538599) (lf 161631833538599)) (node (lf 7896134315035445444742) (lf 1157533966220705818) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876163) (lf 6272631657866327261206) (lf 1876163) (lf 1876163)) (lf 3227943))) (node (node (node (lf 13490069639) (lf 3162479) (lf 13490069639) (lf 13490069639)) (node (lf 3288719377) (lf 9298086849239174463532) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 1157536168196784198) (lf 5436465229) (lf 5436465229)) (node (lf 8855504637150434525356) (lf 891797396399898650) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 9371630615761105649680) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 8043735281518988918842) (lf 16711622837) (lf 16711622837)) (node (lf 14967038163) (lf 882796790993436686) (lf 14967038163) (lf 14967038163)) (node (lf 16711868599) (lf 765703203903062054) (lf 16711868599) (lf 16711868599))) (node (node (lf 8117414157133615939732) (lf 9150296715071022415900) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 466993) (lf 111061479538702) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 7748371182666264117268) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 8781560013969997512772) (lf 3318163) (lf 3318163))) (node (node (lf 128104447402149) (lf 8043618172535514284062) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564270279) (lf 882795697723179044) (lf 14564270279) (lf 14564270279)) (node (lf 1958119) (lf 747680009300525078) (lf 1958119) (lf 1958119)) (lf 3391789))) (node (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 8855337970971087274030) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1157554860700041298) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735727) (lf 6272640672762163413028) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488007) (lf 8043555114444149587984) (lf 100615985488007) (lf 100615985488007)) (node (lf 12550758555) (lf 9150512914241415659596) (lf 12550758555) (lf 12550758555)) (node (lf 14564384981) (lf 891820483057057806) (lf 14564384981) (lf 14564384981)) (node (lf 17114833131) (lf 8781559997477323096102) (lf 17114833131) (lf 17114833131))) (node (node (lf 999903581619609754) (lf 7379535384781250838556) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9445588753034933305504) (lf 882794047583322132) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 8560054943508725055508) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 909835984165224518) (lf 3457297) (lf 3457297))) (node (node (lf 163830319906859) (lf 9371900839435329765406) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459019851) (lf 1157518573862993958) (lf 181425459019851) (lf 181425459019851)) (node (lf 136904835899593) (lf 8560199059796312801302) (lf 136904835899593) (lf 136904835899593)) (lf 3522881))) (node (node (node (lf 112161730035850) (lf 3473791) (lf 112161730035850) (lf 112161730035850)) (node (lf 12685058197) (lf 9371909855430677545006) (lf 12685058197) (lf 12685058197)) (node (lf 64327403610181) (lf 945837291111350286) (lf 64327403610181) (lf 64327403610181)) (node (lf 111225898279995991999184944) (lf 765702104391434276) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12416393365) (lf 6862891440528599253016) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 9372081009808703979598) (lf 16980091067) (lf 16980091067)) (node (lf 12765570287955624935450) (lf 1071967769371164686) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 114852675792886373586534460) (lf 8781532978078582079530) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681179164676) (lf 9371900838335818137628) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 954875284611965122) (lf 1157536164975558678) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827033) (lf 7748542319452104507412) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 8781713139655863271498) (lf 3293467) (lf 3293467))) (node (node (lf 97318390292645) (lf 9371765736944066543656) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432139) (lf 1157555957258895398) (lf 14027432139) (lf 14027432139)) (node (lf 15906726059) (lf 8707601877799440515098) (lf 15906726059) (lf 15906726059)) (lf 3539273)))) (node (node (node (node (lf 13020250246) (lf 3375457) (lf 13020250246) (lf 13020250246)) (node (lf 61026049777679) (lf 9371729710346070769708) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330831) (lf 1157533969039278148) (lf 61029271330831) (lf 61029271330831)) (node (lf 130307900154029) (lf 7305793443383040573466) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 1144021519950659638) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 8043618185729653817398) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587207) (lf 1071941381091704846) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566549) (lf 945846089486581796) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983952621706) (lf 6346391615862070296604) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292335) (lf 88521021014030) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 675621315750838292) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 8781713122063677227050) (lf 2105597) (lf 2105597))) (node (node (lf 1035927981531660455) (lf 8855220868584682405918) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646665) (lf 945844442769276954) (lf 1646665) (lf 1646665)) (node (lf 128658297356482) (lf 7748371183765775745046) (lf 128658297356482) (lf 128658297356482)) (lf 3408169))) (node (node (node (lf 11342651537) (lf 3309935) (lf 11342651537) (lf 11342651537)) (node (lf 7583703085) (lf 9150666019036560490540) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 1071965573770756166) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 8781559990880253329434) (lf 1957999) (lf 1957999))) (node (node (lf 116560313385109) (lf 6862891436130552741904) (lf 116560313385109) (lf 116560313385109)) (node (lf 1531963) (lf 9371927876426256826426) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 1044926379994693646) (lf 14430134423) (lf 14430134423)) (node (lf 15503909047) (lf 8560172046994641551398) (lf 15503909047) (lf 15503909047))) (node (node (lf 52228882915351) (lf 8043537106642709839900) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 141302814277646) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 7231871355800711905300) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 8781596042767016542276) (lf 3449251) (lf 3449251))) (node (node (lf 11879653541) (lf 9371783745845017919518) (lf 11879653541) (lf 11879653541)) (node (lf 128107668906181) (lf 909817289648668705) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892519) (lf 8560054944608236683286) (lf 1892519) (lf 1892519)) (lf 3391797))) (node (node (node (lf 11611021451) (lf 3539321) (lf 11611021451) (lf 11611021451)) (node (lf 1523892) (lf 8855355985369596788782) (lf 1523892) (lf 1523892)) (node (lf 5839167571) (lf 1157554862176436328) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 7748380198661611896868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963857191877664902) (lf 8043564121643404345360) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124085) (lf 9150666036628746534988) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 1062957271447273486) (lf 14564368585) (lf 14564368585)) (node (lf 15772377275) (lf 8781596026274342125606) (lf 15772377275) (lf 15772377275))) (node (node (lf 270365) (lf 7896044218846057807900) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 1157540562887917588) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 7305793440084505690132) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 8707908146763358076998) (lf 3277077) (lf 3277077))) (node (node (lf 102816082649227) (lf 9298140884738121613342) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 1157532867514368038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803241) (lf 8707809041183276679190) (lf 136905372803241) (lf 136905372803241)) (lf 3227973))) (node (node (node (lf 43433863553039) (lf 954870333587488792) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 9298239972726016966702) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 81371645247502) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 8781532974780047196196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437673631771) (lf 6862900447727854010392) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 9372026971011221946454) (lf 12684992669) (lf 12684992669)) (node (lf 14832853195) (lf 1071972167417741326) (lf 14832853195) (lf 14832853195)) (node (lf 2089087) (lf 8560181056392919564330) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 9298140883638609985564) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1062938032812687382) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 909808496374530068) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 8781695129655400267858) (lf 3440925) (lf 3440925))) (node (node (lf 130304812884139) (lf 9298059825442386935848) (lf 130304812884139) (lf 130304812884139)) (node (lf 14832738507) (lf 891806195512819754) (lf 14832738507) (lf 14832738507)) (node (lf 1925323) (lf 7231871359099246788634) (lf 1925323) (lf 1925323)) (lf 3260747)))) (node (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (node (lf 855780697969082534) (lf 9371846803936382615596) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 131406606491851) (lf 1157540566109143108) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104396091565) (lf 8707745992987516633114) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 1144026468625399884) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 9371900852629469298742) (lf 8120639529) (lf 8120639529)) (node (lf 52232641372183) (lf 882795691481792526) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727597867061) (lf 1071946879053185060) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478020867438799962132) (lf 6862900449926877265948) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 17114325167) (lf 91270269943822) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 7453178241490100633620) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 7748524331441874059332) (lf 3187075) (lf 3187075))) (node (node (lf 1384489) (lf 6863008537417445982238) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 1062938033081122842) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 6272640665065582018582) (lf 15906676933) (lf 15906676933)) (lf 3522857))) (node (node (node (lf 92369178460294) (lf 3457393) (lf 92369178460294) (lf 92369178460294)) (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 1157540566511796298) (lf 5436416017) (lf 5436416017)) (node (lf 69826438094895) (lf 8781596019677272358938) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47830836387863) (lf 6346391609265000529936) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414164371881811994) (lf 8855365006862502707272) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973401673) (lf 882798990016725006) (lf 5973401673) (lf 5973401673)) (node (lf 136354878636214) (lf 7453376409769309945894) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 34636696838159) (lf 9371720694350722990108) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 17247928334) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 8560036929110215540756) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 1044942873474957380) (lf 3383707) (lf 3383707))) (node (node (lf 15637749925) (lf 9371864810638310735902) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 945846092506480676) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 7305793441184017317910) (lf 66528037642281) (lf 66528037642281)) (lf 3506491))) (node (node (node (lf 13758734475) (lf 3391869) (lf 13758734475) (lf 13758734475)) (node (lf 64325524299813) (lf 8043708253324154880046) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410953392339) (lf 141303082811500) (lf 120410953392339) (lf 120410953392339)) (node (lf 8855513644349823500462) (lf 747687705881919524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 9371846788543219826704) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 9372062994310682837068) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 945864778902454286) (lf 14564270233) (lf 14564270233)) (node (lf 138554170359994) (lf 1044926380800540710) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 1319069) (lf 9297996768450533867548) (lf 1319069) (lf 1319069)) (node (lf 46734412128261) (lf 141297177231380) (lf 46734412128261) (lf 46734412128261)) (node (lf 761945) (lf 8781532965983954173972) (lf 761945) (lf 761945)) (node (lf 3408153) (lf 1062958371496099910) (lf 3408153) (lf 3408153))) (node (node (lf 1053944579064422538) (lf 9372062969021915398174) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1679437) (lf 1157536166049300518) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 1062931983217033238) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211591))) (node (node (node (lf 1216014783430656015) (lf 981891931620196380) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1515703) (lf 9372080992216517935150) (lf 1515703) (lf 1515703)) (node (lf 121510330785989) (lf 945838390622994446) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074417) (lf 8560181053094384680996) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1270046982769180699) (lf 9371657641756916432920) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341807) (lf 9372063014101892137072) (lf 4228341807) (lf 4228341807)) (node (lf 14967070875) (lf 127551134302222) (lf 14967070875) (lf 14967070875)) (node (lf 2089183) (lf 7748542331546732412970) (lf 2089183) (lf 2089183))) (node (node (lf 125355869667493) (lf 9372080982320913285148) (lf 125355869667493) (lf 125355869667493)) (node (lf 179226167279687) (lf 141297311449110) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777873) (lf 8707908119275567382548) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 1071972167820623954) (lf 3490079) (lf 3490079))) (node (node (lf 15906250925) (lf 9371864816135868874792) (lf 15906250925) (lf 15906250925)) (node (lf 14832738501) (lf 945849385739436065) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930637) (lf 8560036932408750424090) (lf 68727060930637) (lf 68727060930637)) (lf 3457357)))) (node (node (node (node (lf 13355901063) (lf 3228009) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410598) (lf 9298077842039919706156) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071971074416656582) (lf 1071964474259128388) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 130307497500845) (lf 7748524308352129875994) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981059645553156100) (lf 1144046259834699888) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639129) (lf 8043681238323460374586) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 1044925280483049486) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800359) (lf 7748398214159633039398) (lf 17114800359) (lf 17114800359))) (node (node (lf 12684861595) (lf 7822131141761518780444) (lf 12684861595) (lf 12684861595)) (node (lf 516153) (lf 107762944606222) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 693635714260353044) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 891820486144081988) (lf 3252619) (lf 3252619))) (node (node (lf 10920724719606218145828) (lf 7527109338470707314718) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 119310502125765) (lf 141297579884570) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 7748380190965030502422) (lf 16040927463) (lf 16040927463)) (lf 3260715))) (node (node (node (lf 109962438312080) (lf 3342709) (lf 109962438312080) (lf 109962438312080)) (node (lf 11879686289) (lf 7600896323561772761134) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1157555959674814538) (lf 16174948559) (lf 16174948559)) (node (lf 1648386740299874350) (lf 1044919783730774042) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252047979033116695) (lf 8043492064049366286352) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107371) (lf 9372026963314640552008) (lf 12685107371) (lf 12685107371)) (node (lf 5973385241) (lf 1044928579017981966) (lf 5973385241) (lf 5973385241)) (node (lf 13872528070709319761976) (lf 891803993469665318) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86441664369572614550765582) (lf 6862999529118679597084) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 747686058761961492) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 7231889370199221420052) (lf 14967070935) (lf 14967070935)) (node (lf 3326223) (lf 7748542346939895201862) (lf 3326223) (lf 3326223))) (node (node (lf 1400875) (lf 9298086841542593069086) (lf 1400875) (lf 1400875)) (node (lf 1486237360290627659) (lf 1157555957124677668) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132506789404841) (lf 8707745990788493377558) (lf 132506789404841) (lf 132506789404841)) (lf 3408193))) (node (node (node (lf 13758734493) (lf 3506557) (lf 13758734493) (lf 13758734493)) (node (lf 93091568025198314593222676) (lf 9150539919346505515054) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 765693303332175886) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 7748398213060121411620) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774804) (lf 9372026932528314974224) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107741) (lf 9298239990318203011150) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905947) (lf 108859436351502) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727329366077) (lf 7305793452179133595690) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29140078370853) (lf 8043699236229295472668) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857246212) (lf 1157518572789252118) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1056849) (lf 8560181044298291658772) (lf 1056849) (lf 1056849)) (node (lf 3522841) (lf 8781596046065551425610) (lf 3522841) (lf 3522841))) (node (node (lf 59927477723173) (lf 8855220874082240544808) (lf 59927477723173) (lf 59927477723173)) (node (lf 59929625469003) (lf 1157540564095877158) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150666052578913616040) (lf 7305649328194964455450) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375433))) (node (node (node (lf 1225023081257508878) (lf 981891931754414110) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12819292311) (lf 9371864822732938641460) (lf 12819292311) (lf 12819292311)) (node (lf 121510330671253) (lf 747682203089190926) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107210014896) (lf 7748542328248197529636) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 87421711769739) (lf 9371765728147973521432) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309023) (lf 91270270689318) (lf 4228309023) (lf 4228309023)) (node (lf 14698504347) (lf 6124994653782087483412) (lf 14698504347) (lf 14698504347)) (node (lf 17114718399) (lf 909820591002435626) (lf 17114718399) (lf 17114718399))) (node (node (lf 30239724216359) (lf 7600833264370896437278) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986823) (lf 765700457674129434) (lf 113812943986823) (lf 113812943986823)) (node (lf 1712289) (lf 6125012669280108625942) (lf 1712289) (lf 1712289)) (node (lf 3309861) (lf 1071986461471785068) (lf 3309861) (lf 3309861))) (node (node (lf 15906349229) (lf 9298239969427482083368) (lf 15906349229) (lf 15906349229)) (node (lf 61028331806795) (lf 1157552658992398378) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639378441600868428) (lf 7231889373497756303386) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3342675))))) (node (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 7600842279266732589100) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556239) (lf 93469293838378) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057873069) (lf 8707628899397204787226) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1712273) (lf 954870335063883822) (lf 1712273) (lf 1712273)) (node (lf 1515577) (lf 9372026952319524274228) (lf 1515577) (lf 1515577)) (node (lf 990909030104334484) (lf 945840589646282766) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389599349) (lf 8560235096289913225252) (lf 8389599349) (lf 8389599349))) (node (node (lf 981871590655615114) (lf 9372062965723380514840) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325103) (lf 88520618311694) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 7748308132271480815636) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 8707908131370195288106) (lf 1056889) (lf 1056889))) (node (node (lf 100617059377319) (lf 7822203200455068467230) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486430125394151096454) (lf 909815645750247450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 7231862349700968775702) (lf 1925351) (lf 1925351)) (lf 3260711))) (node (node (node (lf 11342651527) (lf 3211631) (lf 11342651527) (lf 11342651527)) (node (lf 7583703087) (lf 9371873825534146887724) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 1157540566243360838) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368015970476) (lf 7748542322750639390746) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 98966516727957) (lf 5829873768000938803216) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416524441) (lf 8855419042361449857082) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631447) (lf 891803990382395406) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114652887) (lf 7305793449980110340134) (lf 17114652887) (lf 17114652887))) (node (node (lf 1302559) (lf 9297870667660967264284) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 141300800765966) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 8781388850795878055956) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 909834884653596740) (lf 3326211) (lf 3326211))) (node (node (lf 11879653543) (lf 8855274911780210950174) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1157532867380150308) (lf 15638012103) (lf 15638012103)) (node (lf 16040911047) (lf 7231889371298733047830) (lf 16040911047) (lf 16040911047)) (lf 3457325))) (node (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 12550856885) (lf 9150485876150976970798) (lf 12550856885) (lf 12550856885)) (node (lf 16174948553) (lf 1071972170840522834) (lf 16174948553) (lf 16174948553)) (node (lf 132507191861423) (lf 7231871364596804927524) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118208171532423) (lf 9371720687753653223440) (lf 118208171532423) (lf 118208171532423)) (node (lf 1532075) (lf 9298086866831360507980) (lf 1532075) (lf 1532075)) (node (lf 14564384969) (lf 909834881834975246) (lf 14564384969) (lf 14564384969)) (node (lf 17114685659) (lf 909818391979180070) (lf 17114685659) (lf 17114685659))) (node (node (lf 999903581619609750) (lf 7527109337371195686940) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1614019) (lf 1157532866306408468) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 8707628896098669903892) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 8560235114981610897478) (lf 3490065) (lf 3490065))) (node (node (lf 163831125213227) (lf 8043744273325080887326) (lf 163831125213227) (lf 163831125213227)) (node (lf 120410416455883) (lf 882796790993436705) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835899561) (lf 8707773012386257649686) (lf 136904835899561) (lf 136904835899561)) (lf 3547567))) (node (node (node (lf 112161730035856) (lf 3506559) (lf 112161730035856) (lf 112161730035856)) (node (lf 12148056213) (lf 9150566940944269787182) (lf 12148056213) (lf 12148056213)) (node (lf 64327672045637) (lf 1044916484389896206) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279995991998988336) (lf 7305793448880598712356) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14563877013) (lf 8043483061248158040088) (lf 14563877013) (lf 14563877013)) (node (lf 12685058221) (lf 9298239993616737894484) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 111058459639822) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484317) (lf 882798993238163498) (lf 16980484317) (lf 16980484317))) (node (node (lf 1315079681447600132) (lf 8043744272225569259548) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1026932878649893058) (lf 945844442500841494) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1827025) (lf 8560199058696801173524) (lf 1827025) (lf 1827025)) (node (lf 3326235) (lf 1062960570519355466) (lf 3326235) (lf 3326235))) (node (node (lf 11879686315) (lf 8043618178033072422952) (lf 11879686315) (lf 11879686315)) (node (lf 121509793849541) (lf 141298385190950) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958123) (lf 8781388854094412939290) (lf 1958123) (lf 1958123)) (lf 3162443)))) (node (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221931) (lf 9371756731943835041836) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967755) (lf 909834887673495620) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091621) (lf 7453367395972985421850) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944596496389) (lf 954870335869190202) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825639449) (lf 9371846809433940754486) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 84670180179982) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 8781695104366632828964) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 6420178592157042720796) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 141297579147278) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 6125012668180596998164) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 1062942978333311018) (lf 2105593) (lf 2105593))) (node (node (lf 1035923583082487942) (lf 9297942726354516951070) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535120453701) (lf 945840592800858138) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 8560027923010472411158) (lf 15906709733) (lf 15906709733)) (lf 3424553))) (node (node (node (lf 13490135185) (lf 3342703) (lf 13490135185) (lf 13490135185)) (node (lf 3288670225) (lf 9298239971626505338924) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 1157555959406379078) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574799) (lf 909811794909413402) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 116560313417877) (lf 7600761199080276983824) (lf 116560313417877) (lf 116560313417877)) (node (lf 34638576050203) (lf 9372026955618059157562) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038151) (lf 1062940778772611086) (lf 14967038151) (lf 14967038151)) (node (lf 139654621610198) (lf 8707745999584586399782) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 34636696870927) (lf 6862963500321660567580) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 141303082745870) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 7305658332095684329492) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 945863681672626244) (lf 3482023) (lf 3482023))) (node (node (lf 128104984289445) (lf 8043681222930297585694) (lf 128104984289445) (lf 128104984289445)) (node (lf 14564270277) (lf 909817295487451172) (lf 14564270277) (lf 14564270277)) (node (lf 15503777959) (lf 8707628897198181531670) (lf 15503777959) (lf 15503777959)) (lf 3359031))) (node (node (node (lf 13758505099) (lf 3187075) (lf 13758505099) (lf 13758505099)) (node (lf 1523894) (lf 9371864819434403758126) (lf 1523894) (lf 1523894)) (node (lf 6107603027) (lf 1157555961688080488) (lf 6107603027) (lf 6107603027)) (node (lf 140203773255855) (lf 8560036937906308562980) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 963870386419859607) (lf 9371765723749927010320) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124077) (lf 9298239989218691383372) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 1071964470836232206) (lf 16711885013) (lf 16711885013)) (node (lf 139654890078426) (lf 945847188998209574) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 270361) (lf 8043618171436002656284) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 1157552657516003348) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 7453367392674450538516) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 8781695123058330501190) (lf 3211543) (lf 3211543))) (node (node (lf 1053944579064430763) (lf 9371927861033094037534) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8634004080183119200394) (lf 891803996489564198) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 8781596017478249103382) (lf 132506789159081) (lf 132506789159081)) (lf 3293509))) (node (node (node (lf 43433863667727) (lf 878288799225069596) (lf 43433863667727) (lf 43433863667727)) (node (lf 11437260579666835849238) (lf 9372026949020989390894) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 102762974726248130400632852) (lf 747680004065902606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 882795694703280164) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50029859676187) (lf 7600770210677578252312) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9298239996915272777818) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 115456506216462) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720445434923302974) (lf 8707755008982864412714) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 125906229502117) (lf 9371927859933582409756) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 1071945232067444758) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 8560235087493820203028) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 1044950570056351826) (lf 3473693) (lf 3473693))) (node (node (lf 15906218155) (lf 9371846801737359360040) (lf 15906218155) (lf 15906218155)) (node (lf 15906480331) (lf 1157533967294447658) (lf 15906480331) (lf 15906480331)) (node (lf 1925291) (lf 7305658335394219212826) (lf 1925291) (lf 1925291)) (lf 3293515)))) (node (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651750) (lf 7600977387255553949740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131406606491847) (lf 1157552660737228868) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507057627309) (lf 8781532969282489057306) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46731190509573) (lf 963886881576763476) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120639513) (lf 9372026953419035902006) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656897046) (lf 891802890870751246) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 66528305913909) (lf 7231889380094826070054) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020239958042) (lf 7379409283991684235292) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325151) (lf 141298384551950) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 7748326146669990330388) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 8560181070686570725444) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663461) (lf 8043600158137004769310) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098593321030) (lf 1071945232335880218) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15906676901) (lf 7231871356900223533078) (lf 15906676901) (lf 15906676901)) (lf 3162411))) (node (node (node (lf 109961364504710) (lf 3482023) (lf 109961364504710) (lf 109961364504710)) (node (lf 11879702697) (lf 7600869301964008489006) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 1157552661139882058) (lf 7583965201) (lf 7583965201)) (node (lf 1648386740367253582) (lf 945840591928442906) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47832447000599) (lf 6420178585559972954128) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107371) (lf 9150512912042392404040) (lf 12685107371) (lf 12685107371)) (node (lf 8120901719) (lf 891806189405683726) (lf 8120901719) (lf 8120901719)) (node (lf 139653413519542) (lf 7748524314949199642662) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 52228882882575) (lf 6862972507520915324956) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548449) (lf 725162013311025172) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 8707610881700160389140) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 8781713136357328388164) (lf 3211535) (lf 3211535))) (node (node (lf 15637815465) (lf 8043708244528061857822) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 1157552658589745188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 7453367393773962166294) (lf 62129453998121) (lf 62129453998121)) (lf 3522875))) (node (node (node (lf 11611119761) (lf 3416479) (lf 11611119761) (lf 11611119761)) (node (lf 64324987297813) (lf 8855364992568851546158) (lf 64324987297813) (lf 64324987297813)) (node (lf 117661972979906) (lf 141303217029230) (lf 117661972979906) (lf 117661972979906)) (node (lf 9372026984762365821102) (lf 7231889378995314442276) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428900450345598996) (lf 9371864802941729341456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107765) (lf 9372081008709192351820) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 1044943972181000206) (lf 16711884953) (lf 16711884953)) (node (lf 139653681987770) (lf 8781713119864653971494) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 1319065) (lf 9371783744745506291740) (lf 1319065) (lf 1319065)) (node (lf 1459212463857270853) (lf 738678859641421846) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761937) (lf 882786898610257940) (lf 761937) (lf 761937)) (node (lf 3424537) (lf 1071965570750857286) (lf 3424537) (lf 3424537))) (node (node (lf 1417261) (lf 9372080983420424912926) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 945847186716147745) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855486620552901755048) (lf 6125057707475405668378) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227975))) (node (node (node (lf 1216014783430770703) (lf 878294296917508126) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639143) (lf 9371765743541136310324) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785941) (lf 1062931982679457806) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507191877809) (lf 8707755005684329529380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1270064574955225115) (lf 9371720692151699734552) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341791) (lf 9372081028500401651824) (lf 4228341791) (lf 4228341791)) (node (lf 14698569931) (lf 1071986461069115406) (lf 14698569931) (lf 14698569931)) (node (lf 2089151) (lf 8560199070791429079082) (lf 2089151) (lf 2089151))) (node (node (lf 125356406538405) (lf 6862945487022662680606) (lf 125356406538405) (lf 125356406538405)) (node (lf 179226167328839) (lf 738678859909857306) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105561) (lf 1044916485195890708) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 8781713156148537688168) (lf 3178789) (lf 3178789))) (node (node (lf 12684992677) (lf 8855364989270316662824) (lf 12684992677) (lf 12684992677)) (node (lf 15906480325) (lf 945849391041364010) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 8707610884998695272474) (lf 68727060930605) (lf 68727060930605)) (lf 3490125)))) (node (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 9371864818334892130348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978771065200842) (lf 1157555959272161348) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 139104127393965) (lf 8560181047596826542106) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339658901) (lf 1144050657881211000) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622839) (lf 8043699252721969889338) (lf 16711622839) (lf 16711622839)) (node (lf 14564384967) (lf 1062939679260966926) (lf 14564384967) (lf 14564384967)) (node (lf 17114800343) (lf 8560054953404329705510) (lf 17114800343) (lf 17114800343))) (node (node (lf 14832345243) (lf 7895918118056491204636) (lf 14832345243) (lf 14832345243)) (node (lf 516145) (lf 141300398063630) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 6125057704176870785044) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 7748542345840383574084) (lf 3260675) (lf 3260675))) (node (node (lf 10920940896786848227366) (lf 7600896314765679738910) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128106595147973) (lf 1157516374705487908) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908967) (lf 8560036930209727168534) (lf 1908967) (lf 1908967)) (lf 3309867))) (node (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 16174686381) (lf 8043618181331607306286) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 111061479882826) (lf 14027448465) (lf 14027448465)) (node (lf 132507192090799) (lf 8781713113267584204826) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301511) (lf 9297870661063897497616) (lf 87421443301511) (lf 87421443301511)) (node (lf 12819325099) (lf 9372062992111659581512) (lf 12819325099) (lf 12819325099)) (node (lf 8120901705) (lf 1062942977795899406) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955257345633878072) (lf 7748542329347709157414) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 855771900802187414) (lf 6863008536317934354460) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1450145) (lf 1157516373631746068) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 7305676346494193844244) (lf 14967070927) (lf 14967070927)) (node (lf 3375377) (lf 8560199086184591867974) (lf 3375377) (lf 3375377))) (node (node (lf 32438747504683) (lf 9371873817837565493278) (lf 32438747504683) (lf 32438747504683)) (node (lf 1486237360290627659) (lf 90170758955044) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 128108608430249) (lf 882787998121885718) (lf 128108608430249) (lf 128108608430249)) (lf 3440961))) (node (node (node (lf 94568470151306) (lf 3539325) (lf 94568470151306) (lf 94568470151306)) (node (lf 12416622757) (lf 9298113871936450363438) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158341) (lf 882786895388639246) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946281) (lf 8560054952304818077732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893333) (lf 9372062961325334003728) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 9372026966613175435342) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 945866977925742606) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020102025498824900668) (lf 7453367404769078444074) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 24741763391493) (lf 9371864809538799108124) (lf 24741763391493) (lf 24741763391493)) (node (lf 117111747322053) (lf 882794047717539862) (lf 117111747322053) (lf 117111747322053)) (node (lf 663585) (lf 8707754996888236507156) (lf 663585) (lf 663585)) (node (lf 3195163) (lf 8707908148962381332554) (lf 3195163) (lf 3195163))) (node (node (lf 11068316686594672508964) (lf 9297942731852075089960) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12249124504285802504266) (lf 1157552658723962918) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040960235) (lf 7453223280784909303834) (lf 16040960235) (lf 16040960235)) (lf 3424585))) (node (node (node (lf 10035389090458612408334) (lf 954870334661230632) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1564855) (lf 8855364995867386429492) (lf 1564855) (lf 1564855)) (node (lf 990910679573217476) (lf 765696601867108366) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445818464107209818288) (lf 8560199067492894195748) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120409073885339) (lf 8043618169236979400728) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 141302814277665) (lf 4228243487) (lf 4228243487)) (node (lf 8191345281055680184474) (lf 6272568606372032331796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17114587327) (lf 8560235099588448108586) (lf 17114587327) (lf 17114587327))) (node (node (lf 1324087980348211239) (lf 8043555122140730982430) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118210990497927) (lf 1157518573057687578) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445732885817342951584) (lf 7231817313704694988822) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326245)) (node (node (lf 8707709976289488486564) (lf 9372026945722454507560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028197556295) (lf 1157554858015686698) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441600868396) (lf 7305676349792728727578) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3391829))))) (node (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 61026049810447) (lf 8855220876281263800364) (lf 61026049810447) (lf 61026049810447)) (node (lf 61029271330887) (lf 141298653626410) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104127639757) (lf 8781415875692177211418) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14027202705) (lf 963877534318641198) (lf 14027202705) (lf 14027202705)) (node (lf 3825655833) (lf 9372062981116543303732) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573102740) (lf 1044919782924828686) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121131093) (lf 8707809048879858073636) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983952629915) (lf 9372080980121890029592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 88520752545806) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 8559964871516177481748) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 8781695107665167712298) (lf 1056881) (lf 1056881))) (node (node (lf 96218610196615) (lf 7895990176750040891422) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 1157536165243994138) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 7305649325995941199894) (lf 1892547) (lf 1892547)) (lf 3309863))) (node (node (node (lf 13490135175) (lf 3244399) (lf 13490135175) (lf 13490135175)) (node (lf 3288703017) (lf 9371900847131911159852) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 1157552660871446598) (lf 7583965263) (lf 7583965263)) (node (lf 9298226494919463764140) (lf 8560199061995336056858) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116558702772373) (lf 6346382602065745772560) (lf 116558702772373) (lf 116558702772373)) (node (lf 16711622825) (lf 9150566947541339553850) (lf 16711622825) (lf 16711622825)) (node (lf 14430134471) (lf 909818389160312846) (lf 14430134471) (lf 14430134471)) (node (lf 17114652855) (lf 7453367402570055188518) (lf 17114652855) (lf 17114652855))) (node (node (lf 17044242358287) (lf 9371657643955939688476) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 115459526115342) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 738671710534139924) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8560235113882099269700) (lf 3350935) (lf 3350935))) (node (node (lf 128104984289447) (lf 9150422816960100646942) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 891802896977936420) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 7453250300183650320406) (lf 16040911015) (lf 16040911015)) (lf 3506477))) (node (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 12483739828) (lf 9371846805035894243374) (lf 12483739828) (lf 12483739828)) (node (lf 14027399313) (lf 1157555960211685458) (lf 14027399313) (lf 14027399313)) (node (lf 140203773485263) (lf 7305658340891777351716) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118209782210711) (lf 7600842263873569800208) (lf 118209782210711) (lf 118209782210711)) (node (lf 1532059) (lf 8855392030659290234956) (lf 1532059) (lf 1532059)) (node (lf 16711885015) (lf 945863679390810126) (lf 16711885015) (lf 16711885015)) (node (lf 17114685627) (lf 8560235097389424853030) (lf 17114685627) (lf 17114685627))) (node (node (lf 1318945) (lf 7600896313666168111132) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 891801246838079508) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 8781415872393642328084) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 8707809067571555745862) (lf 3522833) (lf 3522833))) (node (node (lf 163831125229611) (lf 8855419026968287068190) (lf 163831125229611) (lf 163831125229611)) (node (lf 113813212455051) (lf 882796797234806822) (lf 113813212455051) (lf 113813212455051)) (node (lf 128108474212521) (lf 8781559988681230073878) (lf 128108474212521) (lf 128108474212521)) (lf 3178821))) (node (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 9298140893534214635566) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 1062930883167813646) (lf 51132995510293) (lf 51132995510293)) (node (lf 111225898279995991730552880) (lf 7453367401470543560740) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7969822190145161576596) (lf 9371648634557661675544) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685058205) (lf 9372026969911710318676) (lf 12685058205) (lf 12685058205)) (node (lf 14832853203) (lf 1044950569250865166) (lf 14832853203) (lf 14832853203)) (node (lf 16980484285) (lf 7453376411968333201450) (lf 16980484285) (lf 16980484285))) (node (node (lf 99517413531813) (lf 8855419025868775440412) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404162) (lf 945838393777602582) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2105567) (lf 8707773011286746021908) (lf 2105567) (lf 2105567)) (node (lf 3375389) (lf 1071967769774112842) (lf 3375389) (lf 3375389))) (node (node (lf 11611234469) (lf 7600959370658021179432) (lf 11611234469) (lf 11611234469)) (node (lf 130305886871749) (lf 882798996258062378) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 738675009069023258) (lf 16040943819) (lf 16040943819)) (lf 3195211)))) (node (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 9371765739143089799212) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967751) (lf 1157536168062566468) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823917) (lf 7748515301152875118618) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004497941) (lf 981891933633462330) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 9371864823832450269238) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 747687700647411726) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852433461) (lf 1044925281288912932) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025429) (lf 6641539521041959993372) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 90170758299662) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 6272586620770541846548) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 1071950177588068394) (lf 2105585) (lf 2105585))) (node (node (lf 1035927981128999046) (lf 7600869293167915466782) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259987013) (lf 1157540563290570778) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 8781388851895389683734) (lf 15638241477) (lf 15638241477)) (lf 3457321))) (node (node (node (lf 13490266257) (lf 3408241) (lf 13490266257) (lf 13490266257)) (node (lf 7583703081) (lf 9372026947921477763116) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 141300532674630) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574767) (lf 8560235090792355086362) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 8043483056850111528976) (lf 1237015) (lf 1237015)) (node (lf 11584834534455803985946) (lf 8855355999663247949896) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14430036119) (lf 1071947978161569806) (lf 14430036119) (lf 14430036119)) (node (lf 139654621610166) (lf 8781532975879558823974) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 52228882915343) (lf 8043555121041219354652) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 130852689133582) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 7453232284685629177876) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 8707908145663846449220) (lf 3514795) (lf 3514795))) (node (node (lf 12416524453) (lf 9371846796239801221150) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 909817293339967524) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 8781415873493153955862) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 11611119755) (lf 3219847) (lf 11611119755) (lf 11611119755)) (node (lf 1482805) (lf 7822347324439237607470) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 141302814376040) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762366017742) (lf 8707610890496253411364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 963870386017198214) (lf 7600896307069098344464) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094124061) (lf 9372026965513663807564) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 107759924707342) (lf 14564368537) (lf 14564368537)) (node (lf 139654890078394) (lf 8707908129171172032550) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 270353) (lf 8855274910680699322396) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 1157554856539291668) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 7748515297854340235284) (lf 778329) (lf 778329)) (node (lf 3277079) (lf 1044943972986585158) (lf 3277079) (lf 3277079))) (node (node (lf 1053937981860438154) (lf 9298239963929923944478) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8634058123378647646346) (lf 1157533967026012198) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835670185) (lf 945838392905187350) (lf 136904835670185) (lf 136904835670185)) (lf 3342661))) (node (node (node (lf 1215997190170869775) (lf 878304192388087836) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1396149973103861782) (lf 9298276001523035996206) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 119311307530437) (lf 765694402843820046) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107185) (lf 7453376408669798318116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738724379) (lf 7822131139562495524888) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 9372026973210245202010) (lf 16980091037) (lf 16980091037)) (node (lf 14967070931) (lf 1062977062656868366) (lf 14967070931) (lf 14967070931)) (node (lf 14093889002892771967038) (lf 8781541985277836836906) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 98967590600869) (lf 9372026939125384740892) (lf 98967590600869) (lf 98967590600869)) (node (lf 1468220762757857351) (lf 1157555956185153558) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 8707809040083765051412) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 8781713144053909782610) (lf 3490077) (lf 3490077))) (node (node (lf 11879686309) (lf 8855355982071061905448) (lf 11879686309) (lf 11879686309)) (node (lf 130306155323589) (lf 909820594022334506) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 7453232287984164061210) (lf 15772246187) (lf 15772246187)) (lf 3342667)))) (node (node (node (node (lf 1630343) (lf 3539297) (lf 1630343) (lf 1630343)) (node (lf 1071953480082866342) (lf 8855355984270085161004) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8781650092566125297862) (lf 1062957275004371012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 882790197145141274) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 981901280086278228) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 9372062982216054931510) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 909817289648668686) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 7305676356389798494246) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020239958036) (lf 7526983236581629083676) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 9371806279240076607646) (lf 93469293232142) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353243) (lf 8559982885914686996500) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 8707755023276515573828) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 9371765731446508404766) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098593321028) (lf 1157555956453589018) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15369543845) (lf 7305658333195195957270) (lf 15369543845) (lf 15369543845)) (lf 3195179))) (node (node (node (lf 109962438246534) (lf 3506545) (lf 109962438246534) (lf 109962438246534)) (node (lf 16174686383) (lf 8043591159733843034158) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 1157554860163170378) (lf 14027448525) (lf 14027448525)) (node (lf 1648386740367253550) (lf 8707908122574102265882) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 47832447049751) (lf 6862900443329807499280) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107355) (lf 9371873840927309676616) (lf 12685107355) (lf 12685107355)) (node (lf 5973401625) (lf 909820588183601166) (lf 5973401625) (lf 5973401625)) (node (lf 66528305946681) (lf 8707755006783841157158) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 52231030431767) (lf 7600842270470639566876) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105533) (lf 725164212334313492) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 8781397857995132813332) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 1062957271984472132) (lf 3244303) (lf 3244303))) (node (node (lf 15637881001) (lf 8855364983772758523934) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1157554857613033508) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 7748515298953851863062) (lf 66527500509225) (lf 66527500509225)) (lf 3350935))) (node (node (node (lf 13758603409) (lf 3441021) (lf 13758603409) (lf 13758603409)) (node (lf 11363716799950966136868) (lf 9150512897748741242926) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119860996235458) (lf 738671705165299726) (lf 119860996235458) (lf 119860996235458)) (node (lf 9372026984762097385646) (lf 7305676355290286866468) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84628054252200188107210772) (lf 8043708236831480463376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 8043744299713359953998) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 1062958370958917646) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1062940779310055462) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 8043681221830785957916) (lf 1319057) (lf 1319057)) (node (lf 1459208065542299652) (lf 1157516373765963798) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 729169) (lf 7453376399873705295892) (lf 729169) (lf 729169)) (node (lf 3473689) (lf 8560235117180634153034) (lf 3473689) (lf 3473689))) (node (node (lf 33538124898341) (lf 6420241649148895789096) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458688581) (lf 945847192018108454) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150634525732254580904) (lf 6272631660065350516762) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293511))) (node (node (node (lf 1187857) (lf 878297595452440606) (lf 1187857) (lf 1187857)) (node (lf 12416639127) (lf 8043618184630142189620) (lf 12416639127) (lf 12416639127)) (node (lf 117112149942421) (lf 82471156891662) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856689) (lf 8781541981979301953572) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1270064576834273307) (lf 7600842268271616311320) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341883) (lf 9372081032898448162936) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 129750157590542) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114718399) (lf 8707773023381373927466) (lf 17114718399) (lf 17114718399))) (node (node (lf 125356406571173) (lf 8043537107742221467678) (lf 125356406571173) (lf 125356406571173)) (node (lf 118211393167559) (lf 747686059164614682) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 1062930883705405460) (lf 1777825) (lf 1777825)) (node (lf 3195173) (lf 1062977063193772136) (lf 3195173) (lf 3195173))) (node (node (lf 130304812884133) (lf 9150512894450206359592) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 945849388893880362) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 8781397861293667696666) (lf 62129722466349) (lf 62129722466349)) (lf 3227987)))) (node (node (node (node (lf 10268844167) (lf 3178861) (lf 10268844167) (lf 10268844167)) (node (lf 3288719405) (lf 8855364991469339918380) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065200838) (lf 141300398456900) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9298240007368016167116) (lf 8707755000186771390490) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525703317) (lf 1144052856904466556) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622761) (lf 9371864826031473524794) (lf 12416622761) (lf 12416622761)) (node (lf 14564384919) (lf 1071946878649925646) (lf 14564384919) (lf 14564384919)) (node (lf 17114800311) (lf 8707628905994274553894) (lf 17114800311) (lf 17114800311))) (node (node (lf 12684861589) (lf 8043492070646436053020) (lf 12684861589) (lf 12684861589)) (node (lf 499769) (lf 108862456250382) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 6272631656766815633428) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 8560199085085080240196) (lf 3285391) (lf 3285391))) (node (node (lf 10920940896786848227364) (lf 7822257243650597011486) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13490512069) (lf 765702107411333156) (lf 13490512069) (lf 13490512069)) (node (lf 15638257863) (lf 8707610882799672016918) (lf 15638257863) (lf 15638257863)) (lf 3326251))) (node (node (node (lf 1400971) (lf 3375481) (lf 1400971) (lf 1400971)) (node (lf 11879653521) (lf 7600959373956556062766) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 141300801110090) (lf 14027432137) (lf 14027432137)) (node (lf 132507192058031) (lf 1062934182240288794) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615582834823) (lf 9371657637358869921808) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819325083) (lf 9372081006510169096264) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 1071950177184858126) (lf 5973286937) (lf 5973286937)) (node (lf 16712016057) (lf 8560199068592405823526) (lf 16712016057) (lf 16712016057))) (node (node (lf 999887088878043286) (lf 8043600157037493141532) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 2105521) (lf 765700457271476244) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 7453250299084138692628) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 8707773038774536716358) (lf 3408145) (lf 3408145))) (node (node (lf 1342104577880981547) (lf 7896161313535881281566) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181424653697099) (lf 141298250973220) (lf 181424653697099) (lf 181424653697099)) (node (lf 136905372803301) (lf 7748524306153106620438) (lf 136905372803301) (lf 136905372803301)) (lf 3473729))) (node (node (node (lf 112160656195722) (lf 3359103) (lf 112160656195722) (lf 112160656195722)) (node (lf 12416622741) (lf 8855401021365870575662) (lf 12416622741) (lf 12416622741)) (node (lf 46734814781461) (lf 891794094777597966) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722499121) (lf 8707628904894762926116) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416393367) (lf 9372080975723843518480) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 9298276019115222040654) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 1044946171204288526) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025498824769596) (lf 7748515309948968140842) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1315079681447624741) (lf 8043708243428550230044) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125907840344261) (lf 1157532866440626198) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 8781541973183208931348) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244315) (lf 8781695125257353756746) (lf 3244315) (lf 3244315))) (node (node (lf 11068532865974057410602) (lf 9371729708147047514152) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12249124504285802504260) (lf 1157554857747251238) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1941739) (lf 7748371185964799000602) (lf 1941739) (lf 1941739)) (lf 3457353))) (node (node (node (lf 10035389090458612408334) (lf 954870334929666092) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12282290327) (lf 9298086853637220974644) (lf 12282290327) (lf 12282290327)) (node (lf 8117540287063797563540) (lf 882790193923571726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464106941382832) (lf 8707773020082839044132) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102815008776331) (lf 9371864807339775852568) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 141303082745889) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 7231799298206673846292) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 8707809052178392956970) (lf 2105473) (lf 2105473))) (node (node (lf 161631296618535) (lf 9371720695450234617886) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393151111) (lf 882794047985975322) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892581) (lf 8559982887014198624278) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 1433647) (lf 9372062974519473537064) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1071950180607967274) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639371844329504812) (lf 7453250302382673575962) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3424597))))) (node (node (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 9297942734051098345516) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 891820489163980868) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639725) (lf 765696606833295386) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14027202705) (lf 954870335600754742) (lf 14027202705) (lf 14027202705)) (node (lf 8120639543) (lf 9372080995515052818484) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1062934181702746126) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 8781596025174830497828) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983818403978) (lf 6198817663272125448220) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325179) (lf 141297310679054) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 8707538824106122330132) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 1044928579823796266) (lf 2105599) (lf 2105599))) (node (node (lf 100617059360903) (lf 8043564129339985739806) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 945840589646340122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 7453223278585886048278) (lf 1925315) (lf 1925315)) (lf 3326247))) (node (node (node (lf 13490266247) (lf 3285391) (lf 13490266247) (lf 13490266247)) (node (lf 3288702993) (lf 9371909854331165917228) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 1157554859894734918) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007367613317292) (lf 8707773014585280905242) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519273109) (lf 6420169578360718196752) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622809) (lf 9298140900131284402234) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 945847186716147726) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114521783) (lf 7748515307749944885286) (lf 17114521783) (lf 17114521783))) (node (node (lf 34636696870935) (lf 6862945485923151052828) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 141301337702414) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 6272640663966070390804) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 8707809066472044118084) (lf 3416479) (lf 3416479))) (node (node (lf 15637749927) (lf 9297996769550045495326) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 1157533966891794468) (lf 14027399365) (lf 14027399365)) (node (lf 1892551) (lf 7748398205363540017174) (lf 1892551) (lf 1892551)) (lf 3522861))) (node (node (node (lf 10537279627) (lf 3506553) (lf 10537279627) (lf 10537279627)) (node (lf 1491124) (lf 7600977388355065577518) (lf 1491124) (lf 1491124)) (node (lf 1728595) (lf 141301337981010) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 7453232293481722200100) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 819742003801809030) (lf 7895990169053459496976) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12550758555) (lf 9371900864724097204300) (lf 12550758555) (lf 12550758555)) (node (lf 14564384921) (lf 1044942872669356046) (lf 14564384921) (lf 14564384921)) (node (lf 17114554555) (lf 8707809049979369701414) (lf 17114554555) (lf 17114554555))) (node (node (lf 270367) (lf 7822257242551085383708) (lf 270367) (lf 270367)) (node (lf 1663171) (lf 945844442366623764) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 765693308298412052) (lf 17114587343) (lf 17114587343)) (node (lf 3178773) (lf 8781596043866528170054) (lf 3178773) (lf 3178773))) (node (node (lf 129205167038635) (lf 9150566932148176764958) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456770) (lf 882796795087323174) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905372803273) (lf 8560235088593331830806) (lf 136905372803273) (lf 136905372803273)) (lf 3195205))) (node (node (node (lf 43432789811215) (lf 878297595049787416) (lf 43432789811215) (lf 43432789811215)) (node (lf 846777897163456660) (lf 9150666020136072118318) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 64327672045589) (lf 1071938082556772366) (lf 64327672045589) (lf 64327672045589)) (node (lf 111225898279994892218925104) (lf 7748515306650433257508) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1269787) (lf 6420178589958019465240) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 9372081013107238862932) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 1062964968028782606) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060608667254972) (lf 7748524317148222898218) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 125905692598437) (lf 9150566931048665137180) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839618) (lf 1157552657650221078) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1826977) (lf 8781559987581718446100) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 8707908153360427843666) (lf 3391773) (lf 3391773))) (node (node (lf 130303739125925) (lf 9150485872852442087464) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980293) (lf 1157532867782803498) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 6272640667264605274138) (lf 16040943787) (lf 16040943787)) (lf 3244363)))) (node (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 131404458746027) (lf 8043618180232095678508) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717255) (lf 945863684692525124) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091597) (lf 8560172040397571784730) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46731190542357) (lf 954875284275494988) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 9371873831031705026614) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 765702099425329166) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867093) (lf 1062939679798427684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51129237069845) (lf 6715326497336932417564) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 141298250317838) (lf 12819226783) (lf 12819226783)) (node (lf 105181121517887267174711324) (lf 7305604288900155785236) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3162371) (lf 7453376426261984362564) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981531652230) (lf 8043591150937750011934) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 1157552657918656538) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 738672810045767702) (lf 15638241445) (lf 15638241445)) (lf 3506473))) (node (node (node (lf 13490266265) (lf 3441009) (lf 13490266265) (lf 13490266265)) (node (lf 7583703057) (lf 9372062976718496792620) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 945866983227408458) (lf 7583965257) (lf 7583965257)) (node (lf 62129856700463) (lf 8707809043382299934746) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 9371648630159615164432) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371881812010) (lf 9371864833728054919240) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 8191327264458147414166) (lf 91267250044942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139654621479094) (lf 882796794214907942) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 52231030431771) (lf 9297933718055750565916) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 141303216979982) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 7748380189865518874644) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 8781695121958818873412) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160357) (lf 8043699237328807100446) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638077641) (lf 1157536165915082788) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 765694407810039830) (lf 66528037642313) (lf 66528037642313)) (lf 3473723))) (node (node (node (lf 13758603403) (lf 3375485) (lf 13758603403) (lf 13758603403)) (node (lf 33538661720085) (lf 7896134300734210031662) (lf 33538661720085) (lf 33538661720085)) (node (lf 1522266157846528083) (lf 1157555961956515948) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372026984762366017710) (lf 8781397866791225835556) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386419851398) (lf 8043618164838932889616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107771) (lf 9298276018015710412876) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 909835981346619406) (lf 16711885001) (lf 16711885001)) (node (lf 139654889947322) (lf 8781695105466144456742) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1319071) (lf 9150422815860589019164) (lf 1319071) (lf 1319071)) (node (lf 42336097181701) (lf 1157555956050935828) (lf 42336097181701) (lf 42336097181701)) (node (lf 778321) (lf 8560172037099036901396) (lf 778321) (lf 778321)) (node (lf 3326231) (lf 8781713137456840015942) (lf 3326231) (lf 3326231))) (node (node (lf 1053944578930204810) (lf 9372026940224896368670) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634058124478159274122) (lf 909818394999078950) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063176) (lf 1044917584707518486) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162439))) (node (node (node (lf 1216014782356914191) (lf 954870333855924252) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639127) (lf 9372062977818008420398) (lf 12416639127) (lf 12416639127)) (node (lf 119311307530389) (lf 882787994900283406) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074449) (lf 7748524313849688014884) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738740763) (lf 8043492068447412797464) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 9298276037806919712880) (lf 4228341815) (lf 4228341815)) (node (lf 14967070923) (lf 1071984262045827086) (lf 14967070923) (lf 14967070923)) (node (lf 2089199) (lf 891806192492920874) (lf 2089199) (lf 2089199))) (node (node (lf 1026919682631073957) (lf 9372062967922403770396) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179225630408775) (lf 88520753315862) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810593) (lf 8781596016378737475604) (lf 1810593) (lf 1810593)) (node (lf 3359007) (lf 1062964968565866578) (lf 3359007) (lf 3359007))) (node (node (lf 130304007577765) (lf 9298077839840896450600) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432133) (lf 1157536166317735978) (lf 14027432133) (lf 14027432133)) (node (lf 1941613) (lf 7748380193164053757978) (lf 1941613) (lf 1941613)) (lf 3391821)))) (node (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176731410602) (lf 9150503889449974857772) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 999913480378728646) (lf 1157554859760517188) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104127590573) (lf 7453376403172240179226) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645284720644) (lf 1117009268907638868) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416639145) (lf 9372080996614564446262) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 945846087204503566) (lf 14564384979) (lf 14564384979)) (node (lf 13724936103172250435636) (lf 7453250308979743342630) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 10537361557) (lf 7600770212876601507868) (lf 10537361557) (lf 10537361557)) (node (lf 516157) (lf 141298653020174) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 8781343814799604269076) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 8781541999571487998020) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241189) (lf 7379535385880762466334) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 88521021751322) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062977070777794724) (lf 7453232285785140805654) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3244331))) (node (node (node (lf 109962438312070) (lf 3539313) (lf 109962438312070) (lf 109962438312070)) (node (lf 11879686313) (lf 9371765740242601426990) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 1071967772794011722) (lf 14027448521) (lf 14027448521)) (node (lf 1648379043718479918) (lf 8781695098869074690074) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1252030385236410391) (lf 7600770206279531741200) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1548475) (lf 9298239987019668127816) (lf 1548475) (lf 1548475)) (node (lf 8120901717) (lf 945849385739436046) (lf 8120901717) (lf 8120901717)) (node (lf 13872528070710125068344) (lf 8781541983078813581350) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 86441664369572614550798350) (lf 8043564128240474112028) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 738678859507204116) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 747678909788897300) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 1071964471239229508) (lf 3293455) (lf 3293455))) (node (node (lf 8560118009301034123428) (lf 9150512888952648220702) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 50033081294923) (lf 1071946882073083940) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551554600) (lf 8560172038198548529174) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375425))) (node (node (node (lf 13758734481) (lf 3473789) (lf 13758734481) (lf 13758734481)) (node (lf 11363716799950966136852) (lf 9298086850338686091310) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119861130453186) (lf 747678904554258446) (lf 119861130453186) (lf 119861130453186)) (node (lf 9372022478413690945710) (lf 7453250307880231714852) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10330573028833030774806) (lf 8855364976076177129488) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107757) (lf 9150666037728258162766) (lf 8389107757) (lf 8389107757)) (node (lf 51133398212635) (lf 1071965570347876366) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 1071947978564812838) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1351717) (lf 9371846795140289593372) (lf 1351717) (lf 1351717)) (node (lf 1459212463588810756) (lf 765700457405693974) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1056857) (lf 7748524305053594992660) (lf 1056857) (lf 1056857)) (node (lf 3490073) (lf 8707809069770579001418) (lf 3490073) (lf 3490073))) (node (node (lf 59926403964965) (lf 7895990182247599030312) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 945847189870624806) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579047833768) (lf 7231862351899992031258) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342663))) (node (node (node (lf 1225005489071464462) (lf 878304192522305566) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 12819292327) (lf 8855355988668131672116) (lf 12819292327) (lf 12819292327)) (node (lf 119311307415701) (lf 738675003700232206) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107210014928) (lf 891802893958037540) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1270064576834289691) (lf 7895990173451506008088) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228309039) (lf 10805583886) (lf 4228309039) (lf 4228309039)) (node (lf 14698569883) (lf 130849669234702) (lf 14698569883) (lf 14698569883)) (node (lf 17114718431) (lf 8781559999676346351658) (lf 17114718431) (lf 17114718431))) (node (node (lf 1368103) (lf 6862963501421172195358) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1157516374034399258) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105553) (lf 1071938082960162836) (lf 2105553) (lf 2105553)) (node (lf 3227941) (lf 1071984262448529512) (lf 3227941) (lf 3227941))) (node (node (lf 15906218149) (lf 9298086847040151207976) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 1157540564364312618) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 747682208323780634) (lf 68726792233005) (lf 68726792233005)) (lf 3277139)))) (node (node (node (node (lf 11342585991) (lf 3244397) (lf 11342585991) (lf 11342585991)) (node (lf 3288719401) (lf 9150512896649229615148) (lf 3288719401) (lf 3288719401)) (node (lf 1071978770998051014) (lf 909835987185123398) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9298240007368016167084) (lf 8781541976481743814682) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136316053) (lf 7600743184681767469072) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 8043708259921224646714) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 90167738400782) (lf 122609976631495) (lf 122609976631495)) (node (lf 16711999671) (lf 8781415882289246978086) (lf 16711999671) (lf 16711999671))) (node (node (lf 14832345237) (lf 8855148809891132719132) (lf 14832345237) (lf 14832345237)) (node (lf 499761) (lf 141300532297742) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 7453223277486374420500) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 8707773037675025088580) (lf 3293443) (lf 3293443))) (node (node (lf 11342766245) (lf 7896044219945569435678) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 1157518573728776228) (lf 14027399367) (lf 14027399367)) (node (lf 15638257831) (lf 8781397859094644441110) (lf 15638257831) (lf 15638257831)) (lf 3375405))) (node (node (node (lf 1663115) (lf 3408249) (lf 1663115) (lf 1663115)) (node (lf 16174686377) (lf 7896107279136445759534) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 1157552661676752978) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735759) (lf 1071941381495046170) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118207768879239) (lf 6862963493724590800912) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564859) (lf 8855365009061525962828) (lf 1564859) (lf 1564859)) (node (lf 8120901657) (lf 93466273333262) (lf 8120901657) (lf 8120901657)) (node (lf 1153058409375531192) (lf 8707773021182350671910) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8191210140627843104918) (lf 9371765730346996776988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 1157518572655034388) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 7748398204264028389396) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 8781560015069509140550) (lf 3440913) (lf 3440913))) (node (node (lf 1342104577880981547) (lf 8043735266125826129950) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459003467) (lf 765703206922960934) (lf 181425459003467) (lf 181425459003467)) (node (lf 132506789388489) (lf 7748542320551616135190) (lf 132506789388489) (lf 132506789388489)) (lf 3506497))) (node (node (node (lf 112161729937546) (lf 3383707) (lf 112161729937546) (lf 112161729937546)) (node (lf 12685058213) (lf 9150548926545760272430) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158293) (lf 909808493555515406) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991999184976) (lf 8781415881189735350308) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14563877015) (lf 5829873772398985314328) (lf 14563877015) (lf 14563877015)) (node (lf 12685107357) (lf 9372062995410194464846) (lf 12685107357) (lf 12685107357)) (node (lf 12765570287955625000986) (lf 1062960569982205966) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 14020102025498287898684) (lf 8560172049193664806954) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1315075283132653572) (lf 8043735265026314502172) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 125908377247941) (lf 909815645481811990) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827037) (lf 891794097865015316) (lf 1827037) (lf 1827037)) (node (lf 3277083) (lf 1044946172009840714) (lf 3277083) (lf 3277083))) (node (node (lf 11068532865974057410596) (lf 7379508369780556333096) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912724082885) (lf 1071947981584711718) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 8560027925209495666714) (lf 15906726091) (lf 15906726091)) (lf 3490121))) (node (node (node (lf 1225023082331373585) (lf 878301994572759086) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1499303) (lf 9150666023434607001652) (lf 1499303) (lf 1499303)) (node (lf 990910679573217428) (lf 891797393312530446) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9445818463007429755056) (lf 8781559996377811468324) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120409073868939) (lf 9371927857734559154200) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341855) (lf 17247928353) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 7305586274501646270484) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 8781596028473365381162) (lf 1056895) (lf 1056895))) (node (node (lf 161631833489447) (lf 6862972508620426952734) (lf 161631833489447) (lf 161631833489447)) (node (lf 8486466157489772093634) (lf 891801247240732698) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925349) (lf 6125057705276382412822) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 26941189349391) (lf 9372080988917983051816) (lf 26941189349391) (lf 26941189349391)) (node (lf 61029271330891) (lf 1157555957527330858) (lf 61029271330891) (lf 61029271330891)) (node (lf 1639378441399271468) (lf 7748398207562563272730) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p35516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30fa521c70d0e123eea4f3c70b0aee15cc6088f9b0b4e166c61183b3187e0e340be85b11485024e0b787090e0e1b3416180928feb075c3ccc1630f2f3e243c9409381261c663408c5281270aa42be84d50e161c1c3408c051732166c1018f8f0f2a1e5c3cc87150e321c743bf87170fea1d7c0c0817d000203d4134819113ce1abc0b9848704c6113c0498b509f0700047c181628e8f212c3a34fcd802200223fbc8270fed3ef610181c09f770f9430e4fb7890e1aaa7d9c209030127560b787090e0e13cc36682c313a93ec61c6836e9f5f02445a84fa3909a1dfc0bf4f8990961dca7c2c3bf14ef00043f38a0790761c5a4eac2a909aa05dc3868709067a0cb410989d50afa281c5ff8c3914ee18746278f8503a6070c3cd87210fd60f042d38f9f18553e167c281c30f361c843f583bf1f76277a7c2c1d7177205c40c88b2f040227647d94a7798720f441df87eb0e421e6c7dd81c4940f27542be82a909aa1c343848a070c3a187c1e884d50552281c53b87190f023e1426a83d11f1e1e6c39087eb077e080c2cd817d03ee3e8a7c2c2a914ee1c643e981770e161c1c5f783bf0fda1c942d38beb07f60dcc24386af04d2090c7c44b9f801e057a53bc7970fce3e3c1df8bee940f05dc196833d04261c3438587090aee15942d3859b082a281c5f78bfb17d630145fc83fb0cb62b5c52cc68315b1281e1018f8f0f361c843f58a071f0a30946138a011859281e61a8c3d1866280632d8f9a93d329b41e049df8e1a1c247d88a0693ab0cb40bb833d04260aa41a484d50e1a1c2c2bb856d0b12277c4f489d50b1e16341fa8a59140229dc7d78bfb173e30141c483d7001e175c1df81910fc61c443b987c502c21a341ac4a01866a0cf40fd870d0e122fbc61a8a01175d3ebe53b8bfb173e0f5c00783bf1f7a0d5253bcf8f14ee3e363cd8a6d900e1faa52cc335067a07ec386870917ce305c5d18a01840628024eac9e902ee0cb419e821309aa27545368f8d040629644f34fa3975e065c6194a77877e0f041eb8fcc94db13542ca8a7704063e3c3cd87210fd6296461e8c51183a296e1eb83be94b31c2c384870714b229b434286ab08a2296a52cc70b0e0e1a0c34486ab08a229627cdc70d0e161c247d74a778ada15dc1fa870d0e161c245f78bfb17f230145f3865b07ae277656589db8d062b224eac9e90e1a1c2c38485770ada27542ca83f513b62fbc5fd8bf9180a2f9c32d83d715962b244f6869102d229da4edc2031f1e1e544ecc7150efe05f24eac177065a0cf4109870d0e121c1c19c833503f606dc7cd82031f1e27644ed89dd13aa1e6c31585f30e4230d43f583c09f370ce419e8177036e0cb4109870d17f62fe432d89d916c3082458b49e982ee0cf438587070aee15cc2b283390b22164c2c581b70d5a3efc134841507663e6c5f78be71f1a2fe45f583fb071a27924f3cbbd032e31320bdc7150efe05ea4efc3490b1205dc19e833916c216442c9858b18a62ee40db8c4b032e3efc6258c1b0e161c2438385770ae630ac1d9838d13ce27a434889df04861ab25b0cbff18720cb40bb833d042613543858707189e1ab41348fa282df1c2438385dd0bd217ac0b786cf16c215b42b284fb09aa160c7db8bfb189e080c7e683c10fca3f3e38a877f1f6b3ed41254fcd87f63efc6134fb796c215b42b284fb09aa160c38587071f6e2ffc3558fbf090e2fac7e5c3fb1f930f047e3c3731f8b3ea43f24fc3877e0d647dec7e31f73212c3e24fb796c213540bb832d067a084c7db8fb91f793f0600683589f7f1c2c38384a50d553ef60bb832d067a084c7d1cfa31f7708045974fa39f463eca7dcc26904953ede26a824b04063ecc38a877f1f6b09a40c04fb38f2a1f940e083bf1f631c3438485f50bee29a25b0c56d0aca13ec2c1870b0e0e2e145f78c3904061aac35684a9090e09a45b081810f061c743a680b9024a2c8a500c1d71402281e50385f1140905be2f585e90bba160c38587070d9205bc3564faf94ce1a0c5344fad82c23eae0008f838ee6212c3874b9587ae0d6251ac00b02c505be15485830afe09a4121816f16f62e547d2416f8e0e1c2c0bb832d0d56121c134833d042605bc7c184a51f3a07146028bef17ee137451a4f9d84d23e5a7c1cf9d1f561c843cd81c482df1c1c38586ab090e3eb41018c4f1f063e7439087850f3605fc0e1819103a6075c0b78bb89f07080c3858c530e0e1aac25286811f053eb62438c051f5612943408bf69f571c343858f9d0e421e140bf81910ba205cc7c64fa9909a1f425cacb9504062dea7d3c83b0f2d3e967cb81c494671c2c3848a3314aa1a4452b4fa38e2a1dfc0c04fa1850212ba532c4a708ad298e5318c30946b1c2c3848a3494c71a0461e4a3594c629943488a349f3b3e745f58f9b18553e763ea83731f3a30e47cfc3fd165d3e761fd8bef1f37080c7cccf8f1f2f06047cac7951f2721343bf4f9187f60dca7c7c20303893e262be85830b3616847c44f8b840606027c4c79d0f0e3e247c5818102fe3e341018c4b032e2ee27c6cbf9032e2e7a7c5c70d0e122f045cd81c303a6075c30f8bdc9f131e743c38f891782070c0e981749f1305fc0c881729f0f2fe41018c4a9f0b0fec1e04f838e161c1c7bf8f8184fe16a43564f7f988a080c5ec4f7d885e08b42d986649ef715dc2b983750765) (ReplayFast.packedGroup 6 0x1a3c23f8a90a1770b6428686bb0dc242b641f905590a621422adc70d0e12195430e861f039217bc383870b152a2a4c37e90ad13c20a4411690bb0ab642f435d455b8ab6022438687090caa1874383870b152a15cc2b684b709762a4482a8a8aa1771c24383870b152a1a0c54b455b8e0e1c2c54a90ad13c20a44223870903922a5c37e87fb217642fc383870d152608b43858a95052207242f786fd033a1e2c3c687290e5620bc3aa86670ab610bc21980d91516232c01588f8a17f1bf43848707152e1c2c54a81c9088e42b44f082910ff642ec3868a93045a17bc2aa8667105e1ca43c5819ca17b2104394882f0cce10cc02b88ca8ff71a3c25b85050d7611ac3fd883ea17742b438687090caa18741e8861f03a60724383870b152a2a5c54890bb169611d46268c130d2242de00790b706b142ee385870d2173166c2e850b78f9a1dec0b14fdf9fbe05fa859c7792163201c3e550ad8e0e1c2c54a90ad151612ec38687090caa187c0e48a9711120ce419a90b114e605941338589011242cc3478a91013e028447c893f0e121c1c54b82d90a1a1c2c54a8293216b052c06c87510e4e1d9c08a50b38b363132858c7070e162a5454584bb0e1a1c2432a861d0c3e07242f78a970dfa1a44169828d0d7620fc39388510dc21434857c059127d42b638388890caa42b20e4c7070e1a2a4c3858a950b5e2a2c2d889e10b5a19542f788890dfa0cf419c8335065a092c12390ad0afa164c0db8267005a009c017818f0112232c00488f9029a08bc21981c9052612fc06c87530e5220bc3318629042d42b638687090c3e187401390ab80a200223acc72f0eb11956383870b0ca93f9e0fb8fe6a153099c12346558b061ab2329c6550b06194a853c2c1049542962b9833f0672004407250a380820022850c2c50495427e5fd8c4f04062f7284ec70d0e12176c30e509b8b42193284cc2c50201425e2d183869f3b1c2438386cb09ee024a3c3c7871f3a0dc284ac33d065a006c1084a3584a628d2849c70d0e12178430e40fd860a03f40a050918b921afa497d091059e0b2c497509192560b5c4a847bb89661c0c14382f706461ae482e87ba870f0d141c34b3b96760452832c5650e0e4192847c32d0aca0502846c04d0011422e14f82468c2b18542c450898076017a843c03b021120262ae86eb10ba2022825c70b2095421622984faa1070a7c14c8246a10316540b9507f8b1e05ca83ec06900ce239a1ccc343086e14ec83c83990af60f0c2648366a0f715942b383408b7716ec2e285888cff1c3433f50798a22144c1b350778786105a83ac541095d23ae475806511e941ce3dc8322a0e30c24125506f8cb618da3cec79d1f3a0dba836c20102f90e6621b83990af541ae1a18364a0d31bac829d05306451ec63b682b10e5a1ec21ccc399082d419e1a283790011419620b841d0bca193a831c03b00b541863978814a0bf1ae482ec72910812cee2ae876710a6202a088cb3b0221416e14e8297048d41662f285888ff7214c3fd48118e5a20442ae50578ac2105a82ac35b09091fce40987f2a0a71edc42ec85f10b91d6e3ad874b909a1d2a5d1cba317420d02828c58d06c9413e2d58588a09b097c0ba504b8b9a1afa824c5dd0c41411e16e8248a08b17a41fa504386b611ea820c5eb0b1140fe2c58588a07b164c2ca83f48277053c09d503b8bba162281cc3fd06dd2cee3b683230e5a1efa59ccb3916760d0281bcbbf17820d0281ac5e3203140ce384851f0dcd40c669f902f8d02351a816c2a90e3940ae1e883bea053098c0514b3f967a2cfc1a04f8d877a3e340e1502784fe063a812c3fd1e21408e0a7830502751cce399884d0fc94086039901fa01e1f4a80ec5e32029406e7c987e4a033168c2c44ffd85b23ff280bc5e7202b16842c4501380e640463c0900f90761cd2806c263048d402e1a385ed079d40261b787158fa21c543f283bca00f1bbc2d086b2a00317ac8005005868a129422b500390be1eb27f9c3491fe5400616181d09fff178c2c4437f868a0dfa7edc2691fb53ff6380850d064604543dc8ffb90a61d9a7fcc7050cca3fde191883110661ef27fac1f702e93fce23a84548e3b03dc3af871d0fd20f027f8c85310593fbe2ae880110be20227f6c03d03ca016a40ec84b10393fae7c683be9fd308044ec879503813f9e13181749fb70aa412547838f061d36413874c96c3080c5b0409382ee1c343848707067a0cb404985e30d9a0b0c7ed8fe58422193a3f3c7e706dd1f5640387d494ef29dc1e04fe39fb2071238bc71700013f8610081c49fbf3e243be475d940e1d727eec7d7038a1c96392879c9fb716840494fd98f363f5e000871f8e421c7a7eac3c11fa73e340e24fd18e4a1e1a7ddc78706e63e7639287d69f37049407b80730eb63dfe4268732984715dc2b284f3082e129c00c80ce94871c3438585cf0ba20e240c8836f02fa1f9e3ea88070f0905be41d87e681271c24383816f01261b2a4eac00f02c5024e0b787090e0e275404986cd0586290c38cc71918891dee392877a94870aa4611817717ee3dfc5214c238552279c1018a438e161c1c3568f9d038928063408c5093cf1a0460240938ada15944ea84fb02de05dc3848707067a0cb42be86cd05520b0c1098093188a2fdc1018f8f0f2a1c543bf8c4713ce290c620859b1402)) (q (ReplayFast.packedGroup 6 0x1c1c01788fd005a234c3858ad10e122b4c34887070ada0cfc19a8259011202344ad81210076292a12ac7270f520952525c7071122009c00442598e161c1c56884bf051a1c2456982d30e1a2b34219822f029a055c37e8565067e0cb412c87a90e4e1cf43a887b900f6035419180ad0262050c4d84a37897e0362506c8450d7506862c7870d0e16167c0d085d093c31a0c626499598a63014383833d065a084c5f18203149524fe1aa87efa166057a313c7090e1a17642f787070e162b445698acd0dfa07dc33086270fde29e41698c4d15fe16bc2d88aaf13e200b4469822f086623e603f873d0e4e214436d47ef8e121c342ec81f70cc2189c38388910e162b445698acd067e0ce419a8c4d15fe099c2d785b101122abc4f88027005a00bc00488d311fa00ec026822f0526423c5cc8b3112b63ff409589b08cc31c2c3838ad10e122b4c19c83350d221a3c53c8ac704ce0224050809f12b623f40a4850d05b2045425f829301b21d9c42987508cbf16c462646278e121c342c585dd0c39188e39588308bb3189c2bf86228baf0cf419a803d03f512ce386870b0ba200bc2e743ff8e1a1c2c6268bbd0362088e2ec857d0bad072600f8008826b1c1c3868a9307fe2a2c217870b152a16bc3848a97044628342f986fd0452199c418872b101e1ef441787290ea620b439387a10ece0724628869114e60b5c25988f90526052c4ca84bb06720cd40ef815704ce022405080d5026a24fa111c7070cc22a340e487070e1a2a4c3848a970be21c2c54a83ff151616bc6248509096623e41498995097610bc37e833d065a1fbc333865f044608b43148a3713c2069c10c47ef829615cc2b6882d105e1c9c39487ef0ea60f7406c88cb86961952330c7070e162a5425988f90526052c1ff8a8b09761c34549842f00b2015c49f88cb045e198439e873f0e821c9c394872b0ece1d4c3de880f026a035a444c72f0f2112ce4ca87070e162a5486290c71112027c04e8a73127e0a3425948898e0e1c345498709152e07248638c510be22a348628889214a42aa863d0c5132a0ffc383870b152a1c2454b88890ae615b419c83350d2229cc04f848504ce1654548805106c543164ca87070e1a2a4c3858a9507fe2a2c2d781c90e122a5c2b9856d06720cd450685f3189231443488a73013e1214133858d218706c40b844b38e0e1c34549870b152a0ffc54585af09761c2454b86fd217612cc2f888cb00ae2a32548d0a500112656383870d15261c2c54a83ff151616bc3848a9711122a44347899520a231324cac7090e0e2a5c3858a9515221a3c3868a9307fe2a2c2d781c9111215dc2b690c3151a0fd401f8c510be6283402b8059119624fc4ca82910526278447c80230011430e2f8834d182d42f63478c50951f006400444b38e121c1c54b82d90a1a1c345498433045e05343858a950dfa0cfc25949958e121c1c54b82d90a1a1c345498433045e05343858a950dfa0cfc34784b709671aec41f88410e4e1ca43b3873f101a044c03d855d01ce04b4847899487ff1c1c3868a930e162a5425985b113c216b43848a970dfa430c017802d11f2232c0a584bf086642f454685090be201fc39e87410e861c9c395872d0fde203c41a83dd07b61574331834b07fe2a3c7bd86aea17b1c1c3868a930e162a5425985b113c200b4465802f11f2009c86390c30e0e1c3454984330e162a5425f814b111201fc39e873f0e821c9c394872b0ece1d4c3de880f01ae04d449f90af809e002209ac0ad0e121c1c54b86fd0aca0cfc196850d05b215740898323026a039c09f899489671c1c3868a930e122a5c25985f30be2283454690cf218a42f402b8059119624fc0a6822f0a1a0b64330873d0e4e1d9c8578114a19f1c1c38590c715294316383870b152a2a4425b8709152e1a3c37e86bb10821ca439f870d152612cc2f88a8d0be62834861866180ae232c2adc14d0ab512ce0e487070e162a543868a930e122a5c37e8c490746430c330882f0e52210486384b315221a3c25b86ba89671c1c3858a950392431c62483a3075a1c3454990c30cc220bc394878b182e309c1c48459218a12cc25f88f9005e27840ce800f219b0dc4865c35721933ee43e750c785220a4c4f0802f11f143160e48c4907461c1c3868a9321861984417872910821c2c54a86fd0d711986383870d15261bf42bb85650cce19842128629083a2a3a861c22d045e278401688caa17b0724383870d15261c2454b835b151a17c41d68c48a15f15cc2b68655811212122adc43300fd0726383870b039215f435641c98caa1c1c3858a950e1a1c242b9856d0c3a156c0e484b709762a448218a8a83931c240e485ef0e0e1c2c54a8a970dfa42bc85e868f0d222a44539809f014223e449f850d05b2430c39388510dbd430e383870b152a0a4c37e883f0d7142f685780890bde1c1c3848a970dfa42f449f81490a1a0b6437088590e5a1db408a50bda15e1c3438486550c3a187c0e485ef0e0e1c2c54a8a930dfa42f435d88410e5220bc02b88cb218308bc2198666a17f0b4c37050bd85260a3447c809b14e542be2ad870d0e12195430e861f0e0e42f485781c90bde1c1c3858a950e1a2a4c3848a970dfa143416c86e121762144190829105261c9c4f088f9105a199c017842f151542f6383870b152a1c2454b85730ada) (ReplayFast.packedGroup 6 0x189e2e780270ba1095e386870704ae16bc31342578e1a1c1c12b8ab88d2b1c3438587090b16173c2c1861e8453123428284590e1a1c2c3838af110a21a5448184b9014a1dcc1f5805900aa045c51788db04521c2c38386fd0aee159419f908f082e274456f853500ce23f62ae807b12b6203a3b9c3eb0ee5226e2ae87531086203234ac8510e161c1c44d882d091a1414044869512de0b6447e80090e0e1c2c3868af100a2012c08a8a2f11b61dac114843300fe256e395874091fb1c1c38580bb13a215dc2b288fd15be0fac20b40bb8aca0cfc19680bb028523f6383870b0e1a2bc400e80250046236c55d89fd0446019c2d98b288d2b1c2c383889b01362a1434a90af185a3074012870d0e161c1c55d838d189a008c11148518e161c1c0a4814b12de240c04d8aff0d2a2a12416c3f309191dbe42f876e8ee71c1c385870d15e215dc2b28425082e2b7a246c459091a12ce1a18772891b20b408887070aee15cc2b2833d067212cc2c085930b160ecc246868f185a3074626834d0b6227ac0db8013001200fc61e8b31082e0ff455a448d891a1a2460e44b38e121c342ec811108b21c2c38385770aca187484e90930b06161c2ef841510a21a3c56f84b3091a302460d83fb181912ce386870b0ba2173c2598027211a0292428c5770aca10543838573185a30746298c05187a0d341fd8ab507661cbc5f18203148520b608884590e1a1c2c38385770ae60cf4196889915e21a3c3b98c1d069a2ae41d9858b0e5e42748498be318a63014109820314d51dce2c8836686a31c24383870b15ea2b9c25b842b18a21bf42bb8573182e0d3422d8351157a31041d985ad0ee617144ff822d0522199c3fed05f105d1dce384870718a21c2c57a8ae70d262a1c44e8c270e1a098c5da8453090e0dc43e787110ee605840c890b8891b1c2c38385770ae60d2c1a683b3157511ae11482d70dc2214442a87270e52202c41687fd0aba198c2358405091a0db23d4c70b0e0e1ea2469c70b0e0e169c35648918076423a3fdc5d700111ea625686aa8cc3036c06642558092002209fc70d0e121c1c09f825515e5189e2da89fa84af16c44f542558bea28c209fc70d0e0e17c42fb8a2c8223095431387070e1a2b343848ad30cc217cc50d85d711221c2c568800902220a4454589f082231c343838acd0e122b4c33085f31436256c02988d3086608bc0a687fb022e022408885ad0e162b4437e8565067e0cb43d48ac7096e1a3c12b86bb173229e4420884701361ca439688fd0e7e1d5c06a807b015a049409f89b092b7095431387070e1a2b343848ad30cc217cc50d85d711220024088870b00ba20fe00f802104451fee3fd82550c4e1c1c3868acd0e122b4c33085f31436175c448870b15a215cc2b68339066a099c548847f14f223f456386911f5d1fee12a86270e0e1c34566870915a619842f98a1b0bae0cd419e81fb022216b4448870b15a21bf42b6833f067200243fd858d06ce11d4852826711fa29e412484bf05260b0412b8121011a256a3fdc2550c4e1c1c3868acd0e122b4c33085f31436175c448800902221c2c56885730ada20fc4f8822305221fec56384850f52008402e47a9811204442d6870b0e0e2b443848ad30dfa1ea241fc2550c4e1c1c3868acd0e122b4c33085f31436175c4488009022216b43858ad10dfa15cc2b68a8b0ff62b1c2428089003e01743d4c09d014223f453c84bf04af1a4416982570d761ea4429883e8ff7095431387070e1a2b343848ad30cc217cc50d85d71122002422381110b5a1c2c56886fd06720cd43fd8089214a099c47e809114f12a2e385870715a20a4c01188fc8cc3189c12a866094e70eb41b14a4b86b223e685981608e5f1c34385859f034e1742330c66118a10966397874482231c1c12a862704b2175c448800900221c1c3848ad3066a189c19e825504b207ec088870b15a21c3456688f913e216c42eb88910012292c5c782c1153a0b3c54888fd097e0a440dc86fd0aca0cfc19681431362198417986bb055a400c41e4a4b8e161c1c568870d159a23e44f885b10aca0cfc1968a4a82230954385870715a21c3456688f913e216c431382590bae22442b2833f065a00240888a4b81ce0044525411184aa189c12c85d70e0e224419a833d001202243858ad10e1a2b3447c89f10b622bec116829103f61c2456986fd0aca0cfc1968b8f022e0b044ad8a9d02020b6408882ef026a03040a14a4b96ce04fc5948125136126560928b2891f3095419e8259067206dc009862704aa175c38388910011096631387070e162b443848ad30e1a2b3450d85f3189216bc2d88aaf13e200b43868707159a234c21986270e122b4c50d85f315fa0b5c11482550dfa198447c42558c4e1c1c3858ad10e122b4c3868acd04aa27c42d88259143605c42f9858f18910966385870715a21c24569868304b205ac0f2870b0e0e2b443868acd04aa27c42d88c4d034217442cc899484b31c2c3838ad10e1a2b3412a89f10b621c245698a7902e61a442c78c4c84ab055c383870b15a21c24569870d159a1bf412c8aaf097610bc2d78a4b1436059453c869105a60a3435d8255107d292e11485f305ae077c3338ff10f4109660ab87070e122b4c3868acd005a234c0a6822f086601fc39e87270f42096453c8165143617cc16b81de84b3))) (q (q (ReplayFast.packedGroup 6 0x2f6c0988125171e1ae441e87310f5a02441088bf9040229aa048c7090e0e1c3457981b905822aac16782ac80f301e4383870d009a240438585730ada0cf419c8335065a236411281350026009c55c843103b616b40d8826b14d608642cc85cf0b1a0242135c7070e1a1c2c578804d12020a4c25f814b0dfa0884143807e83b71c1c38688d9026a009c55c84310aca0cb419f80110286273c009833d067206dc0ed821114d601941358b1316c21684597426b8e1a1c1c009833d065a236409a8027157210c419c81b703b6084453580150aee4194202826b0e41076e0ab87070e1a0134480814b0e122bcc0dc81e5145a0b5c11381db00fe1e84429873c880b1c34383857720ca194a143d05f0e7d09ae09a87070e1a23643858af1009a240425f814b0e122bcc37e8adb04d629ac329806904422cbc58f807b080a0fec3a08b230e560f9c40781110a121572135c70d0e0e0cf41968185042208642f3864c826b1c1c38688d913f608ac0268901044a01e4001870b15e20a4c25f814b0e122bcc37e85770ae615b42b2833f066a0cb400880150072050c4e7826b00fe1cfc39487531082035c05880af15d204d435c86b7095e16b4347869107662b94541835b08a2090c02e8109024109ae383870d009a240438585770ae615b42b28339066a10b4213811115b6105c20e83e7076616642e8858f0123099c2428a8301222b92112c7070e1a2364001870b15e201344808293097e052c37e85770ae615941438225085a109c218811115b62ae483380d90eae1cb420b884707ce09ac1d942878e0e1c2c3868af1009a240414984bf02961bf419e8339065a0884115822714d627ec516818501b21d5c3968211108e07940db826b8b5a1ae2112c7070e1a23643858af1009a240410ec293097e02f203cc7070e161c34578804d12020a4c25f870915e6022403c831f05b20b5c4b68a2d00b2014c08888d9085a02f203cc0890e0e1c2c3868af1009a240414984bf0e122bcc03c85530a1a14244b6811100b2015451688d9044e02f60a580d900fe02ee3a988430e7d01e600880890e0e1c2c3868af1009a240425f814b0dfa15dc2b9856d0aca0cfc1968143139e01e405d822501622ba400a8417095e2b6c05e821d08a211d457683f502220edc2108c3516462cec09f806712da014c46c421d809a1c24383870d15e61c2c5788ae5014a1a3c08b8b99024a2cc205ec0890e0e1c2c3868af1009a240414984bf02961c2457986fd0bde087405e8ae481771c1c386856500220cb419f8143139e013448080bb15d202c411240bb8aca15cc383870d009a240400a84af01121c2c5788293097e052c3848af311321bf405d8455017b03643dd87510d2202f2112c0890e0e1c2c3868af1009a240414984bf02961c245798b7101aa1a3c348875115ca02f6541872701421d9c235896c81771c1c3868565065a0cfc0a189cf0e122bcc3858af10ae612bc22884f515ca1a3c5cc8b31024a2dc203cc7070e1a1594196833f0286273c3848af30e162bc42bb85730a5a14d42988aed15b62ba41be84af082e114427a8ae50d1e2e640968b30809f163c2e7404d8e0e1c2c03c804f00f21c343838899001202ec01d804d12da02f438487070e1a2bcc3858af10d1e1a44572809f150502ee03c870d0e0e2264004803b007e01344b680bb017905661028be0817f217c3d540bd8e121c1c3868af305b2143419f908f139e02b43858af10dfa2e64598812b01261b745f1884f04fa1cc409a87ab050e09aa05dc7070e1a0cfc84789cf0e122bcc3858af10ae615b4347869115ca2a0c23f80bb019e09f41218aab012603a45bb40bb8e0e1c3419f908f139e15dc2b28451094e2bb420b80eb15b62c2c5c283fd1701013e05e80bf0d5d013638487070e1a2bcc3858af10ada0cfc19a803b009e013409081110bb228b404e85f7217a2b9203cc70d0e0e1c2457988990e162bc42b9833f0672039404480790012008c01280bb003a27ec1118257139e23641488afb16ce2ca41158131024a3ff45c7811712d901e619f83390ae6039404487090e0e1c34579870b15e215941968143139e01e44b6809d009e013457281110bb228b434785f718a101e60a3803d0e121c1c3868af30e162bc437e833d065a143416c846b0ece1c9c3c487b900f228b43e289fb0522089419182fb05f20bcc5358135155608440bb82430332056454147c58e0e1c3401780291572236411387c480f31c24383870d15e614340a3846b0ece1c9c39e803f007a15dc2b2833d065a012402888d9022210b403f8079044208ac0338a6b13f62b6c10884170306234a3e2c43102921cf403f47bb85261adc06c88470ee7204c3ab47218e421dcc1c68f8717b51dce5e68beb040630aa390cbe71836080c5e447118e161c1c356448d984a30cc1fd8c4a88d70b6408a44218e1a1c1c215842115b508a634890be843b08a425b868f105a12341e884590aee15cc10e83b315fe313460e8c2d04ae0e342358bbd0b26098c055805902e911ae383870d15720644282845901121bf400783550f8a1f2c38887210f9e1de40b0815f049a11ac05484330052234210ec58b07a23074616859b0e5e2f8c57f85ad0e1a1c2c2e785d1071206440d88bbd001e0d543e287cb0e221c843be87cf0ef205fc0be837102c2057c10e82d30f75) (ReplayFast.packedGroup 6 0x13a3a0c595084a0d8a32fc7090e0e1c2c57a804d073a0e8c01687ab0cbe27fa232c04d086608bc0a6802306d21c24383870b15ea01fc3a287410f8620cc40a87e10eaa119455e85af09760e4a232c023003a1c24383870b15ea013437e833f0ae615b42b2832d073a0e8c2428ae7096e1d0c3d58b31189a30742d8846513fe157401789050f120a4c3c680d68f571c2438385730ada1214573874308be1eac60887578b4e3efa3a1cb511686116c2d38fbf1691155601f800888570f9c1bcc03f00b90d4625f8433045e05342d7807f072a1d143e187e08047007438487070e162bd444e804d067e15dc2b9856d066a008c2d685af0b622af44ff8029076600bc016890511ba0a4c25f8433017a02241a8822502410d4604487090e0e0ce419a8971011e02345738a8706b6099c0b28062808f0cf419c8025855a06da011c0250052008c1d6822d0e0e1c2402388dd029a0d44409874300fd0d463838709008e23740128023075a08b4014870b15ea013437e878f106a1994314837902ee069c4ff82910335011e0128023075a007438487070e162bd444e802d005627fc48282910856011c1a8825514610d46383870915a6013438681d30bea17646288c1706a21eac5a640478e0e1c242158ad30e162bd425f889d0ae615b424280890012011c02489711462142c16a90b488571c24383889d084b012c004422d8e121c1c3858af5009a15cc2b685550aa610cc21588dd15a600b4015805700aa27fc4828a3112e20a4416a90b5011e1ff2011c0250052013438487070dfa15dc2b9856516520ecc61287bb00461994212842b15c22b4c1f384168047009462680290e121c1c3858af506720cd4418883710661f0c3c8822d120a00bc4ff8291033a055c01180db0d272d2c1338253150d08b642287090e0e1c2c57a86fd052612fc35c4029809a1c24383822d045e27fc01688dc804b1c24383870b15ea013437e8abd085e12ec0128757120a036c3498c4d165230945a587ab072a1f7c40988350f7619947be822f13fe00a446e47bb8e121c1c2bb85650c52101c20e8ae08f571c2438385730ada0d2c23487ca8d27009438387090eae241406d870b15ea2af425d804d085e1c3437e8339066a088c0d381b10052099c46e8a87045e0a341bc86290b3219942e788310b1a20cc3498a0c86f315dc2b2833d065a0de2349c7090e0e1c2c57a85730ada0ce419a8267090a2a1c3498ae68eaf1c24383870b15ea1bf41498abd09760094056814b01ae1a563ab8813108e1ae2012c7090e0e2af419f8565065a050c4e98025120a1a546268b290f562d9a34ac7070e12009400e889d0e1a1c2c11181a700661a5400447ab826620b234ac577067a1c3438487070aca0cb40258049007e00f45698695082e084409f8a710ca6427a012c7090e0e1594196833f0286274c0a3804d157a10bc00e889d0e1a1c2c37e80230446069c0d8802911ba08bc004802500fa1d0c40988350f5617bc86047ab961e00743848707113a00243fd8a311656075c01e8b16804b1c2438385770aca0cf4196806700ca2b845388417008a0842011c7090e0e1594196833f0286274c00e889d0aee2ca46128b67024a2e3c00480430f55007638487070e162bd402686fd067e15dc2b2832d004a2af421785af09760054008814313a61f146268b2916ce04cc4168905003a008c46e89ff045e019c1488ae1083a18a43dd482d828e1c24383870b15ea12ec02685af085e1bf42b9856d05261ae44208845108e210c4198813101a1f743ab855d072a0364233834b0ffb02243e5c48515cd1f1638487070aca0cb40098015009a1c2c57a8025157a16bc217870d0dfa15dc19e87a104462374011822f120a1f14332862906f3107410c83788f8b1c24383870b15ea0a4c25d804d0b5e1bf43fe47b9843229c23d5cc33082e0ff457043798e121c1c570804d14e218bc3dc40258f560de4314804d0e0e1c2401088dd086608bc3858af50dfa009c01289ff120a16c414884bf0f771ff433247ab8e0e1c243d58ae08f731c243838ae10e1a29c43298069165d1eae3d5804d084a1c1c384802111ba08bc0a6870b15ea1bf419f8565065a0044013814313fe274c2d880670cca01f441a87ad90261d0a3d5c7090e0e013419e832d0c5218bc538801304310de62bb856506f210723d0c70d0e1620fa03dc22f086601ea3c6c1430266274a3c4c7070e12241444e833f0ae615b419a8225024225c40478ae708fa129c004807901911db6384870700f200ec4e98995171d1d9e0eb8bb28ea70d141ce83628e7b2164398c8130ed91cb61ce80368e4f1c9c4b5895301de2492393c727135203ac554472b868a2992394cff70ccd1c9e07680e913951c862d1864c8a630b6428686dd215a1ada235c58f0843166c2c443658b2a0d9216bc14b0a1a0234235404d809a0ab638587071f010a1e0cc826b8eaa095e419878c844b00ec00441db90861d4a03cc33f11210136383870d009a2264004870d0e121c1c19f833d065a00f401d81db0422423c53589cf00ca236402580490222176409f8bfb00f22f720edc03b026b024c58940918b1a173a03cc70d0e0e0cf41968201042229aa026c7070e1a01e402689010e0e1c2c3868af1052612fc37e8565067e0cf419680110026008400f814304ae088c4e78b671652)) (q (ReplayFast.packedGroup 6 0x6043bf884d0f2a1b3409a85a10b3615942bb841d067e0cb4383870b0d5e0a040a1883d0552090c4638a3311923f845f548c9880e2322463cfe1180920fe41f8bcc907b1c343858707149e29745308a5f130a18ac0338c4b118e20f42d7802d147d01e603c84ae91bb240446e8c2a92db1c34384895394a617cc52b415982b208041048bfe82b305645e0490586e6240e7d487949203100c2038c2091bb0ff461c48db8b06236638487070f71235e1eb8c1291a70dcc31b88d1904a1f4a3aac70d0e0e1d523f3c7e703012326622848f16d9209641d8824913b3e4c3e3489983021c7e000871f0f09224656f8a550c5a2b5a09ac7070b061c2436685a9058a04d2429cc33091a3f52428c48f105921165f08841858a024a3e5c70d0e161c243e5483f96aa123c5ec483d8e1a1c2c52f89d70b622972418c487105b0dcc3e8c0010fa22134389407980f216147e6482393e627d42d789e48ffb1c343858a5514a616bc51e47fb8fca18e43f7c84d10451fae1fb83c08fbf3eec0c047dd890e0dca3e5caef13f216d455b47bb989e0fec61340ff8b0a15f41b14079807e03fc04987070b061c2436682a9067a1eec196803d0fbe085c3ee80790e1a1c2c3e58c3917a208142cf85ab038a30cc6108795080e21345298a550fa216bc1b747e1940a18ac50147df807a00fc34a47dd80761eec01e83b50d2a01e42c187090e0e024c36686cb055213543ee83c10fd6201c3cd81c5040a16a45f047dd88060ff45f085ab18551f2e2bb85650d2a106a3ddc03b01261eea3e2cfeb038518be318862f00991eee2d48b128f730b0c36647ab8b5208623c8c78d117201ac464478d80ce01a44c347898e1a1c1c4dd89b50c5a260207fc5830e121c1c36680ff0d951db6088870d0e122afc3aec62b142617cc56140798eba15dc2b2833d065a00fc5f78b170d2a2ffc20d821708061db45fd80490cb6166c5fc404980f21c343848a53136a2b6403288d70096012455f85f714391db62c1857d0e1a1c241f9861c8d2b160c2bb85650d291d762c185770aca00fc3ae86958d2a168c20b475d962e00fc5f7859b17f22f9c38687070aee15cc2b2833d065a2ffc20d82170806169c5f583b3071a1d5651e8ab50c5a2ac23a2c1250e8701cc39ac001140e1cd234ac70d0e0e0cf419686530c9a169410846938292023c14780d88ccb18dc1de865f94da20a2283c27904960c1406344bb886a41da232c43d0a2615ea217c7050cc90ffe00880ce878b0b6436f43938b1a29ca146c59106c509ae2618541086e15ea116c14d0a16045210ec14905aa045209fc0010eba03c204dc4c701c90246625820317b500963c3817e804709f4123401d8e121c1c3858af5009a008c00e8025009e2ca42d7839d1579013e386870b0b3a0e6c048402580461d5c012402b8fde0d5a012c01d16362cc438487070ae615b41358b26803b008c00e83a3004900a601e8008804b013c38487070e162bd4026833d067200a41e285b1004a27fa014c01d0e121c1c3858af5009a00ac2d889ff00460e743838709005a23740448029045a1c2c10e8af4805702243848707013600ac482409b8e121c1c3858af5097e026a015c01d00461c24383833f0aca0cb401580db11ba050c5b389d300ce2b843b6906681371c24383870b15ea0a4c57d86fd0d2a036200ec04f00460da438487070e162bd40268abd085e16bc25d83930fba20cc3aa813f15f60f14044801d120a0a4c06c401d8e0e1c2400e8a87009e01343858af5157a16bc09f83c515f610bc25d802306d20e4c3ed8843101a1bf419f8565065a036c04f809b02862d9c573897113a604cc283855c803b013438487070e162bd455e85af027e013c1e2808915f610bc25d802306d20e4c3ee88330eaa007444e828d01b2241406d865e878b31345d987090e0e0ce419a8692827f1c2c38680230b3a173c2c5801d0e121c1c44e8383009a2af42178af509760da42d783930fbe204c41a8847009e007438487070e162bd444e804d0dfa15dc2b286b90642199c33280090ff604fc3148ad3078a106a135c47b08b62b9a027c3ff0112055c38487070e162bd4026804f00521194016802b13fe24142d882910e82052c25f826b01b111960278023073a08b401483ff01121c24383870b15ea013446e84650b6227fc10ec02f043a2412232c7070e1223740a6804f00460e74116802907fe02240ab870b15ea013437e84650c521994418883710661f0c3aa87910e8227fc0178905052628da3a0c29103391196011804f07462ca41ff801d0e121c1c44e833f0aca0cf41968465033e16ac0c58031042e036c0a18b6713a604948518b8e88cb312c59487090e0e0cf4196874117b5013e0118369003a1c24383870b15ea013437e833d065a2af421785af09760e4c3ef8813106a013c594846511ba00d4117819f0cca2f6c314874184121ee2232c023009e1c243838abd003a22743a1874108c91d0e011801d0e121c1c44e85770aca1d0c0048381070a00fc2d1841a88cb013438487070e162bd42d785730ada304c23d846515cd1d0e011804f009a1c24383870b15ea2af42d7801d113a129c32fc0090eda2d9a232c7090e0e22741a6842515a5013e386870b009d0ffe0ab8023003a1c24383870b15ea2274026846511ba197c55e85af07fe1d043d5404f8b3a) (q (ReplayFast.packedGroup 6 0x2822852c62f0e1a1c1c50e862d144529162ef803f07d60f2a520c01303151d5638687070eaa18bc520862b1489428e2b28577211e107284ecfa91f6e0db2849c38d06aa43241b750918b261622847c0790e1a1c1c2ed864ea11b099c12450858bb6193283ec5df079541e62b48561099a131c84250778036063a58dcb19163615ea3e8c7d106dd419e1c485d29f33092412382a904d23e62832c3fb077941860688036a0bf0fec4165053904a05bc7d38403040a2e640e0505187ae0d64815c3bf08b2135422a50139fb2070a805c26304913ff622c84529fef16642c44ff189ee115a7f7c71b0ebe03ca7f5c2e304620d027e3c5a307053f0636986cd0a2a2d225c6cb8d17120d027dfcfd903813ebe21f867e9f43116c69b4f8784be2a0a7c0c0011f722e527bec4cd01c9304611d867a97d71e540e14bc19fde137a36cc6d90a021f025ded0530dd928f61ce8a3c94cb00345498a6484cb09940b94bb5801a11a45ca4ac7958e1fb25ccc3bd0bea18da5c7c57d07052e160e08b818e4a20aa5b8c3ad140d2d4638b8adf02de28ba5a6c1fd0e892d2e206839685c31b4c36582e10dcd2d2617386e696172c2c02e48eb87fa23aa5a1c3d106c123ae475836e96773f346c44b0f89aa40aa585c2e903f52bf60fe818095f703bc0394af58b1a0e6c1b14af395260d62239c47308a928be1c48a2e95e31354576c48708ad2ba61c4836295cf1394276857a95cb002c6944ae19d4e08046624adf95260d5256dc2c510852b4e32d85b695a3040c0a8811b0af52b3639b879a958f1c940e04abd873a41aa1cbc39707052aee2ce839b07052ae610281c0956f10d41b14aab8b3a2aaa55ac3fb06d91dc63b88322956713541e04ab184020602557cf9703812aae1cd8384955316345038363098214642bd4a9d8f2e070254bc3430b1a162254ac0db006d2a4e7dc8000952313541df4a8d84020702545c59503a62a2c0c8817095170f442fa8363071216da543c3fd1f8e0ef2542c7ed07792a0e15b824894f316540ba4a738552070a538c3f106cd29ae1858142945f28bc1c14a6587ae11747e04a6184d2428252fc19102b9297624383f7070d293e38b80011f4e3e24521c1c302c60aa44194a3f85d61b9a51ec3f7070528de01d8a3386860022518c59506cd28be1fb83bc92e30b1412448eb877a217e1c483d106c5212e3898fa906e1210e01d8117020d209e1a2882690770e7400a80329067093412448278032089240fc3fd06e5205e33188158c462012409c149167514c63808530901f1c0485d48078c5225c23e1d07d11d51a4e03c8a42826b236409a44b989721a4a1e2c701078908a638182288f6b1c2c84846bb8e061aea35cc7030d71044e0a48112822b052408a46eb8dfe1baa376c6ff0dd901de0a680768d6f1c0c35b46db8e021b6a03fc14d00fd199e382866681b3052c06c40d582960352069c14b01a5035e0a580d68dbb1c0436e46e18e021b8236fc7010dbd198e38286628f671f0c3d947a78f861e9a3b8c8130ee11c8e3da87228ec71ed43b1474f8f6a1d3a3b0c8070ec11fc641987f08f4720cc3d147ff90861ffa3edc8430fb5200642f88008ebf209c3af4749904e1d22406c83b103d143e425850e9017212c40b455d902a1572402c80f0ab91efe406855c8f7b202c2ae450f900a143a191c7bf06451c3e3de832280031c3c00047238e460002389c713000128b638680790e0e193209bc147026d01f60a6807c8273051c09c4a1b8bd20cfa25dc53b0975026e0a9809a851b0d0c146407b829a01ea509c7052181101603c84048f5301e43d44a0d868641e207ec14f01f9281e1a1905082430544090436386860d8a1e5c3470795050e0a781428cfb1c3433e467b8e1a19ea33cc70d0cf119de386867686c30d0c1b0436786860d9a229c34908a50e161a2838487030d141c04383868a0e0a22ac34908a9115e1a48456878f0d1c1e343cf868e0f3a072c15301c90f261a383c8879b0d1c1e646e78e121b9a35fc70b0d7d04f60a7813c8283053c0a049d7807a275a1c9c34307251c4603c8710940b011480549ff91b22faa330c0110cc11e2e421878a93fb1b5436847c18646157483087c08f6f0c8c15890030f6d27ee3db8322883f0c8c3e187c0883308241028e948437107c2b18418842b0854194821a93f304944c049f59f521dd24f8c3d7181127ae02082c103a1279603c870b0e0e1aaa46cc5eb11b1275e2f081eb039d25c646e897093a70dcc26a89d19f8a0f0238dc71b0001272e0cb815c93771a0c3458a7e93631c2c38380790d561ab42b985651f4126a6865836e932b003c1ab497187f62c8a4b7c8dd165d236e03c8588867f1c24383833e919309a424387de8e731ed439c48c7a026060239bc8070e6d1a560078a4a826b2fac5fc838d17cd01e62d485a7118e04d446d869502b201e42c187090e0e237436686cb1f3a0aa426a8bc11faa2f4234ac8db118e1a523bfcc2b0cb6309a2d9c70d0efe16cc2da85b1156116ce386870b15ae16cc55948c780f2160c384870709e61b2a426c00f06b101e62d38078907f13e4049483d802a002203cc5a900f1208e00980088eff1c343858822867f13e436540798ae6159403c81350b42236c0ac832d067a08642b28577083a166c2c1870b0e121c1c19f86af04d20a040a1883d107e) (ReplayFast.packedGroup 6 0x2116386870b1089299e52c8f9f00f21c2c3838a6694b31c34385865b07f6211652c8ad68c3f0db44d888d90d0a30b430f8ad318a6196c1fd8a090cc9187e2bb836d11b2301461689b10e1a1c242b28845082a314c32d83fb15b217dc30f8b8520dd2b4e61680790e161c1c3fb83f714cf0ef484e87e494c7178c32649b18d0a29044d888d9026a309c03c870b0e0e0d24356826906e21f5c7e882ad0b122f742f1909f0301290603c870b0e0e3eda30fc13500f20cf419a81fd214a07ec30f8a6e86db0db41fb8c210d0a290403c870b0e0e1aac2438370948323645f780790e1a1c2c38387d71fa21ab413482ad17a206040fe82030ca630e21b6c8d917de308409a8c350d0a01e43858707108a30e4355848706da1f3c3e9880b104a2b4c837819103fa080c5208bd0945b3ea41b648458aee159420b87f78bc628b2342c7f711b21a1403c870b0e121c1c2bb8565067a0cb453383490b12178c20a82ad0d56298c10986cf0bb22112533c7f71361201e38487070ada159486547f793e61d5c38c8685100e1d5c1a28aeb055a196c386870b067a0cb41098a67169e080c3fb4b4f97b21a045f149f380f20d147ff484182b22cba403c2ad068a1a1403c9041026a0cf419689f304262d3c6274685855a201c34284d50e121c1c36788410eae0b140498b7709ba2f62420c84117a12bae03c904093e701e43868707067a0cb42f18fe4900f1c2c03c87070d56305c40387070e121a1426a86cb0bc601e438586ab090e23642d78c3d185a314c1fd8a0911a5201e38387090d0a135436585e30b5e201c2bb8565082a296446e8b1e900f15dc2b287070e121a1426a86cb0bc6105403c870b0d56121c46c85b50b5e0e24386833d065a0e344f98bef18722c8c10b880714f7081452949f3826a1c34384833d066a2bac5e683b715b227cc34885f714f643ac50e4bcd8e1a2afc1b190f095d70f445438b2f07f62966386870914b11a1603c87070e161aac34285af0e1a1c244d882ad14c61b3c57582c50d06024c5f14a638712114427b906b012643a41c68bcc8d0b1a144f3c75714c51fde4f38bf68d0b16d41c486850e1601e438386ad04d20d1419e8339066a0cb482090f307ee0ab41e090371f461f92342c3450b5e43d41c4813500f21c3438485770ada1fdc83583f5055a16242f18a490d061a145714a49867a06e419682130e1a30745f18c5307ae080c52447f780f21c1c38586ab090e1d5c2d790f5071215cc2b6845908f60d8c1e883bf0fc61fa440e87f70bf21a0c2278c46a1eb04d403c870b0e0e1aac60b8a018eae28046204c17890e04d461a8c27182e0f445438b2aa1e701e487750f187f6306a877c0150705305e1c48135071a0d8c60b50ed8eae3102875c16503f543a60498bc8a1c31c2438390e09fa73f4c1de50e7832e05f2872c5650835438e13e80c6a1c31b2c36684d521bf0aa47ea50dd87e60a3286dc25302c124fe007893ea11f1d5c84750d9868a20f286bc3f71fa943562bb8565082d434e1fb87dea1a30ab41094c2396b209f461150cf84d2093412350cb8d9a1b2c863c2c509f543162ed8588958f2b1c1de4135826a2364156833d065a0842860c12500e5286e0c88b9e826b04d486082ad17c6286c04950c1826a177c38487070d021b2c279883f055a2f6285fc19702fd42f6104817ca17700541c245e18bc207ac01e81cca11f1a0461f41358e0e1c242ee86cb0ada159409a908f09f542e61a290ad802a089209ac7570269423e09a8015211e04d2851d0550f79423e1a28224912327a43cd45d98bb21c34385870711212d3e2ec870b0aee159420d8b4f14a92d863158a68969f0cf419c8335065a2d845379036941330141028b308c3b1c7c0bf41358c3a423c50481350b1630ac5a78be1165e2c6e46c88dd163540ee1fd9008963705643494a6f840a080c589461d963604d42c58a0911b240ec5b08a6f0c3a27fa81dc1350b162d3c58d88d9067a0ce419a832d206e2c4c102861c969f04d42c5872e9637282446c8bef163608145914b1b941204d4610858b14de1cbc5e8490392060702537c8070d251f8638687070fc127861a1859120751ff631188608eab100c1fd8b1e826b04d42c8834300f240ea30fc19f1481187638687090bba187430f83d103a62c6c0e045d98c5e1c34385870714ce18ac53741358aee423c2b28a09082a15cc1d985d90eaa04d46198c21071a303209ac5d90aee423c2b28a09082a1c2c3848b4f07f61ff409a8a5713c229523fec5730aee0ecc84785651412105409a87fc969f15cc2bb83b3211e159450484150bb230945a78fe70ff92c6e38487070f3629b485141358ae615dc1d9908f0aca282420a85d90eaa04d42b68205169e2c6c1c68b289fcf100c58f4b4f8ae615dc1d9908f0aca282420a85d90eaa04d41028b1e8bb328248478c1b187230ac625838d215a2ee42c985d921720d540068fe7169d42e638487070f9205bc1df84d50bba1b2a2ecc70d0e120f440fb85d8a15b423c60d8c2b071a23645ff8a09187242b462980790d0231141a4903aa15b003c38687090afe314c85683d10bb2074c85c835708b2116c6228453090e42ec3ea8370a1771de43468162a1731c2438387c91f4e070c859c2a90d9942b6384870706aa1f240b790a3877e13543654a09a14629123f0d0a50fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x15dc2b29095082d011e23f8360805f1c1c384857f0d9a0aa436584d50e1a01e400f864f03fa19341fb833f0ada159419e8339066a0cb404984fb11b22dec81b8141162e3e6c611401f808e05ac2b9801f0b8a15dc2ca802f005a0ecc0b4816706ba15b419a80632112048456780a8808f007c0b585c5008d0a461eb893e837f00f402f401f82d604d419e8335003e059c46c81fa803f236419f8135003e30d461c816b037e163c0b48c3d1866196c34341bf867e007c5f78135067e007c61a8baf03ae30e4386870b0e1206fc619865b14560a44514436d8aee159419e832d0836201a148c33f0d0630f20dfc135067e007c61a8baf03ae05ac0c8858d181a30f45cf87771f4e0a4419f8c390afe1c2438385770aca105485290b3037d007e0b58191067e04d42bb856d067a0cd41b6858d0b1e0fd43dd88d903f617d41fc8003003e017a2fac335067a04d40fd870b0e12314c5dc8c1b17fe0f5c0eb8a191376285a1fcc36d0b1e0cd419e813511b207ec3dd8577067e15b42c683f500f20fe41eb85f5070615dc19f90e48beb044438687090aee159420a876d0eba17d442985f687f30db42c78335067a04d446c81fb0f7615dc19f858d0aca0ce41968ba3183a2f9c0eb83f9082a30241fd8a1e93db160400447bb91b227b409a807907ee43bc3dd49ed826a05ac1b689ed034e427a4f6c13517f615fc87049bb801e1a443478a4a86db04d44f6859513760db462449bb82d627b40b48577067e15b481e85950afe04d45c282ad1376314432d8a4911b230124ddc1350d021a1c32d8c411f3a2f72343c70d0e161c244dd8a810d0e2bba4f6c04702d5276e00590da86bb0cfc09a85770ada0d741fa416b87f205aa4ddc70d0e1626ea429c1d714291f2e00783548b6741743df42918d021d5c618416b852205ac09a833f170a15fc3848707067a0cd446c81fb0d961b3426a82a90b6618bc2fa85f703ae1f2c0df879b0f2629b47c4885313b6303400781630d1630f24edc7070e1215fc36682a9170a16cc3178135067e17dc148816b0bea075c0df86cb09aa1e6c5368853066a0cf446c81fb0f961c34385858d091a30f432d8a6290a70cd419e813511b207ec19f85f50bee075c3e583fb077e17c45338c2c8bef23645f783fb13fd17d65d783fb174d16ce0b58335067a04d446c81fb067e15dc2b2841505222e1438687090ada16cc5108ad90cb617d456183f50b1a276a2d9c16b066a0cf409a88d903f60cfc2bb8565082a0a445c2856d10a617dc3b683f506ba16342d989db8ece2fe2429c7070e1215fc36682a90d9613540b58335067a04d446c81fb067e15dc2b2841505222e14386856d214a287432d85f10eda0fd42c6885317f1201e86887e08f971c34384801d0c5628aa148c135067e2e142bf8c35052223643dd8bfb21c204d45fd8205165514ce1c48356896f07f486b4291826a28020b5c135067e16542c7816b18a2296409a8c49186a15dc2b98565082a0ecc3dd85b282d715dc19f856d207a163c2ca8b850e1a1c2c1488c3d1866196c25b85330bee1a0c3458a2902d629fa299cc33187a303438687090aee15cc2b687cb07661d5c618847b08b62b8a25bc70d0e16276c4f742918b1e16545c2829106db313460983d7211e15dc19f856d207a163c626870b0e12159420a848d15861a0c56042918b2a0a441eb8c1d06da0fe62bf833f0eae201a148c65b009a15dc19f856d207a163c2ca80790e1a1c2c38386fd0ae627bc56489ed052216d455683b315962bfc5e68ac5096e141435b86ab108e3dec55f853307f220425e6c5730ada2b3e3ab847a95971c3438589da93df1c343858709159627bc2d88ace976700ec08b8060970b15fc6298681188a0ab47ce8be096c30f440314a8f8b022a3a3b3c1350ece31225aac01d0e1a1c245b08a56969f045c055483f809a17c400e433f8e0e1c242bf86cb0e1601e438386ad04d21aac24384d50afe1c24366883f067e0aa45a782ad16ee2d54589875b824a03dc3ad80b8969f01e4385870705021ab219fc57f067d2c7e7c489d495bb1594196814295af1cdc0394ad3807e0f3253ecacd00e529ee02281ce93e301140e849dd807e0f9c1e5484583f6016a1b6c65b0c5215dc2b683b506da21141fd8a67207a16544f889dc94cf27fc46c81350e1a1c2c384833d066a07ec5d381d71456298e3418a28908b18a41da85770aca105432d884494b304d434090ec943f1c2c3848a1f0d062882504c5770aca106c09a8b2b0cb6211459841598aee0f442b2841b077a1f943f781590cb641bc4fbc845141105662bb856d026a0fd419e832d042e159420d833502b216342ca8bf9176607ec0eb87e082b315dc2b6813507ea0f4419e832d042e159420d80790e1a1c2c0ac896d040a2fe402785cf13fe0e2430f41598aee15b409a83f507a20cf419682170aca106c19c83350fc207ec0ac8ac717f2013c0d089ff163640da0acc159040a06845fc49b187a22ffc5978ac7055a05623bfc75718891a1603c870d0e0e0db486a8a628c3f0ff4804436d8aee159420a861f06da26c434288d9026a1c3419e832d14ce27dc4ff877f18562c7c10b840314f527de52c8f9f026a1c2c384833d066a21142fa85f114422b740fd85b113ee05943438a7c93bb04d4386870b0e121dfc4ee4a67826a299c3bf8c2b1fce) (ReplayFast.packedGroup 6 0x1596152904a89a71434232d0550dbd10961f2907c880b180c31d867a873318342df867e81fb151407e437b89a61afa1bac4f308a90db62cc86690ca10d46289851908a90d063348620867f3dfc3a5807314ba02e219ec5dd207d007600e8fea867300745544335803a2b42196c01d15cd0ab600e846484d700741354291803a0e620d0c01d0af5056600e8340803f2a4c1ab401d803a17a41a3801f11b5052e1e883f70795044601789c8812703ac4a84091801e013e47c835680930f9c1c9401d803a1ea4048401d803a0a4419f837b0296024c5b68049022205645834049803a052c0498b6d0522024419f833d065a0f5c5ae804f03422c1c10b8b670806196c0244111803a052c0498b6d16b20cfc2bb8565067a0cb4583841b042e100c1028a4680f314dc17f8808803b007403c8091003e111c4f9811080f300740498718803b18a400e8091068a007c03c85770aca0cf4196841b0bb2410410b4159880605620d0c5770aca024c20d401d803a0dea0c2c959135e03a454d414b81220d1400f8aea803b024c00e4135921225ec076897681271714048401d80760244049801d0efd024e0498091030a01e42bb856508360e1c243833f0e161c24383856d088e13ec36786ad055209a41568b77162613743ad401d8076024c00e404d88a213ea00ec33d065a00f410b85770aca106c01d804d003a0a4419f81350296074c2eb83350f120684092804916f618b41b641a194122c4c0d08b28866b0cfc38687090c5e100c3158a690d062cc20a5c33d065a085c2bb85650836024419f87e10296100c3ab8b2682970cf419682170aee159420d829112da18b44fb41118efe024202cc06700ca2b1a026c0ad15b900760568565065a00740a18058803b15dc2b68135052204441fa804d003a17cc0488345030a007c3838573067203941ce808920d6027404f814b05b2143408a873110b21b7434890ab1415052e855893080b30a44088804d003a17cc38386fd066a01640a588f111ca23cc0a382d90a1a044c02b876b0e623fec450895b10b208bc219807b0dba04c409983230d6a1ef20a5c059066a04d42bb856d052204441fa804d003a17cc38386fd02960a4c25f8375080a04c40998351084a0b6428681130e623fec191865d0f7910964988057115d0d4609984bf029615dc2b68135052204441fa834b003a013438386fd045e10cc1a88425091b20144ad807e884b1434282895706b62582202c34b12fa249402b82d90a1a22f408983510e6226b442c835b0dba1a3c4e0437580b20cd41ba437d822601ec4ad876a86eb0a44088837500a20dee0488345030a00221bac2910222013400e85f301220d140c2870712620b6428681130ed6256c03d8425118501662bb856d026a0a4408883f50696013400e85f301221c1c02c805512fa23cc46180b106a2289c508837506b6288c51280670d1e2cc219ac291022202441a28185215e039c2b6801d01220cfc38385650d061d5c27d833509ba25ac47f8293097e14c219ac0910aee15b409a829102220fd4027804d003e30fc4f9865b18890a4609a8a010121044641f811081230a440bb88d9067e007c2bb8565082e1fdc048833506f627fc58d8b1686f723640bb833d065a084400f81350e1a1c24343869314a6295c61385f30c4d0cd619f875512dd024646c829102ee0cf419682110aee159420b801f0d0a0cfc09a8bf918921234048896d06f50a46156801f0e1a01e4385837d0ba2236419f833d06720cd4196829086fb007c34282ad17b50dee625813518922fe419e832d1652085c102836c852340dc0d8813517ba007c38680790e16173c1c485d103222e6c0eb83ad05222f220c3c1d702bd061619f801f026a01e4386870b067a0ce419a832d0006061c1bd837d11b21a144ff8bfb206e2fe42e881a10f422c5c0c281fb07fa10145ff815900bd0dee00f80790e1a1c2c38885cf06f6007c38680790e161c442e783890ba206440c385f513fd1c460c3801f06fa23643428bf886fb0df41bdc37b13c90df64f2837d21e5061e00a81868bef0e241b7436d8e1a1c243138a56830f004c0c381d3067e06e400f813500f21c3438585770aca0cf41968211082e101434381c10f2a1e6c7d48f9314da17dc2e885cf03220e241b68b550eaa189c1b78c268c4f2b1c2f88a528bef007c342833f026a30945948c49091a23ac46b83bc830f007c09a85770aca061c2fb801b0d0a105c3138171034206145948c49080a2374625820512d917de52085f70c4f061c00f80790e1a1c2c00a86850c4e1d9a343c1b914de21022fbc015003e05c40dc833d065a084419f81350d0a10140d88b291892309404889df150d17d6520802504d21c421b6c17d17c1061e00a81b900f21c2c383833d065a0db42028211030e1ab21b6c01f0d0a000c19f836d165e312c46e87a11362017a19fc01f13ce0cfc342872f1865171600f89f287f317ac4f5433f964623645f78bd1040204d461a833d065a084438487070aee159404982c521421b3413485e31872106c7d987811f4e07044b689e7120100be55380e912d1007e017833f0aee1c1c2bf80790e1a007c326856513ce105a1aec1d7149d00be46c802e82d7160441e402f8afe1c343838079003e193c0fe864d07ee43840178581044a15fc386870700f2007c327864d067e)) (q (ReplayFast.packedGroup 6 0xb342e18337028a054419982af12ea08ac147852f0e4e14c44e287050866290417789930d3a271c2d880bd00fe0224046873f131e1e2c3a0815704cd2906147822b115f0c8c3c6c7ad00fd14c60aa814f117205142bc833b0cf618fc20289b3130e109c3c682f115ee0832297c5c3051e05540a780e9117208ac16681450af20cec37f82f5083e0c8c43287ad00fe153c21986ed138a18a433d42af829e09b407481551172170c0a28151066615bc45782af06320a141498993138e09144e284330d3a1c9c35089c30a5e1bac43188110dce1dc2157c26d01d2053c0a882af05de0bd44c9872713f627240a7869d138e1a0c298496986760cac4b449fb866615bc37349698426259e2f586d0880b15e419d86410cf50abe13680e902aa053c45c81510af20cec1578227044208bc09a8987138a101433d86410da50abe13680e9115e05540a788b9059a15d40a283230f5a25544d582af0aca271a157c26d01d2053c0aa88b9028a22bc16683230f5a25544d5895f138a27ec801841f10b60ccc2b786e704da0b34074814f02a20ccc19d877113920f1436e86910be6263c09a816503f606e4157495f8af20cec2e5867e92ab10c403f48af829e1c1438189c5048a271a36dc5e90b1109b60a883330ade09b4373896884db053c0a8891d05e6055445685c30af21b54167826d12ce1b3c36d85ad115e089c110822f125a24dc4b28641182122be25f82930e02051420f88490d061aea36dc293097e1c040a88155115a05142bc833b0cfe2594117841f10921ae442d8151067615e433f89650daa053c2b785af12aa22bc36d86df0d1e14244af818506b6411436848af90b6212445786830db922be25f86d7115d28ae12586a708ad09b636a826d0d9d1ffe2f186d084db0b3c380814f02a224741798155115a170c0a2857906761a7449e80af050a1bbc33d8965045e27ec05fc0bf04d9124e3df87ff092528a60aa814f116a08bc4d14a27829e05444d280eb129d024e0a78151012528960aa814f116a10cc21389a30c7e266a470c14f02a2054c47080eb11d121164b380e9138d1dc6074850d1391170e0a7815102a623bc07488e28b671c0c14984bf0b661ae2122c5790676172433f420d80fa256c3874139815e0a143b881388127024c4d341a58ace15e4022841a831309fc123827f0bc61bbc12285a50d5a401c15085c30f561b2c15f81a50a720a8426285a5031a0624002801b002e08342c484af02b2114435f865d0b1e099a2e1c5a50bc61bbc13f90070f560afc12286ad098a1afc0d2818d03120014106833d02b215bc5a441a58b4a09fc37786ad200e131435f85e30f560afc12285c30f6a06942c4909b02b241ec1a383450af2105a3d5c27f0495091615b88f305ce091238ac3fb20d60d9c1c483d10e2a2ad2324c33b066605440aa884486230c4432487aa9447145c09042e98a2e0ba2510c2b50491287e29c84ae943b081431b4a19801e0f7250bc2a10d7d28561f283cc9423425c1568fc68d6b100c10486b494170e1421b83868f331e640e14a098bba1b4a500ca7d038927fe1e68435079d27de1ce90ba93e709244f7c29504950f261f383c893cf17a417045f5886a0d4422b85f508a927962368a0693bf17941e7436586860d924e0c2bf137709ec12549b1884a14ec1e649ad8b362a5a4bec5790ade0fd44bdc15502a201724bbc6ef213525be27c8b7c92db05540a98931006525ae0a78153002e438a4b0c389032217522fbc7d50bed255e0aa8153006124c600a857502aa15e40a983b3121200e2492c17d16e9242619b833b002606da480c85d0dd523fe1e881d300c523e619b83332151013e047808d009d23ce15b86cc91e30a7414a818c91cb098c83f404d8a2214e402648dd874643ba46dc24705b6092a46cc58b1fed235e1fe882c9187101c7d840bb852612fc06b80bb00f922f61a28347086e105a457c2930d6d15262a48142914322bc1259023060a050425188a0915f0c2c0628141114314fc22b40ff87ce03fa429c4c909820e120fac6b30d5a126c35f41f383ea07bc0ac41ed83da07cc0ac484187ae1992329c3870d4e194a41fc5a90b1120f61f581f700bd206e56b8828900f00f40f281ce8eff07943bf47f7899e132c1b247e18bda0c2418089f08e5f01142f687a10e5d1eee32686570f5308d433f47a18b2a28c41e68363099214ec288843703410ab629c82ac8f1307f40e6477f839e07340b881750eda0b6c181823302b11db60d681708ecf06b40b947638a8a05023aec7630fd91d5e221867c8eab133c35f474f8a3206823a5c4ad01991cce00d83868e5f01141e547198d5a1acc26286be8e2316ac83b470d8a76150422b470b89e6115a156c4c305591c2620183c085730a6c35f41e983d20ae40e740c586160314383c54502851bf620186b587821ccc03946af8bda29ea34fc23705ba0562349c46906ad067e0aa81530026067a343c14f02a20b04080419f833e00c2342c15102a640a233bc45d06b119760a88153014916de1c685b706de1f5440d463b8b2211d41b3906b08a611541d58539055918be22186768c5702e41b9874f0fad189e00882248beb13042ecc5410341175e2d086ef0d55171614085bf8d5e15ee363824a8aef13cc1e6457387ae0ef2015c00f00550ba617481208adb0a6c35f869f0679) (q (ReplayFast.packedGroup 6 0x10be584840588060814563437d8ace05540a78579139222ec281837d0806106c4dc42fd829e0cec19585f30376085c4c542d3866615bc37387ff048a053c4d0850302aa22d4169819b02a204140178b91172616cc2f485eb0d822e0c5bc89a705b217c42f98f8d08060df20cdc40505fa053c199856f09b2066c217814f0c7e27ec4dc44d9880a0bf4017814f02a204142b38579067619ec4da84d90daa1b442f4841a89b32e445c981550dd205443198821103a17e447f85fa880b0bf40a785670af20cec29a86d30cf617a420d89b485fb00bc0a78151020a15e419d832b05fa101429a86d30cf62e4c2f589cf0c62085c4c4440582aa053c26c8405161227ec45d8069131513662b78333029e10be37389cc85fb00bc0a78151020a1b540cd8b930da217a42178b82848b053c0a88105005e09145c989fb0da217a45c182fd085f100c58442fd8ace053c0a885790836245a122c151029e066c4fd892283371b543ff402f866615bc373802f0d9d01e60a28808805f0544017807901de053c076856f06661b9c4918501048a0554451819b123e10cc1178705028a12340a8814f02a6237c25a84bf12361a6c4904245805e01e40778151029e03b4199856f0a4e136c26c85291236245c2e68151005e01e407680ef029e0ccc2b78245059e1b9c491424580f200bc07780ed029e054429587270a52245c325890b05e2054c46f852712361a6c490829302aa228c0cd891f086608bc3828145115d066e017807901da03bc0a781510af20cec33d819b0a5614a4393863f122d066e017807901de03b417e819b029e05442bc833b0cfe27ec49182cf0a021c042d6815502a60514408855d0f7e21643c787590fb61b742178913072a0d2c2ad8921048a00e22adc14f02a6054446f85750ade0a4c34780d90caa2462217c2fd029e05442bc833b0cfe27ec49185ad02aa228c0a988df066e0ccc36c895f1242241c149869104561d0448680d902ae022413342fd829e054c0a888df097a12fc48986d91241066e03c814f005e03bc07681510af20cec33d89fb12460b3c380862902aa228c0a988df028a153c2138431122e244c2ad86430db21c9c485892105ea08841498bbc80f300bc0aa814f028a054419985790ade0cec4708079122222d4217819b144e0a4c316854f0866109c4d1899b0cf6156c32186e70c521c9c4bf809305fa088416c8bbc8c5b0b4c01788e10336289c25f8293085e053c0a880791222140c0a283330ade18b440888470d6e1b9c34180928c8b096403f462d805e053c03c852709b61364294899f133618b432285b3866615bc2d9462d866615bc2e6c5cd0ace15e420a84a5185d17362f485b38dce1b422adc579067618fc33d419b885e053c03c802f02a21bb40cd85b30a4e14ac4cf869b0e4d10be0a78079066615bc380855a8337053c03c8151005e23842ba8337096a12f44cf89970d361c9c35f86d91452053c4d186ed02aa22d419d832b0b5a17344b9828f00fe1cfc3d6878b106a066c21781770c5218b410c897e8db315e419d86d88ddb053c0aa88b50af20cec21984311346265c36cc5c70cfd16ce017814f02a201e4488850302aa22d40a285790676157412c85b3134619fc12285c712e6265c11589548b67053c03c8155116a08bc0a7815500fe22d22adc6e7134d14d62f186d280f301e4169c9fb0d9d09b62e3803880f3054401780eb0af20cec03c894d0dde19ea03cc079005e03ac0a883330ade14d4513826d005e238425f829302aa054407588a9086608bc38280790a5a0514199856f067616cc3e085b1124e1b9c04986d1125e0b4c2f590eb127114d60aa815101d622a4219822f0e0a14b4470814f028a0ccc2b781530d3a1a6c49d80cb129202bc1428b69096a1b9c5b786d9012509b628086e712a101e60aa8151005e03ac45488e1029e0c6c17f812b024e0bec17c8727126624ec202869d129a289c21980ba805f053c0a8826d1342271c551802f05fe0bec3938405147500be0a8826d1296053c4d085790676271c551867b13f600bc16c850d0c52054c47d8079154a12fc149855b02aa233c0a285350e4e14dc376886310ca204420f842704422a7c3218a3a8a6b15e419d867b02aa233c0a789a1028a101431f8a3b153e088429a84270f81271e0a9826d11f601e4552855b02a2252c0aa88cf029e26840a283330ade0abc4e3412f825e10cc11787c10646043c3d6877300f6049406a412f845e04ba157c22f05260b64157812f825e04b419187ad00f50abe16c850d086608bc25f82930f821574095825900f501e62ad826d02a623ec0a8894b02aa233c0a789a10aea0514199856f055e0a3c14289e31512091434e8aa30e4e10cc3738565005e2a6428684bd00f1156e136814f13420544199856f0e02271a157c26d1492291c1578155119e15d419b814506461eb42988a990d7e171c2ad8aa29493053c4d0815105fe0be4393869d1511291e0a8826d1296053c4d083330ade0b644e3c6e7005d14c63d68954855f0554467822b045e278c1228aa284db05540a7814502a2170c13680e9059a22e4157854d0aae12d425e84bf138626ac4e3852f0d361c9c298898f083e08ac117897512be27124c7c575029e0a3c2b289748a632194375452f829e054417782f513261a7439342af829e09b407481551172) (ReplayFast.packedGroup 6 0x180c110898710f2275c1698588809f053c26c807b01d20b342e1814502a2013c2a684b5097e12f44e185f113561a6c4c790690e4d013e0a784d900f603a42e1804f050a0a4c4c985f1022b1a74086ca09005d013e0aa814f09b201ec07488b9059a170c0a2870f083e41cc19187a30fe2188c42d8ffb0ee614c40868a41022a013c3e0810f01b1013e26c807b01d2053c4d582cd005e17bc2a5812f0cc617fc02786df0221013e0a784d900f603a416685c3005e17bc0a886110c1e04d44d781df043a0f7450c804e825f152c0a784d900f603a443c802f0bde159c2bc8629081226cc20d841d076a177c1bb86d10ab60f6c4d74115828a01ec1669073021a05540a784d901d2083445c410d82aa053c26c807b01d222e4166802f0bde05442168433030a17fc30784d3022101ee0a988fb055e17c425f8703022a04340aa88cf029e268426c814500f62a8c1178433025e04ac09380ba80f7053c4d0888d09b200bc0a88579067601ec17f82fb0e4e28ec320867d017b166c19e407b82a623ec15785f1097e1c0c08a80bd021a0554467802f0bde05140a8857906760b542d6867d00f6107c116885b00c6183c088850d0dc101ee0a988fb055e17c425f8703017a04340aa88cf029e268426c802f0bde05140a882270442283c51d807b0c2619040888a9b0e4e1434370842d0a6e428a16ac7030bde203c35d8aa71092184420f8227141d0abe08a80bd021a0554467815309b200bc2f78575066e05145248b010d7e16b43188aa30f6a09b208ac15311f60a4c2f882850b9a223401785750ad902f60a988fb111a00bc2ba80bd050a0a4c2e6856d0be102f6017856f0bba054c47d888d0aea02f4044808f1542121423f85910496115c06ac6a90b1102f60aa88cf01aa283c113810d02a623ec26c8145017a155c2a884bf043a17c43988a49064502f60aa88cf01aa283c113815311f604542a980bc822b054c47d810d216903560868155119e054c47d814f134213640178575066e0ccc03d81110e0214341168321045608bc4f18aa30f6a184c2f88a9b0d2212fc2168a7502ca099c044811510261da409481db01a908b603d81110a1a0554467814f134200bc2f785670af20abc5518613153610b4116895b0fe201f41ed806500ce0ed451d8a9f0c86106a116c155119e00bc03d8111055e2a8c3098a9b021a054c47d833706661dac11682d7011229d40fb8266855f1c040aa88cf02a623ec0a789a109b200bc2f78575066e051415784330be21afc2d682d194261e3441a407b821a054c47d802f0c22181c30d8aa31536142c03d876b022a02240478aa10ade15d423f8a2b0da501ee0aa88cf086608bc01785ef0ace15e44ad87f10c4601ec1ed866308060ed4314841b153d043626c802f063a0c7c16a82d1021a0b645078a75154e18445518155119e10cc0a988fb005e17bc2ba807f017a1eb425f88350be2199c2d68a168c6308bc21987288c5b05440aa88ad129613640178227045e24b430885fe8c2b10cc40a8a128bff053c0a8896501d227122fdc5db202917c626c85f11549044626c814f02a204422f9c33b065608640e545f1829e054442245cd89b2053c0a88a89132203ac49d45b3805e177436885a90ab7177430a45358b322a5a26cc14f02a204140178b970bba0cdc199833b06561a043698a2b171910be0aa814f136623540328a5087b3176c33485990c9d0ede2ed88d885a715e419d832b0c7a19f42cf8212848b08bc331419b845e10cc40b41378bbe00fc1f583cc805f15e42b7815102aa04dc0e98063029e04140178b91048a2de40eb8b7300b600fc81e84e10ace066c29a8151026e074c0aa814f020a00bc1228b7900b600fc5c1806307a20ef43f28f7f16120b4c46681bb00e1066e0a78151020a00bc09b81d302aa2e441228b7903ae2dcc02d8b090af215bc031803f207a2e0c270840307fa2e4c81a8b7e826f0b4c122814f02a204140178b9102aa0ccc19d813703f610bc1e8897b007e2e0c58483d716fa16540cd855b11aa0ff43a98b7e833700bc0a78151020a10bc1e8897b007e2e0c1db8b9107b20b4c0cd81550ab622ac26c88cc8ab70914199833b026e07ec017814f02a204142178b9107a225ec01f8b8307ae2df42ca80070ace15e429ac41b0bc6156c29a44d985e61362270c5790ade0d1c1a183f4885f10bc2f485b2885f09140a78151020a00bc5bc8b83085e13845c9455b8c8e1622270c5e30b65136616687b1022504de169802f029e0544082824516f2066c0aa8063117e230445283d105e614b428182cd02261d943b78801026e13842028b9305fb1bbc29a42d3805e053c0a88105048a066c17e82d286fb0f444bd42fd87a22de40aa815106660cec03181d303f601740018b0900ca07043ca8f9302aa054c018819105f90b4e0a78151020a00bc5c8824516f2066c0aa85790ade0b4c0e981d716e6018c02d803f16122e0c81e806500ce05c41de81910fca3e4c17ec19f12490b4e017814f02a204141228b7903360b4c0a78151020a00bc5c8824516f20cec199837d03f6067c5ba8b09151a1e4c40e82fd0bfd0df60aa8151007e016a17ec5e913f90b4e5848059170509162b783330dce259a0cdc56f06661b9c12282d3059a066c0a78151020a00bc5c887ff17261b442f485eb17062de417e837d0be2)))) (q (q (ReplayFast.packedGroup 6 0x49c088892a824f04a40a888e1052612fc2f7833706661844049822912720594133808901b104460aa81511152089c03f410d809e136406980eb02a204544938155115201dc47082930e0600bc0a7842d084e10c44a189451282184c2e5892b0222089c39382ff0219045601784d9009e01dc4708293097e1c0c075815102aa22a40a288e10a5a04a408a842d1286183c0498613125e08ac2f7810d0dbe049c42a81db01ad04a60a8850109fe024c3078942822b08ac03dc07b11f904360aa8151115217bc0a28553085a250c309860f125e024c20f885b0dbd034e086814f01a625cc0aa88b500ee013c26c802f022a10b421989991346180430786d0822b23840a78155116a08ac0a889110a0621dc25f87030bde051432288370aba14a44cd80d5134602f408840d58b62284a069c14f10ee055445a802f0af20cec0698a29044225fc08680d50c8219f2069c10d009e053c0a889110a0621dc0aa88b500ee136447084bf0e0600bc2f7814501a604542d680d50c2a268a08ac14f02aa22d40a28579067604544d1867d144a123208ac14508661232069c14f10ee13640278077005e0cdc19d85290a4e266c4cf80d30d4e1a8c2ee86d1212206dc48480bb031d04462bc833b0c7e19f2069c14f0a9e21dc2f785ad01a6199c4d180d58b720cf2069c5ad11c20a4c25f882f20ba1ae203bc04f09b200bc2f78575066e05540a7807701d603b445a89a501a61afc3da85ad134628a408840d3809e136403b80eb029e03b44b984d9009e01dc076814f01d6055445a822b134a00bc2f78575066e1afc069807f029e055445a83370aea1afc06985ad02a623a4115828f0ade1cfc3d681db0fb620d425c8667133a268c2e38997097a0e5446580d881a710cc21889a30b8e265a03bc04f09b200bc2f78575066e05540a880d50d7e01dc08a88e11152034c0948433086225342e38940825305540a888a9124e08ac094807c81a705540a888a9124e08ac147814f12220cdc2ba86bf0b5a17bc0a28333024a04ac096894d0e0a284c3188835106e1dcc44480d3033a02240ab824f04ce24e2096c15502a609b2094c15502a222a4493822b066e15d435f85ad02a61eb441a866704da253208ac3370aea013c35f85ad09b205540a7815102a603bc483811504da247a08ac14f02a2136402780ef02aa228c115802f0bde044203bc4d9009e035419b85750d7e16b401785ef00ee04a40aa8151115204544a64129866e15d402786bf0b5a136401785ef02aa053c0a880ef1146247c08ac22f022310cc16840d5829e054451380ef124101de2ba833702a201dc3da894e80ef013c26c8575066e053c0a880ef0f6a2482027c4d90aea0cdc0aa8151009e252c4568077045608bc49485ff01aa1ed42f840d5805e013c03b84d902a2252c0aa88ad045e17fc113892d0c1a180c190814f123a054c4718871097e044406b80af016224f406a89628223013c03b862d022205440aa88ad044e24b401784d9129608bc2ff861312b2142418f85ef08ca1d4203dc125025a226c06b4077805e0544027887100f601dc0a7891d02aa22b4032893700ce257408680bb8ace15e419d832b0c960c4410b841b0ab617740d283cc80ef05440aa804f115a01dc03e873b10ba1eb44a5814f123a0bcc0a988e309b204542f880bb015e02c4094893d12c61bac3538726822b01ec0a8804f1296053c48e82f310e200bc0a2811502720c8c165892d0c0e185c097810c82730544027894b10e21364017814f0e0a1bfc2ff87270bba182c097c6990b1104560a98151009e238c1428115127901ee03b8151009e252c26c814f123a0bcc0aa88ad00f6152c0978727027201f4480873a82730544027814f123a05544568065126e1364097872700f6152c4a58111059e1c04179815311c621c40178575066e051419d832b0dd6219420f828f050a0a4c494893d0be2060c35f83b7043104be0a8814f09b2044403d8509030a013c48e8155115a21c409c895d025e019449b864b0b6625a2097c04f02a2044403d814f0a96252c167870100ee2474179815311c605544568145025d04e60a8804f022201ec0a7854b12960b3c3808077123a0bcc0a988e302aa22b40a28067025f04e449e869d0be20a4c106407b82220544027894b059e1c040a7891d05e6054c47184d9005e17bc0a286df109e216c42e841f050a0a4c49e85f10d3a1c9c29b86ea80ef0544027894b029e2474179815311c6055445684d9005e17bc2ba81450ab2154c2168433030a17fc309860f022224bc36f885b083e0a3c1428293125224f42f885c90571013e26c802f0bde05540a7807b0b8603a445c812f045a013c18c82f10a5e17c425f821d02221dc41e2885510ae216c0ed895b01b2191406b808b084e1d1403b421d89b201ec2e180e9025e08b4027852f0be212fc0a7815105ea1c9c178898705de264c155815511720b3401785ef0ace05142bc821d0bfe10cc15781350c36185c4d7850b048a20d43d687f3102201f41ed8401076a26cc325841a848b05540a788b9086621e419d832b0cce09142d8862912ea0b4e0c186a52082084a157c43303ba1e343d2421d82aa054410e422d82aa053c26c807b01d200bc0a887050e0217fc4e4821d8c1e1844031412f82aa053c26c807b01d222e411785ff005e054411381350c1a) (ReplayFast.packedGroup 6 0xc2318c6811ca118b62c88e848bfb00cc0188389032224fa293c5270bf9186e23b83ab06c1185e22385648c2b3d342c58f508c231a0473b460f8d023d02306c6ef05a5181e3408de48c0b1a0474046038586073a300c6811a1117fe3408d688beb137453b45f18d02363a2ecc6811cc117463408e6a824f049c01a45cd891e212a2adc55b006117261298530812718dc04990e68b8715fc2be86ef0f7516e624783728b671a0478c45b188ba0e340068357219215de24783708adb1bbc20e4569999a1a046624565993e1a0464b455d994e1a04657455b81ca134401a4559898211f22abc55f0ad212ba290c05b00be1484090455382b241ec2ba84ae8aa30a04066454f87ae2d422a6c23b0482017a2a5c57f0576092c18481d08a930b8c0fd453183ae3e0a297c15102aa016a296c10b01e914ae26084848a4f20343bb450984ce0b0c4f744098afa1022281c28121411406184801c89ff1bbc7e044fd87ee01da26cc4ab083503ee07d84ce85a30f8416844d38602134a24ac57d0929134e1818710899f0b7c0904495892a214c22944bd879e27fc2ec44b98abe158424244b58ad615c4242448d8dde1b2a241c57f0afa193430586ca827b14fc09e44818afe15f4336864c85330a64072441f88a6107c22b4465861e050a213c15302a2028a20fc51109090b7616e806288171c3420b41f983f207c40ac44098dde1ab2200c4dd077d0b2637782c887bb170435843db84fe091a1e4c20321cd0f161018cb687530b0c4eb43998a2214641e6437b871a0dc21b6c03f08160f841e5435b8932114a19ac2c304910c862c08fcc863b074c3c4420d89e608342fa83ce863714440d043199566115a18bc01507460e12189c16f1522115a188c4dd1f090bee160824885e712b400c838485df120c2b4848085af22741ab42d5832e0e3404842d38afe15f432685bd0d590b2609b803f0afe0b241e642d187d20682167c03f09e6083409b82c987d2279a157c6710b2d078e08581d300c107360f1820b03990aae1018f98829b053431841f58b4e07d2153c03b06690a4e2d18652850b1e841e541118b320442023c435008d09b61f289b0849f177c50a42458bc625da116c3a913c908ae01f83c8845300fc41e421d8bb60db20f4c5eb03d108362f4857683bb110c1cc41db802a1cb20d2c50d078901ee2c9807a833b132c50b419b8b3a23720c2c5931fe9060e1898548827301043434135899e1592097c2a706f504b61a187f6825317b44f841278546039208ac345209d044633485d0821b0e343e540fd91e2091a023c56b0ae210dc02340ed880e08243ef40d58006036c33080fd018d034e1048fb30c72024e412878081130a04123407d8462084203dc1f702e101e611983090306084203bc5a70e65013e2d486b0805f00bc02785dd0da1013e0a7815109b201e4393804f00f603bc076802f00ee149c48d86a302aa21ac2ee855b0b12185c0314077829e054426c80790e4e01dc027807b01da054c07788df097e05544518703005e17bc0a28089062e0bbc487809300fa248c36f8859102210b42198915123e1804368407d805e01dc38184d9009e01ec07680ef029e054c0a888df097e022418b80790e4e0bbc48782f11216024c06987a705560c6c0aa88a310d617bc0a2833b065601f4402862303ba04d43088617123e066c06a862905a6241a049c14f02a221ac28084ff12462454352855a8113053c0a884d900ee013c03d80ed02a603bc46f8293097e0554451886b0e0600bc2f78575028a15e40448093026a0b2c069850109fe13f449189151232183c48f86310b5a16bc489835b0ab6169c1d940d390b617bc0a7814502a2157436f807d1245024e0a88155029e228c0a280930aba10b421989150c26247a049c14f02a2034a044c07709b2013c03d80ed029e054c0a880ef11be0a4c0aa88a30e0600bc0a28093026a0224069c50109fe248c30d8914811313640a8814f009e01ec077814500ee1c0c07681551146054c46f8293012604d425f886b005e17bc19b833b0112248c03e88050c46181c3088617123e08bc30a80d50f8216b448382c9121a05942c480bb8b5206da049c2cb044e107a044c07709b2013c03d80ed029e054c0a880ef11be0a4c25f815511461c0c01785ef028a0b3c36f841f10b208bc1138811123e04d42168613122901e603b84d9009e01ec076814f02a6054407788df052612fc0aa88a30e0600bc2f781450a560bd403c89230a020b3c36f885910b6204420f842d0866089c48a891f0c2604d203cc07b05ea013c295807709b203b40a7815302a203bc46f829302aa228c381802f028a01e427f89150c1e186c48f8135045e0b2c8344079805e1364027807b01da03bc03e82f50a5601dc0a7815302a2237c25f870300f101f60a88155029e228c2168433122a183c48f407b805e1364027807b0a02024c06980eb02a213fc4a1860509fa251c0aa88a9021a2534436807711c217bc03e806500ce24cc4a280bb0da501f60aa8151115210cc1178293097e15d42b7807d0e7e1eb40ed883501b2284c04485af090a0d6c4a0407b82aa054402784d901a603ac454810d129a10cc117852d00ee238414984bf0e06051403d410d82a2013c26c80d301d614b403b88e1097e1c0c017814502520454493810d0aba204412c875910b2)) (q (ReplayFast.packedGroup 6 0xd2c0e985670af20cac4cd85fd002a24c403e8417043a26964d28c29163a10145f449a5866e053c199833b0656054c4d18bfd206e2c545ab840304122a1c47a80b11301268e4cf8b2d1622268610183fb158d267e1fe8405158e08045ef499d83a62eac5f6800f0bfa004c5e78667164117f60aa81530bf9266e0aa8153002217f24ccc47708f206823a5c0190e95241e2c78906826b04b409a839b142e42022eac1b10ba9265e28c847e847316540d482390071264e2c781ab0471131e26380e4932316a413f818c931f1b9c272851b08a9262e26584529313101c31c418d831a08cc0c744c7898e13342294949899a25224c3c4c5142d25fe25983b292ef329465683fb194525d62c790c292e7130428d81a092d3004406341418b36175207cc0f90281259e2ca817083c307844b2c1a902e108e611c817092c72fc43408c00820b00fc7e640c58486115c22a80a1018a04124afc3490c4d25760078959871a1f422efc20302f9140614a85df0a0240024aac27104ba091a4a8c2a90491253e2ce8588929b16341d285d29297144429e81a0810f021c0d983af0071252604f80e4921f083c48749478a561152493c4a108ad0e661cc8926928b096c1388246928712b42d3894185021aca49ec4a912770a041ff49398c2630423d7c27f0b521aca311c6230f5d24de64f8d8f024a3792499c92f1d4e3abc22f8d28925f24bc7d08d2e925f11a422e8eca925b121c3d2492b82020c2c125451d8a3a0482494c309046a0562480c58b12010a6e2eb901d200e0a6c2c686be924f130425e448d8bc61232492c511098214e40d042ada0d60d9c1568454924714ec0d0474fa0d60d8c260874e92430f9c1b1491f9dc20824749491b84020814764485588b6215248cc68119ed23960d888e49147048c03947058b1e3c1a0a6c70502991b6e01e88a28d830d1c36d46b78d6e1b02106c5e90419180e1a490408743169c1d045df8bd6180a088c58b0221073601e81cc84db177c136469180861a421b6c5e506d90c5e2ce831685e7169c1794915801a3f5a3c4c7890211244e08b8100922301cc26a82a902460422487c20b02b120be41786cc921b001c8204845871221123bfc03d0efd241e0d88172917f22fc46649018cd2173a468d06f11a20dba2fac3fb0be923fe3408dae914717ac45148cd9f523e4c1b788cd02f91a462f4869091fb1a0478348fb871a065c01248e98322174a471c269115d1e9e26e83fb0f4d19363bc87850c9923860d8807a91bf04944de48dd880617d246cc9d90e25235626e83c0919f19a42e948cd8322419a465c20119d1230611e81b6917f196431b471f8e3e3eca45dc71f15610cfe092833e902f049407b45278b4e205a0afc52702bd22e63408ef88c9b065c32648b58406215a44dc7cd0fda226a457c125115b22b438d450f824a143c38d48ad8e9a02e2454c6811aed226e1eb889a914b23c400e48a38efe0794297489d8bd63a5a44dca2f06a92236201884e91133f647c748799e7a162c79d48779e86162c7a2487187ae3f0a436c6811b4121ae0cb8836830f065c0c348638afa12b4358485b824a100c3f8485984021d1242bc1d7038121562348d3e909f08143a248499e16162c783484799ea162c678483587ae20d2422c3d10f9520f610281c4906f1c7c85e4835a16229b451787ca905f145427d475d877e1d7407b48218402439a40dc6811c79205e2558413070d20562bf86ef09061b2c209840d0dc6068218ec31d173d204e3408e2090231a04703480f8d02338a406c71f21cd0bae17586cc90131a0463447f184121fc2402c4030cc920061028fbe8fe3206c837450f8ebe03da1d0c49b07420e12248c3090421122e3408d5288cf137452d438f871a13741eb87f0803f003400f42219c2a164471e410f824a0ff4543861f077a1244245838f0fca1f8c7bf806f00e6088403f895b100a135c233810f0dae143a3ffc6051cf118be33c862f048208fc01a47f787ae1fce006846915e51fc61df8fc50aed190e34086428fbb0ff453b46418d0219023edc6811ebd1f063408e2a8f7f1a0471c47b58d660ae435547b18afe04f23d3c9d10b711e961fe8fc88f47196c049462d8c5a399a3d0c487103d1e36092878b84122602329c6530b1a16447ba413d827a408c3c4c1830da51d963b285930b163a323bbcd8f0b1e373a3b8cdd10b16373a3b7ced50b163b423b5c38d0aed1da678585931cc11d96747858f1ee91d667af858b1ec51d4639183fd15091d063f690648e031d042c987008e83375c2c88de08e7f3a3c2c88e6a8e673a242c78f6a8e63002c325472d87ee1f72394cefb0b1a3b72393ce390b1638f2386cf6b0b163dba380c5951c211bfe6f285951c291bb622e86ec8cff08ec33f46458c8a3a3231ac65b0c691bb622d8d468dc340841b746d987ee170a36ace010b16380a360cd53001639aa35dc40704121d12315c3f70c551ae6007800d1a351ade007800d1a491aa60068ade8d3b101c102869b824a280234cc1251b111a4627c83ce821b0e343eb87cd06de052c086463d8b72049431e468f83ae199e7eb879b1519198e203882c8cab075c54646539e6a162c798464d82be0c74873464b84a63e0a323c2690c5519162ca8f308c8736ec2c68dce8c83354c2c68d728c7f2bcc0a5882c8c7b407c03746338322) (q (ReplayFast.packedGroup 6 0x53c0a9803900620e24008837116be02cc05a88e680b30df405d817b085e0cac03e85670af2105c065805903a615bc03384d50f8a0aa407484fb0bc60192074c14f02a20402033c1d3029e054401782a903861e6c0818a6d1612178c2008b2500cb0d242d0861880b3074c0aa814f02a201641fe8bcb151a08043cd8a6d00ca22cc453837d077e1354075810316fd019610083fd029e05440a987c300ce242c333808b0d0a2d1202cc1d301d201941be8f8d158e0ef402c82cd05e208040ff87e517963ea40a781530f860dbc57c8155029e05140a98389086201fc01c87ad02ca0c8c145898c80cb053c0a8893500ca245a074c1d302aa053c0a888c5116e22ac100837d029e05447c682a901d204045ba40cb82f6159c2bc8417065601f419b8155029e0544199833b02a62fb481b8be9162a0ff433b88b7113e01741e8861f150e0ef41c4848701621f945ab8f93019609a40bf8793832200e233bc14f02a61f0c1fe815502a2054c02e83d10c3e2a1c1de83890fca3e4c0198039002206445ab80b302fd10be05d81f702f60cec195821303a605540a8897d00ba0d0c1e88009085e0cec19582130ace15e420a8bed00222692217c42f185230dc4cf8b2c885f159c2bc8415085e10144d18b1c885f053c0a98c1f179e2c84203820911ea260455780af1f9a2d7a0bdc67702aa054c0bd883b12f905ee21780bb03a61e4c0c8816702ca1e441238bfd17be2cb41348a8d040205ec3ca47938006255a3c8c345206919de05d8609868a17b22fec5db212117b62ee85a7212110be0e9842f002a2c5458885bb840607043ca8f9302aa054c31985de885f0cec195862904260d1405d81d30aea159c2bc856f0836169c34286770bda00bc21782a9058a182413485bb0c3215fc2ee86c512fa1ab409a847f20d516ee05d815502a6000c2dd82468bdb159c0a781510ade17f427d89710202000c2f646778b4e129400a83868c9717748484619817642442c4859512f918260d3860903021e047d381bd17da2fcc26e8b788c132f3c5ea84dd16e917f62b3856f218d17b605d815502a616ee0b28030834f0cdc199833b065616ea05dc333067607ec0d380bb005516ee1028209206d02ee0aa815100ba0d0c2ee85910b12000c86e83370676054c1d680bb006100ae0d3833b066607ec2ba833702aa05442bc81530056017400180070bba16242dd803300620ecc2d581b6885f05540a78791085d16ee19d8333034e05540a8805d000e07ec2ee802b08410a4e1fd8403163907760a980330b7600c203bc891038100ae0d3815502a2017419d833303ba074c19b81510656054c0018077052617b4601802b014a192c59f402b82aa054c22c802b006517b60e981dd000601dc52782928a673e9c4a881c2805705540a983890c6600aa149cbbb02a2054c29980a5166e11a4149453388b20a4e0aa81530e461f34299803280ef0cec199800303f6162c0ee85750ace0cdc0aa81510af215bc0a9800f001a2cdc0198031014a0ecc0db847b094a01dc0c4841a83bb069c19d833303f6074c2ba81550ade054c5d08c0b17ca25ec001800700762df42ee845b005e0aa40e187931f12077426e8c0f08aa1214213824d14be00c20eecbe503a6070c3cd8a6d0ec22c640a7833b0656054c40b83c116b60fdc20183fd12d6031c60c8c0700fa168c1c1829303ba162222dc5dd1742116c2c58a4f09aa302c5d08575066e05540a885790676054c0058b41006600c421380a5076606440db824d009a057403b877907ee27a222dc575066e05542bc833b02a600cc01885bb0bda06da0d3c1e506760ccc0fd83f303a60f4430486190aea05542bc815308b6004c0198031034e17b608a83b288b7302c5f2845b000a24c400a8b19180e0edc4cf445b866e055419d8153006600c41c481b70746301c30f8b1883cb01440f282c3005d07960e983d103ca003c0aa815315be00041c48f89143600e20f2c1e500a217f42f683470cee16220f2c34b0ade01440f285fd008a2c342ba8567029e0c840b58b53174a2eec27984f9176212bc23d8b73091e116c46f46778cee0d2c02881e5066e0cec2cd8931036e255a33bc0510bfa0d1c02288228bfb01441a585a58af215bc0f583f489c3169c2c440518696074c1e8832b00a216940fb897d09c217a42fe807d135e0f0c33b834b09e625f233bc34b12fa15d42b3800912da004400a84af134e26743488676933b0cdc199833b06562cfc006899c8cef0cdc0a7833306760cac33b800d16062ce45998b35168a080424781251309269e5f98b47001a269a4d7c34b03ee25f41e78567066615e42b78009002a1074373848c934f19dc5ea8667164919de39187170f9a3e9c33b833706660cec1958b03151a2ce24cec33706660cec1958bf3167e1174579496d8aea05442b781530ca311ec052461397aa2fcc4448c428bfb067c2d2c5a507a20ccc19d81fb07d626722d2c34b03a60f442b385790ade0ed41fa81f703d6182430c861312da04542fe8b9d174a269c586841707fa2b1c0fe85a50ca117f641f80050bf926ae26a82a9005d266e5b58b57080a2c124b6c56f0af20d2c1da83f50c26186430481eb03ee0f442b3832b133601f44b68417068a40624b6c34b0aea15e410e86510b460ecc4b6499b876a074c4cd89a7973a2edc2028b0c9337) (ReplayFast.packedGroup 6 0x10ac2ca856f0d0a15d423f906b017600ac0808b1d164a2c84596848f0e2902ee1ce8050812b01442ca83430b42405c2c485e5017501a60aa815300722424019405180a225ac0344091868e1082047c3d1062101462bc857502aa15bc1bc815300d20514001803303ca01441fa85dd03ba0ecc1c4808f0bda01a41bc83d10122003c56f409180d20de41e886a9166d023e2bc857502aa15bc1bc815300d20514001803303ca01441fa85dd03ba0ecc018819107120f440a88685084e02941268459116e02445d58353094a0c4c3e4406986f215d40aa85790ade054c03484d501e20fd404a808f00a214bc0ff8003181e115c2ee803303ba12941d940f180d2135401782c317ca01a426a802f05520de4015814f02a200fc1f585e90c920f3c1fb909916fa067c5e28b1904021a6a047c5750ace053c2bc82a6811b0fdc4184069811e01a460780f109ea0232078c08f06f20f447c28c0a811f01a4607837902aa054458c808f16fa13d404a9062811f039c0348c0f06920de41e8802b0aea0cdc0aa81510af215bc19d8153024a03c45a0808f014a302c1fa80950a5e000c01e8be5077e1d742ee87e505523dfc01784510d0a116c0dd80330062077403981b709fa0eca078c155029e054419d832b02a6002c5d08fed033e2f941088bc50402242c04588e6811f00fc86c803f00d2303c2b385790bd213cc167856d079d023645982a909e600ba034c37900d2023c0468095005605540a8906312622df204ac5a500b1023e2b78069088e159c0a7815112fa13ea046c447011e111c4b64069829e05441a3803f00d200bc1548b19020622cc0468008811f05440a7891d02a623bc2ba856f168211f404789be80d301a458c808d007e14bc1bc834721550236223857502aa05442b78153011a3fb45d0800b0ca22d02046c03f0a5e074c1bc83eb088e00ac3e185750ace053c19d832b02a62f94324819f002a2f141088c07095e080424780b5130a02bc47b4069807e05540a880691fda2f9429781d31632199c0cf8bc480d32c644b7802b1fae1e6c1bc83eb17420f0c22380f1024a143c15480690d5e074c7c1824d084e15d40a7856f02a62d0423e808d012a23b2034cba1182a05540a7833306762f940fd81d7038225e403488b086f305540a88379085d25f601d909881e300ac38d875f01e125ee44482030e260aa47e7457b8f5e09fc2bd496b807e05124abc2a91fc503c609280f11356237a217c42f007a25ea4a9c6bf0d55254626a850e9263049458c491784fe1c4248ac2051fc510be0aa8151085d240e2ed901891bf04947f7469596f2080c5c9463396f22ac45844145926225ea015c7c300562dba028c0070a5d00ae3e1833702aa0544199802b00a200f47f6805d0a5e099c0f2890316b5014601587c3049a05540a8815300a2000c01f805900c60f440a280a508b21a045b183bb16b61a145a986330d2905160aa81510f8600ac028803f00b2018c1e88007066e0ccc2bc856f04ce2ccc81e87f316b60fcc373901d0f862da45af8b0516ae159c2bc833b06562dac0a2841b0cf6085c201820512a501463e1815502a2014429788df16b51e66154879892070eec4a847358e6a01c227ac14f02a213d2053c3fd0fa100ae48180a700560f443e18b5b02aa0544213803f00c62ccc48b81d316a628d448a877880570f443e18b5b02aa05445af83d716d2018c0c281eb0055029e21380a70f86240c5ad8b33001a0d643e687c31666240c2dd8b5a92a31a045b140a78f86240c5ad815102a6116423480a7166524c60f2852e922f05540a88fed00a1240e3e184271666245c129890316a5245e3e184271666240c5a9800b0f8605440aa8f8303a614bc031803d07e62d5c2988b68920705440aa842b0b2a05d47f6805889eb13d4021810291bf10ac02c48c582aa054421548b78aea15bc82148b38f862df458c850f16b51eae16187aa83bb05540ee48ab82aa054c1d680328c9b3f5c32648a78f8615d42b3856f095e114435189e6913f0b0c12547878f0e0602448c40311a9069e2cc8ffe8197069c06547c3829e054c14089688f5b1f943f68f930cef1c9430ccab11fb63f822ddc00d0e4502ce0598fe08b3f003c0b0405182aa0544297805100b910be02c8062877705440a9847501490df61fe881f1f8a0eea191c3e505190a2e2cf8a9683ff2df426e8c0a82f70e6c503416783220e2401240bb80b205540a8805b000e407202cc0bb033e01620b2c5a9204d05164cd8b5e80cf30bc3408c3a80b3016400180bb02a6055401881670d0a001c80e806681d30f443e2406780b205ec0e98066819708045fe40678006019c0a7815301d203240658487179e2efc5ef8bcb103e069c48140e98ace15e420a800300ce0404074814502ca08041028bde82cb000c0aa815303821e547d4836f071200ca0a2c33b0656084c0a88153185210645a2893511ea022c40041018202307c1498c2882030ff42038c3681d30cec19582130ace15e420a814f02a2054c5f68bfd17d22d5c59e83fd034e24d447a8981011602c441640cb829e054c06380c904d2121c05a8bfd01da2fa205aca8d01673e54558406796222cb42dd8b1480cb2cb458a82ab1621016602c8b2101962f3c10081d30382016459080cb179e08040bd8c1f065601f43ca8fa91f262ac40be819102aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6c181815888bf19a4842424f884a164412781890645116e2f281e587ce0792221c5990b16233a217c43702c9109e2068164882b13a41e6440b801e2e521e1c8551dba117c69c43bb8dda3b8a1dcce3d03ae381a1d1c4750055031627b90a1018a25c21ccc53b0a2211b40b28189156d02e60c087830171087648088bd0439032606d80c88243148c1768120870310d41bcc3a506c50dde2a08363086a0caa1afc3490679095600a834512ea06c412a835283bb16341b183ef03b90d4e1d1801500690cee1008a00805700ac22943399f7605f219bc43708860912156c36d09d205920a9c24b048e134c16d815882a3396c2c58e5d0afe15f454b8e5302a20f5c0a98e56805700ac156433380562292196c02b121d0cae015874e863700ac4cc4313805625ca168c02b12510b3e0158398854f00ac25e429380561402148c02b12950a2e0158924850b00ac3bf426b80562052106c02b0419085e01582d083f300ac0fc4213805628420f6c02b03d907ce01581f283ff00ac31d41ef80561a7a0f3c02b0e5d07960158284803b00ac00e41dd80560ce20e3c02b06590686015826a831300ac1484165805606820acc02b02b105460a88e550bb2053c72c415189aa396c0a98e57077e17643f28e591f52323c27b88a1103e0ff46ea893d090e05446c0857b1cbe049435a8e4082ab3f0412441539cc21a042798e5882a30ee43f28f931f5215fc2be8373090e175c3779007031216f4327826915fa39020a7c4a508ae129400a8139805615f41c3853b1416114c24a831a826b0a0412540cb83de08fc4b340598056169c288847d094a282c491838680a300ac1ce84a707020e142be80cb20d61cac1a8843508da248a015c05102a20554215802b0076016c09c80588203169c35540cb8afa0ddc1b140698b224312033c71702de1faa032c59120d5013e1fe83bc805f167419e402b80a215d419b8333009e0eec01585a7094a115c017826704921b2436389ad12a500be2ba80510686129414d84570b4e053c2b385790b2a162436186ab026a106c1bf402b809e053c02883bb00ce159c19b83330af200ac2bf85eb0bc6016420a806504ce00bc0b886c90322092c134827f0c3a0402032c567009e053c2bc802b0bc610542f58067048e0f6c13481011fae1e1403280cb030100be0278455005600bc362814f0bd601642bf858302ea090c3568975033900ae027814f00a20eec0338343066e0ccc2bc856f067626b40a981650cfa01a401784570586121c02c802b04ce165441f858902e2040435181911fae1c8c36587850fda1b9c0be862101960f445908b2d20ca2c72034c051135a013c1dd83430aea0cdc19980690d7e071c2c486ab0b2a1b1c84641c780a2013c1dd8067029e01a42bd87230fda3f5c3c289ad0aea0cdc35f85bf04d213540a9816506661a940e382c30be60cd428481e71f81071e080818101962c8459682930781040619d832b042604045884069809e053c02883bb066e0ccc24384510056099c1b28a3107120f4426a80670e461fb44258068805701444d6804f02a605940a7806700560cec195824707b60cd413482131fae1e1403288af0c6604020b2c051068615e480e85910b85054e0a785790815053e2b3857909e617a4385845502ca12940a7841d078d053e028835f07ca229c360404f80a205540a8842b009e2e2401580670ace15bc27d8b8302ca2e4c0a78b7f091e417a0a7c04f0ace15bc27d8165005e0b0c5bc82a900ce3f8c0fe8695122e2dd2027c0670f8615d42b3856f02a6053c27d802f02ca0aa41618bf3009e184a0a7c153076a053a0a9c153118a01420cfc0030065054e2b3856f09f6054c0b2c05106860ccc2b7901d091a16443734153805e0b0c15480670f8615d42b3815317da30dc4448bcf009f09fc02784af0e2207f47f1415389ba054c1fb806714ed054e01782c302a5013e13f80510aea0cdc02787af0d8a0a2c35f4153805600bc154806709ba143c3e1833706660cec1958217162a2cb44448b1104fe1c442a98293163a123c56a414f80a205540a8842b185d05162d09058812b07f444c4069877e307a033c067007a01a402883431045019e034827f00ce01440a88155085610bc1f986490006054c04a83bb0cba22dc019409580ce23e2034c067066e0ccc034908d05860252034c095007a14bc033805102a20554215842f0ace15bc0a983bb0d0e13ec01781c7014a22dc4d68068812b019c028815102aa10ac21783f30c92000c0338051066e055419d8153006222ac0db406780a205440aa842b085e0f440a98fed00b214bc0018067164220ec0198b1d071240241fd80951659019e028815102aa10ac7f680590a5e000c831806700a205540a88fed0856159c2bc833b0656025420d821702ca04060158337029e0ccc19d832b179e2dd481b8bdf080603c609282051301019e0288067077605540a88fed085601642979063000600ac2b3814f0af20cec195815302ee084404a841b019603c4080898111ea24d4092808b166903c602885a7094a0e741c240bb88060ef2033c09500a205440aa842b1fda165402c90630ace15bc27d802f0d0a15d423f906b01760e24154842f07a203c40a2836f0fa605bc1de8066828b01440a88155085610bc1e88be9183e30a458e82051fa503c6028815102aa) (ReplayFast.packedGroup 6 0x15a247cc6811e450c3e0eb830e91ef100c18748f19f56276a45ac3c91f2a22d2417c57f105d23be15484d505f923b60928982905f149c377882f05f9239e3408f3691a31a0477148cf8b26163c7988f3720de3cd242ac8cf10aa3282467c91f0402081475644e389c60592402c209100923162d383db80360f6c13f847c8523132414841ef83de09221cbc047072d08762c2821c85370d0c14d42ed89ee0bb22bac5a10ae9171620185c48adf0e742b742ad89de0ab245bc2bd12551c163828e60897b165425e41c9868e07223d7c5370f5d16f62c685bc819300440644051802a01420a2c3470289144e2d18b4a8733144c1cc43a1802a0e820e6c5e703991ede35885430d5912f686e83f303ee01ec25e9048846f08dc585455584020ff40be901b07790bc60ac81ed0356259a144c3470aa9094600781d70ef21e6c5cf816303860704144821f04a20bc43db428b8ac60a2a459c6b30d5a155c2b185450cf713140b24241848219ea458c303042122ae2a085430cad229e21c8656914b1bbc38c48559996080c658449b801e199a197c49b02c9027604e8a23065e3df2427c1c708ad202e0cb8c628ea7144c29c81648db71fb439287e31f12075c5214665850204d425484378d8e10da280c3db04fe16a423e4437848e115c22985bf0d66166c0ce4425913e0a4e14983348583010416089eb0a02073a1cdc345050204d42d3839b0b1109ce139815886af1c8c42587cd06ad0d9e2f484f3078d0d962018afb0e1109b62c883e5084a09b40f34229887e24e20f3c36706c610dc18d4027902a31ac4278d930b2a1d4c6ca81e71b2e22246cd8027000600f401d8d911af21b6c332838906c608a41b2466587fa36743328d9f20120dbc3e787d310163e9c0b78a8b03860f0446a82a909aa36642f18f87131e1b4236dd0dd07e606140fb807b074e0eac4bf802d00c60b94050c0a10a39009e4278d93102a002436d8d9d21ba009c03d46db909e364c444859510aa1b6c6c8488987262dc41d68975120e06c402b803910db0a7c4a448559b362054635884f1b26079c6cb87531b2a0ff43328d9f1033165480e4665840a414c32d830f08b72064545866483cf31ac4278d930ea636542ca803f049e0f9c490845b1b3a0e4c0f383891b3e366c6c882050c49214e0e989748ea720542ca8abd0ea60e7400a8009045342ac0258a790eda252401941c9807e01ec0e48228909f368441d8cf90d0236644e086131f0e25146cb8159035201ec3fb8d9c9077098c124824706021cac4a2883182b207b40d4816c902b0d244368d988d731ae45728e428ff70b0409447eb8f9a1dec3e38f930fc305fc2d5d0cf0b3d062e00d85ab03151f0e08b90628e0f3e547de451f880e42f41048781104a18da0cfc0db033d0fe61a485fa861f081455c8b8120dd0bb602082c707f20424187870680cb0d84032851f16920bb481943c39c86392c1c68e4487770f0c1dd8f008f5f0bfc37545638ac615c4257479d8d8e1c621efc3df02c91e0e1c685ce8d931b24805477f832e11123a7c3490bae17ec3a7900685730ae4359475788fa091a22fc59908bd1d3e2c586a113160ae2397c58d07451cae1308a828e2b045c05146ed88e20592364c26303df07bc12342e980ba0ba402f46bf84fe4282357c00b0e451aa626e87dc8d4b0e341ab837a8d47169c4fb469f807e0d247e6469b81b625a2261c4c308a5109e20984268adf00544fb856f0705134e1e8849187ee134a11ac5e3048a195c11a84908d2b098c8058009048e16040f746938492091c154826901651a1e1c68625880e2342090c0630c4a4224090468582b207b40d581708cfb0d240d3465d8d023d92328cce30d02336a324c6811c2918ee203884e8c671a0477745c58ff61c2229dc3430b8a0a04044824b033a1b242c68420886b15c482b42db8faa29b447540cf8246121c067418f92aa004c1ed85a904fe264412582db031d0e1e1c38a0b0a76144442981648737169c36286b2873314ec21a81648703163418b8b710ea6066c26085190a820e040b2437f873616742c684a506fe05ec1cc84568c3b0d144a7455180061542309c03f041907be180817502e60a5c0f744cd898e133414c908a8be70fcc1c945ed864a0cc410844fd8b4213f2082c3470209173e00686928b970b0c094c2490252092a2decaab15760e6c2b7c5410add169622a845309c6125c0b2435b88de0d6a2bccab9080e1e72191c137148a14ec1f583230b22011c25984c9141a0592094c29502521abc3f0801c8aeb1bbc2f182450f7619cc7d7456f86c641ac21a831a8adb004454a45678022036c08344459fbe05820a1c0450419041e01b8031088a0eca081c1030286041a1abc4871ffa0d5a061c0c30211154e1eb861e8a5f065c2cf43558faa42c40a5c36f02960d5209cc13908ad148e8128cc48457000c11583e707ee0f341b7857f15d1143600285d709960a6a167c457059e1152284c95f114224f2280c24913e6007217dc04121420a4c17d423f847e0a5c0ac42ed85da02aa27ec6ef0bc6193a20ac5e9082913ee0608a6a85b30afc369830d0495044e28682d9022513d6001806089a700543a9839d171d08ce2c085850ba6173c11982a502b112f611f85cb0ead050e182814285bb0b7c16e44a7994e246c74c447d831e0634478824b05b7)) (q (ReplayFast.packedGroup 6 0x9341bd87cf1f123ee42978ddb04c638ac3c18d1083bb17547058e230b1a00ac250828b074a07722eacded1252166c4d2858f1c56121c4ce8e1713261a844728d1112c21f1c2e783890ba925867d48f9306e225840bf49a584d2264e7158e23048e098c6888469001a096c46d899d1c2e121c2548497053243341c489c102b206c44c980389253121c6f68e23134e0d244d58e29076e24a4026866a9253388c1a484871bda125c4d389ab1c520edc22a89a50d4209c413d86a70bc61c340e388f3125226ba4d8c67102b126be1d7866f044526ae4ce8e1701da32024d3c269134b388c123824d1bb6267470b8349134a0edc71386ef203a227c1698dfd07ee075c1b989f513a926964ce8e1704960aa4714889f1bfa194c640449989321cf449580db010d268e12586c58d8a1ab24cfc4a513ed2676711899d0b4e0e1e2298457002a0e1a4cec4a51c45266e252831682a716440a947018bde1c041c68de50d023774009874f1ba6121c1b887d30fae31dc7d38fd10c310f7e1da85ad1bca165c1a586811bba19ac1ef804d05ad26661048624873f00540b28427073e3f1a4cbc38d0aa524261a586ff0d02053c6ee43df8dfe1a046ee890908a50eae1d583de9213265c4848ddc932f121c22a84d509e6376c3d28c7693230fdc84d49598c3231da459c8b3051519ee1a4814f0b4e129480283a10b121b0c3da45a5801a256216bc5a10dde175c26587b4824f05fc1c682d68067049c019455988a2156229cc5390cf511f67dd817e84ff10e432740239a7e002c72c401784fe16a400b847d0045079e0f38d5689d716942758454931f00fc174498b931608241028e96931732941018cb4878b18a425382090789130e26484c2930b00fc127497f82ca13144c5497d99fe0494687443d802a28ca1d9c43d07651bb600880368517130437641a18aae0f9c4ee8ad303420a2c1b0497384a611124b7c471121d254e2388a70885f075c7f4432f89560cba1efc3a702c90d9e1ef847106ce10bc1b143e3883a0d9a1efc3e307bd24162ce835e85330a6484580e4878f14e42a083c6851b0fb41d3828c91670e9c1b147c988e2139422a473d82ca071c251845688971fb43e683bf08962e5237bd0651f8a3e4233bc7ed12a514ce0c188b28a33123c3d244e39fa219da23dc51908f5122e12386ef142e1ab2207c4eb09c5084e2078213007e277a109c40f09160054109448b881e179401f83ca8667122c6a6432d866601f2152ccb7043b1a0465f41b58d02322a088c21d065a1af40da8110843b0f6437b86f9117a08740ac82a508850d661018f971f790d561c68354834b0d6485b87c9049a14ca089c1a50e7a044a431c3fd18f92126835899706c502e60928201017120ce2bf8fc08eab15fc15f824b04920c347e042b98b821d52080c57d05720402371c6e30b2d0b8e15982e3039505760eb815c9047075c54e81628fd715f412582470d8e24e23f0c269048e09347d6477b8ef63f443b8c1970b5716ac85f476f81b602923b2c57d002a0e7c1c1843b00691d2e140812e8027004c280457b88a215ea2a8c0db0aa10a762bf870d0d9503e63f087d68147036c008819f006e08f40db8327053a03e40514277800609da097c74b025e218a3abc00f11b11c9e0cb800f0e231f843f586a58fae1a92367c24b0d4e1b3a386c98f05ce2a0a335c2fd091a0adc4c7426184c22882329c407120a20f230ac0430419159e243854b89aa1e92241d01121810cfe340801a84fb0d6c2b34277894a04e2139c247049209a41548fa483471d3c3778245092e120c33581c683171c8c3f683c115e220b200dc0450eb2211c00d861507fa1d94329800f14ee1354423801b0c2a01143ac83fd0eca194c007882d090e113422b870c803700542a5876f0eca194c0078fd70ef2006c0fe8711031606440d18161049a09dc139401b8ca6211c3b2800f0b02089439387130a961dbc2be801b04fa09a419f87708a97211c3b28653001e05ac01e897910910c767eb8fe30ef20aa4419816082f3048c34d414b801e04a600087131f123e4c4b78160808b25cc424854b12e62124022812902d61852094c8470e4e25cc42480450eae1f343eb87650ca6003c2c0857f1046052c1c48fcd0ee205e41fb8a0509aa143c154812882f3003c0008f8902f20c743a241798e263dfc38d874d032204943a2806f02f201d405b80d10071208e4b98849008a1604411876e92e725cc3b787650ca6003c423897984023f5c3c28957830209a44ab824a92e7004c14447e19fa21dec3f0496fa19e05fa3abc7650ca6003c391427d802e09f43ab454b8afe01042a582c092db15f40448281129125ae007895f8e2e1c8c0b789538f9a41424a7c3ef06c11d5e2be87568683176c2c58340922700ec48948d9840223624a5c403040a3f52456c2bb12aa05621edc2a905c3135440b406b915a1c8c3eb837300d622620c6c57f05c1054e2c685c30ae20a6a07ec57d07b5006e00d818d01fa054a4a4c6ef127b401c49cc9870d5909ce5418273048d24c612586d104920b9c14a815892571cac0ac825d04de091a494c1b302b124963408e9092471a046fb491f8d023c3248ec6811e15245e42b8acd2181243e1f883608cbf100c448865f20dd242e75386811d5d1cfe39f85931e69242634086fe920f23e478d4901888e) (q (ReplayFast.packedGroup 6 0x37ec702838d07f603e41b74131804a380471b8e1b07f6080c2ef81d50a121ec410d8215190a35f44c087ad026204cc1de83c107aa135426f84571006121c3d982b10ca5057e1a486031ffe16242ee815f1c2238247078e130ada37e20afc00f0a520f5c2e081970d42075c49f815f071a196c70f46a19bf638141fd90928b83380471b82bb1c3514a671a8e3b1c3a118e1fd895c88471c1c1e442519bae377c1288de107ae0e1c6ec838d0b2e0d247ff903b1bc50e1e252838684a30d242ee8589029e37641c682511baa0e9e01e842484a31c046f1811384060fec1b787e70fa609a41d340a1804a02847068ddd170e2e2c71981131c32108c71782511bfe11862f5889f058609a41248fc119061ba437783fd01a638c2211c58b08460cac6ff442386b20a4c71843598b161bbc334845f07b20fdc0fe88cd0f2a1f940e288ef07810a4e2c585dd04060fec05187950fca07147de83bd07820aa40e983d109aa412416c86751261044e5c58b87004a0d1419e8e2f022609441498dfe852f12b417985c10bad0a4e012889f058609a4149800306b220bc3c28c831f6638c2128c3d704a242c4536840b0f9615cc1df846108c6108c2948bc082270f5c1a2901d208238c46ff81d7080a320a050c5ad004a0d7c362899b052e15fc05086a10daa1c3416187990da21ba43778c7d09aa044c70946d592d60092350c0250afe25ac6fc8e0903ae009438685df1c261bbc33586cd09aa0aa40e1879b14da218c1e045df84063ef4557879504d23ea421b82e5890e3e42050c57f004a0284139c70d05861e6436886e90dde321c26a8e3b022708242e240a19c3a15fc01286d50e1a028424686ef09aa1b341548c8707fa08047ea40a19c3a009471d83fb04061c34139821b042a321c52b87ad02260f0449a84d505ca028422a429786be0d243018fff0bbe0a5c350466187f6080c3308fbc8bbf0d7c30183491ffe177a362c35f1bae1b142bf814f0dda1dd46f186ef0f331c343dc47759bb20d7c1fd8753866a227c1618269106631dc37480d28ddb37646ea87531bc61bbc6f083d7053a135437683be8ea737546f083d70e974194376c7e50fda3e4c36dc72512b11b161af8de107ae0d243018fff1baa378c101899b1bb20fec83280a30fc90cae195889e8bbf384470e8e3b1c06003c2ef46a19bf2384c704866584060fec42b866181461e5214bc1a5052d177e1fd82030e26028e3f788be810f021c051454587a20e4a051c69b0cc2151405145bd9a1e276c7104069868601a21bbc01513ee0e741bb83828af70ee47038fe9191515b632d83fb0406024a29fc2030bbe3e5442b452f83a6112e2218845068111061eb804e883f074c0e543a784963e9c15481c4874b09a41618249049a1dfa0d2c1d707ae003c0d2438587ae003c391844a86b3000c41a432b921a0a4a14bce031bf638141eb90650dee1f8c2438fb9052e114a0d2c6db2056069215dc1d713410a461e88290853309343cc429788b2102a012c7c100490a460e9834084530e4c1d6859b0452174a11cc5a7073a005411c40df8ada1bb406f884884730e141cb84ab065506de4d6859b036e1b12111c4ad0e960e6a0f0c04b033d077620382090671006600c85bc836f1af41334141810206cc0184087833e15b411e8297036d009604380251c46114c22b8141128a0e9421b857b04d209ec6f681dd099a088c2ca846d03de097c0ac8239035207841d3829112ce37f43da81d30b420d64714422383ba3444711802502823894715845308ae14444ce8e171c1612e425a878312fe1f1c2eb8fa91c52230c64041dd8282021c711802508ae114c805846f0d9215f436387b48283021c711802508a6115c288858f11ca06c40ee8889097212d4242897f076205020eec1b112ea0d2400881dd21560e4a0eec45705320772043cddb004a267470b8e2308a6115c22c857b1bda38ac21b8269010e38940cb90bf0efa3e244ed8d1108ea0aec70540879c46009421b82691bb638ac1d2845308ae15ec6f680871c1611d42368393075a3444266800b04a611140c880390882213a043c59b1c46009421b82691bb638ac1d2845308ae15ec6f685110696003c0438d11099a12e420f84b504a625fc1d8844506be175c0c882230483090401c40879c46009421b845308ae15ec6f6846f04e209ec1d2884f0e560564043886d066a37f43498c80886f115c21b824a874b199422b42bb801e049a14cc45308ae14441d784c302ca107c29f80c883bb00441a4856d006e41e420f402580260a640ee8e251bda121c71184a10576376c0128e0b0b2a00ac145c28b07de22ca012c99d1c2e38ac4a2838d06f600943e781911f72173c6888263201640340b6830103d90aee71184871bda07747128299092e267470b819711f642fc0128e0b0efa0e247c48e2b13b6344423a8ff306c2253c3a9429983ba38944ce8e171bda121c7118269048e236c12582a9074a382c297859504c6096c015898708e211b425484a1053217542d08e29075608e464081590ca60aec6fe45d58692268c2c4452f933a385c2438ded03ba38941348e23048e0e947058ddb032e38ac29785a10afa38a41d18d1113b61dd47c990bd190114be71181dd04d237b412384871c4a267470b83a51c16376c0cb8987049a092c35686c71fe634440058fac874b) (ReplayFast.packedGroup 6 0x74c32c83f30c41076e04d81db0d02169c71041db81d2026c2d38e18826700540288abd073a11b4266803303b6416c460411385ce099a074c3a7022612ac04d857d004a12b42d485a101d204cc29e83b91bd237d41d183fb0a3e342a1dcc19702620ee229ec57d1bf238141d183fb0a3e3432099ce0f1c6e0e8c1fd851f1a2903a6012809b0b4216a425683690226003c29e813301d200942d0819708c60ee61dc8c88826704cc6f340e99bea0fec074453d8226003c012809b0b4212b425583df1c6d147e005818a87730ff41dc820109aa2bb419c44ad822612ac04d857d0b52169c2d08deb1bf6386c70f8197063a0f24704877d07463e242de41138136044c2d48dd2822700946ea84ab1bbe026c2be85a71bb216846f1811307120e346eb836307a21d2a255c59b01351186229846108a911e623a84531fe6128424b84e5038e0eac4a7447388ea114c7f98461890e13547e541158016293a07ec0fd0229106e1eb875087bf0fec0c5409b8026026a1eecf9107332bc41e0437789ca11ca197c43b0835049e0058fd681d30944012409b81d2026c49140e98136374c6f780e9024e0e9c6f3427580061092093c9e11be637bc0eb899f1bd637dc01287311a1611d47f9845309aa121c3d28c7881d3026c6e980e91bd20e9c01281271be6003c1a485dd0b1200942d6867b1bd609441fb83fb034637d2128c38d06de26a43e9845902de2acc22a4127834a379a07cc3fb06dd03a604d8df101d2248c6f740e98136374c012834901d237a42c6837f0e5e0e4c80e8deb1a160f446fa800b04e903a61af896b1be502867c98fa90dde178c0bf817d04d207f4803872d0cad026e07480f90142009404d83a713c2049c3df8251065e0f7c6ec4251865e09446ef412793c20d0c820901d024e0944197c1970d0215ea128cdd91bc237546f1865b04060fec31b88d31052090622689e8824f377c70d8e351c0238dc2e081d704060fec1e88fbd00ee0d8c3ca844d071228b204dc0a106ee03e407489090b220d0c00a80090f7e065c340803d0af5019625583a1073a076c3b29083065e026c20d847906c201941cc848c81d303e40508025024e09040748e2d1c32065c4f084611c5e09446ff43c5886e125c24542738b220a34015847108da059425089270a7a1ed2074c0f9014200944f08273078a0f7407483a7095903a6012870d03ae147c33585e30dde10fc26a84ed09ca1b3402683ab055203a41b0451f832e10bc64444ad804a38146fd866b09aa10fc24387a518f510fe16b845287bb38dc70d866b0bc61bbc26a87991c020ee464243c59c3a38ec33583a709aa380c64383b987fa0e963d683c084e727840128273074a065c32d88b5074e37ec28f8c7a874b009470d83a507f617ac44f879904d21ba40698c8484e738d470e81311c0617ac13943a5804a380470d81d70bbd090605080f9024e267c716819713c238bc1208e310bc61bbc641842f1bfe0e6e1618154848327847178e2d06860e7400a838300120fdc01e83c50f45053e1f78362824f37746ef8127029e37620dbcaf1103d053e1a1802513c237840a78de307f606dc3a98dd5040641bc4158fd10db506de1a189e1029e378c1fd8de1208237541018c7720de0b6c414414f87be4072093c343094a053c80284530b121b0c23687b481f303e405080250c0e0e044f0858d0686407482088110d02388471f83b90cc1037e1d680de81f302842c68343004a410480e89e1024e0e041cd858d0746009428480f9001606dc13482411176293c0eb8c868483002c703824112e506de2c683a3048e092c46d81b6848316340c883ad16e20e4c2e984cd087e090207ccd0f1a2e03e4686439b9bfe38c471786651c31049e4f0858d0686410480e8ddd1baa378c6f0837f0406376409383fb0f2a1f941de8fbd07a22e641b185f710510bce1548fb485730a0425682f307ba0e6a13ac7230e8103e6101812707f61e543f283c1038a135415484571192092a050c0a101f21922105c597065507a6126808881f303e405081e90c0d04be25682f3025e175c13a82b883d31a040078e390e2600047c98f890ee103e60508607004a03e41c2881a82bf135424640f98b160cac07c4111800e07a4377845f07b2082c088412784060fec05140f98bba162c30e802510221a047108359052638fa050c025014203e47068ddd02be386471684631c621bbc7168e33024e09a449e8246824f065c00781270d1a1dfa1c3c089050224e44a0425183ae3fa4641415f801e057c6ff83a51c59057e7198e2d032e003c18e8e3102be23c4689415f8dde38b44aa81f504d21dfc1268693190503e6050802504a20e1c0af80f91c1e165c0cb8e090ada384c09883a71bf115b6377874f0346121c24b83f7067214a418cc1fd09f904c60cb820307f60f2419c8785090e29b418c40f9804a0284128838701f204c44b5800f1c3a0e340538c86826325ac71a40f9801e00940af81310dde1d3c243849703460fdc29484fd03fa03e41d28e1b0fbe137e134889e81f303e426f45298afe182c21c81c70d9503e60cb852901f20dea294cdfb0ef61fb41e084d505fa31fc34982430915137e7008e1b06e61f4c3eb8fa71fa218646424131875204c21d2c3a5113d04c601281310266065c007831d0e22387a18ec203032e003c18e4133832e)))) (q (q (ReplayFast.packedGroup 6 0xf2601f83e70bd2277456984ef07ee09b41b9836f090e0e241b0831b0a7607a621d809c82c30f9c2f489dd15a60fdc07f836303d225540b08fd1037b42fc134879d049505863eb837306de121c1c483610a7623fa054c6c7070d015600d816b02c206f4054800f079601547e883e1198e0f2485f837b19950f863928fd10e72080486090e710ae0fdc5228f2c879702a4007848f19623b7c0cb81dd1dc2051416b83f708fa0dee13482e98b82091a16bc36d148a170a054c0a90b521c8c02a40a9891e00fc2f487230b9a3f5c41687cd07121de41fb83cb079e0f441f483e109de21340548164837b058400d81bd05ae003c395803f12aa04146db8197138231bc83681590f0202047d382e907d607e402f4321857e092a16bc1bd02c200fc0b583470bbe1c4c7c985e9007e1c8c7eb8681021a0b563cd85e90ba633c41a380450b1216847bb41bd82c200fc0b58347037a1c8c16b82d519610b5e01f85e9021a07a60828da882c3006c0b581e905ae0584007844700aa3f4439286190ad102961fb860c80ab00fc24784470bd21f5c3fc85b90aee1a041fb8389148a0f2c1e783e907c213542778165089e038c22c80a500aa15a479a8039032210ba0b0c48f007e17a439185cd1fae20b43fc83890ef20fdc1e583cf07d20f8426a84ef02ca113c054c45901c602a4052824d00aa1e4c0b042d78b5a17a41a382d7001e1084082864285d336e432a8c6e85af3f5c340879b0e263e4c01f85e9068e10840228fcd18e907a600d816b03d20b5c00788d085af2344391803f0bd21f5c3e686810b720fdc1e583cf07a20fa41f084d509de21340b2845901c6029408588df197d07a601f83470d023f346d741bd801e3f346d1401b80360f9c2f48ad309de27741fb8447008e05ac1b48363083a06f4005882d0fa2121c1c482d706c106f6073801b07ce00fc2f48ad305d201d44ee83f702d606f431e8808837b17a400d80ff0642180200dc03f02d617a400d81bd03d2002c1bd831d091e00fc0bb85e90d7620b41fb8a45079615d442a880d1e5d0dee005848f093907a624785e9007e07a462d8d391a9e08040cb833903ba0fdc6a88a450aea0f2a0f4c48f001e1c8c3eb85b906f60fdc6318d410cce29140eb8d70837b006c0b5803f068e06f400581e90bbf0b5418ec129198d0b567eb87850b5208048738fcd1b6d07a6005803f068e117418e85a1203a0b540f487130d0202840cb835d108d0b561a3901d0b4217a47eb863f0e261a043c2879b090e02840229007032e0a046d441e998da32e40f482d4863b00fc1b485e901ce2bcc1e88ad3079613bc20e843b131d06f600d816b007e0d1c0de8fcd19f906f600781bd0b42407418e87131f2602842ef880a863b25b467d41bd801e06f43898f930bbe318c18e8c668bbf08048738fcd1a0906f662c8d4110d6351200dc5e902d6111c1a3801b091e06f400584210bbe234438981271f261e6c34080450ad1177e005803f093b117431f41bd8b5a17a41a384210c82162c007868118d2351c3478d74803706f400585e9068e10842d6849d0d02006c1ae8dae893b166c190c5e9011204d414082b704ce0a843db86ad0d621b1c24e821715a506f62f4803f068e10840de832119f906f62d686811a8e3424634801b0402075c0de45d38f361e1410182f31f1d17062d089488b7b13cc7f945a982523b7a2bdcdb5078e35322a1c4070412280a29ec54313cd147e2d080a0878f3f3414083c6837b022409a824d055227543cb81bc89831e6c3c286188907065c050416b848205aa022c20110ae439c022442b8d0233c21f2c6811eed05ae2e5816a87c73b646608f131e2a061e0cb842e82d705ac1f18187001e0f9401f84470bd20d1c07386c11f9a0a24241859707ce27740d08ad3082a13bc1d58361013a020c11bc50d083902761f38361007e10ac02f809d046e00e2241c03f049e291476c8cc11e2636c41fb82010906439a1f2c5e906c616ca0c3c5cb07ca0f8c0b586c11fae1e142608fd70f361e143bc84230c3233540c38cd2898317bc3408eef0036208466c43e58b960d1c1f1816b067a1a047a88eef03ae0f921b1c3e713ba2b4c2c6818906c50f96777866719b10f8e0b585e907c6003c07f85b287c7172c1f2859b0b420f8a211cee90253065c09443e582d6172c4bd863287c73d2c66b8eed03cf065c46c40ff8afa03fc1f389dd03122b4a0b5c16b0b4e079a1e3c0d50495079e309816b0afa17a401f859b1e860f8c56983cb09de079c1e38cd083cf003c00581e71e210f8e0cb83eb1e8a172c773842f19a10f1e0cb864d11b23b9a1a8c35107c50ee6279845708aa13042f483e5078e0d9a0b5c5e9068e05ac2c44241802a0a220b5c613048205ac2118cd0848317a41a385890c26147c7a183b90482334228fc5e9068e16240b5c03f02d5108e1dc86c10b5a163443b8f1103ae126a1dcc5cb1dcd09060cb842f1e8a16443ab8f1083b703a404d81db04821a042d08e3e8483168471841db81d212ac04d802503b60ee434082410b5237da120c025013612ac0ed80e90772108c1d38240895b0fec231c82d089a29da120c68107f638e40cb8e0704060f2419c82410f09108e012809b095603a40ed86070773160c2be8ddd077216a46f743b99c5a0ee41d38dfe8773118c70683fb040622d421180931c5e) (ReplayFast.packedGroup 6 0x7a620f8f82837b137c778402f868a00ba0d0c6811ec5062634087590c3a3d7a0a5c197029505e6668810d8d02336202dc89f1dc9006e309801a808b13cc335401b8036011402d80c11bb9011e1ed86cc803700fc106801b008a011c0608c82808f011c08680c10bd238344c283631c5e061c716410d8182011c01f85e9048238640078201068e1c8c0a68717021a38c47d38e2d076e215c71740478182011a048c4a908ad011e2e58dfe808b03040bc860702f2011404883690bd20f9c56984ef13ba00fc20a8447020a06840c489ed07560d840de81b903d2011c11b418983122482048c0f3102501160bc8347008a003c63e81051af6024424785cb1bf208040da8e13054e1e047d388570d02088480e42a7956209a407f41b581da3f6c329409184823822022c2a702f20b240228c7d0e263f5c10088d9029a1e6c0cb8e1310ae383c7088599148a19a42c583f7119901161538179059206d401f85e90e463f5c08686810f0a1e6c0228e390bd202420a6c667080e075c0a642c9837a25e41208c7e829b080c333822b0e462364389886b0e3e075417c882b032a3dfc50e814d00e10426243826908f9030602184f90d2217a406082c50212151c3694109a1420b145358108854f05e40de422b84021d0a060c04309f20d1c85082c50012030408441bd8d02172c7034179888e016a067c4070ca6033c19d416184d205e207fc03f0bd20d1c80e9007081213141568ad307d20a9a079c03f0879038e2d386c0813b080c4ab405b8036159402d80ff007e006c2f4834701c6027473389dd07ee172c72c820109821cdc8608b3a813b172c073801b0bb20da401f85e9013a0a2408282e907ce27740d081e915a6105402384ef075610742868360813b08042e5803f0036039c203843b0ba61f5439b836f00e20e2403a8289020a360c127809d0455038e02d80ff0036038c2e58e590402006c0718e83071a00fc1a381bd1d0e3f346c481250dc20fdc16b901c81c7041400d85cb0bb2038c10080f3091e02e4134824b048e0aa40b08fdd0ed505862e08e8a81e7006c2e585d901c608041a583471b1a362c1c68161148a0fdc1bd87e681c706f421d81051b15016e00d85650bd20d8c00d805b0ba2399a02dc0ff007e006c2f483470b960b2472c8201090600347e68d211b121cac092843b1d0e0edc26087370ec2430403683f700ea0f3c26a82ad01e6038c1d8810b0072016c0d981fa8907006c2e589791cb10b2624181050bd2122400d834708422494340836d0afa006c6c7848f017209a437782c9200e1ab42748538891317a400d8347087604142d684210d021dda241c5cb0b5a006c2f4834708421a0438240ff803603fc1208e6e81ff090407f43e1880e1fc2174c2e904d20a046c1848f01710f2e24383c9824624ea174c2e91cd10e56092862a86ab0dec55841e392da40720dec8c30faa174a0b5c201080e174c3ea873706e60dbc0388073091210c41ca87d910ba1ebc31c84e3105503fe308801b8b9603fc0de801b02ee039c309816b03c602b40f48f25198a3b74570819720da1e143c087371f4e430442b83f7148a3c9a0f4c03f0bd20f9c4ee826d15a6105430d84ef075607a40b241e38c2600fc1aa853b03c609b41e581d71fd212721aac613079105ae00d8613037a00fc0b585e9001e0d547eb87230f0a04346728efb15621aec13482e91ed10d560078613007e17a429d849b06aa1de43c285aa81ff05ac00d81bd07c200fc2f4861301fe002c0118c611a9a0804127810513ba35b468183f7122d03fe00d861302d606f41f085a91fae1de407f8c6119ca065c4ed8cea81ff3f5c3c285e901fe216410083f721ce277479240ff8e2617a476e8efb089e03fc24145a98c26006c0de83c9093a236429dc197093704146e343e1801e00fc2f4861307c2126c7eb87230f360434672820110b2215c1fb8a451ecd126e007803f020a371c391810c87c334fc77d85bb021906f600d803f02d617a41a38363037a184c6628edd04023f346da843b1e52069c1db8f2703ae245c1f080b4887708042e9840705ab1cdc86041bd837a006c0b583470c260b5424d8599001e069c19e853b1fae1e1421d857786ba339a29dc72b196e3f5c38987851efe14ec0fe8955138226c427e453ba1820f840c0449b85aa16643098347067a0f241e581d7093612760828c70879704146e442d58c26003c16a83ca889f32dc35d8efe8797184c01f834707920f2c007897a87973f346e543c9820a369a0dec5e906c6006c0b581bd0792002c3098d4c879306f42f48363007e0d1c1e48599041a3b746a68f2b067a094c2988f2687930f240de85e906c6184c0f1c1051b6906f60de83cb068e166400785e906c600fc0d3833d0c26078c6308cb719d6172467341e3801e3f5c3c281e30877216455883e187ee09a430641e3801e1c6c3a48d3f1e020eec12987f30e6202641e881e2879706f400783c98c260b5616a8cb712f633a216acfd70d761e143cd86191dfd06f6082800f068e06f41db86131b4e340c6e685c91b9106f63098da712f6372a0b0c5972039006e2e5801a80ab002c69c401b803600fc2f480e700aa0f9c1368ad3082a13bc0b080ad0756186c04e808302c905860b58055003605840b583e70bd22b4c07f836301ce25541e487d70faa3f440de868105a9)) (q (ReplayFast.packedGroup 6 0x24c1b785af089229540ce8a4c8453002c77b8d3d07ca07740c8819702b63bcc2a1858d04510f961a18487091e36941edc5511f9908fe1d3823e87b301dc1e0815b0fca3e4c836423f8016003c11f83fd09ba02fc1d28ee11a72168437785191b4605041c3423f801e23e20d0c6ef0bc60bf4095c6cd0a2a1b9a03cc3a70036023c09581a101ce01e4032834303c6168403486ef001605dc319815f12aa1c6411a843520ea0a6a0afcd59030e356a03cc08f0256006c0d08079001e057c3c8859709ba039c0bb823f04021e4437785a1002a0e8441787b504d60aa43f58fd507ee08d211fc6ef12861e442d080e71b4600541d0882f0f6a122c154848704d21d6a0afc00f0b6501e62d0808f001e039c00d815f00d205f4032c343203a078c2d0801507420e744fb882f1f8e0afc15b8065091601e411f84fc837b00541d0839d0a4e144c18d890f073d05f679d8ee5030e3cf20afc6ef01ce006c78e8f0f1db6065c3c88943002a0e84100817d1b6620bc293878505520e7c3b086e302be205a0d0c3a7001e068426e85e30a6a039c0bb81bd07b21e444688201002a066c41783f721bd0f662f185350016003c78a8ed91a9208040eb872b12aa270403b815907ee0ec63388244837b178c29a86ef0016003c073802f076e0f6422f8ed91a9207f42f683f7028225544e0815900ee36c409d81b302b6049443941a18bc614d42d080e71e1e1e4415c90d9002a066c4178db3007a0fdc1548125067602da095c12b074e006c0d080bf037a247c1f28197085e0c463408f78837b06f411b822b8d023d4a0dec00f11cd06861d381bd04560c442d383b1034210bc0cb87da87633bcc77b8ef504121e8c00a8a3c86233cec79f8ee5116a3cf2115c00f1e3a3c8476d88b51e3d06f600788f9046e183a095c00f037a02fc095835906220e9c115431189ba003c100865503ae1e6c03b8a6d07ee10041e8819b07263c5a0dec00f0036052c0de8311074e02da188c60f0702003c790853f03220c421c2ca6d11a90d6679983811e9d08ae77683811dc104ae01785f31e2d02fe26e88910412100c35a87e5024a04ac7bf8f930fde01c485e8fb30c6e10cc0ca819300fe02fc39d41bd9e7a0e0478f414b805e17cc78740b79dca0e0476d408f8296006c05b808f19b63f5c0948ce5037a33a42f186ef045632dc11cc2c302220552115c12919ca166c1ac8576837b174c11c411182220eda06ac177042a3bfc6d38d3f041204d4140888101aa3f3205bc08f0036052c0de83fd0e361c4c09480a704561d347c98389070a3bec21282c3113e000c09a82691b8e05fc09280b7032241821c2c0a70712235c24387131f261c8c41583690b360e142f186ef0142401c0c8826904e209ec221818103fa13f432b866f0ce2105c0ac855f15062d2447943858b36235c24383fd04560e9c1fe844f1dfe369c10486390dd225021b1c0871f9908ae1008a77045603bc7f143538e6e228c064432b8bc614d20dec1bd02523d520dec59b0e263f5c19581bd1eae3d642c583530cd223a4050432b8e2e3e9c32a83a71de10be60c8852e837b174c0de871e8297023c0a5801b05f204a421542f9901e0cac7eb878505f21c8c3f688d5095a0fdc1b185e3197a0dee1ae8cf286c7166c0bb89ad06c61bbc12282350cae19c4458824a86c733cc1c28cca8657166c2c5832b0b361a042568cbf06b233da19fc7131efe101c10486bb10d61c7c4168073067e37020f3cef703ce3d720a5c01b0296023a1a9c3890fa2212c1fb8487048a171c2eb433f84d2121c09183fe82973f5c3c2814b05f317ac161889f049207a6134824d030207f40f4414b9fae130439187ed029622e2051c20901450626224899482970ff446a408f811e052c6688189025233920c4c18904730e9c65b4189805e15da0a5c01b011e052c0c483a71fae04a43cd8f670caa3bea0c4c3a703120be411c43179ada14fc6b7431183360c5c1a98541065d0be67eb84c10e4616742d68efd05f23bfc3c88729002a226a17cc7131efe0824201883700e2064403a835284733d5c3478ef083133d143478ee68297023c0a583a912f204a477d414b8bba162c30e83a90295050606d80110a0e0504495414b92f23b9a047c1890296023c1d3833f1fae1e1411c835d19710b2645a8cf6811f052c0c4801b05920be4047856906220f5c19fc68119e90be61d38cd506ba32ca14cc089053204d2164c3a7054f337c1ae8cb482970624153810d046e15a40a5842a854f00bc0864189854e062416483a700360be419f84dd0e461fb41df84d307810cfe00d82f90e461fb44488fd70f361e1411c833f08ce195476f433f9ee60cfc3c842f99fae1e6c3c282f90caa08e477942f99dea20847ad42c9874e3f5c3cd87850472108c32a8f488313006c1648189011e0e9c17c408f811e2bd217cc7230fda3f5c3cd82f908ce195446842f99fae130448e418980360e9c2d68fd70f361e1445c8655013a3d842f1818885931c8c3f68fd705920d0c2c6805b11220e9c2c683431fae1e6c0d382e99e9e195477642c985921c8c3f68979074e3bac2338ed885933f5c3cd8f3d0caa0e9c77242a7854e3f5c3cd8785075208e430c88fc8473065c11c42a7805e0ea44bc863284731f840bf42378b4e2782110c2390b4e15ba02dc1a71e7e1c7c260826900b5) (q (ReplayFast.packedGroup 6 0x3e9c558865504d2370c052885882130d241db814681470d246d2810d076e068433582a912a1011e02d80230036011c007800b014605841fe815f1a7235040cb850919f604940b58d4307c235142d0843f02120f120b5c7c9051a437426183ab038e249a0b0cd4b1a7a358c10090e70f0a1e043ea8fa70caa359414690dd0712130c0b083708147002c00780a302be34e41c9822d07a20fbc5438161890e213a0afc339098213543ea87a108ad028e6a58d3d0b1a028c33e8d010876359a023c02300b6023c023415b8faa40e2023c04700b6006c38981291f263bcc5588269048e0cfc2e08f5c808f016c011806d011e0d2400d871b0e261d7c7c981470cfa0edc0238ab104d2091c46d82670d7a1022023c70d0bc6369437780470cd5051e7eb84c1021b369435d8ef6811f0ff40c5406d8a12008a02dc3a700b6008c032c99b0cf5016e02d800b001e008c073801b011e1424036837700ca11d40ff8ff302fa135427683ab06c20f4425d810d032e15d41df87e50f5a3e4c85e8eec821b11d41bb8ff309da0eac1b083d109aa3ba43d683be80cb039c450834902ee0f8c76c8db1040213040928737028e01cc1fb806480db356469d8d4912fa065c10084c11fd2057c39b81d30bba16441f9806d00ea0482047c0e711420d240bb808f021a1cbc76c8db1040204940a3867d0b320edc78a891707ee1bbc11a82d2828f3c3c10d82151e2e100c4c0410d9a7635246aa8cff040216342f9867d1ab635742018916811f023c6a480a387260eb4116896f07de1cf202dc05b01430cd444f82c30bd61c4c7c981e880b7016c011867b0141016600a9005094a0e8402c84528143016c7eb812909823ba2032c1a32039016e011801b00ca01e42c6867d07260f441c0805b0e461c5c3f68fa70be602ec174405b8692016a032c02300360e9c032899b0e461c5c7d380a31fae166c1af80a0817f20cc12440a38cee195476c40a189823baa049c59b06bd020e1bb83491f9a0d6c39e83af0106067a047c3770022023a032c3a700c9023e06d850709320322032c3491336016e2d68ee504021c5c7eb8fa700b6215c43c4023811e008c051800b18c2003c662801b19b6039c0328cd1017e0e9c672819719a21cac66d8cb712aa27040498ce703ae14fc67481a10b420aa40508bea81270d0c2c883f30bf607e4674904907f6080c32c8092817f0d0c1c9858d00f217cc1e881a7196e339c15d8ce880cb0d0c00d8015073a0e0401490dd19ca32dc67388b500ca33a2051c023011e002c007801b01460e9c2b480bf1012203c340834306d232fc06a8cf70bc60f1c80e85a102a61bbc2c885630f76150420b40d587f60e142e940bf86860e4c2c683d1101e10043408a6d197e174c0d38cf6816729b42e940a3874e008c047800f01ce006c0518569021a08dc3408cf5197e33c403282c8814715a41c0810c80470e9c01140798bd626b2011c01b011e01e405980bf06d205841fe80a30656008c19c84d506861684377901d02a6078c4f085570319008e1b4801b00463bec2d086ef12aa054c0cb81090e31028e00d808f00f202cc05f816101460354100833909b6135c0b581470f0a1e6c0ad906c828f0ff43ea873714da207c81c90c100e6013c24384290962048c0a3849301922d920b5c16b033615f416d40d5811e01e4059801b017e05dc10a8369043605841fe800b01ce008c77f83c713820354104813b13f1028e1fe858d07260b6c1e8879b077a1f9405182010aaa056e0ad81c081473bfc2cd80a283371304011416b8016008c6b5819713c20c5a0b0c3431de208040b08f590bc614d47aa90e70f023e9c42b8f570b2217ea0b0c2010016358420381dd0876174c24383531b7d02fe1b4800f02ee3c6c76e8ae10a4613043ea8737103e43040398487079236d2059c079011e039c00d80b3017e002c00d832b02c206f47738f43032e168421789e11e89058619580651aad02fe00d808f00f202cc0b083c7017e3d1c77f8381046e3da40c38f6c817f02fc104840302d643048078f7f0f021e543f290bd21ce0ef40ad83d115720e4c77d416b9b7a369c1c082371b8e22d46e441618016008c6ab8381046e35ac0cb8316817f3ce47ac8ef1070208dc7aa88b51ead02ce005800f01ce05dc7888f1b1dba2b846a683450e5600540598f290bc6168c3c883a10dde25544e0857b0a4e20bc1cf8159024a0aa42b5833b07ee066c24087ba8167100c260873714da0d948608073016605846da4079874e023c03c816b09ba0ce428c80bf003608fc1a1800b03c2178c47f853503c50ce61fe820107b1078626e851907fa05dc19c81e1074a36b20f0c3fd06863f340f08087071240e43e9816f11a90ce61d28d4482d70e9c0b5429ba182407c2dc4229935a1c620b5c01b011e01e411f816b02ee002c11482010536178c29a83390b421bbc4aa871904d2434c11a43398bc614d41a183691ac6168480e81e302a6065c4f085630db20ce214dc369090e054e1a1901d053610d40a942298bc634f44aa85a10dde0f1c4d683e50e3236941348395046907861c983ad03c105ae00d808f00f208fc00d8369043605dc10a822902d6077432e43c786860f1a0eec40703ba0dcc0ad87d31f4e2ae20b5c3430016006c243848f02d6359c1ed8dc482d7101c100800f09820aac0b587d50b5a) (ReplayFast.packedGroup 6 0x27545ca820703b241cc7fc90550bf21a2428286dc811b0ff4428808d0e560682046c1351b5633ec5328da280fb42841348971049a0bec04682c505f625c412690a104d20ff4428807d026a021c6d640938036008c0ed82c521420bec0bb8093013f0edc334827b05fa13f412284f10bda22f411940938046006c0ed90a104d201e445d836900da0bec0bb82150436024c2c585dd07fa3bfc10488810841024e2c585dd07fa006c0ed90a104d20b1417d8851117604d42108dad0412220203cc0230036076c17d90a1058a01b403c80930bc6006c01181db013b0b1427f89708127006c0ed90a104d225c4126806d05f6027404682011046024a04ec01b03b60bec4bc90b90c65024e38f8f6c811b3bfc77e8087880608247d987850efa1e045368f89104a2e640b1407d8e3e3c2203cc177005e01e4334827b05fa091427e807d09760d0203cc58b005e17740bb82150436108403c8ee71e8e0804201888080f318cc1008881080608aa023c01b0046076c036804680130bb4061800880db3fc427b897121420b1406286cf052a099c372870c808f006c023865080a33e9c412806a808f011c2d6801b0046076c17d89712142093413480511de2080455887850efa1e0439b90b11f123e9c41286551eae17740358f590a6a3c6c2cf82f913a901ae203883d15722874038863905ea075450986230561014600d802303b6428413482c505f601ac45d805080d7123c0354059880e08247d980ed0f0a1e0424787371f4e20940288655143a01c4463863914261ff43d74051826a3692023c01b0ca2016400d802303b6011c2c5857f00360bec4b882c51f821bbc02840598036008c0ed804705f625c412680510bc614d43c88f0f1dca1c8c7c18fad0f9a074c0eb819108963cf2028cf3f005e3f64043404b8b3a0ae2023c01b0046076c85082690e3d00ce1fd88d4804700cc023802300960144007805900d901de19b8361097615d2036c01b00da11e41a48cc7074e065c65881310212332a036c47919850166028800f00da011c011804b0e5e31bc00d8cc300660d2439583a71962016466585e3076e19f4664875503ae2554377866b02b2135433884fd213607f41fb807680b3039c450836902ee18a41fd84610ba6080c155821b042a03243ea809f1f2202c447a40518036008c023803300960164028807906ee1c8c09487ed198e11d47f984d509da051c1df407986920f7c094895f19de33b480e843f011a068a02cc10d00a301e439783490e5601441ef8ccb076e19f43aa818b07ee09144aa89b080a301e4395834907be257c02885e3076e19f43aa89550dde19ac0ac84d50ce2264453b4051812633ca025c033008e008c00d804b001e002c62f8c5b074e31640288c63032e04c463385e302d6147c3778c650e1a1e5436681d714e501462c683930be619f41e88c650576319a025c0470066008c00d8177009604341ef812900b233bc2f18051198e062c1fb89c10dde09142d082730f76195c3cc80998ce60842028c0010e8e1c8c3e68fd70ef204a4678803788d2094c39887f313b6173c04b809903a60f440c8838901a2042c27a80368097006c0118047006601b403c83491fae0f7c3bc8051013a16341c983ad16e219f42668c6719ee094c4ed81910be600e4679804b0a62109465e409d98b6332c66683b704a6332429883a71961014601980010e8e1c8c3e6802307be1c4c02380e70696257c2cd835f00a233cc2f1851f0dde1c3467a866b032223cc23482530e621fcc2e78a23012e074c1e8838909ea418203cc34901423f5c3c28cb5054e02741db8ce080b304a4631405198b6257c63240338066011c01180510cf6002c0078c5d08f23302028c00b001e266c62e872f198100ce019802300a219ec02880470299014601180470036266c3978cc1199e257c0498cd48067008c023805900f2006c0bb814d002a01441ce81330afa04e424a8383093e00cc4b78427065d01e603c837f0b1a19f466b897b19650166023802300b2330418e89050b3a3324051835d196101660238023014a01640a6c12919a5029605280470046057c1d3814c82bf06941a48059017a33520a6ccb3002a24142ce854f19750296023801b014a333a086c12919b9029602c8022810f021c7b040a3884a09dc30140878caa3bda041c5e30dde168445384fc80b3016425286a2808f0e9c023405b88ea3fcc2b38452808f016c01180e70036228402383770146003c05283fd02be020c043810d08ea3fcc22984d509da121c1be814787562d0a086c0e711420da41a4801b02ee368c76f8125032e0324084d01d0ada165a041c3fd0e56039c4508369069205dc39780831b46049406483b70cd6068426a902c8193086c10a885513010296051800f00460ddc07388a10036029404380c9021211d41d18ff303fe114c243810d017302e413487ea821b37040c38dc2821308041a48f1d1b66065c873843b0f023c847d386551e3e15b480e40c988f23b6a052c72b06921cbc0418edb1b66080421d8f210cfa0edc3aa8f1f122e1a4c1fb825d07620562051c023011e028a043c34902ee0324043836309460eaa051c0230036028c0528713029a3e4c1aa81e6810f0da41a4817701923f3434d827d090e021c1348166814b04a477940a38e56020c0518109028e19f438987171f26))))) (q (q (q (ReplayFast.packedGroup 6 0x196c40241979b26040c6c14195896a11520b0c14d0b0605820c9c35d1d2d0316732800d018a347a0c3cd870206365a010cca5004232520bccd35001a3ab202ac17900a905fe734800d1a45015602a8e5282fb05f4648800b18b505f6007800d18a905e6007800d1a39059e646800f1941058e2ca83a282c313dc7f882c521421a9c369415f8cb621020a6c06d1fe2192c0a6415d840a1bf20adcff1029b13dc162870d0d9d052e24388e2828f3a744af8e92828311b41b341398b2a233a069c6ef01a504be14b812e8203162c0804133856622b2098c2d9126104a62c883b8823716fc22b410d8a221562084c3491ffd03ee28b80fa8207055c01040d38b4208d2064d0a705820c244f540c383f2018a05bc03b0abe046c273810281670bcc0e240a3804202dc7438c970806082405183450b5a006c11180b31b1239642608737218242b40ed40b7804202dc72c80a300361e4421282fb0586000c41740b78146168c0108c970d2606e42d681770dde170411a824307ee0bf426a83a4816b1a4c12185c08147008405180a5874e3962051c0211cde028c733838d192e056c26040a3804239bc0518e8707f60d2c01080b31cb2080c052862d20de20ac7e887250c32325a059c0210036227c17d8c9704d20a040ed82090d32231a052c021192e0b6c26040a38bc60d0c0108e6f0b5a006c80e86ef03c616446c4815505520b1416181db1cb2325c09283fd0675028619b894e813f068c1fc409583a6293a043c345120501ae059906480cf0fec2e987d514da0f7202cc5e30b3219f438686ef05a6091432b88f304e20b42028c4d50cd5011e0eb8298808316340d34023891e235a004c2c700820d2427b80091fe10086023800b001e006c01181db21420b1403680210ad2027c4048c608043006c01181db12e24284134824d00da0b14023800b001e00840cb817f0f0a1df43ea8f891396074c02c815d00a20d0c04a806b146e019c01d8d6d0c4e436468380871ab50256036801b014601ae01d90dd07e612cc0308bb30992046c23f4051a14209a40bf878514da01441998adb161e2eca028c97121420a540288d4a80b301b416290a105f6002c02c834300d628dc033803b1a7e189c86c8cfb1a76021e247881e80d70b1485082fb013e34f2033c08715b501664b890a1052a0bec005800f1a72014601d872b022e1f0c45b808102b1008600d802303b64284134806d008e002c007805900a2019c0358021016a075c7b386811ee900868508269016a074c01d8a3721ba0fcc010805e80d7002c0078d4f0076436456d8f1309aa0ce2033c2c521420bec76f809f1a81014600d802303b6011c0368059214209a4007805100ce080403583430b1a069c052858d098229b416d83590a8a02ea035d0a104d201f410080a5001e3c9c01d90d900d5019e00d802303b64284134800b00ce02842c68343034e0bec04a8d448143100c1048fb301a6231c3c2878105fe14dc39b8a6d104a01c405d8637085a08bc375807f04b2219204ac39316e22b6c1f784f10635014600d802303b6011c03685dd012a26b40178059058a4284005800f00a219a40278d4915b6050448984fd09e21192028c201005e17bc134800f1562130403587810e6e3ca40288f1080d708040078ab109821e0439b8fa7104a1a0479b806b1e3102562ee801b0046076c4d68067858a428417d800b001e025469c4059a14209a416282fb0016003c050806700b2080405180a583ae2aba051c2c52142359404f8f1e80b3003c7788edb016e01641a1858d034e3bda050c2c521423c746b1809f95b628dc043c91309e213ea033c2fb00ce08042ee85ef214209a4162814b03021e143c087371f4e209403580870a6a352c04acadb0282024e489808d89e229aa043c5f31e41019e77985f31db5011e023808d0036008c0ed89712142093413480870efe006c01181db12e2093416290a105f605dc66e8cb919da208c101806719dd021e00d802303b6428413488bb0036008c0ed82fb12e2093485082690efe024c16281771e06021c78280678b421bbc17e823509aa019a049cf5b1de61fd432a408d808e023400d802303b625c4850829504d2093416282fb0bba04d404986ef05fa1b3427886e514d6244c13340938efe32e467782031131023600d802303b642841348971052a0b142ee808d0dde09ec36686e502b219b404a84fc811b006c0ed90a104d225c4126877f05f622ec38f8f0480f3178c37782eb0341013e1fe86690b32162c10088cd0f2a1f940e082910779011e023801b0046076c03c804f00fb178c04e404f8036008c0ed804f12e20934036807d011a024c6748ce70406208a049c01b0046076c4b8824d058a0dec1fd820310a2208c09a8c72811b0bec152407d809e006c01181db00da01f4049808d19d1024e027807d0036008c0ed8919011b25c41268203104642e466a407d8036008c0ed82fb217232ca03cc01b0046076c16290a105f605dc04f8047009e006c01181db00da0bec03c807d196e33a42cd829280fb006c01181db05f6013c10e859b0526246203cc01b0046076c023804f005e01b40bc404f8036008c0ed90a104d225c4126806d058a0bec2d680791176258c049807d0c52178c29a808d1dfa2fd476e83d70aa61114027838b032a064c3f287e31f263e247dc881d0302) (ReplayFast.packedGroup 6 0x1943a786ef013e121c24b83f70a520dcc32787d303fa3e9c02187a511de0712035c3fd00d506766c480651b09046e229819d023509660858b608467003c1ae418381021f0a08cc03b12e204641739099030623ca111c567024108661fe846282431bbc0908454842f1f34352420d824a0ff4102815d2182135480784570fa60b920f5c4870c8e1c620e0c03f0bd20ab41e683cf0822085a0dac407061d063680781c082ff08141b28914828311c4279870b0a7a05020bec6590b6d0486246851b03190476154850e80530d0c014402d805a048207ec11d02b103de004814303b503be00583de81d701cc73a40bb9d0e01ce1d3862900ce01cc032806d1bb239540098e450406006c7368c931142085410d84c10f5a100c4c0873700e21c2405d80eb01de01d426a83d1126a28e416e80d18a3a1152039c62900e60b0c44f824901a20a5413340d58662099a039c07301fa392472c8d2102fe06d2039c17f01aa18a407b8345002a07ac106807300aa089464788dd03b501ce06a817f03d60834039817d12f5083672b8e65031e347a0f5c62901ee083431480f701aa05fc0f58015068a012c46286b9191a35fc446822503b508364628e4083d700542808e4682ff18a407b80d502fd06de2608a6d017505fe1ce80150b4e27dc1cb84d9070501ce201820309820e9439b84d509ba01cc0ed8123058a421a07ec62902fd038e092815c81ab18a407b80c1003606dc07e8c8d1c8239246e9821501aa081402580e31afe1ec409282ef130506de31480f301ed03f631480f70bd203f20dace67031f00344bd417f918a03da025c04b044503de03380ed8c2239ba06acd1b08ba390a068c5eb064a0cc417187ab0431033e26586aa818b00f44a983f303d6275c2678060812f0fbc1bc4067874e005a024c4dd1f95005e0248369002e019c72f806d1bc614246c68c9d1142049404b8e7f04360ff4047817f031e393c10a8272812f006c1068e4f00061402035c4e3074a1f5c0db4067802e0da4033806d1baa14246c08c8f1142101c30981250436004c72082150f15019e00b8369018a0ed41fd821b00d601b407488a100ce025c1028013042a27e46bf409780ce025a062c017009201ac0678d8701aa325406280e90876034206ac97b01a3004c72340cf8c26005a04bc013191901ae284801784b2012400b8e591cce025c0098e4912f60034690895503461cac4e0815900d60f441eb8e850bba162c0fc86750c41025e73c80130036392200bc0170092176404b80cf076a0fec00985f1091e16e44288fcb0fae00343d384d51fa2076c8508adb04d23e2c68d40cf8d02004c740801b1ca1025e6c1848f0026390c0da8c90802f012404b8e591cce005c72481051cf20fec2e9806b0faa0dbc1a7897a812f176406783b50092005c28181db006613743f187e901120a0409a87470ebe093415480d501ee390c091869b12d2346c35c80d108ba025a067c011020a395c00b8e47050204d415480cf1929012611980ed1cbe012473f836904da363403680e90026393c10d8c9d114208541fe812504e708044c0426d8a1208ce07682331d0d09664928e86849f137428c423381da2492078d0a115b6023484c40ed809203c472b80ed1cb201b407483fb06d208cc6c080131c82086c64788a1042a1e32119c0f101da142472c40ed809203c472b83fb01da076c01984dd0fca3ea42dc8d81026a0aa438e83cb1f9503b602480f11cae323c1198e410a0636042478a6101d908ce1fd80171b0216e43e9816f00661afc6ea40f1846601241b4824f01d209641fd8067002614246bf821b114208540788c8c84b308cc024824f01d2111c1b48bad17523a040098e470086080c2e98b71072608b43ea873708e217cc1f7821b042a325473e870d02ca101c0da843b06de295c292807109621b5c2188492849f01b4119423f89420592119c2330092093c0098e49047e16340d1424f87f6004c12781db006613743f28fa90b7203546bf81350552252c646424f8a0618c42f8848f036a15920e0cfa702de070211fc3fb0ba601ac3ea83d115d20dba119c049046639e211ac407040a0a6a119c0490c0908be8078f7f0fa61f94475422b807e09b4191421188ea12ca024c01306d20ed40248042840f101c50e41e188da213a021c0431cda006c7224043808607843ff82071cf639941c683491c8e1684108895513821bbc21f901d0e56056438c84870b2e19b410ec26909fa07f43c342119cf639941c68d1f001a0d5a103c2071c8d082605081c6840f16841a485e30b121bbc4f0843f0f32055414e87eb1cae090c3498c9483c3006c318801b1c9207841e18e4306ae179435c81e9807e079e1b682cf081e11bc27541e189e61234094870c8087010c0f38604808707840f4806d1cde39e47418e87192e101c10480431cce0e3446187e70fae09a427190a71cb1010e64b84070412010c1278e8520de20ac3fd84e31cb107a60f081e71cda39fc73c8025192a07a42848d8683d3082420381250876231c26f8e5683cf006c0f041e3871a0d5a0f0ce47051207843188e4883c3000c10641dd80ea01720ecc44b1d9107063848403040a244441e41a79ca2164c76a41a38146040c741407f89ba224420182090d6a17143f287af1efe1fbc43080710c6e256c219822f00fd067e1fb8fd28337)) (q (ReplayFast.packedGroup 6 0xafc051414d83de097c12d814c8147178c051414384b6050a0a6c0f1057e09ec37987190b063f020a1c1a1048602aa096c12d142d050612d876682572a4c3c141298b1e096c0d78172819716540f7825b04be00ac2368471138205640f980cb20920fb405f411f830a097c03d81ad035227040ac410784f20c8205bc30301e100e62ca80e8800720ec02680030692189c05b8129007601944a284c7023e07b44ba81070492097c078815902d2020402f812b0071041e15a80fb02b202048314003809a20ec4a28509098e25140328f87138220c40788159021a05a40408003098600e2001c1ed106203c40ac81690102041c00185208257130c1d9410d8b1e07bc12d868481a3288c06840cf821a033c2424129928e115a08fc2bd1375046e4a984ed038e0eac0a7404d869203ac2ca81ef04be096c078802b04f60134088c4a1051503c60ac81ed12c903ae4ba83931112004485540e9825205041ba40df86924052062c34908d5030e1b2883c8173098c05c40bf847e213a051c6f5014502ee7c58edc8173255441840b583fa168405240ab8b422292041c4fd010619fa052c6ef0106195c21a84170a821ed2051c12b0da501e637785e31f8201e40ba4093807e024a04ec2031195024e2f481e4811b157c27786f113cd01ce2c883430bf501ae2ca81b101bd01562c880c4809b046c12340418026059a017c06701d500861a4816080370194110401980263922004c0090752006a004c0090032325c00d80651926019c2f180548037002464f8019192e01946498067069200841db8c99005e324400d8c550f0616ec3e6401b8012006464b834900ca324c0338021076e32640098c8d003600bc648838d0dde168480e809f087e255421a8529090e087438c402f8012006464b80650286324a010c0130012323400d8021191e327c00c8c9700ca324c033834919361bbc80e812109aa00bc648859707ae1fcc1df8c550fda1cac39289c112aa02fc0ac82a90ce20c640e2402f8012006464b80651926019c0098c8d00360d2480e812109ee054c02684970411006630b8009801200640208e6f005e02ec1098e790b4634841a280131c92178c7ff81a301462a5c2c587331cce1fdc742402f8012010400c8e6f00263924052801b1cf2068c0178e850e5608040358e6707ae06dc74389c112aa05642f181a10dde19c4154819f0e4101ae00d8e7903460cac57a8e8707a206da00cc019002618c200cc0410c22006c30283a7003201ac039892480d7006400d804b009e076c26e86811d2224dc35a404f858a42840498ada80331e4400c801b00261a040358e611cd61fb42608fd70d6e1cac02789c112aa00541d081db02b2149c1cf84670802020408f8e8f07a2030a027c03b21420b1456d8913151e023200cc01b0c0a00640398925009e178c2d1806900ab1bbc1cd404f8b4601a42f18a970dde055434080b51cc100661d3804f0032006c0ed84dd00960152027c03b022e209c078401980360064027801b03b6004c377823709ba178c4aa815503ea0aa412180d307ee103420988d506361fa4055875f0a59013e2f18237013900661a2859d0b1a410457a83f102f611dc1f7816500320cac02781db09ba01563408e911cc224dc0ae404f89e22b6a021c2c502a9010600480130082010c0338e490036178c377804f00aa1f943f68f930e4a18641cd8e58809f019c00d8e79034604440278e588087004c3188013008602e41fe86811cc201ac1d287d7089a207a05cc04100ce178c37782390752019c2d0820a8087006c302404180ce002400980411c92006c73c832b0345010600986310086004c00d804100ce0da40a984870d02207c03587d68087004c00d804107fa019c2f1836902a6121c40f87d302de235406481da80830d0c03383690082010a035ce5109c6398202ace671cf21104742400980ca01ac0098e45001239541008055042a053202ac06500d601b46ec844700aa004c72280091caa14240ce80e900360d24195901d02a619ac24380b88013019403580550bd6004c722801b1cda26b473880e91ce600246ec84470a121e640ce86ef10b639d2074c065069216442fd83a301d501ae03380e90bca0ed402a8065002601aa0a1c06701ef16441fc40e980ce015403283490026168403481530656407424380430a960482035c53500850156032805500d60e9c72a405580d6004c02a801b0286390202ac06700d601547298e6507fa03dc3778349203a004c284889f0586065c13880bf024a061a02ac05500ce178c37783a90f3101560358e5707fa019c1a4901d0a1201b46c080e9024a062c02a8955030e3974090899702a1061e2d086ef06920edc0f5874e80d7019400981b900d6019c73a82150832053603380651cea004c722801b1cda100c10d84470a122704036819d027627e46ec406b80ca01ac731801304da39cc722801b1cda0f5c1a4901d0dde16842238509029a02fc0ce8dd905520494139406b80261424377826d0692407405f82a90b42053413b806b0036061c04d84c102421d8417042778dde09b41a4901d017e0aa42d0814d1afe374c0928277008a391a13bc26d1c9a390c1a4901d07ae09ce3ae84d5024109b62d08065088e09b4722874f013e12a41fb819d00ca08041a4814d09820b546ec426d869217ec1db85db0b42) (q (ReplayFast.packedGroup 6 0x2ce00980a900ee0d0c1a280351d460ff400380b30d7229dc26a8971058a27cc06e40358692004c0548345006a00f206ec58701aa04c206cc34506920176009803c806b02a400980770012003c10c8035049a0d2400980a900ee0ff4004800f0b0e03241a18345000e3a640448ec7016601740508933135101761a480130b0e03240548077001200d41268e99000e0172067c349068a0d1c10d84a7110102262b981d7163e1f8a02ec00f0e463eb438b8a4f06ba1f340c8818d03a6076476340358692004c054807707fa00240078587019200141a18007048e092451083010432022413881590102033c0d980350062156c2688b4f08f60172067c3470692004c1a18345000e3b1407785a5016634ba050cea71d660e3476240999a4e3a5474985b11d3501e614790b501b20c7c1434077803a1572020c00d12bd007600980650152328c00e8c57008232840068059194a01dc03c8453090e257c4168099195501e637785a10bc6037c02c8065096a12e420b809f024213940674077815200740208059194a315c650800d00ca328c1ef8cac80b3019427983750e16249c0ae84b50a5612341a8404181520104054801d18ae01946518059065632b41ef800b00f2002202cc077092e128402c87c9051a059203bc0a9003a315c0328ca3087e115c0a88cad0ae20f7c00580090b2a046a02cc0a9003a315c0328ca3090e128402c84510cd632b41ef86f700160f4400485951165016624b848701520194651845502a613547e580a11959007603280a919460ddc00e8ca10e5e16f423a8ff303fe329422984ed08e6125c0b2807719590076054801d0083184c652401d815201941a483b5003a32a405e804107ee01644bb404181520d2400e8ca9017a32ac1eb806519460ef43f18fb90fca3ea41b9848708a61164472840b001100761da80a906960194651801d0132094408f8040813302a403283f7013e25da00ec0a900ca328c1c685ad076a32ac1eb900907ee25dc12285e301be1684052801d0eaa02643d440cd82563a5201ec03d1d65031e14f82a302e50046193801104de03740668763018d05760ca845508ae12e41894153838e1152080c6ef0f220e84080415183c2114a0a7c0c11bed0536697892f003e0e3419e8ec4827b1a047614139947e2d2453c4133801e0022095c0030206395208bcd2b042e34c2077cebb1d663b1c7538ec5132e329a076cfcd1b3103ae23c8d3481c311cc0778d36807b1a0475c401d839a00f42f389550266073c0e88249041e007205dc0030bb10276081800301d90176059811717660174040809c816702cc12e80e10e29023601f808c8167098408b88b702b207e40c140a98006040c004409d83f61524823408d8bca079a042c3fd0fae1fb41cc881e805b165403d81f707e643742ee802c810719e45294079869203aa001c11f0005010e2c983430bf612f2001c0430b96010c001883b013a0904818809d1076000c0418043068e17a42358079011a03040598085017618cc468800d015102ee7828ee11dda16c46d640b3813a000c0418043068e17a423580791df63bf476e8eff1dce0e344cc8cb681531a041528e070d7636ba042c03f068e17a423580c1011204d40838f8704b605640f68521047a02140b8841d0afa02a41e7409d80860d1c2f4846b00f2000c41d8083013a02cc05d824100f220ec059820302a21a046b98d5f1aea1a1c63440bb9a9a35b46b582410406355c1c6862518c102ce001883b029e35ba04ec043048202ec04e808312f6080c02183470bd211ac001800d02563f4439280b282571a0478c8f3502563cc205dc09d010601e405d868112f233da05dc00d11cd027602182410006010c03c83470bd211ac041883b05de02744bd8003008601e41a385e908d6020c41d82ef013a080c0068f251e4e3c440958fd10e4a02ec7ed81c48257196c41582070ad102762f480c102ee3da47b88f291c6211a4095804b027a372c04e821511da33a2095c00d02563d1a041c093008501e603c80828087010c2f582c3100d01ae03588888253041c0784079825225d42c7813900f1010e02181438252163c7c389c10d0904e615f81ec8087000c021813911723bc209cc14d0b2a20ec00180430776055c09c88d1205e1a045328768827334fc77e8edd00ff00347c04043829a1654001883b0106050c02189070bfe00344bd865c8087050c041814d008604e441d88a90d02346403f8c6882a3000c41d83328273050c0a68083008616540ab8139040625ec00686810c8a1cfc37f865f120104e64738a650621010e2bf883b2142010c13486e90272053c10181810f02209431c8681080631a20a7c83b115104e60018139001a29944bd8310827316540bb885503021e0441286810ad23cdc20181388287020c0a68595000620ec0a18d611eb2063c78d4143810605342ca80031076053c0a18d6d1ad635bc6a683d7033631820a1c14302ee00340a88f291e4e3c9466280110096085404e865b080618bc10d8a52828725ec391814282a300347948e0d1e4e36d4792885b1989053e2ca857f000620ec850804304d21ba404e81810f0220940a78d6d1ad618d46b7414f83021e143c08fd7104a00347948f270c6a3c920a1c7cd1eda3dc45da8f2881073e1c0d082bf0286091c1388159035205b411880828147) (ReplayFast.packedGroup 6 0x3ae40148ecb074e3a840198049004a137402580351b41012600d82411d71006e0148ecb0066006c7288049001e015c01286a900ed015e03b8049003639440078033074e3a8431d8056809300a47658033074e3a840248025020a368411a807680933abc00d8e5100c2002c69b803300523b2c024848f078e3682030c03300523b2c2fa8025074e3a840358029074e3a8400d8e51008e08ac76a402980ca3ae41d38ea10066006c72880291d5e003c030806b9b4218ec03b40618d3e014e1ef80248053019475c801b1ca2184c0708028806737dc01d801b1ca200cc757800f029e00940298ecb095a436475c4053829e009400d8e5100663abc007806507be3ae2019c0531d72006c728814f004a00cc0708eca80670fec6fb80331b42006c728848f10a23f2c00582c509aa210c69b4053a17237da019c5031bed006e03b8033004a018476584f3003602446d0401b80a63ae41d38ea10066009430a8df700363abc31d869d001a0aa48058d3680c300cc012814f00a63ae4019802500ee0e9c750823500af04146d04053806609040124033874e3a8400d8eaf00ee081420180331d720954768860902be3b52019c0770806006c757815700660f441eb8ed5034e238403d81f71da206440be9048806701dc00d8eaf074e3a8430f8405071a214c768401b80663ae42ca801a806b038c03b40338066013476540338b2a0e9c750844700d63b44019814f004a0fec03b820505b620a4837811f1da900ce2ca8141012600941fd80330fca3ea42dc80b31b41009609e8ebb00ca3ac40128e47028600a47528ebd071a0d5c0068d2d004a20ec723402580523a9409e80251d7500c64008076805300a4761402580ca3ac4761803100a6074c761800f02ae1a0475d806d004a00d474b889d0586227c0e5807704d207f4457835706d61d1201ac349001e075c3918ebf042e00d2029c00f074e293c74b4011802207fc75f4035817a3af2018cd970d02142475d40298d023aec008816b1d7d008e131883080230044011802b08da046c088845680471654723800b08f234b2008c0230b2a391c008819280473f5c1a4901d00463af4013c58d012e254c11680be804720a476080651d62196c0088e97040e01da008c2750051001e0648eba800b16141a385870b020d141a180050692004c008815700060a140038327050606b406382650eda1d9c01881d300a6015c1778933052a0a84196807710de220c4438869111e21ec44b81490a160bdc10f8703097e066403c878f04ae022c3b9870f01ae0b3480980dc800f036c003809b20e1001e0088007000a1a540088003002601dc06d80b7004e0d141a38023006a01bc37c821b00c101be03b83450b0e0d1c2c2806f043609fc20b406f868a161c1a385850cae018602f8880806b0d241a285870ac21bec0728867006a018418588750162221450f86d280c30d241a285850a660c5201ac305060221d4057887e80470d1c1a283430692004c00880030b02161c14280b7004e01dc06e80db0b0a081401a8301060e1ab435984c5095e22ac02f80cf00c201bc0bc8022806b0044001834900260d0c01a8933068e0d0c1a480130022000c2c08587050a02dc01380db111602640fb80df1d4e3aec697807f1d8d037e03b8347068a0d0c1a480dd040a161c2c280df1d46215424786f90cae193c44984350a8210e42ab816481bf0d141a380df1d623ad45328d2a81bf01dc1a48343068a161c1a38585091e224c2b1855707ea223c06f8ec10df2195c455841681bf08641eb800d1a65037674c8e951d2e3a4c693800d00450266001834900260d0c1a2897510fa06ec04c8e9881b7160400880d983da413407840b780221604059cf870251026e2c0858700220a1400985ed016d01be20c8eb680c3262c760405f80be3ac42018eb680bf101c1fe8ec0806b0d241a182ee802302a41a38585006a026c00980b3001201dc037801101b204f41a38585006a026c0598009002601dc037801101b20aa41a1834509ba017c75183fd0fba1ae438e812305021a6a02fc0d909ba0aa40098345000e003c35480dd07a20f5c75a805f1a56117406d8061020e07e206dc2df01f6147444a405f800a001c06d850700bd037626e8013068a0efc7e187e908b211743af8d2b01ea042c3b740d98692004c1a183450b02001c1a38ea71d66003c06c405f83f2017c030808101f9036675d83fd0e461fb415b82bf077a11040ac83d11d8e15340fc904880df01dc154834906860d140038347102a049406c8ea71d663aec00783fd0e4604fc38987ed02163dfc1de806f07a2077206cc347068a0d0c1548815027a1374127850f001e3a8a064c3d71d8d02ce1a480130166006403b834900260d0c753800f068e3aec1a28eb307fa092412680070b0e1c8c3ee8f830fda13540e983bd02620f44040805e816703640098135102a0d1c2c28035013602cc127807681670d1c2c280350136092c0098e47026a004c1a183471d4a003c1a28eb104d2205424788af00ed00d600480a9068e004c2c380c9006a0d0c752800f058a0d141a38eb106923aec1258135102a01dc24788510cc60fdc0698ec0806b0d240098587019202a403b800906860d1400380351d4e3a4c75183fd01663aac0eb80dd07821fb439281c3055204d428c8d9281bb135416285030f11)))) (q (q (ReplayFast.packedGroup 6 0xdc0548023003e005c0088077040a101c01e802b1d52018c8378723105500ae1d38215005a01942ca80390056086c238813903de295c096868314a900f60168eab0072008428480751be608346ce40378046004400b80a90063019c03b82050c2601dc0168025010a1c9442b8eab0d5e012200fc0a90035005e0118017002602a47564017802e02a4009801a802f004401680a900263b4c00b806703ae1cc407540178b2a007a008c3a70022005c02683a70022005c01183a70006004c74940118046004c1d3803101523a4c03b83a70022349c005861300a500462de805b002100c60818e9e80470e9c01e8023002601bc74d4023807a00dc1d380a900263b3c01880170036184c01283d707f60ef43f18fb9128a27047c38bb5004634c2018c0a9007a004c7678037001e075c018403d806e00f4033808b00261c9c04bc6130049022e1c685530e4e01c60098076807b00dc0098003071a01dc2a9861300e900de01683a7006e055c001803d00263b4c74e801d071a230c2038579040a1f4c370900f1f4e2094038883d1312089c16581df0f3e21743d7403d806e000c016803c806f00b401b80a9007b004c766403780ce003c0f1402f874e0194066402d811600dc2c880e913c20e8c2ee8065069220fc2d080a9005e00940168103006e019401e408b819600da02cc059004900de08f80130bba01a41d38065069200dc0458103012e3a8c7498613004a14246c980991d5a0edc00e83fd010a1ce405a90c08133083403b408b806e004c0454037801201a401b80978c26076a01bc6130206004c00d8349017a003c0328fd700021c8c3bc87471f72025c01b8116812f004c08180250a120d2405e800f0bba01944aa809707be078c6cd8ecf013e16841fb80a5169a007204bc509002600941a480bd074e019474a8d95003a223475b874f029602aa048c3a7001e002c0248e9280ab02a475580551b25022e0548e42810f023c00e407f890e274a01dc03b1a5d01f613d810c80f7017c4bb4079864a028a03ac003004901be001810300cd01b680e8ec880c701b441d85091b2601b400d80771a5225140328ea317862f1c2f7861302b63e1c4e080251bd204340ac80d103da3aa4040806307a2043a036ce430d7200ec6f485091b2601541d38e9280ab00a475380651d46075c2f78157149e1ae403b86130e5600941fe820d122e3ab44e0895503fa16840848159055e13f201ec03d01ee3adc0218e4507e60844695800b130a00940348deb00aa3a54651888d0a12365201ac681006901a601d90a10bba0b144b88295023e044c366830d00d101ae1a284e080d30b1409a897121420a542ee811f00d204640ac4069852a0352030c0030051015e116859b0b2a097c015815908e206ac0b8823b129a02fa027c04900ee0ff41a4818b00162064004404980ee016c024850919f1012603b802d069202b402489c10e1a056c09d8d0b024a013c80e8223087d013e01a807707fa0ed4032821b1a6a26e4230868b0d0611b44c68a17136d01262c6832b0b3634d43018d27041a0084685402d83fe1644027802d0091013e0ff8077009e00842848d0b19f2083402a8d26809f18a40ff807707fa01940c5800b008600ba024c3f91a6900b60ff807707fa00b486e80090712002c3e8401f9382251406c401983a634bc006802501ce0f4400380191d66013c74c81bf00ee178403a83fd03fa1cd200cc00707523a64697800d004a01dc00c8ec9111a012200cc1d307a2001c1a08ec5004a0f541e983d7002a0d2c1a285a11266006c697800d17a62f5c2dd8001003e1fb441c8f8907120e441c183f70782136c3de85fd20aa00640ea825313b61b7c2da8696809f001c697800d1bde0094759800500ee1c8c3f687131efe05fc76485a1029901260258d98807700ec0028fcd009d011e74c80298d02006e02480351d5e011c765801b1dae16840148e511f0e015c75c83450f2217f40d383d7025e01f40d08da100ee37dc154812509ba1d7202bc0291ca200d475780471d96012402b86c91a6e003410c807680af01240238ecb006a3abc0148e5100363b5c0d3858f0b263b444b6807d1b420e3c6fb4049806a3abc0148e5100363b5c01282131d7201242c785931da20e3416b80ff07ee1f440068d371f0e028c13880228093006c76b81450049011e01a8eaf0092003469b80291ca2011c3644049808e006c76b80490cfa3b42024c0651d7200d40f18eae808f019475c80351d5e00a4728858f1da2069c2bf801b1dae078c0068d3700ee265c0f48024806b00a472885950686006c80e8ed68053006c76b85a1005200d475c80691d5e003c00283b71da21c8c1c6835710961f340c48eca806b00a400d8ed70b4201a4757800f068a021c1db804b1b42006c76b83450742040400a822504d6121c03b8df711c61faa019c4f70cd500a60198ecb1daa00a475c83a71d4208cc1ae8eaf0016184c69b802508ea3fcc22984d5125a01da019c0291d720e9c7508ed500363b5c2d085e30dde05541548033008e0e1c00785351d5d00ce1d38ea103ae070c3ca8fa90f36006c76b85a10bc61bbc6d081270b7208cc69b83f71d5e2554069822880530e9c7508ed503ae006c76b806504263b2c012807d0bc61bbc6fb815509ba0aa40e187c50f360f441eb8a6d1d5e124446a401b8036) (ReplayFast.packedGroup 5 0x7600e8021001d007601a800b0046005c00e81d70036009c012802b1d921cc40de8d2e8057002c0118017003a075c03b840511ee0f4457a8ec4804f008c0798016804700d4005801d03ae01dc0158025004e008c1a1806c804f002c013801d0b1a00d476281b512da3b22015c105004f002c00e81d7006a3664013802507ce006c06085e91bde27741fb87311a5e186c03b81c11236245a013c00b003a0ed41b481d7074e006c398803b1bde01dc1fe891703fa129c2d085e306560292011c40510be15e2010c00b074e08cc023401f802a2d4200ec00b074e011a00bc00b013a002c02e401184be0bc2007c90b001702a4009802d001601dc0328eb50c26009400b801d1d56003c1fe801100a229da005c0130c26009400f8017034a184c01680170016055c0088021006612aa010c01f003a005c009802d0a12015200fc613002e0e9c00e80131d26003c03b80651d2a00b474e841b00490076008800b0b1a19f2005c00b005a005c0ab801300220d24022901d004a013c2cb400b802e007c005801d0026019475184791a55007e0098011005a007c0228024803f0074009801f00ee01940478ea2803f00442d0802d002e055c0098077074e01942f180450cd6029421f8033004a076c26a85ed0952013c0d0811d1b29007600b800f003a078c00b800f002600b4766895f012d00760098065005a3ad400b83a704663a5200bc0090006004c00f801d002e016200fc009003e004c001807707fa00442f1802d018a19ac03f843e803f002400180130022006c00e8017005a019475a8ea31a560034234866b09aa21c200ec04d0011005e00480110b42000c0098017074e019480586c9201a2394154857f0c26009400e80a5096e034a00ec011005a014200bc013000601dc008802d074e019474e8e95002e0074749808d004a265c4728e9a803b058c00bc01300060e9c693802d00060e9c0098e9d0022184c01280651d2a013c0208e928023004c00f80110b36092c15f88db048e005c2c683a30baa1af402b8266802f007c12582bf11b600440868613002e01bc0128509003e42840ed8067086e121c123824d04960aa401683a700ca007403d80211d3a3a4c048895e8043015432980891da5007e3098017003e019c0818021002e007c0338013074e00940138e93001e008a013c0130042005c00f802700623ab2013c013004a005c00f8067001e021a011c02d074e051a010c0270021007e008858f03de097c03e40178026007c01740118026005c008801f80ca02a475b801d040a0e9c10a80650042184c28488a11bd6086c02f89f91b29005e0088065074e004c06640118026)) (q (ReplayFast.packedGroup 4 0x2400580031215001e0048061001a047c00580030036001c00580031f0e270405c87f31a5d003606080050016000c0828d990482005c03b8def002a3b2431d869d001a0aa48058d2e802b07247c3807901fe06841388243106100161d38015000a02ec0098029002b002c0028e590006004c74c400f800600d2002c01302060006014800b0002009400e8ec7026e135401f83eb074e3a640608def000a3a9c0ab8133068e0a2404a84f5021601dc46f80ec800b002c0008025003a261476340018016007476383a702ae0ed40008ea7068616440028d9921ba0e242fd8ec9001e005c1fd80f90fa6403c03481db00ee129c860400f8016007411b8ec6800b002c0258017003a3b1c0008ea70b220ed41d38e9902ae43741c48077207208bc3e9807300d23e9c0b78ec91236030c0ed400180160e9c74c834b002a005c0ab800f02660004002875100e100161a680a700e100060078029002a002c00e8ec702ae04cc0008fb9132a028400280bc802b002c1da8157003a00a4763806903b6003c09980151a5e169c00f801902290056005801d1d8e1cac1da815700d2076c4e0895502b2005426a800b0096366400e8ec70bba01ac1da815700d2076c1d08ca704d6223476440158016012c6cc85a7003a3b1c00a8ca711be2d440f8808104b1) (q (ReplayFast.packedGroup 2 0x240018007002600547638ec51d92196c0068075000a005c1fd859503de097c12d80f1043608542538329010500560048043000d001600382370012001c2ca8343203a002c00280090006001c0098ec71d8a003403a8ec90cb6005482988f71236100c22d40158012000c038400d8012024c003c013000e) (ReplayFast.packedGroup 1 0x152004c00080030012001c009800e8007002400380030b2a07bc12d89c10021000e00480070b2a0d0c80e800b074e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35516 : (runProg 6 (evenMask 217) (s35516,get4 s35516 0) p35516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h68 h70 h71 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35516 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3733,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1160,Z5422,Z1160,Z1160⟩,⟨Z1992,(R Z6481 u122 122),Z1992,Z1992⟩,⟨Z2763,Z7428,Z2763,Z2763⟩⟩,⟨⟨(R u70 (R u68 Z391 68) 70),Z4392,(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5648,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R Z2186 u122 122),(R Z7074 u71 71),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7543 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R Z665 u73 73),Z5053,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1599 96),(R Z5943 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z7180,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7670 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5227,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1813,Z6316,Z1813,Z1813⟩,⟨(R u113 Z2509 113),Z7308,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3818,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1209 32),Z5486,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z6572,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2783,(R Z7458 u122 122),Z2783,Z2783⟩⟩,⟨⟨Z504,Z4750,Z504,Z504⟩,⟨(R u96 Z1452 96),Z5733,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2227 123),(R Z7097 u71 71),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 Z3035 123),(R Z7575 u122 122),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z720,Z5070,Z720,Z720⟩,⟨(R u32 Z1636 32),(R Z6138 u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),Z7208,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z7744,Z3326,Z3326⟩⟩,⟨⟨Z1019,Z5263,Z1019,Z1019⟩,⟨(R u68 Z1853 68),Z6362,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z7329 u122 122),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3860,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1247 96),Z5547,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z6636,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2822,Z7489,Z2822,Z2822⟩⟩,⟨⟨Z555,Z4808,Z555,Z555⟩,⟨(R u89 Z1509 89),Z5793,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2269 112),(R Z7128 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 Z3133 125),Z7608,(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨(R Z774 u71 71),Z5138,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1658 96),Z6194,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z7232,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,(R Z7773 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5297,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6404,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2668,Z7371,Z2668,Z2668⟩,Z3619⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3884,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u89 Z1339 89),Z5576,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2150,(R Z7046 u71 71),Z2150,Z2150⟩,⟨Z2862,(R Z7509 u122 122),Z2862,Z2862⟩⟩,⟨⟨(R u68 Z605 68),Z4910,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1549 96),Z5837,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2319 u61 61),(R Z7148 u71 71),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3184,Z7648,Z3184,Z3184⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5177,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1760 u66 66),Z6264,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2473 112),Z7265,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3447,Z7808,Z3447,Z3447⟩⟩,⟨⟨Z1122,Z5362,Z1122,Z1122⟩,⟨(R u70 Z1954 70),Z6436,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u113 Z2714 113),Z7406,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3758,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨Z1167,Z5430,Z1167,Z1167⟩,⟨Z1997,Z6536,Z1997,Z1997⟩,⟨Z2770,Z7444,Z2770,Z2770⟩⟩,⟨⟨Z459,Z4512,Z459,Z459⟩,⟨(R u32 Z1424 32),Z5658,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2191,(R Z7078 u71 71),Z2191,Z2191⟩,⟨(R u57 Z2952 57),(R Z7549 u122 122),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z670 u73 73),Z5058,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1603 96),(R Z6110 u71 71),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z7185 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7678,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z984 u81 81),Z5231,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1818,Z6322,Z1818,Z1818⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7313,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3509⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3824,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1216 32),Z5503,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),Z6586,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2787,Z7464,Z2787,Z2787⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4757,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1466,Z5746,Z1466,Z1466⟩,⟨(R u123 Z2231 123),(R Z7101 u71 71),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3045 123),Z7591,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z737,Z5083,Z737,Z737⟩,⟨(R u96 Z1645 96),(R Z6148 u71 71),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z7217,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7750,Z3333,Z3333⟩⟩,⟨⟨(R u68 Z1027 68),Z5267,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1858,Z6369,Z1858,Z1858⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7337,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3564⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3864,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5555,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u57 Z2086 57),Z6656,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2831,Z7494,Z2831,Z2831⟩⟩,⟨⟨(R Z560 u73 73),Z4821,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1520 32),Z5811,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R Z7132 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 Z3151 125),Z7614,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5142,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6208,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2437 112),Z7248,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3417,Z7782,Z3417,Z3417⟩⟩,⟨⟨Z1082,Z5305,Z1082,Z1082⟩,⟨Z1919,Z6412,Z1919,Z1919⟩,⟨Z2672,Z7378,Z2672,Z2672⟩,Z3635⟩⟩,⟨⟨⟨Z310,Z4096,Z310,Z310⟩,⟨Z1360,Z5582,Z1360,Z1360⟩,⟨Z2156,(R (R Z7050 u71 71) u122 122),Z2156,Z2156⟩,⟨Z2867,Z7527,Z2867,Z2867⟩⟩,⟨⟨Z621,Z4926,Z621,Z621⟩,⟨(R u96 Z1559 96),Z5859,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u125 Z2329 125),(R Z7154 u71 71),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3211,Z7654,Z3211,Z3211⟩⟩,⟨⟨Z924,Z5185,Z924,Z924⟩,⟨Z1765,Z6274,Z1765,Z1765⟩,⟨(R u112 Z2477 112),(R Z7269 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3454,Z7819,Z3454,Z3454⟩⟩,⟨⟨Z1130,Z5380,Z1130,Z1130⟩,⟨(R u70 Z1959 70),Z6458,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7413,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3762,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1195 u71 71),Z5472,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2017,Z6544,Z2017,Z2017⟩,⟨Z2775,Z7448,Z2775,Z2775⟩⟩,⟨⟨Z475,Z4620,Z475,Z475⟩,⟨(R u32 Z1431 32),Z5692,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2207,(R Z7085 u71 71),Z2207,Z2207⟩,⟨Z2959,(R Z7561 u122 122),Z2959,Z2959⟩⟩,⟨⟨(R Z692 u6 6),Z5062,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1607 96),(R Z6118 u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z7194,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z7734,Z3318,Z3318⟩⟩,⟨⟨Z989,Z5247,Z989,Z989⟩,⟨Z1832,Z6330,Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z7320,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3515⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3829,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u96 Z1229 96),Z5508,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6604,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2807,Z7470,Z2807,Z2807⟩⟩,⟨⟨Z519,Z4769,Z519,Z519⟩,⟨(R (R Z1489 u25 25) u61 61),Z5764,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u48 Z2247 48),(R Z7108 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7597,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z741,Z5101,Z741,Z741⟩,⟨(R u96 Z1649 96),(R (R Z6160 u71 71) u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),Z7221,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3341,(R Z7756 u122 122),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1031 68),Z5284,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u68 Z1864 68),Z6374,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2646,Z7353,Z2646,Z2646⟩,Z3595⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3874,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1325,Z5561,Z1325,Z1325⟩,⟨Z2110,(R Z6680 u122 122),Z2110,Z2110⟩,⟨Z2836,(R Z7498 u122 122),Z2836,Z2836⟩⟩,⟨⟨Z565,Z4867,Z565,Z565⟩,⟨(R u32 Z1531 32),Z5815,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R Z7138 u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z7620 u122 122),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5146,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1730,(R Z6224 u122 122),Z1730,Z1730⟩,⟨(R u48 Z2461 48),Z7253,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3433,(R Z7788 u122 122),Z3433,Z3433⟩⟩,⟨⟨(R Z1094 u81 81),Z5311,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1924,Z6420,Z1924,Z1924⟩,⟨Z2676,(R Z7389 u122 122),Z2676,Z2676⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4172,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5586,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2167,(R Z7061 u71 71),Z2167,Z2167⟩,⟨Z2873,Z7533,Z2873,Z2873⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4936,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5870,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u125 Z2337 125),(R (R Z7160 u71 71) u122 122),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨(R u125 (R u123 Z3249 123) 125),Z7660,(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5192,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6284 u122 122),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z7278,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3465,(R Z7827 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u70 Z1137 70),Z5389,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1968 70),Z6465,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2748,Z7417,Z2748,Z2748⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3795,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u71 71),Z5479,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2026 u71 71),Z6554,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨Z2779,Z7454,Z2779,Z2779⟩⟩,⟨⟨(R Z484 u9 9),Z4720,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1445 96),Z5712,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,(R Z7089 u71 71),Z2219,Z2219⟩,⟨(R u123 Z3030 123),Z7571,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R u70 Z705 70),Z5066,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1628 32),(R Z6130 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R Z7199 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,(R Z7738 u122 122),Z3322,Z3322⟩⟩,⟨⟨(R Z1010 u4 4),Z5259,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1846,(R Z6340 u122 122),Z1846,Z1846⟩,⟨(R u113 Z2602 113),Z7325,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3849,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1241 96),Z5534,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z6616,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7476 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4779,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u125 Z1501 125),Z5785,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u48 Z2255 48),(R Z7112 u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3077 u59 59),(R Z7602 u122 122),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z749,Z5116,Z749,Z749⟩,⟨(R u96 Z1654 96),Z6182,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z7228,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3390,Z7769,Z3390,Z3390⟩⟩,⟨⟨Z1042,Z5290,Z1042,Z1042⟩,⟨(R (R Z1892 u33 33) u53 53),Z6388,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2661,Z7357,Z2661,Z2661⟩,Z3615⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3878,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1333,Z5569,Z1333,Z1333⟩,⟨Z2136,(R Z7041 u71 71),Z2136,Z2136⟩,⟨Z2840,Z7505,Z2840,Z2840⟩⟩,⟨⟨(R Z591 u4 4),Z4900,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1535 32),Z5833,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2308,(R (R Z7142 u71 71) u122 122),Z2308,Z2308⟩,⟨Z3176,Z7643,Z3176,Z3176⟩⟩,⟨⟨Z894,Z5160,Z894,Z894⟩,⟨(R (R Z1737 u33 33) u50 50),Z6248,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2468 48),Z7259,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3439,Z7799,Z3439,Z3439⟩⟩,⟨⟨Z1113,Z5336,Z1113,Z1113⟩,⟨Z1932,Z6424,Z1932,Z1932⟩,⟨Z2680,Z7402,Z2680,Z2680⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),Z4236,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R u89 Z1398 89),Z5624,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2180,(R Z7069 u71 71),Z2180,Z2180⟩,⟨Z2888,Z7539,Z2888,Z2888⟩⟩,⟨⟨Z646,Z5001,Z646,Z646⟩,⟨(R u32 Z1578 32),Z5903,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u125 Z2341 125),Z7175,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨(R u123 Z3255 123),(R Z7664 u122 122),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z941,Z5214,Z941,Z941⟩,⟨Z1798,Z6302,Z1798,Z1798⟩,⟨(R u112 Z2485 112),Z7294,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3495,(R Z7843 u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u70 Z1141 70),Z5413,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1980,Z6472,Z1980,Z1980⟩,⟨(R (R Z2755 u50 50) u53 53),Z7424,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,Z5423,Z1161,Z1161⟩,⟨Z1993,(R Z6482 u122 122),Z1993,Z1993⟩,⟨Z2764,Z7429,Z2764,Z2764⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z4396,(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,⟨Z1413,Z5649,Z1413,Z1413⟩,⟨(R Z2187 u122 122),(R Z7075 u71 71),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2947 57),Z7546,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z666 u73 73),Z5055,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1600 96),(R Z6102 u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z7181,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7673,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z967,Z5228,Z967,Z967⟩,⟨Z1814,Z6318,Z1814,Z1814⟩,⟨(R u113 Z2511 113),Z7310,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3820,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u32 Z1210 32),Z5487,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),Z6576,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2784,Z7461,Z2784,Z2784⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4751,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1456 96),Z5743,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2228,(R Z7098 u71 71),Z2228,Z2228⟩,⟨(R u123 Z3042 123),Z7588,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z724,Z5071,Z724,Z724⟩,⟨(R u32 Z1642 32),(R Z6140 u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z7211,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,(R Z7745 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z1021 68),Z5264,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1854 68),Z6364,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2613 113),Z7333,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3861,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1281 89),Z5548,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2073 112),Z6638,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2823,Z7491,Z2823,Z2823⟩⟩,⟨⟨Z556,Z4812,Z556,Z556⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5794,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u112 Z2273 112),(R Z7129 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 Z3145 125),(R Z7609 u122 122),(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨(R Z775 u71 71),Z5139,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6196,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),Z7233,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,Z7776,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5298,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z6409,Z1899,Z1899⟩,⟨Z2669,Z7372,Z2669,Z2669⟩,Z3620⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3885,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u89 Z1341 89),Z5578,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2153,(R Z7047 u71 71),Z2153,Z2153⟩,⟨Z2864,Z7522,Z2864,Z2864⟩⟩,⟨⟨(R u68 Z606 68),Z4916,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1556 96),Z5848,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,(R (R Z7149 u71 71) u122 122),Z2326,Z2326⟩,⟨(R u125 Z3192 125),(R Z7649 u122 122),(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5178,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1761 u66 66),Z6266,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2474 112),Z7266,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3449,(R Z7809 u122 122),Z3449,Z3449⟩⟩,⟨⟨(R u70 Z1124 70),Z5368,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1955,(R Z6440 u122 122),Z1955,Z1955⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7407,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1178,Z5442,Z1178,Z1178⟩,⟨Z2006,Z6538,Z2006,Z2006⟩,⟨Z2771,Z7445,Z2771,Z2771⟩⟩,⟨⟨Z470,Z4528,Z470,Z470⟩,⟨(R u32 Z1425 32),Z5671,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2198,(R (R Z7079 u71 71) u122 122),Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z7553,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,Z5059,Z671,Z671⟩,⟨(R u96 Z1604 96),(R Z6112 u71 71),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z7189,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7679 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z985 u81 81),Z5233,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1819,Z6323,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z7314,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3825,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1218 32),Z5504,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),Z6588,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2795,(R Z7465 u122 122),Z2795,Z2795⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4760,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1480,Z5749,Z1480,Z1480⟩,⟨(R u123 Z2232 123),(R Z7102 u71 71),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7592,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z738,Z5091,Z738,Z738⟩,⟨(R u96 Z1646 96),(R Z6152 u71 71),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z7218,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R Z7751 u122 122),Z3335,Z3335⟩⟩,⟨⟨Z1028,Z5272,Z1028,Z1028⟩,⟨(R u68 Z1859 68),Z6370,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2617 113),Z7338,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3866,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5558,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u57 Z2089 57),Z6660,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2833,Z7495,Z2833,Z2833⟩⟩,⟨⟨(R Z561 u73 73),Z4848,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1521 32),Z5812,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R Z7133 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7615 u122 122),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5143,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,⟨(R u48 Z2456 48),Z7249,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3424,Z7783,Z3424,Z3424⟩⟩,⟨⟨(R Z1090 u81 81),Z5306,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1920,Z6414,Z1920,Z1920⟩,⟨Z2673,Z7379,Z2673,Z2673⟩,Z3639⟩⟩,⟨⟨⟨Z320,Z4124,Z320,Z320⟩,⟨(R Z1381 u25 25),Z5583,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2159,(R Z7055 u71 71),Z2159,Z2159⟩,⟨Z2869,(R Z7528 u122 122),Z2869,Z2869⟩⟩,⟨⟨Z622,Z4929,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5864,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,(R (R Z7155 u71 71) u122 122),Z2332,Z2332⟩,⟨(R (R Z3234 u59 59) u61 61),Z7655,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z927,Z5186,Z927,Z927⟩,⟨Z1770,Z6278,Z1770,Z1770⟩,⟨(R u112 Z2478 112),Z7272,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,(R Z7820 u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u70 Z1131 70),Z5381,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1960 70),Z6460,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u125 (R u113 Z2725 113) 125),Z7414,(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3763,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1196,Z5473,Z1196,Z1196⟩,⟨Z2020,Z6548,Z2020,Z2020⟩,⟨Z2776,Z7449,Z2776,Z2776⟩⟩,⟨⟨Z477,Z4652,Z477,Z477⟩,⟨(R u32 Z1432 32),Z5704,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u59 59),(R Z7086 u71 71),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z2962,Z7568,Z2962,Z2962⟩⟩,⟨⟨(R Z695 u6 6),Z5063,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1608 96),(R Z6120 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z7195,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7735,Z3319,Z3319⟩⟩,⟨⟨Z990,Z5253,Z990,Z990⟩,⟨(R Z1843 u4 4),Z6334,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2555 113),Z7322,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3830,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u96 Z1232 96),Z5513,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z6608,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7471 u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z4770,Z522,Z522⟩,⟨(R u89 Z1497 89),Z5765,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2248 48),(R Z7109 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7598,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z742,Z5104,Z742,Z742⟩,⟨(R u96 Z1650 96),Z6170,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),Z7222,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,Z7759,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1034 68),Z5287,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1865,Z6380,Z1865,Z1865⟩,⟨Z2647,Z7354,Z2647,Z2647⟩,Z3596⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3875,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1327,Z5562,Z1327,Z1327⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6692 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2837,Z7502,Z2837,Z2837⟩⟩,⟨⟨(R Z586 u4 4),Z4875,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1532 32),Z5816,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R Z7139 u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7623,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5147,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6238,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z7254 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3434,(R Z7791 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z1095,Z5312,Z1095,Z1095⟩,⟨Z1925,Z6421,Z1925,Z1925⟩,⟨Z2677,Z7398,Z2677,Z2677⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4192,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u123 Z1395 123),Z5597,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2169,(R Z7063 u71 71),Z2169,Z2169⟩,⟨Z2876,Z7534,Z2876,Z2876⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4965,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5871,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u125 Z2338 125),(R Z7163 u71 71),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨(R u125 (R u123 Z3250 123) 125),Z7661,(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5197,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6294,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z7280 u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,Z7833,Z3488,Z3488⟩⟩,⟨⟨(R u70 Z1138 70),Z5393,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1969 70),Z6466,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2749,Z7418,Z2749,Z2749⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1200 u71 71),Z5480,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R Z2027 u71 71),Z6556,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2780,Z7455,Z2780,Z2780⟩⟩,⟨⟨Z497,Z4728,Z497,Z497⟩,⟨(R u96 Z1446 96),Z5720,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2223 123),(R Z7090 u71 71),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3031 123),Z7572,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R u70 Z706 70),Z5067,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1629 32),(R Z6132 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z7202,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,Z7741,Z3323,Z3323⟩⟩,⟨⟨(R Z1014 u4 4),Z5260,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1847,Z6352,Z1847,Z1847⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7326,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3854,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1242 96),Z5537,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),(R Z6618 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2817,Z7479,Z2817,Z2817⟩⟩,⟨⟨Z543,Z4782,Z543,Z543⟩,⟨(R u89 Z1503 89),Z5787,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2259 48),(R Z7113 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3078,Z7605,Z3078,Z3078⟩⟩,⟨⟨(R Z771 u71 71),Z5127,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u96 Z1655 96),Z6184,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z7229,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3392,Z7770,Z3392,Z3392⟩⟩,⟨⟨Z1044,Z5291,Z1044,Z1044⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6390 u122 122),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2664,(R Z7359 u122 122),Z2664,Z2664⟩,Z3616⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3879,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u89 Z1335 89),Z5570,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2144,(R Z7043 u71 71),Z2144,Z2144⟩,⟨Z2841,Z7506,Z2841,Z2841⟩⟩,⟨⟨(R u68 Z593 68),Z4902,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u96 Z1546 96),Z5834,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,(R Z7145 u71 71),Z2310,Z2310⟩,⟨(R Z3180 u61 61),Z7644,(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z895,Z5164,Z895,Z895⟩,⟨Z1749,Z6254,Z1749,Z1749⟩,⟨(R u48 Z2469 48),Z7260,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3443,Z7803,Z3443,Z3443⟩⟩,⟨⟨(R Z1116 u6 6),Z5338,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R Z1948 u6 6),Z6428,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2708 113),Z7403,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3654⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4288,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5628,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R Z2183 u122 122),(R Z7070 u71 71),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2890,Z7540,Z2890,Z2890⟩⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5930,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2343,Z7176,Z2343,Z2343⟩,⟨(R u123 Z3256 123),Z7667,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5217,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1800,Z6304,Z1800,Z1800⟩,⟨(R u112 Z2487 112),Z7297,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3496⟩,⟨⟨Z1143,Z5414,Z1143,Z1143⟩,⟨Z1989,Z6476,Z1989,Z1989⟩,⟨(R (R Z2756 u50 50) u53 53),Z7425,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1164,Z5427,Z1164,Z1164⟩,⟨Z1994,(R Z6484 u122 122),Z1994,Z1994⟩,⟨Z2768,Z7430,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z395 70),Z4400,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u32 Z1419 32),Z5651,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u122 122),(R Z7076 u71 71),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2949 57),Z7547,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z667 u73 73),Z5056,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1601 96),(R Z6106 u71 71),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),Z7182,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7674,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z968,Z5229,Z968,Z968⟩,⟨Z1815,Z6320,Z1815,Z1815⟩,⟨(R u113 Z2513 113),Z7311,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3821,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u32 Z1212 32),Z5493,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),Z6580,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2785,Z7462,Z2785,Z2785⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4753,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1457 96),Z5744,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2229 123),(R Z7099 u71 71),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 Z3043 123),Z7589,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z735,Z5072,Z735,Z735⟩,⟨(R u96 Z1643 96),(R Z6142 u71 71),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,(R Z7212 u122 122),Z2401,Z2401⟩,⟨Z3328,Z7748,Z3328,Z3328⟩⟩,⟨⟨Z1022,Z5265,Z1022,Z1022⟩,⟨Z1856,Z6366,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z7335,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5550,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),Z6640,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2827,Z7492,Z2827,Z2827⟩⟩,⟨⟨Z557,Z4818,Z557,Z557⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5798,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u112 Z2274 112),(R Z7130 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u125 Z3146 125),Z7612,(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩,⟨⟨Z777,Z5140,Z777,Z777⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6198,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),Z7234,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,Z7777,Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5303,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1901,Z6410,Z1901,Z1901⟩,⟨Z2670,Z7373,Z2670,Z2670⟩,Z3632⟩⟩,⟨⟨⟨Z308,Z3886,Z308,Z308⟩,⟨Z1347,Z5579,Z1347,Z1347⟩,⟨Z2154,(R Z7048 u71 71),Z2154,Z2154⟩,⟨Z2865,Z7523,Z2865,Z2865⟩⟩,⟨⟨Z614,Z4920,Z614,Z614⟩,⟨(R u96 Z1557 96),Z5849,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 Z2327 125),(R Z7152 u71 71),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u125 Z3193 125),Z7652,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z920,Z5183,Z920,Z920⟩,⟨(R Z1762 u66 66),Z6267,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2475 112),Z7267,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3451,(R Z7812 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u70 Z1127 70),Z5374,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1956,Z6454,Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z7408 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,Z5453,Z1181,Z1181⟩,⟨Z2009,Z6540,Z2009,Z2009⟩,⟨Z2773,Z7446,Z2773,Z2773⟩⟩,⟨⟨Z471,Z4536,Z471,Z471⟩,⟨(R u32 Z1426 32),Z5679,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,(R Z7082 u71 71),Z2200,Z2200⟩,⟨(R u57 Z2956 57),(R Z7554 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z677,Z5060,Z677,Z677⟩,⟨(R u96 Z1605 96),(R Z6114 u71 71),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),Z7190,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7682 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z986 u81 81),Z5239,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1821,Z6324,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z7316,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3827,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1219 32),Z5505,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),(R Z6592 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2796,Z7468,Z2796,Z2796⟩⟩,⟨⟨Z512,Z4763,Z512,Z512⟩,⟨(R Z1487 u25 25),Z5757,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u123 Z2235 123),(R Z7103 u71 71),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7593,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z739,Z5097,Z739,Z739⟩,⟨(R u96 Z1647 96),(R Z6154 u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z7219,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z7754,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z1029 68),Z5276,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1860 68),Z6371,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2628,Z7339,Z2628,Z2628⟩,Z3589⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3868,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1307,Z5559,Z1307,Z1307⟩,⟨(R u57 Z2095 57),(R Z6664 u122 122),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2834,Z7496,Z2834,Z2834⟩⟩,⟨⟨(R Z562 u73 73),Z4851,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1522 32),Z5813,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R (R Z7134 u71 71) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7618,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5144,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1723,Z6216,Z1723,Z1723⟩,⟨(R u48 Z2457 48),Z7250,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3427,(R Z7784 u122 122),Z3427,Z3427⟩⟩,⟨⟨(R Z1091 u81 81),Z5308,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1922,Z6416,Z1922,Z1922⟩,⟨Z2674,(R Z7380 u122 122),Z2674,Z2674⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4148,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5584,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2164,(R Z7056 u71 71),Z2164,Z2164⟩,⟨Z2870,Z7531,Z2870,Z2870⟩⟩,⟨⟨Z628,Z4930,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5865,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 Z2333 125),(R Z7158 u71 71),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R Z3235 u61 61),Z7656,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5189,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6280,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z7273,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,Z7823,Z3456,Z3456⟩⟩,⟨⟨(R u70 Z1133 70),Z5386,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1962,Z6462,Z1962,Z1962⟩,⟨(R u113 Z2726 113),Z7415,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3764,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1197 u71 71),Z5477,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z2024,Z6550,Z2024,Z2024⟩,⟨Z2777,(R Z7450 u122 122),Z2777,Z2777⟩⟩,⟨⟨Z478,Z4656,Z478,Z478⟩,⟨(R u96 Z1440 96),Z5706,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,(R Z7087 u71 71),Z2217,Z2217⟩,⟨Z2965,Z7569,Z2965,Z2965⟩⟩,⟨⟨(R Z697 u6 6),Z5064,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1624,(R Z6122 u71 71),Z1624,Z1624⟩,⟨(R u112 Z2377 112),Z7196,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z7736,Z3320,Z3320⟩⟩,⟨⟨Z991,Z5257,Z991,Z991⟩,⟨(R Z1844 u4 4),Z6336,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2558 113),Z7323,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3831,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u96 Z1236 96),Z5516,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z6612,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7474,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z4773,Z531,Z531⟩,⟨(R u89 Z1498 89),Z5767,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2249 48),(R Z7110 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3068,Z7600,Z3068,Z3068⟩⟩,⟨⟨Z743,Z5107,Z743,Z743⟩,⟨(R u96 Z1651 96),Z6174,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),Z7223,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,(R Z7760 u122 122),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1035 68),Z5288,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1871,Z6384,Z1871,Z1871⟩,⟨Z2648,Z7355,Z2648,Z2648⟩,Z3613⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3876,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R Z1329 u25 25),Z5563,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7039 u71 71),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2838,Z7503,Z2838,Z2838⟩⟩,⟨⟨Z588,Z4878,Z588,Z588⟩,⟨(R u32 Z1533 32),Z5823,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z7140 u71 71),Z2295,Z2295⟩,⟨Z3158,(R Z7624 u122 122),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5152,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6244,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z7257,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3436,Z7797,Z3436,Z3436⟩⟩,⟨⟨Z1100,Z5313,Z1100,Z1100⟩,⟨Z1929,Z6422,Z1929,Z1929⟩,⟨Z2678,Z7399,Z2678,Z2678⟩,Z3649⟩⟩,⟨⟨⟨Z353,Z4200,Z353,Z353⟩,⟨(R u123 Z1396 123),Z5603,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2171,(R (R Z7065 u71 71) u122 122),Z2171,Z2171⟩,⟨Z2879,Z7535,Z2879,Z2879⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4971,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z5872,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2339,(R (R Z7164 u71 71) u122 122),Z2339,Z2339⟩,⟨(R u125 Z3252 125),Z7662,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5203,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1796,Z6298,Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R Z7284 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3489,(R Z7834 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z1139,Z5394,Z1139,Z1139⟩,⟨Z1971,Z6467,Z1971,Z1971⟩,⟨Z2750,Z7419,Z2750,Z2750⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z3810,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1203 32),Z5484,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2028 u71 71),(R Z6560 u122 122),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2781,Z7456,Z2781,Z2781⟩⟩,⟨⟨Z498,Z4732,Z498,Z498⟩,⟨(R u96 Z1450 96),Z5724,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2225 123),(R Z7091 u71 71),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 Z3032 123),Z7573,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R u70 Z714 70),Z5068,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u32 Z1632 32),(R Z6134 u71 71),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2387 112),Z7203,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,Z7742,Z3324,Z3324⟩⟩,⟨⟨(R Z1015 u4 4),Z5261,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1848 68),Z6354,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2604 113),Z7327,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3858,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u96 Z1244 96),Z5543,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),(R Z6620 u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2820,(R Z7480 u122 122),Z2820,Z2820⟩⟩,⟨⟨Z546,Z4783,Z546,Z546⟩,⟨(R u89 Z1504 89),Z5788,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2260 48),(R Z7114 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 Z3087 123),Z7606,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R Z772 u71 71),Z5133,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u96 Z1656 96),Z6186,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z7230,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,Z7771,Z3393,Z3393⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5292,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6392 u122 122),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2665,Z7363,Z2665,Z2665⟩,Z3617⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3880,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u89 Z1336 89),Z5573,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2145,(R Z7044 u71 71),Z2145,Z2145⟩,⟨Z2856,Z7507,Z2856,Z2856⟩⟩,⟨⟨(R u68 Z599 68),Z4903,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1547 96),Z5835,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,(R Z7146 u71 71),Z2313,Z2313⟩,⟨(R Z3181 u61 61),Z7645,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5167,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1750,Z6256,Z1750,Z1750⟩,⟨(R u48 Z2471 48),Z7261,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3445,Z7804,Z3445,Z3445⟩⟩,⟨⟨(R Z1119 u6 6),Z5339,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1950 u6 6),Z6432,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7404,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,Z3656⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4344,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u89 Z1400 89),Z5630,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2184,(R Z7072 u71 71),Z2184,Z2184⟩,⟨Z2891,Z7541,Z2891,Z2891⟩⟩,⟨⟨Z658,Z5028,Z658,Z658⟩,⟨(R u32 Z1581 32),Z5934,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z7178,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7668,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5221,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z6310,Z1809,Z1809⟩,⟨(R u113 Z2506 113),Z7301,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨Z1148,Z5416,Z1148,Z1148⟩,⟨Z1990,Z6478,Z1990,Z1990⟩,⟨(R (R Z2757 u50 50) u53 53),Z7426,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,Z5429,Z1165,Z1165⟩,⟨Z1996,Z6534,Z1996,Z1996⟩,⟨Z2769,(R Z7431 u122 122),Z2769,Z2769⟩⟩,⟨⟨(R u68 Z398 68),Z4488,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u32 Z1420 32),Z5652,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z7077 u71 71),Z2189,Z2189⟩,⟨(R u57 Z2950 57),Z7548,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z669 u73 73),Z5057,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1602 96),(R Z6108 u71 71),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z7183,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7675 u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z979,Z5230,Z979,Z979⟩,⟨Z1817,Z6321,Z1817,Z1817⟩,⟨(R u113 Z2516 113),Z7312,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3823,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u32 Z1215 32),Z5498,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z6584,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2786,Z7463,Z2786,Z2786⟩⟩,⟨⟨(R Z508 u73 73),Z4754,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1458 96),Z5745,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2230,(R Z7100 u71 71),Z2230,Z2230⟩,⟨(R u123 Z3044 123),Z7590,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z736,Z5077,Z736,Z736⟩,⟨(R u96 Z1644 96),(R Z6144 u71 71),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),Z7215,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z7749,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z1025 68),Z5266,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1857 68),Z6368,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7336,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3534⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3863,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5551,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,(R Z6644 u122 122),Z2083,Z2083⟩,⟨Z2830,Z7493,Z2830,Z2830⟩⟩,⟨⟨(R Z559 u73 73),Z4820,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u125 Z1512 125),Z5801,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u112 Z2275 112),(R Z7131 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 Z3147 125),Z7613,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5141,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6206,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),(R Z7235 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3412,Z7778,Z3412,Z3412⟩⟩,⟨⟨Z1077,Z5304,Z1077,Z1077⟩,⟨Z1918,Z6411,Z1918,Z1918⟩,⟨Z2671,Z7377,Z2671,Z2671⟩,Z3633⟩⟩,⟨⟨⟨Z309,Z4068,Z309,Z309⟩,⟨(R Z1359 u122 122),Z5581,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2155,(R Z7049 u71 71),Z2155,Z2155⟩,⟨Z2866,Z7524,Z2866,Z2866⟩⟩,⟨⟨Z618,Z4923,Z618,Z618⟩,⟨(R u96 Z1558 96),Z5852,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,(R Z7153 u71 71),Z2328,Z2328⟩,⟨(R Z3210 u122 122),Z7653,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z922,Z5184,Z922,Z922⟩,⟨(R Z1763 u66 66),Z6272,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2476 112),Z7268,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,Z7818,Z3452,Z3452⟩⟩,⟨⟨Z1128,Z5379,Z1128,Z1128⟩,⟨(R u70 Z1957 70),Z6456,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2720 113),Z7411,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1189,Z5459,Z1189,Z1189⟩,⟨Z2015,Z6542,Z2015,Z2015⟩,⟨Z2774,Z7447,Z2774,Z2774⟩⟩,⟨⟨Z472,Z4596,Z472,Z472⟩,⟨(R u32 Z1430 32),Z5686,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,(R Z7083 u71 71),Z2204,Z2204⟩,⟨Z2958,(R Z7558 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z678,Z5061,Z678,Z678⟩,⟨(R u96 Z1606 96),(R Z6116 u71 71),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2373,Z7193,Z2373,Z2373⟩,⟨Z3317,Z7733,Z3317,Z3317⟩⟩,⟨⟨(R Z988 u81 81),Z5242,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1824,Z6328,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R Z7317 u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3514⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3828,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1221 32),Z5507,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),Z6602,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2797,Z7469,Z2797,Z2797⟩⟩,⟨⟨Z518,Z4767,Z518,Z518⟩,⟨(R (R Z1488 u25 25) u61 61),Z5760,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨Z2237,(R (R Z7104 u71 71) u122 122),Z2237,Z2237⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z7594 u122 122),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z740,Z5100,Z740,Z740⟩,⟨(R u96 Z1648 96),(R Z6156 u71 71),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),Z7220,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,Z7755,Z3339,Z3339⟩⟩,⟨⟨Z1030,Z5280,Z1030,Z1030⟩,⟨(R u68 Z1863 68),Z6372,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,(R Z7340 u122 122),Z2645,Z2645⟩,Z3594⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3873,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1324,Z5560,Z1324,Z1324⟩,⟨(R (R Z2105 u9 9) u33 33),Z6676,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2835,Z7497,Z2835,Z2835⟩⟩,⟨⟨(R Z564 u73 73),Z4854,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1523 32),Z5814,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R Z7137 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u125 (R Z3154 u121 121) 125),Z7619,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5145,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1725,Z6220,Z1725,Z1725⟩,⟨(R u48 Z2458 48),Z7251,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3430,Z7787,Z3430,Z3430⟩⟩,⟨⟨(R Z1093 u81 81),Z5309,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1923,Z6418,Z1923,Z1923⟩,⟨Z2675,(R Z7385 u122 122),Z2675,Z2675⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4164,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1389 89),Z5585,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2166,(R Z7058 u71 71),Z2166,Z2166⟩,⟨Z2872,Z7532,Z2872,Z2872⟩⟩,⟨⟨Z634,Z4932,Z634,Z634⟩,⟨(R u32 Z1573 32),Z5869,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2335 125),(R Z7159 u71 71),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨(R u125 (R u123 Z3248 123) 125),(R Z7657 u122 122),(R u125 (R u123 Z3248 123) 125),(R u125 (R u123 Z3248 123) 125)⟩⟩,⟨⟨(R Z931 u81 81),Z5191,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6282 u122 122),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z7274,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3460,(R Z7824 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z1134,Z5388,Z1134,Z1134⟩,⟨(R u70 Z1963 70),Z6464,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2734,Z7416,Z2734,Z2734⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u71 71),Z5478,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R Z2025 u71 71),Z6552,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨Z2778,Z7453,Z2778,Z2778⟩⟩,⟨⟨(R Z483 u9 9),Z4664,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1444 96),Z5707,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2218 123),(R Z7088 u71 71),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z2972 u50 50),Z7570,(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨(R u70 Z702 70),Z5065,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u32 Z1627 32),(R Z6124 u71 71),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z7198,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z7737,Z3321,Z3321⟩⟩,⟨⟨Z993,Z5258,Z993,Z993⟩,⟨Z1845,(R Z6338 u122 122),Z1845,Z1845⟩,⟨(R Z2574 u122 122),Z7324,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3521⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3832,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u96 Z1238 96),Z5531,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z6614,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7475,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4776,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5784,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u48 Z2254 48),(R Z7111 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3075 u59 59),Z7601,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z748,Z5110,Z748,Z748⟩,⟨(R u96 Z1653 96),Z6178,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R Z7224 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,(R Z7763 u122 122),Z3388,Z3388⟩⟩,⟨⟨Z1037,Z5289,Z1037,Z1037⟩,⟨Z1873,Z6386,Z1873,Z1873⟩,⟨(R (R Z2651 u50 50) u51 51),Z7356,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3614⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3877,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1330 u25 25),Z5564,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7040 u71 71),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2839,Z7504,Z2839,Z2839⟩⟩,⟨⟨(R Z590 u4 4),Z4879,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1534 32),Z5832,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2304,(R Z7141 u71 71),Z2304,Z2304⟩,⟨Z3175,(R Z7627 u122 122),Z3175,Z3175⟩⟩,⟨⟨Z883,Z5156,Z883,Z883⟩,⟨(R (R Z1736 u33 33) u50 50),Z6246,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z7258,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3437,Z7798,Z3437,Z3437⟩⟩,⟨⟨Z1102,Z5334,Z1102,Z1102⟩,⟨Z1930,Z6423,Z1930,Z1930⟩,⟨Z2679,Z7401,Z2679,Z2679⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z4212,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u89 Z1397 89),Z5621,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2177,(R Z7068 u71 71),Z2177,Z2177⟩,⟨Z2887,(R Z7536 u122 122),Z2887,Z2887⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4973,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),(R Z5883 u71 71),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u125 Z2340 125),(R (R Z7167 u71 71) u122 122),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨(R u123 Z3254 123),Z7663,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z936,Z5211,Z936,Z936⟩,⟨Z1797,Z6300,Z1797,Z1797⟩,⟨(R u112 Z2484 112),(R Z7287 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3491,(R Z7837 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u70 Z1140 70),Z5395,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1977,Z6468,Z1977,Z1977⟩,⟨Z2754,(R Z7420 u122 122),Z2754,Z2754⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),Z3813,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1206 32),Z5485,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2029 u71 71),Z6570,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨Z2782,Z7457,Z2782,Z2782⟩⟩,⟨⟨Z501,Z4743,Z501,Z501⟩,⟨(R u96 Z1451 96),Z5727,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,(R (R Z7092 u71 71) u122 122),Z2226,Z2226⟩,⟨(R u123 Z3034 123),Z7574,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R u70 Z715 70),Z5069,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u32 Z1633 32),(R Z6136 u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),Z7207,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,Z7743,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z1018 68),Z5262,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1851 68),Z6356,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2605 113),Z7328,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3859,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1245 96),Z5545,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z6632,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2821,(R Z7483 u122 122),Z2821,Z2821⟩⟩,⟨⟨Z547,Z4802,Z547,Z547⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5792,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u48 Z2261 48),(R (R Z7115 u71 71) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3104 u122 122),Z7607,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z773,Z5137,Z773,Z773⟩,⟨(R u96 Z1657 96),Z6188,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z7231,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,Z7772,Z3394,Z3394⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5293,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6402,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2666,Z7370,Z2666,Z2666⟩,Z3618⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3881,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u89 Z1338 89),Z5574,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2146,(R Z7045 u71 71),Z2146,Z2146⟩,⟨Z2861,Z7508,Z2861,Z2861⟩⟩,⟨⟨(R u68 Z600 68),Z4904,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1548 96),Z5836,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2318 u61 61),(R Z7147 u71 71),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3182 u61 61),Z7646,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5173,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1755,Z6262,Z1755,Z1755⟩,⟨(R u112 Z2472 112),(R Z7262 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3446,(R Z7805 u122 122),Z3446,Z3446⟩⟩,⟨⟨(R Z1121 u6 6),Z5342,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1951,Z6434,Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z7405,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z4376,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5647,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R Z2185 u122 122),(R Z7073 u71 71),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2892,Z7542,Z2892,Z2892⟩⟩,⟨⟨Z664,Z5050,Z664,Z664⟩,⟨(R u32 Z1582 32),(R Z5942 u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z7179,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7669,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5224,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1812,Z6314,Z1812,Z1812⟩,⟨(R u113 Z2507 113),Z7307,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩,⟨⟨Z1151,Z5417,Z1151,Z1151⟩,⟨Z1991,Z6480,Z1991,Z1991⟩,⟨(R (R Z2759 u50 50) u53 53),Z7427,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35516 ok35516)
