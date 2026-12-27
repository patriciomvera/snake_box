import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 130304007577765) (lf 6862999530218191224862) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 945847192018108454) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925323) (lf 8707755000186771390490) (lf 1925323) (lf 1925323))) (node (node (lf 17043571204103) (lf 3359103) (lf 17043571204103) (lf 17043571204103)) (node (lf 1499191) (lf 8855419034664868462636) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 5534662808028219293704) (lf 64327403610181) (lf 64327403610181)) (node (lf 1675407239156768852) (lf 891803993603883046) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 963870386419859607) (lf 8855148803294062952464) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12684992669) (lf 9372081013107238862932) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 7231799294908138962958) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 1126029657402949740) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319057) (lf 7895918118056491204636) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 78073244688398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14966972575) (lf 9224065673668950442006) (lf 14966972575) (lf 14966972575)) (lf 3408153))) (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (node (lf 12819226791) (lf 7822338308443889827870) (lf 12819226791) (lf 12819226791)) (node (lf 12322848423588720590862) (lf 1062957275004371012) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057823917) (lf 9224470999834437779482) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113811198697611) (lf 927848736225869854) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825639449) (lf 9371864822732938641460) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 6125012661583527231496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 1125991174495977510) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1270046982769180699) (lf 7527055287578597376016) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325179) (lf 141303082745889) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356811) (lf 7231862345302922264590) (lf 138003676356811) (lf 138003676356811)) (lf 14093889002893308837950)) (node (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 117661570228418) (lf 141297311465494) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810649) (lf 7453367393773962166294) (lf 1810649) (lf 1810649)) (lf 3178789))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879686313) (lf 9298275992726942973982) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1157554859894734918) (lf 5436465169) (lf 5436465169)) (node (lf 16175161519) (lf 9224254832549881741348) (lf 16175161519) (lf 16175161519))) (node (node (lf 936845490254913678) (lf 1135014320695902262) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094124059) (lf 7822338323837052616762) (lf 4094124059) (lf 4094124059)) (node (lf 118211661586583) (lf 7453232278088559411208) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 9224434994127162933316) (lf 16712114361) (lf 16712114361))) (node (node (lf 4093878299) (lf 9372080975723843518480) (lf 4093878299) (lf 4093878299)) (node (lf 1564833) (lf 909815644542287880) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 7305793436785970806798) (lf 6241869853) (lf 6241869853)) (lf 3227907)) (node (node (lf 10920724719606218145800) (lf 9150422815860589019164) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512009) (lf 1098966830100152346) (lf 13490512009) (lf 13490512009)) (node (lf 133056612303042) (lf 9224317875248083648534) (lf 133056612303042) (lf 133056612303042)) (lf 3326251))) (node (node (node (lf 900812294115631236) (lf 3473785) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1387172460931514421) (lf 7896125292435443646508) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 50033618231379) (lf 1157562556744679498) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974509) (lf 1062939679932645412) (lf 1974509) (lf 1974509))) (node (node (lf 116560313385092) (lf 5829873768000938803216) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094124085) (lf 9372081006510169096264) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 891787500929466376) (lf 14564384981) (lf 14564384981)) (node (lf 140204578857179) (lf 9224471024023693590598) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 87421577519247) (lf 7822338305145354944536) (lf 87421577519247) (lf 87421577519247)) (node (lf 1728707) (lf 1157515273717448718) (lf 1728707) (lf 1728707)) (node (lf 6376087631) (lf 8707809036785230168078) (lf 6376087631) (lf 6376087631)) (lf 3178765)) (node (node (lf 11879653513) (lf 9372026939125384740892) (lf 11879653513) (lf 11879653513)) (node (lf 8634058124478226456770) (lf 1157554857613033508) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175112361) (lf 7231871359099246788634) (lf 16175112361) (lf 16175112361)) (lf 3195205)))) (node (node (node (node (lf 1597579) (lf 3227987) (lf 1597579) (lf 1597579)) (node (lf 129754184655012) (lf 9297978755151535980574) (lf 129754184655012) (lf 129754184655012)) (node (lf 130306960629963) (lf 1098969576328445985) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 7748542322750639390746) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863553039) (lf 3506559) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639127) (lf 9298276000423524368428) (lf 12416639127) (lf 12416639127)) (node (lf 12544308438262711230532) (lf 7305550239107557474312) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664576213) (lf 9002920926362240368678) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210760) (lf 6420241635954756255760) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 9298239996915272777818) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 9002686725987477143566) (lf 67626072629275) (lf 67626072629275)) (lf 139105067245789)) (node (node (lf 1315079681179164676) (lf 9297870667660967264284) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 5302198343) (lf 725164212468531222) (lf 5302198343) (lf 5302198343)) (node (lf 778321) (lf 7453223278585886048278) (lf 778321) (lf 778321)) (lf 3522841))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 8855364983772758523934) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 107762945015876) (lf 13893198023) (lf 13893198023)) (node (lf 139104127590605) (lf 7453232293481722200100) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927837191354318991) (lf 1135014319085289502) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639513) (lf 9371783759039157452854) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 8707556831907562078216) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 891820486278299716) (lf 8121147479) (lf 8121147479))) (node (node (lf 87421711769739) (lf 8043618164838932889616) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819226783) (lf 1157503178686709768) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 8707601871202370748430) (lf 138003407855771) (lf 138003407855771)) (lf 2105473)) (node (node (lf 2751782919) (lf 7600842270470639566876) (lf 2751782919) (lf 2751782919)) (node (lf 40136939708425) (lf 1157516374034399258) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 7748524306153106620438) (lf 1777873) (lf 1777873)) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686377) (lf 9371765736944066543656) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 108862456643654) (lf 7583965201) (lf 7583965201)) (node (lf 17114685615) (lf 9002902910864219226148) (lf 17114685615) (lf 17114685615))) (node (node (lf 12147990681) (lf 954875284275494988) (lf 12147990681) (lf 12147990681)) (node (lf 8254906427) (lf 8043735281518988918842) (lf 8254906427) (lf 8254906427)) (node (lf 999917878962176150) (lf 747672312853348360) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827377979451) (lf 8707773038774536716358) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14832345243) (lf 7526974227183351070744) (lf 14832345243) (lf 14832345243)) (node (lf 1548449) (lf 1062938031873163272) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 882783600209592334) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 92919941079177) (lf 8043681221830785957916) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 84671053348890) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876133) (lf 1098960780370280470) (lf 1876133) (lf 1876133)) (lf 3424565))) (node (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 16443187381) (lf 9298077842039919706156) (lf 16443187381) (lf 16443187381)) (node (lf 185823505596499) (lf 115459526410322) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175177905) (lf 1125990074984349732) (lf 16175177905) (lf 16175177905))) (node (node (lf 30238650343447) (lf 7379400270195359711248) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 8855419052257054507084) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 9002920909869565952008) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134042) (lf 945866980341727306) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7010483411371519295630) (lf 9371927857734559154200) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463857270853) (lf 1157532865903755278) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 9003074035555431710734) (lf 8523604047) (lf 8523604047)) (lf 3211535)) (node (node (lf 163831125229612) (lf 8043537107742221467678) (lf 163831125229612) (lf 163831125229612)) (node (lf 1679437) (lf 141298250989604) (lf 1679437) (lf 1679437)) (node (lf 16174882985) (lf 8707610884998695272474) (lf 16174882985) (lf 16174882985)) (lf 3342661)))) (node (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 7822257243650597011486) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 141298385207334) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1639378441600868396) (lf 8707809043382299934746) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 9961448981879765196806) (lf 878288799225069596) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12282290327) (lf 9297996778346138517550) (lf 12282290327) (lf 12282290327)) (node (lf 134705007206611) (lf 639585921796259848) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641074869) (lf 9002956955159259398182) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14563877015) (lf 7527046280379342618640) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 9372081016405773746266) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 6125012664882062114830) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345131196)) (node (node (lf 125905692598437) (lf 8043537106642709839900) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839118407) (lf 891801246972297238) (lf 5839118407) (lf 5839118407)) (node (lf 1056857) (lf 9224110709665224228886) (lf 1056857) (lf 1056857)) (lf 3326235))) (node (node (node (lf 2617368583) (lf 3359079) (lf 2617368583) (lf 2617368583)) (node (lf 3288702993) (lf 8043744273325080887326) (lf 3288702993) (lf 3288702993)) (node (lf 13893197967) (lf 909835987185123398) (lf 13893197967) (lf 13893197967)) (node (lf 9298240007368016167116) (lf 747687706016137252) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3288473615) (lf 981891932693938220) (lf 3288473615) (lf 3288473615)) (node (lf 16711622839) (lf 8043744286519220420662) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 7231862342004387381256) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 909834884787814468) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073885339) (lf 7600977371862391160848) (lf 120409073885339) (lf 120409073885339)) (node (lf 499769) (lf 738678858701897736) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 7231871352502177021966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056881)) (node (node (lf 100067236446375) (lf 8043600157037493141532) (lf 100067236446375) (lf 100067236446375)) (node (lf 12101460473106039078920) (lf 891797397272313882) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1712289) (lf 9224263832052555104278) (lf 1712289) (lf 1712289)) (lf 3457321))) (node (node (node (lf 110510650499205) (lf 3342709) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308986039) (lf 7527055302971760164908) (lf 16308986039) (lf 16308986039)) (node (lf 14027432137) (lf 945866983227408458) (lf 14027432137) (lf 14027432137)) (node (lf 131957100495022) (lf 9002920925262728740900) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 14295670937) (lf 1144046259834699888) (lf 14295670937) (lf 14295670937)) (node (lf 16845873339) (lf 9298140900131284402234) (lf 16845873339) (lf 16845873339)) (node (lf 5973401673) (lf 7748515291257270468616) (lf 5973401673) (lf 5973401673)) (node (lf 1702429936701104186) (lf 8707809067571555745862) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 17044242358287) (lf 7600770210677578252312) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 141296371941384) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 8707754993589701623822) (lf 14832853149) (lf 14832853149)) (lf 3416479)) (node (node (lf 101716168335497) (lf 9371864809538799108124) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 1157516374705487908) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 7231862351899992031258) (lf 16443547845) (lf 16443547845)) (lf 3375425))) (node (node (node (lf 3020136465) (lf 3342715) (lf 3020136465) (lf 3020136465)) (node (lf 1482917) (lf 9298086849239174463532) (lf 1482917) (lf 1482917)) (node (lf 1089988771796639938) (lf 1157559260491448428) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16846315731) (lf 8707745999584586399782) (lf 16846315731) (lf 16846315731))) (node (node (lf 10256777044239291965446) (lf 9150287701274697891856) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107741) (lf 9372026965513663807564) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 945830696458010632) (lf 14564270233) (lf 14564270233)) (node (lf 9372076526007534436538) (lf 9224434997425697816650) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1318945) (lf 6346391615862070296604) (lf 1318945) (lf 1318945)) (node (lf 1459212463857246212) (lf 945833992576573454) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070935) (lf 9224470993237368012814) (lf 14967070935) (lf 14967070935)) (lf 3440913)) (node (node (lf 1417261) (lf 7600833264370896437278) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 1157532867514368038) (lf 59928551710789) (lf 59928551710789)) (node (lf 131956697792680) (lf 7305793443383040573466) (lf 131956697792680) (lf 131956697792680)) (lf 3490121)))) (node (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 11142112670088899641358) (lf 9297996769550045495326) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1062970472298815684) (lf 909834887673495620) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127639757) (lf 9003074042152501477402) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387275) (lf 981891931620196380) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825655849) (lf 9371765743541136310324) (lf 3825655849) (lf 3825655849)) (node (lf 16443416787) (lf 7305586267904576503816) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040563618513108) (lf 1062940779444273190) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 32437673631771) (lf 8043555114444149587984) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 88520216551438) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139035) (lf 8707556835206096961550) (lf 138003542139035) (lf 138003542139035)) (lf 2089087)) (node (node (lf 1026919682631073957) (lf 7527046286976412385308) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118211393167559) (lf 1062938032812687382) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 8707610882799672016918) (lf 1827033) (lf 1827033)) (lf 3473693))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (node (lf 7583703057) (lf 9371927861033094037534) (lf 7583703057) (lf 7583703057)) (node (lf 14966972559) (lf 945864782056669254) (lf 14966972559) (lf 14966972559)) (node (lf 9298226494919463764140) (lf 7748515306650433257508) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 82209907429036952849072136) (lf 954870335466537012) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 9372026953419035902006) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 9002749773083725561864) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 945863681806843972) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952629915) (lf 9371864802941729341456) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 882794046778015752) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 8707610878401625505806) (lf 1810525) (lf 1810525)) (lf 2105585)) (node (node (lf 1384489) (lf 7600896313666168111132) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 945844442769276954) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 909809596020375574) (lf 1876163) (lf 1876163)) (lf 3195179))) (node (node (node (lf 110512261177481) (lf 3277175) (lf 110512261177481) (lf 110512261177481)) (node (lf 16241868982) (lf 7527172396562072010796) (lf 16241868982) (lf 16241868982)) (node (lf 14027399313) (lf 1157559258209747018) (lf 14027399313) (lf 14027399313)) (node (lf 1657395039200706608) (lf 9002956954059747770404) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 14295670917) (lf 6420151563962208682000) (lf 14295670917) (lf 14295670917)) (node (lf 138001528610971) (lf 9298276008120105762874) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 7453376393276635529224) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140459) (lf 9003074066341757288518) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52231030431771) (lf 7527046284777389129752) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 1157507577135939598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 7748542316153569624078) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 11879653541) (lf 8855419025868775440412) (lf 11879653541) (lf 11879653541)) (node (lf 120410416455883) (lf 1157533966891794468) (lf 120410416455883) (lf 120410416455883)) (node (lf 974887) (lf 8707601877799440515098) (lf 974887) (lf 974887)) (lf 3506497))) (node (node (node (lf 1206988891270283268) (lf 3441021) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 134702591025317) (lf 8043744281021662281772) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 141303619698804) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 7453376409769309945894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 7526983229984559317008) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091067) (lf 9372026966613175435342) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278171) (lf 9224434961141814099976) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 1062964968700084306) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270353) (lf 7379409283991684235292) (lf 270353) (lf 270353)) (node (lf 117111747289221) (lf 1062938032275816462) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 7305604289999667413014) (lf 14967038159) (lf 14967038159)) (lf 3211543)) (node (node (lf 7315365933) (lf 7600842271570151194654) (lf 7315365933) (lf 7315365933)) (node (lf 5436448837) (lf 1157533967026012198) (lf 5436448837) (lf 5436448837)) (node (lf 1941739) (lf 882790197279359002) (lf 1941739) (lf 1941739)) (lf 3260747))))) (node (node (node (node (node (lf 17314136068) (lf 3539279) (lf 17314136068) (lf 17314136068)) (node (lf 130304812884133) (lf 8043591150937750011934) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 1157540564095877158) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250187) (lf 9002902905366661087258) (lf 16846250187) (lf 16846250187))) (node (node (lf 25839664226311) (lf 3383707) (lf 25839664226311) (lf 25839664226311)) (node (lf 65424633159703) (lf 9298140892434703007788) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327672045637) (lf 6051171642093026263048) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675405039931916340) (lf 9224263840848648126502) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 117659959279767) (lf 9297870661063897497616) (lf 117659959279767) (lf 117659959279767)) (node (lf 16980091053) (lf 9372026971011221946454) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 7305586271203111387150) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 1126034055449460852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 8043492070646436053020) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 88520216461326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587295) (lf 6125057705276382412822) (lf 17114587295) (lf 17114587295)) (lf 3424537))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 11745419407) (lf 7896125284738862252062) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300559) (lf 1157554859760517188) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091597) (lf 1125984577426210842) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 783713206245908618) (lf 963877533244899358) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639541) (lf 9372026952319524274228) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 7231817306008113594376) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 7453376426261984362564) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1270064574955225115) (lf 8855247882485865283600) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819292335) (lf 17247944737) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 7305649321597894688782) (lf 122610245001371) (lf 122610245001371)) (lf 17114816735)) (node (node (lf 30239724216359) (lf 9371720694350722990108) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1125988427595989014) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 7748515298953851863062) (lf 1810641) (lf 1810641)) (lf 3195173))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686289) (lf 9372080983420424912926) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1098987169387544646) (lf 5436448785) (lf 5436448785)) (node (lf 17114734799) (lf 7453376408669798318116) (lf 17114734799) (lf 17114734799))) (node (node (lf 7674638256168252850312) (lf 1144021519950659638) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8254890043) (lf 8043699252721969889338) (lf 8254890043) (lf 8254890043)) (node (lf 122609976533143) (lf 7748380183268449107976) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410180837560) (lf 1098986069137719364) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6241361947) (lf 5829873772398985314328) (lf 6241361947) (lf 6241361947)) (node (lf 2105535) (lf 1157536164036034568) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 7453367389375915655182) (lf 8389369941) (lf 8389369941)) (lf 3252619)) (node (node (lf 10920724719606218129416) (lf 9297996768450533867548) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399365) (lf 1157559254988521498) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 9003074039953478221846) (lf 1941733) (lf 1941733)) (lf 3359023))) (node (node (node (lf 900812294652502148) (lf 3506553) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11363716799950966136868) (lf 8043699245025388494892) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157846528083) (lf 1062964971585765458) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175177905) (lf 9224434976534976888868) (lf 16175177905) (lf 16175177905))) (node (node (lf 116560313417860) (lf 6346382602065745772560) (lf 116560313417860) (lf 116560313417860)) (node (lf 4094124077) (lf 8043735291414593568844) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 9224263824355973709832) (lf 14564384969) (lf 14564384969)) (node (lf 140204578857147) (lf 1126008766682021958) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 105014032031895) (lf 7896125281440327368728) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 747686058359308302) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 9002956941965119864846) (lf 8523604059) (lf 8523604059)) (lf 3244301)) (node (node (lf 12416524425) (lf 9372080982320913285148) (lf 12416524425) (lf 12416524425)) (node (lf 8634004080183119200394) (lf 1098968479837356068) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369576617) (lf 7305658335394219212826) (lf 15369576617) (lf 15369576617)) (lf 3227973)))) (node (node (node (node (lf 13020250244) (lf 3277139) (lf 13020250244) (lf 13020250244)) (node (lf 129754989985965) (lf 7379535385880762466334) (lf 129754989985965) (lf 129754989985965)) (node (lf 130306155323589) (lf 1098969577201500198) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 8707773014585280905242) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603750407) (lf 3539327) (lf 25840603750407) (lf 25840603750407)) (node (lf 101717107859607) (lf 9372062976718496792620) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 7453124191697502322696) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576181) (lf 909818392113397798) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330573028833030774792) (lf 6715389541134645952528) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341807) (lf 9372026973210245202010) (lf 4228341807) (lf 4228341807)) (node (lf 104575551798932480008470554) (lf 675618017350172686) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 139105067245757)) (node (node (lf 1315079681447600132) (lf 9371657643955939688476) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 43435608825863) (lf 738678859641421846) (lf 43435608825863) (lf 43435608825863)) (node (lf 761945) (lf 7748371183765775745046) (lf 761945) (lf 761945)) (lf 3244315))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 3288719401) (lf 9150512888952648220702) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 141300398473284) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590573) (lf 7748380198661611896868) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927837191354310794) (lf 1080971124227833896) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639157) (lf 9371846809433940754486) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470535) (lf 693629117324804104) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147447) (lf 9224263857341322543172) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194837147) (lf 9297996761853464100880) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 725162012505718792) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 9002749776382260445198) (lf 138003407790235) (lf 138003407790235)) (lf 1056895)) (node (node (lf 3154436103) (lf 8043564128240474112028) (lf 3154436103) (lf 3154436103)) (node (lf 44535120437257) (lf 882794047985975322) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105561) (lf 8707754997987748134934) (lf 2105561) (lf 2105561)) (lf 3326245))) (node (node (node (lf 79791760605864921497911300) (lf 3178869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686353) (lf 8043618178033072422952) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 141300532691014) (lf 14027448525) (lf 14027448525)) (node (lf 17114456239) (lf 891802894092255268) (lf 17114456239) (lf 17114456239))) (node (node (lf 14295474329) (lf 963882483530252364) (lf 14295474329) (lf 14295474329)) (node (lf 8254873627) (lf 8043744288718243676218) (lf 8254873627) (lf 8254873627)) (node (lf 972895731106496662) (lf 9224119709167897591816) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727731871803) (lf 9002920943954426413126) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14832607389) (lf 7895909108658213191704) (lf 14832607389) (lf 14832607389)) (node (lf 2105533) (lf 1157554855733985288) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 9224254820455253835790) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 11342766245) (lf 7600977378459460927516) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 1125988427864424474) (lf 13490495625) (lf 13490495625)) (node (lf 16443613413) (lf 9224470997635414523926) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 13624369291) (lf 3244411) (lf 13624369291) (lf 13624369291)) (node (lf 12685058213) (lf 9371864818334892130348) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 141301337997394) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 7305793449980110340134) (lf 16846332147) (lf 16846332147))) (node (node (lf 47830836387863) (lf 7600761199080276983824) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 9298140910026889052236) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 909801899438981128) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501134010) (lf 9224317903835385970762) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8191210140627843104918) (lf 9372026936926361485336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953868503918762827780) (lf 891801246435426318) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6375989279) (lf 1062927585304739854) (lf 6375989279) (lf 6375989279)) (lf 3244303)) (node (node (lf 19998818348) (lf 6420241643651337650206) (lf 19998818348) (lf 19998818348)) (node (lf 44535388921925) (lf 1125990077601628196) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711753897) (lf 9002758790178584969242) (lf 16711753897) (lf 16711753897)) (lf 3342663)))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 3288719375) (lf 8043618172535514284062) (lf 3288719375) (lf 3288719375)) (node (lf 1062963875027697860) (lf 1157562554328760358) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1639371844329504812) (lf 9002956948562189631514) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 9961593097067841052678) (lf 878300893853155356) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 105015642742935) (lf 9371783754641110941742) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804051) (lf 6051207670890045292552) (lf 14832804051) (lf 14832804051)) (node (lf 139104664461525) (lf 945847189132427302) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416393353) (lf 7600833256674315042832) (lf 12416393353) (lf 12416393353)) (node (lf 4228309023) (lf 9372063014101892137072) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 7231817309306648477710) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513900345000124)) (node (node (lf 99517145063557) (lf 6420241642551826022428) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302181895) (lf 909815645481811990) (lf 5302181895) (lf 5302181895)) (node (lf 1056849) (lf 7231871356900223533078) (lf 1056849) (lf 1056849)) (lf 3375389))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 8855419026968287068190) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 1157536168196784198) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368016167084) (lf 9224119724561060380708) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435957263) (lf 918841538044854318) (lf 5435957263) (lf 5435957263)) (node (lf 12416622761) (lf 9371909859828724056118) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003799) (lf 7305649318299359805448) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798732086666477617206) (lf 9224281871739832057924) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 120407194820747) (lf 7822338300747308433424) (lf 120407194820747) (lf 120407194820747)) (node (lf 499761) (lf 1157515273314795528) (lf 499761) (lf 499761)) (node (lf 9224371956933029609626) (lf 7305658328797149446158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105599)) (node (node (lf 11678318759) (lf 9371765730346996776988) (lf 11678318759) (lf 11678318759)) (node (lf 114912455614661) (lf 1157533966220705818) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 7748542320551616135190) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506473))) (node (node (node (lf 110512261111941) (lf 3211639) (lf 110512261111941) (lf 110512261111941)) (node (lf 12483739828) (lf 9371765739143089799212) (lf 12483739828) (lf 12483739828)) (node (lf 16174948557) (lf 1157540566511796298) (lf 16174948557) (lf 16174948557)) (node (lf 139654084542638) (lf 909817292601770020) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 12147990661) (lf 1144052856904466556) (lf 12147990661) (lf 12147990661)) (node (lf 138001394393243) (lf 9371927876426256826426) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 8707745983091911983112) (lf 8120901719) (lf 8120901719)) (node (lf 1702428837122097210) (lf 9002956972751445442630) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 34636696870935) (lf 8043492068447412797464) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 1125988426656464904) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 9002902898769591320590) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 12416524455) (lf 8043708243428550230044) (lf 12416524455) (lf 12416524455)) (node (lf 181424653697099) (lf 882795697723179044) (lf 181424653697099) (lf 181424653697099)) (node (lf 16443547813) (lf 7305649328194964455450) (lf 16443547813) (lf 16443547813)) (lf 3408193))) (node (node (node (lf 5167620113) (lf 3375485) (lf 5167620113) (lf 5167620113)) (node (lf 16443154597) (lf 9371873825534146887724) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970819895490) (lf 141303082827884) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2056435) (lf 9002893904764476096550) (lf 2056435) (lf 2056435))) (node (node (lf 100615985504407) (lf 9371648630159615164432) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 9298276018015710412876) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 9224317867551502254088) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 1098989367672602698) (lf 2072701) (lf 2072701))) (node (node (lf 270367) (lf 6420178592157042720796) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 945844441963970574) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 1125977980356444174) (lf 14967070927) (lf 14967070927)) (lf 3457297)) (node (node (lf 401453) (lf 7822194193255813709854) (lf 401453) (lf 401453)) (node (lf 5167996997) (lf 891803990382395425) (lf 5167996997) (lf 5167996997)) (node (lf 136354744303784) (lf 7453367395972985421850) (lf 136354744303784) (lf 136354744303784)) (lf 3162443)))) (node (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 97318524477583) (lf 9371783745845017919518) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 1157536168062566468) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 1062934182374506522) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113809185431691) (lf 1080971123422527516) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655833) (lf 8043618184630142189620) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 7453160220494521352200) (lf 14564368581) (lf 14564368581)) (node (lf 9298276040563618513076) (lf 9224434977634488516646) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50029859676187) (lf 9297933711458680799248) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 88521021857818) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 9002704740385986658318) (lf 122610245066955) (lf 122610245066955)) (lf 69827243728991)) (node (node (lf 1026915284316102788) (lf 7600833263271384809500) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 963883583378350274) (lf 1098966829831716886) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827025) (lf 9002758787979561713686) (lf 1827025) (lf 1827025)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 9150666011339979096094) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 1157540566243360838) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007367613317292) (lf 8707745998485074772004) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97316511015049) (lf 1080971125033140276) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622825) (lf 9372062982216054931510) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 738665113598590984) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259286072) (lf 9224317900536851087428) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 981886983818403978) (lf 9298140877041540218896) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564861) (lf 1157532865501102088) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 9002758783581515202574) (lf 6241869909) (lf 6241869909)) (lf 3162371)) (node (node (lf 22542605918217) (lf 7822257242551085383708) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 1157540563290570778) (lf 14027399367) (lf 14027399367)) (node (lf 1990891) (lf 9224281846451064619030) (lf 1990891) (lf 1990891)) (lf 3244331))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 9298059827641410191404) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 111058593857569) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161132188794928) (lf 945846089620799524) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 98966516727940) (lf 7526956208386795044880) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845856923) (lf 9372062984415078187066) (lf 16845856923) (lf 16845856923)) (node (lf 8120901705) (lf 7748524298456525225992) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140443) (lf 1062958371630317638) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 86441664369572614550798358) (lf 9371765728147973521432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 725164211931660302) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 8707773007988211138574) (lf 14832738461) (lf 14832738461)) (lf 3383707)) (node (node (lf 101716168319113) (lf 9150566931048665137180) (lf 101716168319113) (lf 101716168319113)) (node (lf 113813212455051) (lf 909817295487451172) (lf 113813212455051) (lf 113813212455051)) (node (lf 581671) (lf 9002749782979330211866) (lf 581671) (lf 581671)) (lf 3522881))) (node (node (node (lf 1207006484530069508) (lf 3473789) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 16443187381) (lf 8855401020266358947884) (lf 16443187381) (lf 16443187381)) (node (lf 64327403610195) (lf 1157562559563251828) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867061) (lf 7748524314949199642662) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100066162573463) (lf 7600770206279531741200) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685058221) (lf 9372081009808703979598) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 1098953083788886024) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366077) (lf 9224435001823744327762) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319071) (lf 7526983236581629083676) (lf 1319071) (lf 1319071)) (node (lf 125908377182341) (lf 1157554856136638478) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114587351) (lf 8707556839604143472662) (lf 17114587351) (lf 17114587351)) (lf 3277079)) (node (node (lf 892973) (lf 8043564129339985739806) (lf 892973) (lf 892973)) (node (lf 7315529805) (lf 909818394999078950) (lf 7315529805) (lf 7315529805)) (node (lf 16846266603) (lf 9224254827052323602458) (lf 16846266603) (lf 16846266603)) (lf 3293515))))) (node (node (node (node (node (lf 1138821) (lf 3162451) (lf 1138821) (lf 1138821)) (node (lf 103365905588388) (lf 6863008537417445982238) (lf 103365905588388) (lf 103365905588388)) (node (lf 121509793849541) (lf 1062940782329954342) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 891797396534116378) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437260579666835849238) (lf 9298239971626505338924) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12544200349672429731908) (lf 6124958618387998687240) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1675407238955171892) (lf 7748542329347709157414) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1253401) (lf 6346436645261274316816) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 9298276023513268551766) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 7453160223793056235534) (lf 50033349713947) (lf 50033349713947)) (lf 114852675792886373586534460)) (node (node (lf 1315079681447624741) (lf 8855148809891132719132) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670172895966150788) (lf 141296774594574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778333) (lf 7231862349700968775702) (lf 778333) (lf 778333)) (lf 3473689))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 12819226767) (lf 8043699237328807100446) (lf 12819226767) (lf 12819226767)) (node (lf 14027448519) (lf 1098986072023400516) (lf 14027448519) (lf 14027448519)) (node (lf 139104396091565) (lf 7231871364596804927524) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927828394321764490) (lf 981891931754414110) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825541145) (lf 9372080995515052818484) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587207) (lf 7305604282303086018568) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523817079) (lf 7748524331441874059332) (lf 8523817079) (lf 8523817079))) (node (node (lf 1270064576834273307) (lf 9371765723749927010320) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819292319) (lf 137449759055994) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 7453223274187839537166) (lf 138003407855819) (lf 138003407855819)) (lf 17114816703)) (node (node (lf 25841275035655) (lf 6862972507520915324956) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535120453701) (lf 738678859909857306) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105565) (lf 882787998256103446) (lf 2105565) (lf 2105565)) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686381) (lf 7527046293573482151976) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1157559257941311558) (lf 7583965257) (lf 7583965257)) (node (lf 17114734767) (lf 7748524313849688014884) (lf 17114734767) (lf 17114734767))) (node (node (lf 936845490254913672) (lf 981891933633462330) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 67624059232283) (lf 9371864826031473524794) (lf 67624059232283) (lf 67624059232283)) (node (lf 999917878962176198) (lf 8707610875103090622472) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056315) (lf 1126007667170394180) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958042) (lf 6346382606463792283672) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548473) (lf 945844441561317384) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 7748515294555805351950) (lf 6241820701) (lf 6241820701)) (lf 3260675)) (node (node (lf 97318121824421) (lf 9371783744745506291740) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 84670314455066) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007269) (lf 1062931983351250966) (lf 2007269) (lf 2007269)) (lf 3375413))) (node (node (node (lf 900812294652559497) (lf 3539321) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622757) (lf 8855355984270085161004) (lf 12416622757) (lf 12416622757)) (node (lf 185823237144659) (lf 1157554860700041298) (lf 185823237144659) (lf 185823237144659)) (node (lf 1974481) (lf 1098968476951674916) (lf 1974481) (lf 1974481))) (node (node (lf 1237015) (lf 6420169578360718196752) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 9150539935839179931724) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 7748542312855034740744) (lf 16711885015) (lf 16711885015)) (node (lf 140204578791643) (lf 8707809069770579001418) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 122606218076303) (lf 8043744270026546003992) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734412161093) (lf 1157516373229092878) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 945833994992893966) (lf 6376087583) (lf 6376087583)) (lf 3293453)) (node (node (lf 6789194545579406164104) (lf 6346436652957855711262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058123378647646346) (lf 1157559255659610148) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712081609) (lf 7453232287984164061210) (lf 16712081609) (lf 16712081609)) (lf 3260741)))) (node (node (node (node (lf 1089541) (lf 3293523) (lf 1089541) (lf 1089541)) (node (lf 129754989961380) (lf 7527109338470707314718) (lf 129754989961380) (lf 129754989961380)) (node (lf 130306960629957) (lf 1157559255793827878) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 9002920919765170602010) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789794823) (lf 878288798419763216) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819292327) (lf 9372080991117006307372) (lf 12819292327) (lf 12819292327)) (node (lf 14564368595) (lf 7748272096877392019464) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028053) (lf 9224281855247157641254) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10268893321) (lf 6862963493724590800912) (lf 10268893321) (lf 10268893321)) (node (lf 4228341791) (lf 9298276025712291807322) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 9224047654872394416142) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067180221)) (node (node (lf 99517413531813) (lf 6346436651858344083484) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839069255) (lf 747686058896179222) (lf 5839069255) (lf 5839069255)) (node (lf 761937) (lf 8707601875600417259542) (lf 761937) (lf 761937)) (lf 3277083))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 3288719377) (lf 9298086841542593069086) (lf 3288719377) (lf 3288719377)) (node (lf 14966972619) (lf 1126007669787672644) (lf 14966972619) (lf 14966972619)) (node (lf 130307497500845) (lf 8707610890496253411364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 878300894926897196) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 9371864823832450269238) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470487) (lf 9224065665972369047560) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440148023) (lf 7748542345840383574084) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102814874558603) (lf 9371783738148436525072) (lf 102814874558603) (lf 102814874558603)) (node (lf 516153) (lf 1157507576733286408) (lf 516153) (lf 516153)) (node (lf 9224371956933029675210) (lf 738668412133474318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056893)) (node (node (lf 10846928735012546469894) (lf 8043591149838238384156) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12101460473106039095364) (lf 891797393312587802) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1777825) (lf 9002902903167637831702) (lf 1777825) (lf 1777825)) (lf 3211559))) (node (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550856885) (lf 9372026945722454507560) (lf 12550856885) (lf 12550856885)) (node (lf 14027448521) (lf 1126008769299300422) (lf 14027448521) (lf 14027448521)) (node (lf 139654084772046) (lf 9224263839749136498724) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 12147957893) (lf 981902379597906006) (lf 12147957893) (lf 12147957893)) (node (lf 11585104751533025091610) (lf 8855419042361449857082) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 999917878962077846) (lf 7305793433487435923464) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 69827243499579) (lf 909835984299442246) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224602) (lf 8043483061248158040088) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515697) (lf 1157559253780561928) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 7453376396575170412558) (lf 14832853197) (lf 14832853197)) (lf 3326211)) (node (node (lf 97318121824393) (lf 7822338307344378200092) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399305) (lf 1157562553523453978) (lf 14027399305) (lf 14027399305)) (node (lf 15906676933) (lf 1125982378402955286) (lf 15906676933) (lf 15906676933)) (lf 3359035))) (node (node (node (lf 111061010333835) (lf 3277179) (lf 111061010333835) (lf 111061010333835)) (node (lf 1548469) (lf 7822347323339725979692) (lf 1548469) (lf 1548469)) (node (lf 8929206034056162730178) (lf 1126015366369067090) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 7453367402570055188518) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 7895909104260166680592) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 9371927886321861476428) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 9224281838754483224584) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034554964132026) (lf 9003074068540780544074) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843104910) (lf 9372080980121890029592) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459208065542299652) (lf 909815644944941070) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523603999) (lf 9224434964440348983310) (lf 8523603999) (lf 8523603999)) (lf 3293455)) (node (node (lf 19998916652) (lf 6862963501421172195358) (lf 19998916652) (lf 19998916652)) (node (lf 5436448843) (lf 1157562554194542628) (lf 5436448843) (lf 5436448843)) (node (lf 136355549839560) (lf 747682208457998362) (lf 136355549839560) (lf 136355549839560)) (lf 3408201)))) (node (node (node (node (lf 303109) (lf 3473749) (lf 303109) (lf 303109)) (node (lf 3154436111) (lf 8855274911780210950174) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472298815690) (lf 891820489163980868) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1639378441399271468) (lf 945840592062660634) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 9961593105863934074886) (lf 878301993364799516) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 855785096552431766) (lf 9298077843139431333934) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 134704470319301) (lf 6124994647185017716744) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 9224317884044176670758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7969822190145161576584) (lf 7822194185559232315408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 9372081028500401651824) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439131) (lf 7305604285601620901902) (lf 121510733439131) (lf 121510733439131)) (lf 9445872513899808129212)) (node (node (lf 125906229502117) (lf 6862963500321660567580) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839052807) (lf 1157536164975558678) (lf 5839052807) (lf 5839052807)) (node (lf 106390194915959185433296928) (lf 7305658333195195957270) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391773))) (node (node (node (lf 2617434119) (lf 3244397) (lf 2617434119) (lf 2617434119)) (node (lf 3288670225) (lf 9150566932148176764958) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 945864778902454305) (lf 122609439662223) (lf 122609439662223)) (node (lf 8855504637150434525356) (lf 7305793448880598712356) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473609) (lf 1080971124630487086) (lf 3288473609) (lf 3288473609)) (node (lf 12416622745) (lf 9150566945342316298294) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 7453223270889304653832) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393817) (lf 8707809066472044118084) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 837756402579759242) (lf 7896125277042280857616) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 466993) (lf 747686057956655112) (lf 466993) (lf 466993)) (node (lf 9224362949183415074970) (lf 7453232281387094294542) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105597)) (node (node (lf 12215189671) (lf 7379535384781250838556) (lf 12215189671) (lf 12215189671)) (node (lf 119310502125765) (lf 909815645750247450) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 8707773012386257649686) (lf 1925349) (lf 1925349)) (lf 3522857))) (node (node (node (lf 92919001391241) (lf 3228023) (lf 92919001391241) (lf 92919001391241)) (node (lf 16241836212) (lf 7527109346167288709164) (lf 16241836212) (lf 16241836212)) (node (lf 14027432081) (lf 1062960573539254346) (lf 14027432081) (lf 14027432081)) (node (lf 139653681889454) (lf 9224281854147646013476) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 14295474309) (lf 5756068777307456864272) (lf 14295474309) (lf 14295474309)) (node (lf 12819325083) (lf 9298239979323086733370) (lf 12819325083) (lf 12819325083)) (node (lf 5973385289) (lf 882780301674709000) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936633724986) (lf 945864781318471750) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 52228882915351) (lf 8855148807692109463576) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 1157562552315494408) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 891790799464349710) (lf 16980353237) (lf 16980353237)) (lf 3482023)) (node (node (lf 11342766217) (lf 8043735265026314502172) (lf 11342766217) (lf 11342766217)) (node (lf 181425459003467) (lf 1157532867380150308) (lf 181425459003467) (lf 181425459003467)) (node (lf 15369543845) (lf 7453223280784909303834) (lf 15369543845) (lf 15369543845)) (lf 3440961))) (node (node (node (lf 5167751185) (lf 3391869) (lf 5167751185) (lf 5167751185)) (node (lf 2007221) (lf 7896161321232462676012) (lf 2007221) (lf 2007221)) (node (lf 1089990970954113218) (lf 1126029660020228204) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990867) (lf 882796794349125670) (lf 1990867) (lf 1990867))) (node (node (lf 118208171548823) (lf 6346391609265000529936) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 9372062994310682837068) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 9003074032256896827400) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 9224471026222716846154) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270365) (lf 6641539521041959993372) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 945833995731091470) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587355) (lf 6051225692985136201750) (lf 17114587355) (lf 17114587355)) (lf 3490065)) (node (node (lf 368677) (lf 8043555122140730982430) (lf 368677) (lf 368677)) (node (lf 6241755211) (lf 891803996489564198) (lf 6241755211) (lf 6241755211)) (node (lf 136355549610152) (lf 7748515301152875118618) (lf 136355549610152) (lf 136355549610152)) (lf 3195211)))) (node (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 8043681222930297585694) (lf 11879702695) (lf 11879702695)) (node (lf 43435743043599) (lf 945863684692525124) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 9224434971037418749978) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113811198713999) (lf 878297595452440606) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639543) (lf 9371783757939645825076) (lf 8120639543) (lf 8120639543)) (node (lf 14832804037) (lf 7748308125674411048968) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040563618382004) (lf 1098969576463302694) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 50031738724379) (lf 9371720687753653223440) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 141298384551969) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356819) (lf 693632415859687438) (lf 138003676356819) (lf 138003676356819)) (lf 115457138711704186634616894)) (node (node (lf 1026919682362613892) (lf 7895981168451274506268) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 113263121064130) (lf 1157559254720086038) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105567) (lf 9224119716864478986262) (lf 2105567) (lf 2105567)) (lf 3408159))) (node (node (node (lf 13745036271623) (lf 3375473) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879702697) (lf 9298239963929923944478) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 1062958370958917665) (lf 5436465225) (lf 5436465225)) (node (lf 17114734827) (lf 9002893903664964468772) (lf 17114734827) (lf 17114734827))) (node (node (lf 792721505079378056) (lf 1135014320561684532) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16711622809) (lf 9372080996614564446262) (lf 16711622809) (lf 16711622809)) (node (lf 119311441649815) (lf 7231871349203642138632) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710125068344) (lf 9003074065242245660740) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 981886983952621706) (lf 9371927853336512643088) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564857) (lf 891801246032773128) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 747675611388231694) (lf 6241869901) (lf 6241869901)) (lf 3187075)) (node (node (lf 26940786647049) (lf 8043618171436002656284) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 1062938033081122842) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 8707809041183276679190) (lf 1925315) (lf 1925315)) (lf 3260715))) (node (node (node (lf 756688309946753156) (lf 3424633) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 64325255864357) (lf 7600977387255553949740) (lf 64325255864357) (lf 64325255864357)) (node (lf 8855378520966094717072) (lf 111061479899210) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1657395039200477232) (lf 9224317882944665042980) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 116558702772356) (lf 7895891089861657165840) (lf 116558702772356) (lf 116558702772356)) (node (lf 1126004373065261210) (lf 9372080998813587701818) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 8707754990291166740488) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140411) (lf 9224434995226674561094) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 86441664369572614550798350) (lf 8043618169236979400728) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 1157509776159227918) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 9002920913168100835342) (lf 16980353181) (lf 16980353181)) (lf 3211529)) (node (node (lf 12416524453) (lf 9298140883638609985564) (lf 12416524453) (lf 12416524453)) (node (lf 120410282221707) (lf 1157536165915082788) (lf 120410282221707) (lf 120410282221707)) (node (lf 196820500791334) (lf 738675009203240986) (lf 196820500791334) (lf 196820500791334)) (lf 3547567))) (node (node (node (lf 1207006484530167812) (lf 3506557) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 12685058213) (lf 9298122878036193493036) (lf 12685058213) (lf 12685058213)) (node (lf 51132995625029) (lf 137449758998646) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 8707755006783841157158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117658348617879) (lf 7895918111459421437968) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685058205) (lf 9298122900026426048596) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905995) (lf 6051207674188580175886) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672658419804) (lf 1098993765719113810) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319069) (lf 7600770212876601507868) (lf 1319069) (lf 1319069)) (node (lf 8412670172896167502018) (lf 1098966829294845966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038111) (lf 9002704744784033169430) (lf 14967038111) (lf 14967038111)) (lf 3326231)) (node (node (lf 7315234853) (lf 8855220868584682405918) (lf 7315234853) (lf 7315234853)) (node (lf 6241755205) (lf 1157536166049300518) (lf 6241755205) (lf 6241755205)) (node (lf 15906726091) (lf 7453376403172240179226) (lf 15906726091) (lf 15906726091)) (lf 3342667))))) (node (node (node (node (node (lf 1597573) (lf 3195219) (lf 1597573) (lf 1597573)) (node (lf 1062952877965025444) (lf 8043600158137004769310) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871749) (lf 1157554857747251238) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 9224263834251578359834) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639143) (lf 9372026947921477763116) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230546) (lf 7231763262812585050120) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104933028083) (lf 8707773021182350671910) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573028833030774806) (lf 6420223621556246741008) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9298010295745849426076) (lf 9372081014206750490710) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694811) (lf 8707538820807587446798) (lf 67626072694811) (lf 67626072694811)) (lf 139105067245805)) (node (node (lf 1315075283132653572) (lf 9150296715071022415900) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1630279) (lf 1125988427059118094) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 7305649325995941199894) (lf 778329) (lf 778329)) (lf 3490073))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 855780697969049742) (lf 8043708244528061857822) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 1157559257807093828) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 7305658340891777351716) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927837190414786698) (lf 1080971123556745246) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639529) (lf 8043618185729653817398) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254355) (lf 7453178234893030866952) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827109511255) (lf 8707755023276515573828) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1270064576834289691) (lf 7527109330774125920272) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325175) (lf 725157614459142152) (lf 17114325175) (lf 17114325175)) (node (lf 120410684874907) (lf 7748371179367729233934) (lf 120410684874907) (lf 120410684874907)) (lf 1153061709118423230)) (node (node (lf 3154452519) (lf 7527055294175667142684) (lf 3154452519) (lf 3154452519)) (node (lf 48933166964805) (lf 747686059164614682) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810593) (lf 7453376400973216923670) (lf 1810593) (lf 1810593)) (lf 3260709))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879653521) (lf 8043555127638289121320) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 108859570569249) (lf 5436416017) (lf 5436416017)) (node (lf 16174932143) (lf 8707755005684329529380) (lf 16174932143) (lf 16174932143))) (node (node (lf 10537345157) (lf 1135014320964337722) (lf 10537345157) (lf 10537345157)) (node (lf 4228341787) (lf 8043708259921224646714) (lf 4228341787) (lf 4228341787)) (node (lf 8191327264458147414166) (lf 9002758780282980319240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979483) (lf 7748542346939895201862) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12684861595) (lf 6862891440528599253016) (lf 12684861595) (lf 12684861595)) (node (lf 1548465) (lf 1157540562082611208) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 8707745986390446866446) (lf 8389369933) (lf 8389369933)) (lf 3285391)) (node (node (lf 101716168335525) (lf 7527172387765978988572) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270277) (lf 88521021767706) (lf 14564270277) (lf 14564270277)) (node (lf 1876165) (lf 9224434968838395494422) (lf 1876165) (lf 1876165)) (lf 3391797))) (node (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 1515701) (lf 9150503889449974857772) (lf 1515701) (lf 1515701)) (node (lf 185823505580115) (lf 1157559258746617938) (lf 185823505580115) (lf 185823505580115)) (node (lf 1974449) (lf 9224471005331995918372) (lf 1974449) (lf 1974449))) (node (node (lf 17044108140551) (lf 6862891436130552741904) (lf 17044108140551) (lf 17044108140551)) (node (lf 8389107771) (lf 9371900864724097204300) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 8707773004689676255240) (lf 14564384921) (lf 14564384921)) (node (lf 140204578660539) (lf 9002956974950468698186) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218043535) (lf 9298140881439586730008) (lf 122606218043535) (lf 122606218043535)) (node (lf 46734143692805) (lf 882794047180668942) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376054815) (lf 9224317870850037137422) (lf 6376054815) (lf 6376054815)) (lf 3326221)) (node (node (lf 3959808045) (lf 6862945487022662680606) (lf 3959808045) (lf 3959808045)) (node (lf 8634058124478159274122) (lf 90170758971428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081577) (lf 7748380193164053757978) (lf 16712081577) (lf 16712081577)) (lf 3293509)))) (node (node (node (node (lf 73733) (lf 3342675) (lf 73733) (lf 73733)) (node (lf 1062952877965025444) (lf 7600896314765679738910) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8707854109071898132676) (lf 91270270599206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441600868428) (lf 909811795043631130) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43433863667727) (lf 1135014318145765392) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292311) (lf 8043618181331607306286) (lf 12819292311) (lf 12819292311)) (node (lf 121510330785989) (lf 8707502788712033533960) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028021) (lf 8707809049979369701414) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416393367) (lf 7379472327789397770256) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 9372063002007264231514) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 6051225688587089690638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872513900345131228)) (node (node (lf 95119098552453) (lf 6862945485923151052828) (lf 95119098552453) (lf 95119098552453)) (node (lf 4899528711) (lf 882794047717539862) (lf 4899528711) (lf 4899528711)) (node (lf 729169) (lf 738672810179985430) (lf 729169) (lf 729169)) (lf 3293467))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1543626759) (lf 1543626759)) (node (lf 7583703087) (lf 8043735266125826129950) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 1157562556342026308) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127393965) (lf 9002758795676143108132) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140973577) (lf 918841537910636588) (lf 1140973577) (lf 1140973577)) (node (lf 12416639129) (lf 9371900852629469298742) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 6125057697579801018376) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523800663) (lf 8707773037675025088580) (lf 8523800663) (lf 8523800663))) (node (node (lf 120407060603019) (lf 7527172381168909221904) (lf 120407060603019) (lf 120407060603019)) (node (lf 516145) (lf 725164211529007112) (lf 516145) (lf 516145)) (node (lf 8191345281055680184474) (lf 9224110705267177717774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056889)) (node (node (lf 100617059377319) (lf 6863008536317934354460) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039095304) (lf 891801247240732698) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 891795197510860822) (lf 2105553) (lf 2105553)) (lf 3424553))) (node (node (node (lf 92918464454789) (lf 3309941) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308953269) (lf 9372080988917983051816) (lf 16308953269) (lf 16308953269)) (node (lf 14027448465) (lf 1157562556476244038) (lf 14027448465) (lf 14027448465)) (node (lf 139654084772014) (lf 7748542328248197529636) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 14295441541) (lf 1135039060579942512) (lf 14295441541) (lf 14295441541)) (node (lf 12685107355) (lf 9150566947541339553850) (lf 12685107355) (lf 12685107355)) (node (lf 999917328870719638) (lf 7453367386077380771848) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1702429936701104218) (lf 9224281872839343685702) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1302559) (lf 6862900447727854010392) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 88519813808136) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 7748524301755060109326) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 11879653543) (lf 8043699236229295472668) (lf 11879653543) (lf 11879653543)) (node (lf 7969930299079227113608) (lf 747687708901818404) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 6125057707475405668378) (lf 15906676901) (lf 15906676901)) (lf 3350935))) (node (node (node (lf 1946296325) (lf 3309947) (lf 1946296325) (lf 1946296325)) (node (lf 16443220149) (lf 8855364991469339918380) (lf 16443220149) (lf 16443220149)) (node (lf 981902380739748034) (lf 1157562557281550418) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2007283) (lf 7748515307749944885286) (lf 2007283) (lf 2007283))) (node (node (lf 10256777031044749778950) (lf 8043483056850111528976) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8389107757) (lf 9298239989218691383372) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 8707809033486695284744) (lf 16711885001) (lf 16711885001)) (node (lf 9298289549712696230074) (lf 1062960570653573194) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627843072142) (lf 6198817663272125448220) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1459212463588810756) (lf 1157536164438687758) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 105785658223678075989245982) (lf 1098956382323769358) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408145)) (node (node (lf 19998916654) (lf 7527046288075924013086) (lf 19998916654) (lf 19998916654)) (node (lf 51132458688581) (lf 882796797234806822) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355549839528) (lf 9224119719063502241818) (lf 136355549839528) (lf 136355549839528)) (lf 3457353)))) (node (node (node (node (lf 565253) (lf 3539285) (lf 565253) (lf 565253)) (node (lf 4228243471) (lf 9150422816960100646942) (lf 4228243471) (lf 4228243471)) (node (lf 1062970472097464516) (lf 1157533969039278148) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873069) (lf 9224317877447106904090) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961593105864873598982) (lf 878304192388087836) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3825655861) (lf 9372080992216517935150) (lf 3825655861) (lf 3825655861)) (node (lf 14295916741) (lf 7231799291609604079624) (lf 14295916741) (lf 14295916741)) (node (lf 139104664330421) (lf 9003074048749571244070) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 7895981161854204739600) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 9372081032898448162936) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139083) (lf 7453178238191565750286) (lf 138003542139083) (lf 138003542139083)) (lf 9445872510601273245884)) (node (node (lf 810742502202318980) (lf 7379472334386467536924) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027664488512367419398) (lf 945844442500841494) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827037) (lf 7453232285785140805654) (lf 1827037) (lf 1827037)) (lf 3440925))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (node (lf 7583703081) (lf 9298140884738121613342) (lf 7583703081) (lf 7583703081)) (node (lf 13893165199) (lf 945864784204152902) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368015970476) (lf 7453367401470543560740) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5435957257) (lf 927848737702264884) (lf 5435957257) (lf 5435957257)) (node (lf 16711622837) (lf 9371927874227233570870) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215052822) (lf 7748371176069194350600) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393785) (lf 9002956971651933814852) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 981871590655615114) (lf 9298077826646756917264) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1056817) (lf 1157516372826439688) (lf 1056817) (lf 1056817)) (node (lf 9224371956382669815962) (lf 7748380186566983991310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105593)) (node (node (lf 12215238823) (lf 7527109337371195686940) (lf 12215238823) (lf 12215238823)) (node (lf 13490512069) (lf 1157536165243994138) (lf 13490512069) (lf 13490512069)) (node (lf 1990885) (lf 9002920917566147346454) (lf 1990885) (lf 1990885)) (lf 3162411))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 16241868980) (lf 8043618180232095678508) (lf 16241868980) (lf 16241868980)) (node (lf 16174948553) (lf 1157554860163170378) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 8707809048879858073636) (lf 1974385) (lf 1974385))) (node (node (lf 14295670941) (lf 6346364587667236257808) (lf 14295670941) (lf 14295670941)) (node (lf 16845889723) (lf 9372026955618059157562) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 9224254817156718952456) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140467) (lf 9224317901636362715206) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52228882915343) (lf 9297870665461944008728) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 725162012908371982) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 9224263827654508593166) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 97318121808009) (lf 8043744272225569259548) (lf 97318121808009) (lf 97318121808009)) (node (lf 181425459019851) (lf 891802896977936420) (lf 181425459019851) (lf 181425459019851)) (node (lf 974919) (lf 7748371185964799000602) (lf 974919) (lf 974919)) (lf 3473729))) (node (node (node (lf 5167751197) (lf 3416479) (lf 5167751197) (lf 5167751197)) (node (lf 12416622757) (lf 8855392013067104190508) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 1157562559026380908) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9224254833649393369126) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 6862900443329807499280) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 9372081008709192351820) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278219) (lf 1062924286769856520) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 1126010965705277514) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270361) (lf 6862900449926877265948) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 1157540562485264398) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 7231817313704694988822) (lf 14967070879) (lf 14967070879)) (lf 3522833)) (node (node (lf 7315234853) (lf 6862972508620426952734) (lf 7315234853) (lf 7315234853)) (node (lf 7315497035) (lf 891803994342080550) (lf 7315497035) (lf 7315497035)) (node (lf 1117024664285675688) (lf 8707745992987516633114) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3244363)))) (node (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 11879702671) (lf 7600977379558972555294) (lf 11879702671) (lf 11879702671)) (node (lf 100948774286038799349235726) (lf 1157540566109143108) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 1098962979393536026) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113810124955787) (lf 878304192522305566) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639465) (lf 8855337974269622157364) (lf 3825639465) (lf 3825639465)) (node (lf 16443416773) (lf 6051225685288554807304) (lf 16443416773) (lf 16443416773)) (node (lf 9150688575524852891828) (lf 9224471006431507546150) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 50031738740763) (lf 7379481334988652527632) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 107762945105988) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 6125057700878335901710) (lf 122610245066907) (lf 122610245066907)) (lf 14093889002893577273406)) (node (node (lf 1026919682631049348) (lf 8043555121041219354652) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117661167575234) (lf 88520753332246) (lf 117661167575234) (lf 117661167575234)) (node (lf 1826977) (lf 7305793441184017317910) (lf 1826977) (lf 1826977)) (lf 3490079))) (node (node (node (lf 40133315338247) (lf 3408241) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879702673) (lf 9372026940224896368670) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 1062958374515998790) (lf 7583965263) (lf 7583965263)) (node (lf 16175161551) (lf 882795694837497892) (lf 16175161551) (lf 16175161551))) (node (node (lf 936836693155233928) (lf 1080971125167358006) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1531963) (lf 8043681238323460374586) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 7305658325498614562824) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114393) (lf 1062957272118689860) (lf 16712114393) (lf 16712114393))) (node (node (lf 1286173) (lf 9372026932528314974224) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1157533965012746248) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 9224119712466432475150) (lf 8389369947) (lf 8389369947)) (lf 3195139)) (node (node (lf 31338833158153) (lf 8855274910680699322396) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270279) (lf 1157554856941944858) (lf 14564270279) (lf 14564270279)) (node (lf 1990851) (lf 945838393039405078) (lf 1990851) (lf 1990851)) (lf 3309867))) (node (node (node (lf 900803498022609028) (lf 3449251) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64325524299813) (lf 7822338316140471222316) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 141300801126474) (lf 1728595) (lf 1728595)) (node (lf 13577380161132188794928) (lf 9003074047650059616292) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 116560313417880) (lf 8043465042451602014224) (lf 116560313417880) (lf 116560313417880)) (node (lf 1548349) (lf 9372026963314640552008) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 9002902895471056437256) (lf 8120901657) (lf 8120901657)) (node (lf 139105067229371) (lf 1098987168649347142) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 86441664369572614550765582) (lf 9297996766251510611992) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 738678859104550926) (lf 1663171) (lf 1663171)) (node (lf 6376087639) (lf 909805197973864462) (lf 6376087639) (lf 6376087639)) (lf 3326217)) (node (node (lf 11342749833) (lf 9371927859933582409756) (lf 11342749833) (lf 11342749833)) (node (lf 120410416439435) (lf 945846092506480676) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175112393) (lf 9224110711864247484442) (lf 16175112393) (lf 16175112393)) (lf 3178821))) (node (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 16443154597) (lf 9371909854331165917228) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158341) (lf 141304022384758) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 9002902911963730853926) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117659959230615) (lf 8043492064049366286352) (lf 117659959230615) (lf 117659959230615)) (node (lf 16980091061) (lf 9372026969911710318676) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 6124994650483552600078) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658419772) (lf 1126015363751788626) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319065) (lf 7822131141761518780444) (lf 1319065) (lf 1319065)) (node (lf 7822338331541218279556) (lf 1157559254183215118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587343) (lf 693636813906198550) (lf 17114587343) (lf 17114587343)) (lf 3375385)) (node (node (lf 7315365933) (lf 9297942726354516951070) (lf 7315365933) (lf 7315365933)) (node (lf 7315497029) (lf 945847186716147745) (lf 7315497029) (lf 7315497029)) (node (lf 2056427) (lf 7748524308352129875994) (lf 2056427) (lf 2056427)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p33292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2c03a820b14a526ce0a687ed80d6002a2c7c3ad0e661ce455c8735157a16bc2d287ed0c0e2ab44d9858f08312ade399873915721cd455e860914a60eb439b8abb06aa0d2c15382a314922a64559c18d041d26ce399873715762abc39a8abd0cf21ce455c87ed0c12294c1d68355069626cc5a685c50d46083c0c685ee93671ccc39a8abd0e722ae43f68607155a0eb42d785a510bb0f2c20c47ed875a1ccc39b8abb0e722ae439a8abd0e522d2c4d98ab310821d4c42e8ab70fda2abc33c8b2189ae1af23f6c7330e6e2aec1d68b4b156e0f0439c8ab913662acc42087530f5e31043f684df12b6016c52485db03812ade15382a91492016c4ad47ed875a2d2c3998739157226cc55988410ea621743c18b210e6e2aec39a8abd0e521af435d867b0fda2a6408480d112b52ace399873915721ca432c49b3846e08e4524805912491fb607283ad0e6616ac2ce83c11882133425a8ab28b1f0eb4399873915721cd455e8373155a181c1e58b4a875b170c2fc86050e661cdc55d873915721cd455e87290b5616942ce86311fde0eb42c5858f09a6135c26d84df15662abc555895b06e6128433b80cb13660bc438284c910ea04343a88ff9107e249411c865e875b3fbc39c87350bf218c430287330e6e2aec55e87290b5616942ce8fff0cee19e433d8aaf1532128406880d706c6101c1b9895b13662aac0bb854905e20eb43a8879510ea051438181170a5e2adc283850918a50eb639987391572111439b8abb055205dc39485ab0b3a1e043f6885b020e0eb435d80e5096a13245594fff8c0a1ccc39b8abb0e722ae439a8abd0e5216bc1ab83551ffe26cc2a482f11ffa1c1419a82a7055221d4524895b0ea220fc32f844508922aac492805b01893ffe39c86050e661cdc55d8ab90e523ffc35e885b10ba218c3a887530eae21d442087872006256c0bb810b00763fe449290058472112432f50038e6a1ccc55e8729019603245578a990a86400617587049fff0aa4151895b01922a627fec2f10a921af4382885b1ff721dc43a4ff98b5e0d5c1aa80c49fef19e426b85430d7a121c7d1885a9fe700647f983709feb1cdc39c85ee9fe71fa43d5818a9fe31ea43f3c81f0fcd3fbe2fc8733118619d42e047898eb21e227f6c1f517c13fae2ff86ec9fd319cc16d82589fcf16dc12c4f1b8ba619bc78d4fe580ce04f27f1c7390e6a17e43184fe188d2202e001880b10761d127a9c7390e663d4a7efc2db02693f7678488089fb70fcc0fa80af12213f662608f449faf019c0054fd58a06119a4d0c7330afe16ca097c551025e0532177c2ef05ce0b8c4d042ef932a0bbc4e14fbd88a23ef27d6c59d0e663eb27e9c3430b3a05b2096c12d00153f462e383849f9f04bc00547c78f8e098a7e6c3231f9922063ad88810e413f3611e8fcb835e089a7e4c17d05ee0c6c1ac4fc782fa05327e2c5c903393f0e33982549f8308ec1054fbf84e206727dec373079d3eee1b9855308213ee61ec843a9f6f1f4c19c4faf889a3ebc2d94fb587b210527d9c00900d60e7c21d4fb186b60e0a7cecf9d06713ebe1da843a9f5b10ec300864e9f57073c14a4fa98eb220ba7d3c75310b93e962ca879510ee20927d1c877102120ae3ab882b0b291d1e28487469f4305f42ab814c9f3f166421d4f9d8fa23e6e44188808ef321a43bc4e559cba141472a4f9990ee1f1a7cbc4671f2b049c404878b90ae1e2a7c9c5c707053e462e7820a9f1f135c2444f8d8bf618e27c5c2d7051a19cc12c4f8984820bec0c682049f0f2fac5f683589f0b05fc7b285ab06b13e0e2fd8f818b8617020b4c17b02d13dfe2ac87169efb049c7bc81ec9ef716fc0054f4986b63d227bcc78d10761ef27bbc6670ca13dd62768f649ee709c406d4f7187a63c5e78b81ec9edf171c2e04f6d8b9a17027b5c1f103d93da633985c09ecf05fc27881149ecb05fc08a4f6386b6002a7b0c4671ebf0f547aec7f710113d6e42b876a9eb317fc2e485c09eaf19cc7aa47cd91061f327aac5ff0b810e6e1ae839a9ea717fc32647218e561c827a8c8770f293d3e398865d1e9b0ce442188450fad3d2e39687310c213d2624b84728e8f049c3c687470ff20f5a435c80910ae21aa7a3c5951036220c41143a180120e823ffc83d11061ffa7a2c35d074120ce43388329e7f172479f4f4383d63d063db873d1066185279fc27f033d1dee41d877a9e73068439c87350e6616942ce8355068617fc33986e90dd60afc79c864d0c9e084411380a1086214bc1b0800b001a3cea79ecf2107ad3cee3a581ee8e831d04001474f8e9e1f023a5c7bf0e93000c3a587489e7300e42ff87350e6619cc37582bf0dd213d40d0873906aa0d0c326864f083608441138431086e30cc79bc3d71e6b3c5c0f7476990d21da2799c02100151fde42b87f68f7700640c547438f76061c3a187a48f571d3c3d54f318f421eda797cf1110093c2e0018f0b03153cb606c800a901b207c4064f2b9076202a794c3b70bd93c9e01080e28f43219c3d0476190ce1d82792c7370e6a126434c4f2387aa3c8600187f71e3f215c3a04f1d8032061a78dc7370e6a09cc34d4f199e260db278bc7bf0ff7207c3fd4f1587e20f52789c7f31e23219c3ef4f0f83123c360018f0b8f42219c39d4f0990ae1eea783c1fb07ee298a3d6c8690f593c1622282370cb9) (ReplayFast.packedGroup 6 0x1ccc39c80b10ea2134c0ca8afe8b0f1ce439980b10ea2134c57f88750f2a1cd458a82f10a921ca438087050c0a1b1439987390b5e0d541ab80c5127e1cd458a82f10a9205d42d2859d028a01cc08b89390832127c24b853118ce141c58544d38e661ce42d7835506ae031449f887510221cd458a82f10a921cdc58987290b4a19e426b87050c0a12240398363083224e20cac7330e7216bc1aa8357018a24fc0ca8373065b01cc49c41958b921ccc39c85af06aa0d5c062893f01621d4443a8735162a152439b8b130e5216942f7807100e62a1c49c818d08322a8c302900081631ccc39c81750e6e2c4c3c080b112d6137c154810681631ccc39c80b11546216c39b8b1306aa0d441a58343032a3e147e980d1173a2bfc26b8b21054e293402d900a832b1ccc39b87390b5e0d5c1aa8195127e031402a80570be9065639987370e722c4c2c38b0309a620943ce8735162a15240ba87290d5a0cb414e819501e628fc2b385950166057a356c85b0e661ce40588aa30e6e2c4c2c38b0309a640cc3e98735162a0bc40ba872906723f4c35c86ad032a03cc51f830d049a2b5a819c33516431ccc39b873916261ca47e986bc8b0f1ccc39c80b11546216c39b8b130e5203dc0ca829d1fa603445908afe81631f4c3ce87810e6a1ccc39c8b1505e205d439b8b130e5216bc1ab83550cf60a8c819896b206e161c26984db16062b7c81c80f501ee28fc0ca83130672057c03f80c1016224fa81cc60d17390cbe24f903481631ce439985ab06a20cbc11a80b1149a057c02d8a3f01ea3d9281bc7330e721cdc58982a30e6a2c5433d885b0e521af281ac3db001540ce151817509be041a818c7850f6321143d8502f867204243ea878390be1e0a816c7d5067140ae3a8885b0d791a6e2e2869aa0532b5c3658b0aa04f171c2f650258e721ccc2d78fad0ca51dc63c1885f0ee1408e57f80d71545408658180ed0329407e2e485ec9fa71cd43998739162a1cdc58986790cf62bfc0688aa28f97220c3e543db8e721ccc2d785a506ae0d541a5841107ba01a403583db161603040a68fd315f224fc4f08a3f010e046c5ae501d905a1e1a80dc5f90c654066034800aa02f1ce439982230c9d40562fc864ca02703dc7b250018cf64002808c7390e6e06e42fa500f8e721cdc39a85cb0d3216ec31943ad8e721cdc1d649b38b4a0d5c1a589b301b940362ca87738f06217c41347558eaa1dca804c5f90c9d400e1ad8ff98b9a29227e8c0231fa1214e43488529feb09d41d84ff18b5e0d5c1aa839d00be026c0604fef8bb6310257ac10d01fd2ab61ad8aac9557310463284af18e518362e28aaa8c171ce439a87330c1a182c58a4aab8e6e1cd45554af1818a24fa576c5d30339032e39b8735019603241d84ae78e6e1cd43998b170d5a2c1a305c60b15192b1639a87330b5e0d5c1aa834b018a083c4a08abb80ea2a3255cc7390e6a0d541a582050c6d183639c87330c192ade39c87370be91836303860d150d2abe39c87370b5e16ac1e785ec955b127c55b4aab8cde09d434d4aa187960e02535cff103111dde39c873703aa17ba3acc7590eed24e61aa89390e66210439a8af70e722bc41a5820f14d618247f64a5389be042a4e8c5af06ae0d5402c80c49273210439b873315ea1cd457b873915e2294c5508aab155a063449c8a6b13a2182463880d70cf22b9a556c5c91fe92aae3998a5304fe2a8249cc73314a62a842d7835706aa06340ef8a6b018a01c449c4a998b921ce439b81cb0bdd294e42087370e662bd439a8af70cf6294c78d8c7094a70d2c42083550e661ce4578873515ee18241058a6a92b70db4492cff1030d230e3ca88770f0121062e18fe28f8f1d54421463b958a1b2c57646378c7616d431b46a386aa0d2c103469d8e721cdc2f7805b0bd917de39c87370bd9163e42287ee87631a8c2db869c875b170c2f641958e721cdc39a87330e522af455c8abb0b1e2aac22284db0f8e256c0bb82a9032a294c11986090cbe21043a987831186042a0cac7330e6e2aec2c783ad0e6a2af41aa834b076219ec54c82070e721cdc0ca818d0bed0ec6399873715761f1c4ad82a9155e1ce455c858f1556136c22283ad0e6a2af439485af0b4a31c435e860710c22ab43aa87ef1186400c1d848c38e661f1c4ad858f155600ec0228ff912491f1e46187330e6e2aec2c78aab09b60eb439a8abd0e520d541a590091fde034454c82eb05461af442d820f0ea2060c3e34fef91861ccc39b8abb0e6a3fbc55e5009955e230c399873915721cdc55d83ad0e6a2af4529860918e23fbe33d80d115312abe39c87370b1e4022461c7330b1e230c55780231f252abe39a8733157a2abc39c8ab90b1e2aac1d685af0b4a3fbc20c8aaca0171ce439b90098b8a17b27f7c60706ca308a55bc5d11493008c1c2458f8e662924556858f007616bc1ab8355018a3fbc4924a49875a16bc2d28fff0e661cdc55d8ab714920a9c1d68735157a1ca42d785a5155e19e426b85430d7a216c3a888110912400e1b18418956f2adc1d6900318e216bc2d285e31ffe1cdc39a866f0d31401e009836ca0070eb4399873715761cd455e85af0b4a19e45578fff86e6106255bc3ad0b5e169420c87330e6a2af455b873715761ca41b18373155e19e426b85430d7a216c3a8881109113fbe39983ad06aa)) (q (ReplayFast.packedGroup 6 0x1ccc39c80b113c202dc00d80d9029a1cd458a88d1001604b455b812f15ae31c458586cb18f617ec37640b7818e02dc39987390162278439a88d10e6e098c065832f0761032e3998739016227841a585a504c6032c05b88d10b5e0d5406b827f13661054102900e84c71cdc39a80d301aa0ec2063c0b70e661ce42d7835506ae031449f80d90b4a0d2c05889e1029a23442d58b4d015e2dfc03380c712d6011456f82630046104420c83cf0bfa10ac1f3812b0149098e399873906ae16941a580b113c2053403386ac818f1ccc39c80b113c2234406340b78e661ce42d7835506ae031449f80d90b4a0d2c05889e1029a23443068b4d015e2dfc05b8067149a010c4b580c7818e002a06cc7330e7202c44f08735162a1cdc58986790cf6408a05bc7330e7216bc1aa8357018a24fc05b834b0b4a02c44f0860d029a1cd458a88d10e6e2c4c7c48aa30cf62d340578b7f00ce002c0108204816f24e439c873300ea2a1a058c7330e7216bc1ab835504c6031449f832d0e661cdc39c8b1306aa0d0c1a58351016203941318f8512d60aa426f85af06ae031449f80b70e6a2c54178854909a619e457f855f1f762b7c02280d889a716bc05b85a5082a181439987370e722c4c1aa834306960d4405880e504c63e144b582a909be1cd458a87291ff9098e39987390076142c57f826312d61cd458a854905e2157c39b8b1309be134a305c3f7176d03660ba80d884c7157c05b87350e661ce458a82f10a9205d439b8b130e5216bc2d2835506963f4c0688aa3028a1e5c3cd87530eae1f2443e82630e0a060c302820f0fa5157e05b80b101ca1ce439985af0b4a16741ab8343022e05ac51f811b161614bc305896b1fa6183424b8c2718b210441f989388a1702dc05880e50e6a1ccc39c8b1505e2152439b8b130e5216942ce8357068619e426b850b022e05ac51f811b161614cc29786c508be1c0443c87531021142e39987370e722c4c26b8735162a19e405b82f10a9205d439485af0b4a05143cb879b0ea61d5c409887d09121c141b1841107fe24e2269c1750552036608588c3028902de399873901b202dc03588d106eb006c00540d98e721ccc05b811706ea2bfc06c873716260d541a1834b06a202c40728f8512d60aa426f850b1616149c39a8b1505e215240ba87290b5616740a287950ea2216c35e867b15461324127902086eb1ccc39b873916260d541a1834b06a202c40728f8512d60aa426f8735162a1ca433c902b09a503663998739016e01ac468800b08ee1ccc39c835506860d2c1a880b101ca3e144b585af06ae031449f80b70a162c2c293800d01b22b7c0228b4700e6119c40280230e7a2cec3ef837081b31cdc39a85ab0b4a0dd425080d90d35142e05880e50e661ce42d5859d06ae0d0c28585610aca157c57c8a3f160605bc21584cc8a1713d405b806b022e0f4439a87330e722c54178854902ea23442d785a506aa0d2c0a287930f361d6c3ab881b10fa142c22f887504162a1c0058021004610640ca4ab98046002a43ac0b700d61cd43998739162a0bc42a488d10e6e2c4c39485ab0b4a18142fe870507ca19dc33c840709422bfa1edc17507b5161e0ba86c507b7143c40d875b0f26051205bc0b101ca1ce4399859d06ae0d0c0b58a3f07b62c2c08d85650b0e25ac39987370e722c4c15484df0e6a2c54178854902ea1ca42d7835706aa05143ca87510f0220940858595007602dc57845878e661ce41a1859d016203941ab816b147e046c43a43db8e661ce41ed858712d621d67e9860d1785161e1ed87330e720d0c2ce80b101ca0d5c0b58a3f0e6a2c5439b8b130b5603ac58188750b0e2bfa43ac7370e6a11dc33c8ff517852046409848687b71ccc39c83430b3a02c4072835702d628fc1a5815502322b5c4088aff07b61b1416e48118e661ce41a1859d016203941ab816b147e182c4b581511fa6033c40880690c1a2dfa408c7330e721ab6468800a8c171ccc39c83430b3a02c4072835702d628fc2d580eb1606161e23584c887b71cd43998739162a0bc42a481750e6e2c4c39485af06ae0d5433c84d70e0221d443c87510ea61e0441288130b2a12241fc893907b22be4220843d127e2b7c06289d100ae00ec526896b054e042a0cac34b06aa081439c8735127218dc3058fec81631ccc39c8355069606540588205150d02c639a87330e722c542a480b10ea21ca439b8b1310ea2044302900115460bc4382867915fe03642c388d10b5e0d5c1aa81f100e224fc060800b0d5a0ddc1ed481190221ccc39c834b06aa065410781fb150d2046399873906960d540ca820f1fda2a1a2c3c1950e721ccc1aa834b1272161c1078077150d161e55c81959022173c7f187390e661cd458a873716260bc4058875110ea152439488110c0a1c1433c8aff0b0e065400e88d106e640d2408c58701621d4440887350e661ce458a85490e6e2c4c2d785a5164210641b1837315fe19e47c74b2192721ce43998355069601dc1058a86870717541c14ab78c0a16bc2d28355069601ac10587d3882a182c49c46ad8e6a1ccc39c8b1505e2152439485af0b4a16741a5834300ce01a420a86050c661c0c2fd853305ba40a22c3c19503be2ada131c67b0546098a0cac7350e661ce458a8737162616bc1ab8355018a24fc2c3867b154601c4543818d156e) (ReplayFast.packedGroup 6 0x15c02a85a5082210642fe80c90856032a064c5af00ae1cdc39c85ab079e1f7c2e785ec80af1ccc39a85a500aa008c3ca806706960d5c0a689e30b5e0d5439b8739019203144a08071151a01cc57b805b0b8e16ac02b85ef1f7a3e2407140ed8b5e16941aa834b0416105406340c98b8e0f2c2f640578b8e17da02ac05500ae016e39c8737076e409a02bc0550e6a1ccc1ab85af06aa015c4a080c300760f0414e405780b603b423b805701922d845b480190e6a1ccc00d80cf01aa2ca44b689e3008a010c038892506dd016e30680c916fe015c02d80550e6a1ccc39b8b1711a60d5c2ce835506a20d0c580867d154a19d423884c102de2d6452180ed00360334594896d008a010c0748ae1149e2af41cc81e5035e230a02dc0c916d218345bf87350e6616ac2d2805b16ed03b639a8733019203b452188d309ae2dec00580c900ae1cd439983570b5e16941a58115029a2d744f1811b00e62c4457b83dd0821045639c87350b5e16941aa834b00d60814208863681db015c39a873311a60d5c2ce835506960d0c0b6800b0252278c10288108193015439a873306ae16bc2d5835506a203241e080c3128203b408a84b701ea03cc55e8ae7015e2d4225bc05501920f041ab87330e6a16bc1aa80c312820d0c5218085152e089c39a87331486032402a85af06aa0d5c1e080c31282021c57d839906a216ac0768115054f0a4408140ed8e6a1ccc39b8b1712da137c154805501920f0405885af06aa0d5c0618941089208e40bc872901da0394153810681db1ccc39a85af06aa0d5c02a80c90782030c4a0859d06a20d0c0b78a43010a021c54b8afb07322c1c07580ed165a2af40218295035e293a153c75b0f0d0326064829d8e6e1ce402a85ed0b861cd439985f501622b842228b1709b60e1c1d787ef108a1e143f8882d108e1f6430683570b5616741a88343054e05bc5218173053a2d3408a8b5112da1adc085429d8e6a1ccc2ce834306ae05bc521817300ae1cdc58b80b10e520d440ea86a3052a2a3455e8233053a0c4c32f81ff06710a9e39b873900aa17b42e387350e66234c1cf84c1054e006c0868ff10015032639a873306ae16bc1aa803b0acd015e06484b7020a1d5c02a860d0e6a1ccc39b8b170e720e8c54c85c9076e17bc0dc805716fe2d945b4802b002601343af87cf0fd20dbc33e82711549015e39a87330eae16bc1aa835700ae159e06180af128112de39a873312da1ccc39a85af06aa0d5c02b80c3128205e425b80e50e6e2c5c26f82a9020e1e1c41688470162112411c898a896f1d5c39987350b5e0d541ab8057018625040bc8055070e16ac2ce8351068604540b7896d148601140218ae1149e12dc1cc8afb1186021c5ac80e91f962af225bc7350e661cdc58b84df05520d441a18b0701d6159c083877f1106206425b8ae7157a2a6414a475780ae2a6459b85d916a10a9e59d860d169a1cd439985ab0b4a2d1c02dc4a108fe2c0202bc1830e6a1ccc39b8b1700760324479805b00b2015c527896d054e12140bb84df2062042a26bc7350e66234c2d785a50c0a1d5c20c89e300e62bda02dc7330e6a25040bc80c9123a23cc01d81830e6e2c5c05887290cba210c42488450fba1e143da8485149e016c4b682a914a5121615381c281931ce439b901e80ab234439c87370b8e17b439c87330e6a16bc1aa835700aa030c4a089a311a2171c39b89b30bde0d8c0588449047205e458b87290b5616741a590250cba06bc1028843157a2a34422829d032a21843c288151f7a2c0426b86bb0d7a2b9c33e84cd098a2a94072845f020e12144b685450192278a4d9c8d106aa01542e387390e6e0d440f285ee93470d541a18a9912d7089c81248d18b5e015439c87370b560f3c80f87df8b5e1cd439985a5155e170c20c8ac515ed1d5e1ab85a50696053455b800a80ab1cd43998737162e01543ef805511e60f2c48e87330e6a23444a0817900761d5c41689a310921f743da87870e6e2c5c4b58a4f00b6294c4b649a38162262e394865c92d706e439c87370e6a1ccc2d785a506aa0d2c0e181830bde170c20c820f127f2aec57b475780aa247447980b10e521d5a48ec7350e6602c41ab85af06aa1124060894091e702c439a8733046e08e452780591281015602a87330e6a23cc086896c91e70414479405580aa23ce00d805f11a316bc1aa835701811dd621d82270ca5015639a87330b3a0d0c1ab816f148605cc0588ae1088a00ec39c87370e5217d40ea81df00aa250411c88d101721dd4416884711e6181480248f396c21cd439986a3151a07dc5bd48d18e6a1ccc1aa8343010a089c54b48c38e661ce43294875908e204e4168774902301c454647df854e0aa4527805b12d91f4e3368f248f930f74005479b819a002a3cbc5c50b811e5639a873311a6002a3adc82d0eaf211c32e4753898203f23a8c35d003e0ee41c040ed8e6a1ccc57380ed160d1cf62a482f10e0a051443e86ad905a1e6a076c0ed17411a6e33785c08abf17442e0426384c6277c4e2811f1315098e1318a1b02362b4a285c35d0b81134e337827504ad0cbe1088652865b172c31940c78e721cd449c8637018d098e08e81191471036616581ec81971ce4399864c818f1ccc1aa834b0416031c47980771239031e0398075134502de1dc805e816318341a585a506ae))) (q (q (ReplayFast.packedGroup 6 0x3ee615f81ec90b7216c7fd87009f6708740e281b29f5308740d94f93864a05ba7c7c3f1200d3e16057807a9eff324c0098d849e4b09d443b4f1f895e12cc6c34f078022061a782c281036d31ee1f8801906e211841ea4c6f906a319e1eb8bcd89462f0e20d8f44977f14141ce839f0836128c1eb8f5d10692e860fb83f7002a27845d048678a0a219a596c3f1165a2b7a5d0c7a503152e763a080031e121e845bfc1ed03162dee15f883a96ef2af40c34b69837206ca5b2c39d1012106c3fb83d696bb00a43a44b598eca1efa5a6c22303652d1e1f88adf00322cb64f0841b0fc60e741d1836c964310dc1ce49e19e121fdc41281eb07a6184c10889e096270c0c38b4afb836e06d410881b915f52c1e7848b03842207aa580c1ef042206da57fc3a308360e7257dc74303d51c2633587090ddd2166328864d04221c640f586b310b21ef257cc027015e003c3a0876300f51bb63fa87f30ff21ff442988331e561d3c359846903d61c6427a82110dd92bc614881b695d30afc573c67305220962570c2911fd12b7e0fb83f100322b4c1e94ad78fc6209430a4ad38fe61ff43d0874f030e2b160f58abd837208440d94abb802a061a2afc35b0cd6157a55bc2f504152abe23f8464954b20ac44449b386ae26cc10882bf03dd2a8e2ea802507092a860fd83f70c29220e20d83d290ef19cc16d825690d300940cf48679ebe20d242bc4651e5e0dc2426c3f707a5212e27a841b07ad211612d818a9077096c12b48358a0a11a2418c0f3027120be32d882d8f8e208202bc17700ad1cf60ba873c90531cb47fb481f80ce3eca349c4d90d25044e00d811282530d6c094460d8e5a18323e7c72f20011af639786bc8d771cbc35d414582ea051238ec72b0e391c7e395871e8d731cbc35c46ff8e5a1bfa32cc7310cb1042e0bb810a820f05dc083410982ee0422380c72d0e011c1639687048dfb1cb437e47038e5a1c0a32dc7310cb51e7e416879e8e7f1f3c39f47918f9e1e423bec7cf0ef91d9e3e787668f1f207c3c74765903e1d92400c8451001207643b881c8bbb220c2ee481b9106206a413c83b10991e3641d878c904b215c41a476390ae1d8a3aec8690eb9208e433884a8bbb20c42ee4595905e1652410c8290b291f6641385948faf20942ca474d904616522b7c8210add0ce63ec83388e771f5c19c40038e76000a39fc74d000505ce39f800282b705cc0ad415d82e6057205cc1790171057e0b9815e8d4715cc351465f8e6a197a3abc7350ead1d7e0c0875e870700941c1456786b6159a54bc2f51f81136e1ad84da951b008479f41958a820652543c731200929261ad8a4895070d6c7e84a5389d23ef2097c17d025d293e2288fba949b0d6c7c9485f8e6a3dfa062c181018902fe0c080be817b060405e40c38302030a1c0c35b070103060c080c087c70d7c1f1416f82f605ba0b5c17b02d50dfe1ad837e870b0d6c1c2447186c211c2237c36108dd11b61b0846c8fab1cc4782437d86b60df21cfc35d073d0e761ae839c88e70d84239447586c211d21f0c35f07c10f9e1af83e687cb0d7c1f247178e6a1c5a361c7370d8505b60bd816c8e4f1ccc39347158e6a1c52389c7350e251c4639a87108e1f1cd438745f786b617da0e0c1c106721f543d7c85f0f5d28fe37986ee93c3195c20d86508fb70ce42ca8fa90fb51f4619c82cd0f9a1f424efc7d106711f7619c87dd0fb5271621b8f448ddb17fc37686f30c22195c32749b382c23f921abc06706ad268e3bb8aae931720f43e1c8830f8524fe2eb8c7e8e8b1d1400149278bb6313a492c0af01291db640f876c923b1ce439b85af0b560d541a881e5079e17d2479c7350e661494374485990762162436c83b10d9234e00580cf01f9230e62788c318fd23461a583431e720b72461c4af18dd21c639c873501622c243648acc90d7106c19748198daa21ac23447c18f821b543e7887090231b243638f3686af058405541e78d9a1b2c02a414d83f6301a076c3d10b4a0d2c1ab814d01da16bc20a859d06860b7429988d103ce2044305892700e226da305c3d10c1614243f741e791a216bc1e885a5082a1cd40f388c3152a1b2440c48d187a216942ce85330e6a234430587ef0a121fc2468c3d10b4a167429985af082a210c40c48c387a2182c16587ee908729543668a6290330f442d2859d0a6616bc20a8bcd18ee3c1c0fd8a55023e27ba408c9bd00e224a2305c60b177d1fc652b86c915051fbe1fb8c768fbf2484498808f11f11ed6043808913f51e561388f268f0f2bac574860914c51dce0a8802f0ed7025c0018f1f0ed51a4e0ba82a502151a2634486930b811d7e12180c08227044c070475b851e096418f80fa8eaf0c1438a46a388963ee233ec4510a9a16ca32ec7310cb9197e34b85550e2518de39a82b70d1e1b0a306c2f10e0517de00f85c71541159e2e6838089b717341c244d78b2e166c20a44b789c615e422685b2853b17e432a419582ea0b9408e8144825318bc7fc411580423f12064c66d06c2126423940578552137c2ca8773020d0156064801b0b4a16bc02b8115082201540348794822b015406487350e66234c1ab85a506aa0d2c57b884104162a340ca8077003a278c7eb814c81931cd439983570b5e0d541a580c5128203240948115041504a63998735127d045642080c98b5e) (ReplayFast.packedGroup 6 0x13d47a5c49308e522be1e0904319791bb60fb81ed0bb20afc25f84b90ce217fc457839d084a3c145f78bf10dd93c163388f6e915f12fc25c86710bfe0e641dd83b701962fbc376c5b30a261bbc2aa84728d830edc1e08cd088f317fc2ec90391cdd11b60fb80011e8a0e7c2268827077e0f0421b846d0f7e1764698900b1fe232f2236c1ed03d60afc2ff8433086e11e433885d917de2fc42d9851308da155437744799cde08546a241cf8ce211d20cac1d30365000637688af07ee219c00085d71e961b0400088af07ee1bb42eb819508fa11e427a8d870bfe07ec00b89e10fc61d041b8802f005211fc6918223039d11e622f847d09ea13f427b87e508f207ec00b8f0508363d141ce83a309c60db426487e30afa1d8c784807d03da04fc15f81389e0b005c1e98f051e31065643381951e97374c2ff835d20be376c23f87e588ca202440287f71e220f4c57f8368832b41cc0ca8bd717b217fc815847d09ea163c72481fb08fe40c223ecf5f08d1065623e841b073a0e8c00b836d0fc63c243fb83d509ee13f43f28f2b104a1d8c232847903f601f403d8f4b03da05d40ca84411f4941ee803836c88fb0f4c3fc8f2b0fe63c44232846908f211f427e801706da3c161e987f310661d840fd807d00f63d2c7b88175032a111c7d241cf836606dc0ea82ad039e32e45998b310b1d26ce2ff905e8ddb40f40009079207a00044d98d850bfe1b0445783f706ba417c71e81fb0dda278420d839d078232c4014800f0e8126ce000903d20f240f400086c1115e0fdc4338dd10bfe0d7482f8e3d03f62784404846909ea1bb420d839d13660f046908af919611bb62ff89e1101211941e98f710fe61ff415f88330e9e18540f5867904223c1437650798bae38d2839c1d3051606d2457c3f7095e40f400086c120e63c7c457850515d20f543fe874f20ef07bc807c21115e122be81585ff1c6a18141e88dd303f6005c10488af1163403c1b848af9c6a118423f8e4920be22bc4588519082d41d60138d22a0e71b041fb903d09463d1420d83d30ffa1d3c1cf844d0d5218141e881fb082607ac10881b3039e17ac1048a669367019c4d98fd702c204dc3df800d027e41c63b2807ca0df0e8c1be506d87ae3d74233506b8bfe157a815c21d046f073c0d940018d8240f400081f707ee005456983d509ee07dc56983d308362bec14086c50bfe27843d28187031606e40d9821103d61edc41986130c2a195c11b843f05d6216432e867b205541a621984c881a7034c09d5067805e2e72832c29115f5418e0ea83c1036606d41ce864705161b0c2fa505f8cd61e5a63dc1d507820e741cf80630866139c2644001896612bc1fb905f094607dc2ff89e10f4a1f8c0008ad3030e31ec0dc8d9f20c30a440da4001803200046cf505f87ee128c0fb8f4508360f4c00a8ad2800300040068011199a075408681b301fa01741088223029e02b40f58d4101221db63b687bea0bb1b0c2f7505b9016119282cc47708cd07e6309860f03f21c0282bc7670fd1415618580190f423c44419818b030e0db430982e1053e08ac2228f4ea0a73c641e950518e9e07aa827c2a90fb541361d9839ca0970edc1ce504980460dfa783c1bb1e0d411e00f8a4ca08b00540c5498b93160862821c01116b91b062ec86c097431e7c19c4827876e0e7a360c82717421b04812c5d71c4d1b0681e902503ee17fc2eb8bf917ea39ac1f8801913c21e943f188090316061c1b8883504b606e423b847f1bc639fc33585c50d3e17c436084690cce13d42c750258bfe0e8c81e81f70bae409281ec5ff207319cc7b7500b87820edc8054ba183f6209c5d085ff207238941f889e10fc6202481d839d073e106c1e987f30ffa20cc3a786130cae40f451f85b70cd641062f885ed057640fe27286c2a07b13d4234503b87460f047c78caea07318141e883b7073a10942e38023149a0e0424e8414974319cc5d0503188ca27844044ba183ee17fc7b79039073a2efc20d8ba107ee3dc25d0c5ff0d8a40c46f0887704b62e8281cc35d0bfe17040fb8f6f07460f042ef900b204232f481c82bf05b607b46f087bf101a20d281cc1f72066009c698843704ae194412d8211206f062c81acf3103d540ce0fb8b9ca06307dc1f8801913c20f4c81087a50fc61fcc0c5818706e220cc170847f08fa184c30a87d520571c047fd883ea053029410f80c4a0430fc48104fbb857e04d2413c4af0bfe1aa44138e270ce607dc7b78e6b07e200644f087a50fc6062c63d825b0ffa3eec12b4f6f86b63dba813c10d0036018a812ce6b20470fc400c902186da403e4f087e2904f128c2ff835d073e3d141d183c1076e106c33985c10b8a40840fb900b201e209c3df825b0fce1fec43b83d718f614146f05021995e38941f88f8f203f3c4c1e9500f83ee07b415f900b1076209e0c587a90f4e1f9c3fd882707ae31ec23086831ce5402e00c80111979401e7888002a00b0afc1408258a00313d41ea4ffd842a07aa7fcc10d00c528fe0f68615057e28fa7fbc1c9032d163e169858e9feb009c39f4ff1804e1d227f2c73f0ffa0f4a7e9c6f30c293f461ac870b85a2095a16cc7c70cb90b4e16982d88b1f19ac2ff86f10dde1c943858358875f20842c783ae90d3175443442d985b20d627e5c4491e9d3f1636b85c09f7b1c8c3264fbb8e9e)) (q (ReplayFast.packedGroup 6 0x1d7e22a875e984b00042e48858983f0da41d1839f0fcb128c3f24b47802641ea574c1fb00f521661ae8f5690ab17240ef83c10be1214e232882d8746128c1cf451d839606ca236d0510ff90eae1e5904683f313047ec839f089a30e2000c00108da07e41d5882d06c217fc30285d71c6a417c1f8851d08ee214c61281cf09ea21541ea485387e2214c3df87e706d20dc41d1800d0026307c65948558fe63c4400b83708a3b40ac338847308e213d428e83d50ffa1fdc3a78853099a361c2d484e710aa138c65981d50366019411180c090ab004c014874090a72ba483b482da01607e2360c02d20e90f361f88370800311b40fc867106c217fc1d586051ede417c3ea8b47000211dc416885510a60fc41b8907f0fc61fdc42c83d3039e106c25c80cb073a1b0410881ef057e1bbc2aa83cd06921c5a429c7d50bfe19c47b7885298f708440f74c39873e073c1df847890ab004c429c493091a2f4c5ea83cc905b1f545988b33092612341e6482980521ace3a0907b0fee2bfa000c46d03f20d842ff905f168e1f543388f6f075611cc23884f50a26128c25c882d10aa0fc400983d520fe1fd43f988531e2220cc1b6837107460e740fd846d03f219c42ff83ab000207b40f58615057e084437986eb036e1c644d082810d662f8c35b882890ab2f4c5ea84d4905b2cc459984d58ce211cc23884b908f112de7868186879b11e42d984bf039d0eae0fc846d105a0d842ff905f0ce217042e386050bae0eac25b847709aa21541e68c258bfe19c423584e1099a165c39186f10dd20be438b485590aa00340088ccd183f07547fc485583ee41921e6c3cd039d13560fb83f1003222c21e6c67103ee13541e6483b835e17d225bc67103ee13543388473079b13d41fb83d487570d842ff86710b82171c0fb83a30bc6177c1d581b3036a305460b821103d61edc3d08c1f092612341e681cf096e19343918854879b305c60a85ff0ce211e41e6844d199a193400886e71076062a60fc67108e211cc271851d10ab0a44266482d88da07e41b085ff20be2d1c3ea86710b82171c0fb860509aa215442c882d073a0e7c20d84b915be307c0088afb165a30940dc81870f4a3c240f682bf0dde095c2aa8c3585fe1c5a612c1b31787191c2fa482d83f211b433881f706c217fc2e0905f09aa2d1c42a88590faa0e8c2f183ab036606d4108828103d61edc3d08833077e07e41b085ff0ce217042e3882d183d216627a846b17860f5a416c1f70022062c0fc867106c217fc2e085df077e417c2e381cf094612fc1cc80cb10b220b433d8aa0905b30944164c1f96762ce423c81cf097e124c2d94b47878207541ce839f036606d425c86470bea2cb615886c290ab19c40fb84d510aa2cb40fb80110ce20d842ff85c10bc6177c0d9821103d61edc3d0818b04b617fc338847308e20e6432686e704ad215633881f709aa2154596c39d08360f5c4f0c4f508e521563ea83610bfe19c42e085c707460efc1d58b3b167211e423947d5884a0eec1ce44d58fe61ff43d0874f03da07ac15f8211036606e441d8184875707dc81141f988da00040fc8001075638e42ff85d71c8a0d7482f8e5903f61352360c1b30bd2194226ac5d71c8a0fc44f087e310aa13541e9841b073a0e8c1e087d489ab0fc43f987fd10661d3c30a861303d6195c108864f036606dc38c81d5050232dc0098f8f06e20e8c33c839f09461aca1d5c5ff0002157c2eb8e45104e0edc2e3839d083607ec1fb83d30fe620cc30986570be217b40e9903e83f340f40fc85d70bfe068426a81f7187230d475283f1003240844f087a50fc6062c0c38371075619fc7a044d58cee17fc0fb84d5165a07dc57d902b183a307c36087b70f42062c12d8673051a0a1c7e846c183ee07b40f582bf042206cc0dc81d5030e33443d48ae72086368a26ac00d003200443608cd1073e31ec25e906283f340f42eb85ff03ee06843628b47187230d47698ea50b8a0fc400c8adf13c22b4c81087a50fc60f541d1843d0316061c1b8856103720eac29d84d5105617c43db887d0cae20cc0fc4b478bfe07dc1ae905f168e3ada81dc39d20d20e7a812c7a51e1207b2236c5d908d91f567c78cb688db1f5423690248fab17643ea4a3f8b8e0edc1c047d588da000471587d5147e3892782c4f508e62ffe23b8b1da00e0dc251fc3f1147e0f4c20d839d1fb20f0481d8d83195e1fa400980290e7d28fe3388bcf17a21fcc788903b073a0e7c2128433097211e4416cf4b0b651f562ff80011e0a38aa236c00103ee11b41f880190bae176451f8bf717e617fc4f090210f4a1f8c0c5818706e213541d587bf0f6e1fec41983d307aa184c21e85610a7620b43ea43ab89aa0a7c1f881f703da07ac170830b20aa08ac3f981c107a60f541d585610a761f6a51fc01907e241fc5ff867103ee07ac0f6801907e217fc81083a3073a0e7c20d842509720f4c3f9883320aa28fc0b88b1d08f12ffe0fb81eb03da00641f88bff0bfe415481087f315fd41fe3df87e70ff60db457fcaff07a541f62ff8f6e88db1764236503185761b0a236c00108da1bb480585d71cd5402e2e38fa58ce20d847aa48af83c61b0a376c5d70bb239ea23cc5130a3a16ca236c46d000217fc23c8671097212fc26086ed0f7e1fec2ec8f6f1b262fbc5f888af073a106c21283d70b66) (q (ReplayFast.packedGroup 6 0x12945c2803303d61ee43df87b70ed21e3c4198095012e1bdc05886130886056a37bc0cf075a2aac2db85b50e6a1ccc303844902b624e41ec86e911861bd42e28c7882b72c8c2db85b50e6a1ccc39483190e4222243cf882b02b6152429f86f7024a42b463f48f38e6616d439c864d0b6e1cd453d8a7f11e6181c53083d90dd229e4363893e91e70eb4353c5d718e50dee2da87390e66193c39a873911e62a1439b8a8900aa033c2da87330b56167410884c514fa1a9c3268431170a106c1bd48f38b92171c2e285a50b56033c2508377075a1cd42ce88f3184631c423f84c515562bf2479c1f711a7175c5f4488198e607dc5f4479b875a0d541a585c9040d0dee02a803303d61ee43b48097012a175c18c856d04721124440865c86ef033c2da90b11876175c635412f904a184a06ac0b10c0e0152067c0d506f60f7c2da812f06ee033c47985b90b6e16ac2ce834b06860b742148257099a3cb4238437b81aa033c2db85ab0b3a11d421484cc86ef01ac29383e4825f16bc2d283ad0b6e03541ec847306ee106206ac5b50195033e2da80cb01aa16e42db847508e20f7c005837b0b7216dc23a83df0016149c238859d0686234c010801b019e05b407f842b0522247206ac5b90b6e03547d6812f01a23f9c3cd4fad81aa13047d640d58b6a23cc2db834b0686095c12a82dd01f201ac06a4fad84e23eb27f3c3df08e53eb62da88f3075a16bc2d2834b06863eb41488fe705ba149c035841907c93eb62dc85b50e7216bc85a891d1f5a01a41ba412f8b7216dc1a58023092e002c239812f01b9431637d87daa1871bd453450bd875a0d541a8834b068631dc0fb8f869fdb07ec7f6501b80460e02420c01d1081402663083f1185d21ae251846883cf079c39c873303d621ac1eb4bf980320dc259bc7350e661ba437584f5057e3cda420c1c903350eb642083a30759210680482110e721cdc39a8355069621042e6805b0bda0f2c2fc863303e2081454c8b37167e2fe40f5800f1fc700ac3a54b378bb62cdc0f5800f005a1d2a420c7390e6e1cd42d785ab0b8617bc2f681b91082268c1e781df0bf23f8c31983e903e22ccc4ad8bd10bb62f62599c9a3182e176c5f8484190820fa439b87390b8617bc80490bd035e2a642f683c10e6a2ccc5ea8b3b0022406c57d4b338e6e1ce42e185ef217a2a642f683c103721cd4599901b83e2406a599d0090422256c599801303d60db478887b692b700644ad50c180322bea85fcc330bb62ff2236c46d07a5314e3fd83d717ba316460d8c53003242aa85ed0090e721ccc1aa8343044e17e421b864ca17719bc85cc5f90b8142de788836ea12f425c32d50b58e721ccc1aa8343044e10c432648f38ce223ca06ac35f0a4e04dc23980d5001542ce0dc8f1ca1631ce439984290c991f063e081eea15f21b43de50ad857e1baa855c80d0fce11fc1b7882d08c542a62e785c0a13b3c743d4909d0f49429e3fd83d480a3014406250a59ff61f5a851c7c70f3142861f484771545427e2818468a13b1fec78483d703cf079c0f64881910220f284dc50308f942660fa87a11575425e3e38886a12b07240d950939e1207ba804c7390e664022848c5fd07c5423e49c86c707a942360bc88210fb21d543c180b9066a042a845c005018202fc123806285fb3f1c17e80e0a113155c843c2f71f8d42162a58532a10719cc7ac5081804a0e0283bc301041541d6194816ca0d313a4270839aa0c719c42948472a05340a40555055847e0312828c7670ff9411e7fd8fb6a08712cc232502387e227861b883d508ee2782810c74b03d93f4e2f5869e9eb309c412b427984f219c41b08f590001071e0e3828703693f462c0816c9f930d847eb4fbf8e8a1e340914f9d80ce04ea7a3c16b01553d0617d823b06b1309601386b297771bc4375854f18692ee65dd8bb906b1307e21087ff0cb909e62eb827891671d2c0f5485f88fe1a1213cc5d9000209e401080010b921814612885f03963d0242fc0010b922fe45fa86731f7e07740ec870b06b20b5c19182588fcb307c3f187f707a6106c3f28f4484f3000401080010a3a17242ff82790c0a30945fc8bf507ee19cc2e088b31f7e076438581dd06b21c9416b86eb04ae09cc42f470b8ce609ac3854f41833a066c17d8fc09873139c26248cb9f4e1af2286cf470a1922c67ce871e8ccb1fdc1ea436784e6095213cc2110002147461285d90bae08440008e7b0bfe172413c8d3307ee0d9c6f1850507aa1fcc3fc88331e56119c23b90391cd611fc73f8a8d04fe19ac0f88fd30d410d9e2eb85d9000200840008e7b0bfe22c4735806707ee18141e8836707a6106c328865506ae19943918d95099e12cc7998413119522c6033858f86b63cca13cc0010bae176461c8e6b00420fc42e48bf904f2378c28283d51fa211dc23f86731cfe09fc0ce8f2704ae09540ee81d91f9109e62ec85d70bfe30e473583f117ea2fe4108800106ce0f4c1ea841b09ea194433382791cfe11fc0fd8017116109e62c781dd04f22bb21b3c3f100021fcc3b08f111e823f4423b847f06ce39fc546827f03e23c9c7fcc13f00f93f463f98f111e820e8c3fc8f2b079a004c2328cbf0966077c7fc8d949e830fc47c78369197e11fc0ef8e7f1cb309fc08a4c3980020fdc012807f0b9207ec57c8cbf03be17dc1e580610336) (ReplayFast.packedGroup 6 0x2bcc15484df089208e435d865d0f8e2182065c17901963c6c06a83ad18ca140c2d286c50b3a14b4029805b184616bc20785ab18e2128423f893f15c5032e1d68c6500a6016c61180550e721cdc2f781b917c2032c3d48fed1e39032e06a83ad0e6e1ce402a85ed00a60f0402d8c230a062d2c00983a30e6a1f9c3fd90ab06de0f5c638847708361a642dd80ca82f30d2c1aa83ad00a631cc2ec8c071532081c06a805b00aa1ce439b8c230b5e169420785ef037205e43c78c7082f301543e9414d8cea095a076c0250335031e1eb841b10d63d12050c6a515e5014e0a6805301da028406a85a50b3a031c468853302f208442ed832e86870b2c0f7432f875a1cd46208c4f17660b2c2848ad103de21c43df8607214d05e639c873302f2106c329417981420eb419781791fdd0cbe05080ed124d05e606a80a101da053402980c70b4a167429988d10e6a176c5d982cb0a122b4443886090c0e3dc20a6c0a103421ce439985af0b3a0d541a1877480a703b405080d500a6068402a83ad0e721cdc1aa83510bde17b42ed81b903ca31045ec8c4f079607dc84e8b3280a702840d0835500aa1ce439b873306a2106c32685bd029a05e44688067001617bc2f6805303c9053607680a10342015439c87370b4a16741aa83510bde17b40f280531f922344299814c82f303b42d2859d0a5a05361a58355075a081c05081a101aa015439c87370e6a1ca42d785a506a217bc2f6832f03ca1a741e5840f127e3fb4488895914c624e452a8a6714d229940bc84410472137c15485610a7e0c3c17387da81db028406a87390e6605340768f530bfe193c108841b034201541d687390e6e0d541a885ef0bda176c0f28c4117b20f2c0fb8c1707e211b2197c0550e721cdc1aa83510bde17b402c81e4829b16bc2ce843b1ea503b60508f39018f019c02a87390e6e16bc2d585ef0bda077c2c783ce814316bc2ce832f087602842ff901712390286050814d0e6e1ce402a85ef03720cbc20d80d5075a304c3bb8a9916aa2fb400887ef1186061a050c14d00aa1ce439b85ed0bde16bc2ce832f08760eb41aa834b0d8a028454c89a313a2081c1ad80c700ce2ae2063c3ad0b5e169420a86c501aa1cd42ce834b06860b742998fc7018e210c30587f08143015439c87370bda17bc2d7859d065e10ec06a83ad0b560d541a5888103be27441e7835b004a002c105809f0142019c076491d81aa0eb46038279182105361d6814d075a1e6e54c8fec865f0eb43cd814d0f3603541d68c0707ee1e6c39b873900aa17bc06a888103be16bc2f685ab079e0094399891d065e03540f587bf0ff60f5406585ff1826140c2848c031f922ea248ec34306aa25aa440c3ad180e015439c87370bda0e8c2f781b906aa0d445e881e503ee0f2c48e8bf08f37015439c87370bde1ccc3bb8a990ca6032c2ff8211044606bc1d6879b02b622040fb85d7188122062eb8bd88f370d2c1aa83ad040e03543cd88811652107459f479b875a1ce439a873308da29bc5398a710c0e1e6a440c0d5096e2f6420e8b60896f004457d415b875a220206ac05501aa056c6198777168600b454c8bdd00221ce439b85ef03720eb462b81f7096d03560ad83ad18ae015439c87370e6a1ccc53f81b30c9e194c0dc85ff18c217b454c805b07460e645ee8c1b03ee317c4ad8f1d01aa1e9478481ed0d4a1abc3648b0494ff0eb462b815b00aa1ce439b85ef1532016c0d78bdd183607dc860415b97fa176462f40b195a204644ee405582b602c462f80b102b61ccc39a85b50b6e29fc3758c61075a315c39b8355069617142e48c5917ba081c37a81f700aa1a945444a7f82b616d439c87330c9a02c454283ad0162056c62b8a7f0e661cd42db85b50dd213d415f87390c9e0844326841b0b5e16741aa834300fe10ec11381ef0f7e171c60d85c50b92314c5ee8529003207dc5db877315f60a445ca4a7f8b8e29fa542cb6f086e405c85f4a7f8162056c60d83ad18ae0ffc0ad80b10b5e16941d6840f18ae318439b87351272317c3528af30b8a1bd462c4a7b898211d253ac50905963cda530c3ad201231da0adc5b50e721ccc32782110c9a106c2db8b3702b5204608d89ee8f0f1ce439a878682b7056c2e3893e82b70eb41a583550b92083c05885af0b4a105439985b50e72193420d87370e6a0d441a18a61102231dc7c3801503fa0f4c5348a6702b61fca408c0b1075a16bc2d28415127216d439c87330c9e0844326841b102202c41d685af0b4a10541a58355041e1cd47f68a6894c317241d687330b6a1ce4326841b0b8e17146388be5184e00540fe83d30fe61e84788818709560e8c808493f87ee0eb41f98c22923b0fc44ad48f3852203ea461c3d30ff61ea23cdc81118ed1e3e1d68be100321cdc39a8fed1e3a0fcc3d48a6914ce1f9c33c83708def0eb40fb8c708d4f141423344ab80320db2252c47f06dd0dee78b83d481631e6c2da90b101610dde795846282b719ec067c7a1031502c639b87330162312c067815b0d5e1aa4545415b875a31040fb85c917b1033e2ce85ab019e02c426283ad18820ddc2d285c70b8a172460b84a1188a2f6423f81f714e902c62da87390e66193c1d686a7016207dc2eb85c917d102c62ce85ab019e16d4262821106f60ddc1d687390e661934218841b11e62aac25784b10956))))) (q (q (q (ReplayFast.packedGroup 6 0x604494872b02e23ebc3ee888b0e423f2456686a5159e179455f844709ba1f6a7e4c1710fba21240c0877112513ebe0bd8a130ada05fc4ae818112521cac0b882a50552292c56785e7159a11242f5865d157e211c26e882a9f5b02e43aa873a974303a414d8ba102bd3e560bd817d0d9a1b242d74f9182f605f436385ab8b5628627c3cbb51ee70fdc5de4f5385560a52384c54d0e113d061ce8f450746128c5a84f3987822efa797c2cf04ad3c6e0fa81869e2f15447e34c7f93661c9a63cc40707c931de1cf844d1e8931ce1818c7184760812635cbd90a0e3e52632c3e508960f9a630c5fb0cd61c1c3774c5f803e0dfa62cc1fb07ee0dea62bc5d5092e2922535c01314d52bb623b80e290c3095c1558258864b0c6c0cf832515d9073e22586710b7a19c40e7886108e5314e30083e687070d6c1c14c4f876e171c2f84c4b839617c2622c1fd157531062ec8b8c9877175c5c84c33894603f2617cc27185731242ec8bf4984f176c611c5d7181d306e2d885a71ede17042e18418982f06040bd80a4982706040bd842b014930462ed8b62974f176c5d34c0d975e0ea4597475382f605fc3a94c078f0640b2601c2f10e012ff621880a497e3093407d4bed966a17645a74be98cde09525f2c47704b6037a04ec44f01392f8615982ab03692f76138811497b3141c2344bd5859e0152106c3c107390826104834704192f46019841d1fc92ede1a68345055606747c881969767018c02e84e308b20d623b8c23908921972267c2a909be04243b880b88997133c2cc84ca9753138c2624b9586ba0d7c226843a8fb30fac1f787d88d730aa435c4b858062009c65f4b6f8a0e119a5b0c5bb16b306dc0da825504b20c7411e82b304de01525aac4e909c20e7a100c203040201525a8c46516973cbc1b74b4385fe197a59fc06908560f8a59dcf450ca2194c2ff87e0825304a41d84b378c0210c41f14293852606da599c4b108c921060e4801d0b9214740ce8841165306d419182ab00952c8e2ea819c960b0abc0da4afd89c61322579c54f0e29064e0c981b2813b08fc04e80c095df11fc48e4aab9fd61bc433587168f3715fc3cd4a99873a3d1425bc571096d2a4e1f9836c952315f483a4a8b8a0641b2544d0a50e011d9e3b3883883b700740ed819c950b13842664a7f844606da539c55306b1105e0cd82fb0339104e20b85a3082529be00e8ff694d70ea41b64a67857203ea532c50313d9298629281ce93eb07540d944b789c612da4f6c3d71eba11a24e8c54d0821268e20283b506b10c96156899681f30c9407c857d02dd265e12082f500a925ae0e585f2927f2e2c5958939830205fc00e893891e705ec0bf88f29273072402e4927804205f40bf8f72923b0dc4487cf2f08cd23a61d1806491a7008c06e48d182fa05fc06e48c3830205fc00d805c910319d423848718c6618d417f886b8ab21c4a430c4e110af15e41ac48438a4a0f92408c67304ad1fc61f883d28fdf1824119865a8fc315ec3cd47d38152029c2be80f9064a019c0b5479b864e1c9a3c7c40721211e1e181862f0e291dde3bb807300ee243a3bbc99700ea23a23bac24b01891d762f185c08e731c542ff8737a0be1c5a39ac79f105602cc0ae473383f62ba45ac81ea8d171a2c17f85c10bfe1c52394c5b90bdd1bde29286ad8ce211ca34ec6610cfa0cac326467d8cc219422dec54d0aa611ca2d9c49301c6037415a8f648b4b198431a404b80963d020fcc04b03f1135602584d488f3012c23c42d380960b4a25bc04b0cf90eb60258fae86b3012c2d9405586b2012e02a83ad009616942dd87390e66193c3cd90b480ab169439c804b0b761ccc32790b5153242c42de85a50b761ce4399864f009642c485a873700aa17bc0d78777096e2cfc2eb8b508c1707dc25b45bd91a62f622d7c0b1146d16ae08d89c28b4b012c1af805502f318042e040cb95222a4c3638a8e80b70dc43f3884e80a70064535836e8097014c0bc804b00b6032c02581791826176463f40cb8b4a05e402580cb185e2a6485e81790096015439c87370bde2a640dc895b17d9169602a87390e6e0e8c2f6459d83f607aa2c7c3190e3d11b623f885686ab3e6c38f405b80b629821a8c9cf144a0464561434b8a5204da197ca55133204644f74207902226620f3c97113ea04744f6417980a6015442c415b93de244406ac087010a11b2065c05b00a5028643e804d8d5a0512025c0d5019605e41f880a1009616bc2d283ad00a6016c207873506aa0d2c103804d02b629a20bcc0a100a6016c61540a18e6e1ce402a85ef06aa17b402983c106a2012c0f280cb0372016c06a80a116762f5400881f7030e1e945698f0903cd028639b8053019616bc2d283ad00b6103c06a873507e224e4050804d809601541aa805301aa032c1f886f5009a16bc2d283ad00b6103c49c86c70d8a16741a582070f0e1f4c296404d80aa1ce439b85ed074617bc0dc8be50dee256a025c0cb15323c6c025804d02f21bd42ec8c0c82f316bc2d283ad00a6016c20780d507e224e439b873501410136029805b0bb22fc2025c05300b630ac06a805300b6015439c87370bda17bc0dc83a30b5e16941d6840f01962a64026804b1821013602980550e721cdc2f683c116a1012e1f880131f1e00ac3f087e30eba1fdc026804b211e1ce439b873515de) (ReplayFast.packedGroup 6 0x1b0c5be89c10d6a1adc86242e982fa02c408d88970b5a167c1a7834105d21ed44e042e9830205f408d88e7089208e43988565128e05c426f82e902fa0d242d3853f13861c5436c831582fa225c1a485a70a7e14ec4e189bb0d121c5a174c82b108e19720a1c17d0162046c44b817b06320c541318649134902c60bd817d06d6284c0a18acd01620c6418a82630c8a2a3a058c17d06d626f40bd8a13118a050c566815901620bc42a4817f12ba0ba456784df055216440c08929019605c434982630ada1c7c444888b10561f74220822d158e191c5474693830224a40bd8a1302e219143218a8f158e08b42b584410fb5163e2b6858e8b17216c35e41598692169c39c414382fe0dac4ae82e9159e137c154859102fa26f40c0892902f6284c0b883490b4e015c058871702b205040a14159918a05ec509817d0632200c131414382b2112411c81430fb5056611c815880af08e426f82a905e2015c0acc15902aa0ce480e810680af0bc42a484490472137c15487db02a6015a174c59106d623140bf895d02fa0604494817b1426032c2d6834f05d2162c152829b0542292c5538a9b0bce205c5668263089215b4361817f12ba05f44de817b142605c433b86910d1e2b24058854509b22a222c8c36b118a05ec50980cb02fa0d242d3872b0e5a2c9413180b10db21cda2c5c36b06260ba42c5817f12ba05f44de8181125205ec50980cb02e20d242d3835306723edc816901d0d2e3fec3d78abf0df2292c02186931592164438b80b10bca152430681c3159a060c304820f14ad1be61b5831305d2162c37c4313918a05ec509817d06320c4c1318817154d0ba60be836b137a05ec50983490b4e0ba41788a9b12a602c237cc17f12ba0604494817106721a5c2f58abe8d2f407426e8c068b2319dc34680b10a921c022c5c181125208d411c8a4b0bce2b321b5c0cb030205ec0b887210df2046417288ff06d616442c584d909ba137c5178a1d146a1ec434b89fb0fba08d411c89e90bd228ca4fdc17b054a17ac4f446978b5a0d3c0bd887f0d8619dc346869690bb16b42cf834f06821ed663f86c28f6305ec452817d06120c3c5038485902e098a1b5c17b0df204640c088ff114a0b94390817102fa0dac4f48043046a0a9455982630f6a28cc398885d0612281c40b8a35054a08d4021817b02fa0d241a9807103ce042c107878503061ec4242485d854a21723dac18102f623fc0b886430c8a289c05489fb08821ed41858b191f592ace39082a5030205ec08c88ff05ca05c4395830f10b90dae0bd86f902321c84065836b05360aa41508a07146a280c2f3840f1465254e3478716881f05ec08c818111fe0b942d68637165a254c51b86770e02103c43d48178b5a167c1a08c7f16590dae37c811902f622940be836b06160c3c4fd82630c93205c324859f06821c9c552c6730ddd205e1a485a70ad3200c38b440f8f8e1dc21b5c6f90232103c0c0817b11fe032c0b8817d0692169c1b5822d047227ec51986410bd2191c3228a1d144e098c55584470ad21c5438f895315490dae37c8119081e06040bd88ff05ca1c840b8902d0f06301c50e836b0bd628d234bc701146d0dae37c811902f60dac5018721030223fc0b8840f05ca40b43c18c07143a17a451987dd102e21fc1a485a715661c5c33b8697145e1514244436b82e21be408c840f05ca40b43c1872106d6042a244c10b00e6122401e804120f52ace37c82e50232032c0bd817d06920d4c4a98a370c1a1c0433d860914062acc0f34c07808a042a207c17b0e621cbc51985e714690dae37c817b02321c840c088ff007a010439f87e9008a287412d88a5019616b40be85b10b4e01cc1a889dd145e0dac1b98c2d081e178c30185c120be19c425049dd82fa05fc23b80de93b712c4234485d808608d4603810a8df305f437c885d13b91c76352871c90bb05f42d383490e2a1c5c44c89b29007167c1a08c7e8df305ec0be8983061a060447787210de60b9c42e89db0552137c37c8feb100608b411c89ab0c8a2762401c6f31fd60aa4396817d030223bc0bd898302e21f744ef880310921f0c7d78f4f13b2190c32289d3135615ac04384210bb6086237cc17d02f6032c2cf834118ea1c9c131817b02fa260c2b6872d030223bc0b88fed13b208e422487dd0fb6219437c86bc9fdb05ec0be89830ada1cb40c088ef02e21c7c442888911163e9c3ee86bd045a1be44d5882b0c8e11044e9485d8de61c847f68feb10b93fde34889d490bb032c63a817d030223bc0bd8ff713b2181c3048351133e21745a98045008627242f5899090bb16c42d3885d03020d241a9817f00ca077c1074ff782fa0604477817f0bce17944c88fef80ca010c5a94fed8de616b42cf834f06821c9c36185ff0cd61bba065c59f06821b1439380ca9fcf06040bd88f7047228524e0c17b02fa285c08d89c08b5705ec0be85aa928f05ec0be817f128e046c4a74fc993b6046451a4faf830205f447787710882276432189d292a704642a48a368e4305ec0be817f12a604644a640cb8b4e0d243628715030205ec0be817f04c61cac7ca8f91142624a456889bd12ba15b42a48721047208d41168acd1496032c2f385e90c8e2b3c55f8ac709be0114223808721191c860be89bd0b4e0d24362871515a21524178817b142615b418c817f12ba)) (q (ReplayFast.packedGroup 6 0x1a40c0817b062911ee29f86cb0a1d02ce058817b02fa04e40a1856507a22ef404280b303d61efc3db880d10661854365847b0c062f2a244c1df033511ee0bd817d02722f2c58d834f02e20d241a983410de614fc377850f0cd619c440d8bc117722f1c3a6847b094e1192107c0b102f605f409c814306920d4c105899914c629542a08565061a0b9410785870692169c38a8bcb0d9629a2107c0d502ba15a43ce415982b22bac3668af682b318ec36386c91585050e107814306be05620a1c17b02fa04e40588143177a2ed413c8bc6841f032c0a141c3a14605120a1c17b02fa04e40588bcb0286167c1a0859102f605f409c80b11796050c2cf83410c11050e0bd817d027202c45e585a706921c540e18143146e286436682e514861224164820e8bcb2ee42818bb4841f05ec0c0820f120512260bf817b12ae22a414d82a91412205c520436b842206040bd841b0911070e058817b02fa04e40c083490b4e070c38a8bcb06d6179451b8a1912061b3452186450c86181c24489fe8bcb05ec0e180b102fa04e45e5859f06821794304ca130d8e1c9c50d45e58b3e05ec1a085918d961b243938a3886d7285451986cb1479070e0bd859106d6070c322864b1451070e1b5859102f6070c4fc864313f9070e1b58591028602c40bd817d0692169c0bf85ff0bca181c4538a3d03861c5a303c17b0c8622840ac8a2c8bcb17fc0bd817d02722c6c2d6834f030205c40bf86f30a920bc4377866b0d86181c3218a0f12a223ec2f28a2a8c0f0bc42a4818102f605c40bf8955142a240451d85e5861608b4154804d809a0ce22c8c0b102f605f409c859106d6106c0c0817b0bca19140548b5b0c0e240c04489fe8c0f06040bd83490b4e1c5c3038089111a0562303c89d136517960bd8a3d0db21792244c0a9091117962d3834902f628f438b88a702fe05f40e145918de6032a2b4cf5102890c5610880a2828705f40bd8143062a2622244c08916b50c562d383490e2a17fc38b817d02f622440bf81c389121a2406f414382f605f44c18977027202c437986cb1796032e2ff8aa4816306040bd817d019602c40a1811f023a23840e189850472112418a856904c60c3c2c84569862a05f40588143023e06040bd811d11c2070c4c284490e6222440b883490b4e15a43b88847105614fc29d898912fe1c5438b86d90d1115a60be817b112205fc4a184df10ba261a18ac17d0162050c08e811f02f622441a485a7062a0b9c170898912ea1c5c244c6950d150c560a180b1023e04740bd817d0ac6098c2b0897d0c9625cc185817f1286224442e89870552060447081c3130a083e224823902e23d3a0e1c0b10286047408f817b02fa070c2b1856104c6190c4be41c38162050c08f811d041e070c0bd817d112205644c482e70a7e1cb40c088e102fe250c06585ad069e05c4415859510fa1e243808677062a25e402284890d86261a244c17b02fe05f44a182a902150c56107817b02fa0604470817f128617942f4898712de0aa4021810a841f05ec0bf817d1286137426f89790bca261a0e1c14302f602c408f811d02fa22440ac898905ce1cb40c088e102fe250c06581710b121104223897d12f2190c32385e504c625cc4c3830f045a0aa445841438162032c0c0817b02e205f41a485a7128e050c44f897711ee15a40e189c10552083c2c484490882285450786430c8e1ce413189f70b560c5c11682f11161083e05889470386270426f82a90ad205ec0be814312ee15040c088f702e20c5413185630b2a1e241078c070b16282c02185e913cd0c562b480b1128e070c4e084df02f605f40a189770a8205c418a85950f1220ac43182a9030223dc44f81590d7a16ac33c8c070911162e3c4810a862b050c0bd80b10ac2283c321820f828605ec50a80b1128e070c4e084df055205f44bb8541030223dc44f80cb02b21dc42d5883f05e23fec2c5860d0cf219ec303860914222804506820f03cd070e2b4817b0286227c058817d062a18f40e1856310ba098a2b4c17b0286227c0be83490b4e1cac39682630ad2286231ec17b028602c44a384d909ba12265088a0b02f6060447b817d12ee16c42d380731ffe283218ac17b030223dc174c449088e28542f28a0a838702c40bd817d028625dc2a0818111ee251c0b8882b0fae165443e87b31f461e240e18a150bce17944f38a0b054a301a0e1c0b102f605f40a189770a82060447b894701960d242d885a70cae08e417486770e2e16ac30686070c1228340f381c31422083c50082a1180e3ffc505420f869216c42d38353041e10642e4818d06e617c20e1c17b030223dc1a483530cfe28041078183031a279c02182a503850ba60bd818111ee05f44bb83490b4e300c50c87170d1a1a3c5088a010542301c2444143830205f4058811b11ce0c544df8449047205ec17482630286159406585918e3e0b64443436b8692169c2ff8aaa862b05ec0be82e904c61cac0a181810162046c47388970aca251c065817f02b21c7c2d58feb110a2224445853f18ea3e9c18a89c10bce17947f7898e862b06040be88e702e20aa426f86bd10561bec22087dd137208b432389a485d3050c0c0817d0162046c47388970aca032c2d6834f02f605c417489bf0c8a190c31e8159134a26e405483150b5608b4042844116f22e1c39689b31706) (q (ReplayFast.packedGroup 6 0x16144de82e70e5a0a944c1830d02fe25340c088ef113205c45d089b1102e197c154873b06721d543cf80b902be00ec02280eb1392275c1cc8a52883f05f402b85af0ada150c4ea817b0162151c1a88585137a0b9c39682a513060c340bf894d030223bc44c8171010e2e844d888170cbe0aa439d8755100202e401d80451392293c52983d1070e107a303c17d00ae26f416580b08adb16bc2b685938d8a167c1a0817b02fa02c42d78057137a1b2439382628adb05f402b89bd05ce1cb4152817b13060c340bf894d113202c404086050b5a0d3c0b8870310fa21fc3ee829b05520a844d8865f135a205c131856d105613647fb86c2854b05f402b89bd02f6260c186817f129a060447780b1010218140b885930b1a110c224844106a219ec4e986270c4616bc17786070e0621fc3ee82a50552264435ac5e70cbd181e058817b02fa1b24207c64304c5015e05880570d6a181c163840e8c0f06040bd80b100ae046447f80810e621cb433d8a370c46181a35ac18102f602c402b811911fe08e433d808102fa08c40f386270c0f01cc512440f82f602c402b8119114a1c840be86b505360aa41508a070cbe280c40b82630d6e3e54303840f0cf51ade2d686368d6b05c402b82e50d6a1cec3e3818102f602c408c88ff010218140be807100e6079c1a886270a1e19ea35ac18102f602c402b811911fe02040be844308920d4433d86798c4e01c40f343138b9642ea0a0c6710b81015e0c0892900ae01c452b4057830224a404080570472050202bc6b70b5e0604494808100ae050656686270d69015e2a4872d02820604494817f12ba05ec50988c501620204302817102fa015c224865f06262a1c42487c70fba19e414d8a4b0c9217ac40b8abf04c613742b688208d6f060449480810c5e1ad60398ac28d5b1f1c32d4141828202c2355c70508864292349c17d030223bc4de80b1010208c411c899f0c4a19ea347c6231f211a2605886930102318433b860502f605f40bf858704c61a240bd817d12ee0c642b285ab1f2214fc34786fc8d2702046308677016218140bd817d023a047c2c382630d9a158c187868b13120b9c37f868f86aa21ca345c17f02fa1a26346868f01bd19fe0bd817d01620204630858704c6260c18687210cee05c41628f950d1e26b41508fb71f32098233dc17b02fa276408c8a328cf30a940a087dc8cbf02c432f8ace8b5f02c40bd817d0b5d197e0bd817d1f911926058817b02fa2a9c502811b135d13de2e186610bd902c605885b10b4e197c27b841106b6192227bc17b02fa04e432f8bb5010202c4630867b0cf216dc5e384f720360edc31dc5d7175d13de1a785ad010202c4630817b02fa04e432f8bb50cf619e4361834106920d4c3388bb917822c6c0c081710b4e05fc5d584a107e6005c31d8ac115c624cc4e68a2112c20dc457282e50aca13dc038830d09be1f8c15487351e120ce411681ea8cf72f042d685a706b60d845d584a107e618ec464467981623e0c040465f810202c42fd865f07c219cc378835f0ad3192c2b4465f86be02c4324c673010217ec37786f10c5317ec3148fc48c7b10a45d7463b869e0d241a9834108ee11fc3568bb88ad3170c2fd86611f020b2436b8630894f1c9c164c5f90cc2193a058c3490b4e161c2698713094e05ec0be8139179602c42b486cd0d9216b41a782c90d862c32164c3490b4e161c2698713094e05ec0be8139179602c42b486cd02fe1b244b382c305922c6c040860502e20aa43038b09047211247a6850e8c0f1984040456985860b2404085ad069e05c40bf86c30ad21b2c4b48b0f0552198458582391f9515a60bd817d02722c6c040817102fe2c444b689e314862c5c2a0856509be181433083db1629129e0bd817d02722f2c2c384d30692169c3898081094e15a456e8bc10b5a0d3c5e386c315b619ec54e86ab1552093c2f2456982f605f409c8bcb0b0e134c1a485a70e2602c42d6834f178e1b0c38d86070d8e15a2304c43118a5181e0bd817d02722c6c040860502e205fc56889c312be2b642a084df07b6198456a45e58bf23e02253c17b02fa04e425388c48b2310c41f345878b3e0d0439345698d4a2b3a287c2390cb5129e1a7834906a60d041af83610bc90f6e11c8449105d057626f904e82870d842e040b182f605f409c8bcb03020d242d3815d01621c4c33780810692169c0bd817d02722f2c0c0815d01621c4c2e5834f06a60d040a18bb90a062ed4107c35f0bfa17020aec17b02fa04e45e581810692169c494893d0d9224ec26987128287095c32f847281670d7c85440b181621b2c363892c816324ac366894081030204058817b02fa04e45de8181069216c42d38353041607ec05984151f0e2442059c17b02fa04e4058808106a60d241058bbd03f60604486891901661b1447182e50a82050c2b283d107b502ce0c083490b4e1c545e586cb12350206058817b02fa04e45de808107d23dcc5da815d01662cbc1ff85f7175505761f4860107c902ce03480af16b502060bd817d027202c45de81fb0b62169c107841506920d4c105817b02fa04e4058814302ba02cc0f689950f7e01bc23d8b5b01021d220aec15d08f701a42188c1682bb05f44cf806f16b6021404088b28167050c2b2830d07a205ec0be813901622ef40598b5b02ba1e7440e847b1e86) (ReplayFast.packedGroup 6 0x5f40588081021231842c3826300ae25dc2b2818111ce19dc08389470552137c397860502e2042c0a189bf02ae0ccc11889950c4e18944db86ab0b55055e0be8171128e0604473817b12ee15940a189bf0632055c22182c50d1e26da0a1c2390892055a085c0b101020424630805709f613e40648c6c821306040be80570162050c08d88e7128e02041a485a7046a14fc29e853b09f216ac4db89bb0e261864084804305d2263a084c0810162015c0a1811b02fa0604473810b137e112411c8107128e0aa426f8605054a054408486ad0f090ba60be89b7112e06044738045008200f44da907b0eba0dcc3388c1c854b06040be88e7089208e405c8813108e2a1a11ac18102fa015c05881430236239c08589bf0aca041c4a384df0e5e0204302817107b5042e0be80570162050c08d8565020e251c26f872f010205c41768235131e0a942ca8789030205f447389470552137c08580450bd226d2152c0570162050c08d817d0302239c083894705521cbc040817b088611044db89b90c4e2654321823104c60c6415282c4846b0204058805702360bb40c0817d11ce159408389470552137c397817b02e20ba42218441136e26e431185ab046a1b1c2074235823605f40c088e702e2251c2b282ed05d2110c4db86230b56189c1778043046a1814162870302a621e43c1810885db05f429f853d0b56188c4db42e9808608d40abc1570b2a1d6405c42c5830205f4473860502e2163422189b70c4e188c17785ab0fba21fc381414382f6060447b80b1010205f40a18fe7046208b40f389f70c4e283422186450589050e02b817b02fa25dc2a0818111ee041c058894705521cbc040860502e2050c13182a5058a110c2248441141a285450786270c46191c0f385ab13ee0bb43818317208d0b16058805702f605f413182a50ac625dc2a08107128e137c39780810c0a05c41a485a7105621f430685ab06721c4a152c3490b4e1b143898f9082bf05ec0c088f702e217a40af42a1808a111c14dc58b0b29050e02b817b02fa25dc2a0818111ee041c058894709be1cbc040860502e2050c330815f87b628520a1c0b100ae02040bd85890c0a050c32d86611429050e0bd8561141e14040be89770a82227c30283490b4e20fc7fd860d0b561c4c3148568820f015c05880810c0a06040bd817102fa05fc083811b0a82047447b894f113e285c0a185eb0bce282c1748a1509ba1cc454388470d2e20ac14d8563090a19220a1c0570162041c08d817b023a285c0bf894f030223dc040817d13ce010c0a18c610b0e1a2c1318f9111862d4a0a1c0b100ae041c08e817b0236285c2d6834f0d85041e02b80b1020e05ec0be89c1023e261a083c0570b5a0d3c34486c280af02c40c0817d00ae26f44778107046a08e44c8867b0d6a020402b8107016205f44de818111de08e433d81430d2616bc118899f0c4e273c2a384430c42185c19a833702f6260c0bf894d113218140b884df02be04240748155136220ac43e87cf135a093c2e0415f80ae041c34985af02fa06044778231133e020405889bd047219ec31389cf0a8e0ccc30287811ff6164c381415782a2055c8068108828705f40c088ef046a26440bf894d008a17a44e4410782f605f402b898302fe25344de80b102be050c0a882a106620b844d686b70cbe137c083817d00ae050c0bd8983030223bc04289ab010e274c32589bd0162098c1628157061a0d543bf42a182f605f4058805702be050c4c1818111de02144d5808713a6192c131872b02a226f4186817f129a16b41a78171054a0d4432f82a1205a1e0c08484d90d861a344ea435189be0aa481742a5858a05f402b817b1306060447781430162055c0af89bd061a05fc4a68899010205c40218045132227242f5865f0e5e0aa44ef902d1f363e9c15285fb0e3e107c13142c582fa015c0bd89830162057c4de830d02fe25340b883490b4e0b120a1c15f02fa015c4de80b102f6260c186817f129a05c41a485a702860b1636282c50e2619dc2c382630e5619fc32f84df0552232c816414382fa015c4de80b1058205fc0be8057129a057c0c088ef0286010c4c88045139217ac32f82a90e5e26f40bd8983061a22640408171205a3e9c15285fb06a2107e36b875c86a3020419cc5fb0ce61bc2152c17f02fa015c4a68991139217ac32f82a909be0d242d387130cee1af20a1c15f054a05f402b89bd02f6260c186818111de02042d6834f02e202e440981430cbe1b0c150863718c226b459282e10671050e0be818100ae23bc15280b91026057c4de817b13060c340bf894d010216b42cf81710e5e0aa4267833901ca03a407582e305c226c44eb899f135a132430d862b049e050a150c17f02fa015c4a682a10d6e26b20afc2a502fa015c058817b030223bc2d7856d0a8e150c1a889d50c0e057c7f5841f0df2163c05c46f982fe05f44a6818111de0114020803d139241ec36cc3731859163e303817d00ae26f42d782e70e5a05ec4c1830d02fe253404086050b5a0d3c0b8876f10263fec19c86ff055219dc361865e883f015c0be817b13060604477808713a602144d580b102be098c30382a5137a020430286470b1e425c33d415f82fa05ec02b8983030223bc20f89d302be021432589aa82bf015c0be841f13a616bc2b6854313aa05ec058854706a2)))) (q (q (ReplayFast.packedGroup 6 0x202c39d478187e21e0235ac5c90d691be62e386f88f3b170c3ce476f8b921dba3cfc5c30f3d1e762e4879c8f3f171474b479d8b8a397a3c4c5c30b8a370a3c3c5c31b691e162e18e0a8f07170c2e28eec8f0314147af877f88fe1a9a3bac7650f511dbe2e28e508ebb1714706475983f607b23abd05700f91d3600a81f51e1516062c0816a8e7b0ffc0fe807c8e7711fc599473987fe2c721cac395071e2d42085c24702151cde1ff907a8e6b2b1418c473188621942395c21113e91c8600c87488e3f14ac1f3471d815a018238dc1f70f521efc382cac51e391bfe3df8ffc8df317142e18ebc8dbf00cc3a446d989621b3601b8fe08d8f00cc39f46bd88fe2c7235cc25b03111ade01683a9168d1ad62e385c31c75162623f85888d5b017c02e83a30372256a355c5d71a911a7e01b84b10a7d1a7623f81778a0a05da34bc5051e791a4e1cb873f0fd504be09787e28d1f0b2c810468d806e3c32345c4b317b11a26194816a8cff0f9c1f184f507d2247233ec80b08c519ee2b990848cf30fc40c586658f52197e3f387fb15fe12aa2f3c20d03aa06cc0da82310bcd1976429836e8cb71f9c3fd90228c9316d47bb453b88ca0fa429d4643856a139c7b2462f827e04920e9c1d3036118ae2828f608c531bd436946258c2a20943d246238bb63552310c47f1add187e0ea81b48c2f0c6c30b461b8b6e12e45aa84708c330f9c632885685170a2c53381b48c2f0c740db460d8b6e16d4326861f0dd1181e0bf817d01b5179e1cc8bc28b5f12e41df839e8b571cfc1f485958fd20dc22c9c1b90361163e1c787488b1b153c387458b9706175c5b54589921e0dba2c3c50507a9161614882548adb203c3f48465071a0dba2b4c3bd0739159615f814c8ac70efc25e839e8a8f128427680da8a83152c2a983e48a7f1cfc40788348a7b16d41df85df06b215d4326453b900a3c445fc45378bae34f229ac5d91a59143e29282a5039e0f9a280c54b06b113ee1e0839e89bf141479144dd8a060f341f884d98cca1f8a267cf651ece1216273839a8887036c7ba80e2883f20943f1440f885208321edc73f101e2dba19cc4f506710d5621483e306a32a641f3433987d20f9219bc3a320f505de405846682bb05dc0ae433586362f520acc2bf02b10c962e9832486670ecc4d14319802a3c6a18bc2ad176d0c360078f8485df1cb439e42ed8a92300a174c5fd18f10b9e2e88023093e3ec2171c67508e90b1e0198b84858b17e433e42a98bf21a72152c60310850a862e4896a853719d47ac426380d2304a11ac939108108c62728b2c83cf116c3ba41718ab21e1a0afc67504b1055e2ea9080828715743ab411f89ea128c23a410b889e0302084c5550e29041e33085ee816314dc2cb8534810308740db40578cde1a7a022c54f0e25010e17c86df0e250106117865c807b05ec0be80810c0a02c402b803d023a047c0218263008a01042c285890ac225f4083898905ce1c0c43d87c702fa06040bd88e10c86143c4c2410782f605f4058804304c6015c01e811f023a02040c088e11122161c2fd86d70c5217044bd862b00ea079a022c6c50b0d0106058803d058e05ec0be80b1020e015c01e811d02fe047c4a184df0302238439780810c0a0114424810903ce0b8c11880410b1a14fc29e898912f6188c32d8984808321fc302817b02e205f42ca870300822622084c17d030205ec470817102121654221844912f6189c4c2410982f605f40854045820e02c402b803d023a05ec0bf817d023e250c154818111c21cbc04081710212079c022810b8a7e14f44c4862f12f50116058817d02f6015c01e811f02e2041c397811d030223840bf8943055204240f384df0102181402289890c4a0f6c4c2410985c608c43ee4045820e02c402b803d023a05ec0bf817d023e250c15484df0302238439780810c0a05c417387030fba21f411c8231105626140f384430c4e25ea021c1070162015c01e811d02f605fc0be811f12860aa426f818111c21cbc040860502e21b342b1830f0086262429f82e70e0621f443f882b0fba110c224823112f6261431381e6808700f418780570ac61b3408380b1023a05ec0bf817d023e250c154818111c21cbc0408171008614f44bd86230c5e26140f3823905c622c2021c0810162015c01e811d023e010418785630d9a041c0bd817f02fa250c26f872f02e21d347cd871c808305f40c0817b11c2110c224897b0c46261201ec1070e5e015c0588081030205ec0b8817d128e137c154810918c200f408d854111ee161c13185630542015c0bd817d016202040848c61007a046c2c382630ac6060447b85410cee041c4a384df0e5e05c402084431056218c0ab404180ae02c401e811b02f605f4040810918c2161c1318563030223dc2a08107128e0aa426f872f0c0a2834020867902f6060447b8171142a112414d404182f6282c0c088f709be1cbc021815f13cd00f6040810918c202c402b8947030205f4473810b008a010401e89b5028614f429d84fb136e41ec36c89ba8287015c058817b02fa25dc0c088e7128e02040848c610b0e098c18c85650cee041c15484df0e5e05c40a1823510c6219441587dd088611244db89bf0c4e188c177423589be055e35286b8828705f40c088e70162015c4a3810b008a26d4021898f047217a44df410b82f6) (ReplayFast.packedGroup 6 0x14a401e4aa997f6301413c8c0e9353308c5fa497d82f605f44d4808512f92a9e3388f829513167c1a485a706822a22552c92714cd2a762fc90a8953706040bd843701492a3e03380a295130b74299803c950f167c2d3852f05b614b2539c0070b81299e1a98349040918b60ea805c8c3b00c40178b8c87bb00640c0817f20f6000c1d187a1216601920c7c02b134502ce1a48353041618742d385b106c61044102818f0cde02ca0c7c3dd06a60d24102818f0416189c31685ad069e417252ac02700622cd21eec5a70b620d8c208835f06a60d24105862d0682002c3f683dd14aa00f252bc35f0b3e169c85488b10cea14c252ac8b105b9293e0c0817f00bd292e2d6817d0b4e05fc30380dd04fe1282521c18102f6290611180a2947b13d415f803c94773cc47fe46ad830205fc35640c7901a1fec0634a39893612741ac4a3786420b721b3c66f06cd17ce2e385f2946b00842e48a34865302040db832900a913b61f984d8820313b40804a35822a265c0cf4a3389d61b0a517c4ef165928b6171861909c215e426649f7843a06cc1248b3a8e231c4457989f70e2928ae32784330e4d1b7617c82dc8323091c062418d831a064435044898b92122214bc6dd0e4d098614b826094530b444084957945237f44ab8ec69453289c76b85091bfd289e28285031c0d1fb61af87ec944b0c04102424384860812510c31b052917d62ea819a8abb092c2fa445b8aba1c5a125c45b049527e6337827313f128760188748941f090483b40f98b92067a06bc24d05c6186406b81390276019c07c49f7892227da157c2af141d286e3378b5885271c1c2fd8c610dd615d42a5852e844308841494a19801e1bfa50bc0db1f42038250ac66f04ad284e1008a969423176477b4a0f89ce404a506ca0d1bbe375c2818dd4941b395428485071c9d282e78f84b11c9528260128b22940f3a1c1ff8e6c921b243474a8de70a123a12486c90d0a0e140c6f2490d921a37ba30cc67508e515062a0861887b315341ec8532940b09cc2e981989407057c7a9814c9403132c26484e3073927fe0af82590ce602c22c0c0a30b02029a4fec67504a927ee2ae8fc68497092c06049f9864a095a4fbc66d08e527a62198fbc90633fa416d883093cf170c33086350c620c0c2aa87128c33138430c49e38a9613842b8835893b30e7426249d79f1217c225bc4b71f6127561f983d48d9f140c36744b7870a12dc23949d39f620e042708a72939f141c3ee49259eb624924e6c5c50d3527260fa86fe9387077c5ee47b588fe1ed24e0c4310cfd26fe1068b2682830d7c0a048b186be22c2287c6030a1d261e2e48986905f10fc02041078b86041a05bc01f016d1c7e035882e89e301ac38f448589e212124dec2bf029e04f24ddc4f5027926e62ec8e4a8b2301a42c849b78cd617ec2e5850a936b0904181820a93631c1c374485d874621724d7c26300d20d524d6c5d71ca526ae2eb8cba934b175c7184105820a03722f3c5e71349229e2e488a6934b083427d83c103aa15e42f984e50991268e7868f06933f0d741ba49958b9226461af8178931f0d744d94989803a067238ec01b0e39261e00388a68f6b203c3f487b4930b096c071498383be04521d0c3a118a525fe674809d841a0f040ea801b013925e61af901886a301a41a849778e0e3e324b9c4af12e525d60188d0292e700645a8482f8c0620ba38fc6030e3d25be2ec8ecc92db1d2438d496b8a060fc41bd496990162f624b3c0190e7d258600b873e92bf088c162495d8bf218e24abc5071d9d25562ec8dce92a70544635409d8366027403040c3848e030a4a8c2110685253e33085f0928f004c65d492b805e24aa450c6611141250e3358f8292831c1c350493d8396066a421c027108524ee2a786309267004c5ae492d82a2049a47fc47f11fe3d023f2c3f30fc924ae28189298e7e3f843fe8c66923b0fcc0fa837a8cbb11fc32e490f83e22bea42bc857121d246e3a788408b13141c2c4490f88fe2d2c3bf490d8a0a3a32481c3a3216d2406438819e91ff140c20d906c91f7176477948f784b63c3a3bdc02f02a21b563bd87448d5f1abc36a47dd805e05443ee874491df10dc5a688a10bd20e72473c0170e911dee3bd80f091c7180c1f348cb805e23262598fe0918b005c39c48c38c8e17c2458c6031ed122a621b820c914f14740e5819d1652066a452c029006a3302450c43704462cec53f489f9f8206ca1aac60106a9050630181408dff00c437f489d8b8617246c648998b86391a448c7250dd52236431871a91170854444c1f703d5221e3f88f13079922160fa83f30cbe1ea43df873490ff0fcc32f487d8b863b4243cc5c30b8a35a2432d01f0955218e1f8865e90bb0fa425548218b86208221ac4291e89109e21a842706b1216e017874890af0e8c5df44d989b20dc2424c1f11605210628288409087141439f8841901e1ff4637483f88663d12417c52b07c9179e27d85c50bcd1f6e23f87da9043171476c481d8b863b2240dce010b96380a37fc7490dfd1a5634a86ea902f00d458e4813825e0dc2401c5e709f5070614f81c09003271421b822314fe2d343e9805907391f763c681268f6b1ed41b8435184c60d423edc73f0f9f203c3f4865c8f6b0ce423347b38296037a215c02f0e7d0d4659f842b06a11ec62828f148f5f)) (q (ReplayFast.packedGroup 6 0x56a351c04901aa0f445528053173616c42d381f503f62e2c5cc85d30bf61c1c31c855f082103561e88aa50092014c5cd817b02fa2a2406a8137000a279406a803d00920afc5d1805317360dec281884a81ab0f445448049154a06040bd817d02fe13d41ea87f30ffa1d843a7898d026a24bc0028b5713d600540fa81eb061a01ec59580d501121ab44f789f1171e02dc35149eb809227aa4c6c04900a62e6c2cf85a70a5a19b45448ac7057e26340f649e583ea3cfc5c549dd8b9642e24c6c04903ea07ec5c58a9d1731212e0648b9680a701244ee8b9300a62d5c4c6825b13d606040bd801503ea062c3d487a50ff63c240f681eb057e084401e884b01512776024805308f62d5a029c9dd131a096c02489e5171e014c4f5c9271715187602480270c39014e024818102fe1d340138b2b0036017402f81b90746014a4f2c98d04b6012449a892713c9277623b89dc93cb1d345c5493787ee1bd449b49dd931a096c02489a71716234400d8b2b004e1d324d3c17d02fe008406e4993802a3c2a490c17b02fa24824c6c98d0042181a4c6c909131a264c0248b8f07fe2e642fe83e90cee16b40be83490b4e05fc06f84a114ce181c00282a50e26170c31c499380922e3c1f98b92931b01244c68b5713ba24245c780170c0e0dc400d87e91fea2caa4c6c9dd121201245c7818102f6181c00280a50146106c4c683f308622e4a4c6c01700920dc43f187f7131a2e4413183d31725263602485db04462e32497c17b02fa24ba49ac049030205fc0138033165602dc5c8492f80ce04d2490c527123f01ac09b49098046181a30ec93f0c39241e5598b8c91e701245d58b670fba2e3a46cc049007200d45c843798b3e169c1af83610a5d0dde23b888081f3249c5ef40498b5a167c0bd817f009203f447980f906ee2a6c262836106e90dde1bb803d02f605fc46c80fa86d705ec0be8ac281f32fb40bf817b06f2012407d8377007a03e41288c0f06d62a6c2eb8bf486d7002403385e515522a2207cc35301f20d3c0f2817b02fe03ec1bb803d11b205ec1bc804901f22a941bb817d026e305c54d85db08362f5c0fa81bb06d52366002824d0c0d0dae01e82bf030205ec0be8a4713ca2634482807302363dc45da404981f20ddc01e82bf125e01245938b5f11e6003c0fa8b631fc607b2024c35301f20d3c49788f303ca0d04113892106d60de45528377007a0afc0c0817f12122f3c59885db042a02bc5eb890711b201241db891e921306040bd817d03ea07b43df8765126a2cd410a890913d6264c03980d4926b07d42cf818102f616c40bf80af134e0c3447a88d7120a023c1f488eb009210ec1db8776925f1d4c1b5492186d603e41bc8aa503020d4c1a08b6d17b623cc1138bfb042a269c5a08753803e0f2c527436b81f20de45528377007a0afc0c085b10b4e0d4c1a0841111e6089c1b587530fbe106c49a892117f62d044978bda92430fcc490493583022fbc59c8bd3125f08544d3492183021f245e78b31042a02bc49047c983ea3dc23a9c353069e07942d385b108222a945938b5f16c62db45b381f503760fcc522436b86a60d0447982270b4e16c41bc841101f22a941bb803d057e06040bd817d0ea62d7c5b68b6703ea24741f986ad122229441038f71000a04dc1b5475382fe05ec1bc80fd06a60d0447982270b4e16c42088aa50b3e1f7c21d83990036293a07cc17b02fa0ddc07c81370ea503e65528377007a05ec0bf800501f6093407c47538ea60de45448aa50b92067c0038f568ea70ddc01e817b02fe2fc21bcc377007a05ec0bf80fb049a0de4002860686f30ddc01e817b02fe03ec12880fd06820d7c2d6859f02fa0d242d885a7026e002c16e860307ca0f9c21484c50c320de42f2841886ef06040bd8377125e23cc3e48753185d245e00787488f9305ec0bf8c330f92006c3e488f3122e24d4018802b164d24d647987c9122e24d43e449a7815e07d44844935926a17646344935801a2b3a48bc00d09ea30045b18a551fc12396007873e8f930d4c1bb83490f92081410585cf0bfa1fb452b47c986a60d04479822706ee0d7c4728b630f920f7c005491391da245c03b89348f930d7c3e487de91cb176448947df830205ec0be88e50fbe287c5288071134d287e0428089143d244e0bf817b01f60d4c1a088f3044e0ddc4798c0f0b3e0d042ed8c490c0210a459d839d0caa177c458872686ef23cc27a859f02f605f42d38353068205fc5528a590a5e14b45438fdf1226019c07e822709462b6c468847715c617646348b8315ba0ddc3fc4add89ea2b72571c3530682089c6008b6308c620243fb8add87aa0f5c20d88e495b731742ec8bfa94b31d4c4798c2e831300640c449c787d241ea497c06917f91dde0c0817d0eee271c497807114b124f62e4893c91a705f40bf849711a52b661bc847295ab175c5f34ad1802206ec7874acf89ea3f82566c3b714992b26035813492fb21645444913800a167c0bd817d0b4e00f409a852e91cb06040bd891312fa239403b88f5011e2422472c18102f605f4472808f11c125f60bd817d00ea021c0398970922723ac039897c91d706040be891300ee23aa563c59f02f605f42d3800906c214b409b4ac58b3e05ec0be85a7151214b4561c067026d2b062eb8b4e957f12c425a8c689567176c5c84aab85b6) (q (ReplayFast.packedGroup 6 0x25f45ed869b17c611fc5ef861917b613d44ea497d82fe05f406f897784b61d3235cc32f062a16b42d38477094223141b086710d7120060fa8b9c8d732c741f98f8318a91a6e1f98b1c8c5b0d8455343798b9625da197c117062a167c2d386b9154a1a6c31682bf007a14bc15f817b02fa0fcc1978671022e00f41bc8053005200dc0fa81fb12fa20047c18b4892fb19c402980351f063012400c93910022f5a34dc181154a014c014803502fe2d045fd893917b607d44b880e7137d18b65528053006a045c316890707e61a6c0fa81fb179e30142e7897c8c5b1ae45218aa5000a24f45528053005218b459883f303ea1a6a316c005030205fc31646b980a600bc0148035030205fc5b18b2716da24e45af89cb000a017402f81b907460fcc25587e90c0e1eac35c49cb80a600bc0148b27006e267c5b54999805200bc593499384b6264a497c5090fb90f7e0348b3686ef006c4bc4315862a0f7c0c0817b06ee2a2460c8999125e2d9a4dfc58b11ad26a60c0817b0e7e3cec3fe821107ae106c0544999862a0ddc60c8639185a014c01789990cea30a460e8503119126661bb8a89158e0c5431c83df133125c60c0817b02fa27bc4b8807311e92666029802f204224c60fa81fb17a62a7461047df811e3cea1bbc053062a0f7c23d8b67005e18e479d8211133210a41bb8c148c73005449243778bae30a218ac3df030205ec18a8a89158e1f7c31c8b6d158a019c7eb80a5014608440f787bf0f6e1f9c3d0837712622d021bbc675002e014c0c0817f003a2f6c0fa831903722e740328037074630c41b7839906ed24c64938bdb03ea3c1c1118bfa8c732a24552801707e61a6c49883d30f921ff431c874f18f524c60c0817b083626a41b580a909ea084479a89d48d37014c0bd817f03da25644f7869b0f7d1f260c0817d1262297403889ca8c732a245638aa5030205ec20d87c91ee207ec54783490b4e2d7c5bc85f90c711f7e18a8aa5002e0f7c029802f143e084410a87df083626fc1f98fe4937f2fec0d981b90eee14745ed477783ea409418c458b82fa05fc4a2807312b10c5600b83df00a61ddc4f583df062a1ddc4df84290b1526fe00b89bf143f005c4f8c05313d700bc79d477784220c5400b83df0eee26644dfc05313d600dc01489bf16d527ae3a487bf03da26a649381f516bd2666029802f11b21f7a3bbc2110852266410a87771351279661b8921175d1dde1ef801700a618042148999005e23641af83490b4e1d243df81ed03ea07ec3bb8bd7187e18e62e78a9d0c7219bc38947778bae2f9c2d685b112720f3c3bb83a9169d266618a801707be014c5b5803711b226644fa8c1093332dac2d685b1079e2c9c1d48776862b0f7c0c0817b00d20c541318069002e06040bd81ef0f7e1d245208906908b07d4422492f80ce0dac05280a309ea106c1088f3691b307c481043df857e00f435683df124224bc27a88d9124a005c49f89d50ffa26644938b5e933310ac029493f924e2f6a492c92717a5236615f803d09ea1ab41ef8921125e053433a836111b2306400a81f5124a0f541fb85e51841249612d80cf819e1fca46cc25b0032248433a84f500a607d40c587a90ff627548338b6c87bf0afc01e88d90b3e169c299893500d20f7c15f86ad029a096c029893f05962e1c01789270e9a249249fc25b16b624fc4938ba4927f005c1a48353030607d4102818b0fbe2c1c3d248d9857e1ab40a6825b06c200f42cf817b02fa0d242d38353026a14cc4938205124a24d400c8375127e2f1c0fa818b0f4a3c2446c81eb0bae2d6c1088baf08521f7a49fc05305961d340148b52926b2eac1658c2c924b2fac1658ba4920f014c01a803717e92366131863a909700bc0a88fbe8d5b00f42cf817b02fa169c2988ac90a591a8e39f87b48d37039c3a4420f82f605f409a415b88363cf206ac9250e81014e0ad804900a62e6c06a820f0ba22e4c1fb8b9906b642ea107c04902b62e4c06a83f3171d056e0ad820f0092014c5cd861d8ba226421eec47720dd083e02480530cde2e6a0adc04900a62e6c337804900a62e6c06a8b8f07fe2e642e5820e81ab012406a8b930c02012406a8b9306be014c5cd85b10b4e056c5ab86a3171e1ab457c8b2b10960f74019861d1722001421483e30832172c34d484b8092056c5ab86ad15f224fc42546ad809207d45c5804901aa2e4c1af81fb173201240298b9b0cde2a72351c6ad0092056c5ab818102fe2e7c0fa86a28d5b01245c580250d5a07c449e884b809231045cf46ad80922e7c0ad8b57030205fc351caf9165602dc61d461d8092009c49a861d16561ab45c7455f83ea07aa0adc04901aa2e4c0c0817b00d2290402480d51726098c48340d581aa01241e88aa500a62e6c0c0817b02fa1a8c0ad855f13de266442580a9042207ac3df87fb07aa13d408d803d05b62e22425c6a307a22a940c0804900a62e6c06a815b0abe24440be899900de212c5c6841b086e0f4c46c8f208abf16c42d38415082217ec2af484b8d4603541e88aa50092014c5cd817b0b62169c2ff884b0abe10444f7498d8bf60d6c7b6484b82b61a8c06a83d1154a01240298b9b030205ec0be85b10b4e17fc111855f014602a42088067083626645c481191ee1056e35180d507a22a940248053173606040bd85b10b4e2d5c2ff855f0822) (ReplayFast.packedGroup 6 0xd2c303873f0ffa029420d8fe107ae3142303c0e700ce01c4029818102f605fc01480a50836181c05b8a43120d181e5a289ed168107ce038805302fa05fc1b5860716d630dc017802301ba11dc0f9460780e206040bf80b7023201c40be817f0046036c06e825b08ee07cc3a680f88b231cfc3fe87df07ad12260598fe088f702cc7f08b44807b00f41b5c8d300e10a960338a9a807b05fc03881810092167c2d6803d098e02dc2d3852d01ce05ec0be813706d62a94002811911a211dc0ae81f3168a03e405781f5123107ce059867c82bb02cc7f08b72807b167c2d3852d02fe2594029817b146203a4558803d049a0a92073c07111a611ec0f98c49178e039c63e80b318d2141c0ae447b80e2039c0f980b300a611ec2eb8c4d02421cfc40788d30d1630da090c0710ea6048223dc1f30c750fd600f8978866f10741e940e7866e039c03843ed8852412a0f9c59f009216b41f684c903e50fb61fa83ed0c022a221fac67520fa01c21f6c6751ede01c21bcc4070bfa18c21a0c50307a90cde2e38070854b242403841f3904e01c2090c053006e00a459e40e786b63d5a059c071124e00540078753166101c60bd817d024207cc0358fdf054a0d7c073807101660d242d885a7083227342e187130583198431942a58242039c2d885a70bfa10620f9c12106be039c15285fd183619d416081f3009216b42cf84c9073d0b0609080e7058207cc131807107d20e8c1e0811920f50a9607385b10b4e10620f9c0e70b62169c20c80e700e202cc15285cf03e600840cd41f3854a07cc0e58c2a854b07cc1528bd702420cdc0dc83410f7e07d406c8c4d069f170c458434180e2039c1f48053030205fc3f38933095623a459e433780e2014c07383e9030205fc18c81f50f52256c49983a3167a006c02f41f381ce014c03880b3030205fc01b82c10e7e1fa40f98315066e0e8c03281d5184d0cde03880e707d212ac56a4315803a12220f9c2c100e207cc1d48ac08583005c03842a580e2039c00b8053175e00dc1f4818102fe0a945d381d5066e0192152c071002e2ebc60681f380a600dc03889c701cd04664cc805280e3046431c80708233039c02985b10b4e00dc0178c1516ce098c2084071823213d40bd817d00e2247c090c0e70b62169c208407181ce16c42d3841100e2106c08c84f5007a0d241a082dd0c060f9c002892717a607d40f94071924e169c2d880e7082210642fe811909ea04842c880708243046427a809382f605f448f407196ce2f4c3a08f5b00061e84029834902fe2eac0908151012601c40578b390036062c103c25b142d07ce1a4817f1326285a08cc63903e6046460e85a70b62039c2088921083217f4292803d057e164447941f38b4e16c4073841102323074490893508f623ca0a0c675093209d43504119828204620aec6d900a505560bd817d026d050607383e902822d9c00d802116722f4c0a9c1f515f1050600685a70b62039c208805304c61b6460a411988be16b40be85a702fe181c06e82750941039e5528141062a039c38f8bab00a60cbc0a883df16cd039e029818102fe2a94197811901ce1ae431e8073023701dc46b4119840e046c27a8141030205f418a82a516ce2a9431c805317560cbc0a9815518322c7c0bd89a90e7e1d2415f82c102321ff43df89ff0c7a0f541eb80eb07ee0fb41fa841b184202a41bc821103d607cc03a815d11da08c4478411b82820a945b38aa50c720cbc60c82071756014c01e82bf069e046c31e80e70e921efc0f681f5124918f60c0817d02fe1ae44a2807511a90d3e01e82bf00a606040be817f1352039c35c894d00e6237a152c141040e2eac0298151154a0cba103c3150ce6050460c805302f605f47ef82db0012019c552803d16ce18e4017842b0e921ff43df8add042224c40f5412180a600bc3a2878d0241049603b81248283005c029834906a6081c152834f02a20cbc102820b0282008452541418b9e050418a434f854a0c54103871f06be0d3c33886f708ee014c01787391f062ef21a7c315040e1c7c152860302fa05fc1a7800511f10d3e029802f06820d241a7835317720f8c1f284f50d9a12c431e46cd86820d241a783531fc22ee2152c315040e1c7c0be817f054a001436688f981ba16b41a485a702fe1284470c275142d1b3630180490a4a0f84292842914590a9618a8207054a1b341ef8b728d9b081c18a860307c610a410380530d9a12c41ef8b6a8d9b081c18a860307ca13d4029818102f61b345b584691fc2202401489071e12028c59e89390422157c5eb481f903e0e6a103c20700a62a9419788f90d72039c39f87410ffa3c244708bb507aa13d401e82bf03da249c0fa8ba491c3014c552832f11f21ae4073831511c22ffc83148e180a62a9419788f90d72039c18a817d02fe238458e847704ea037a47ccaa5040e0c541f983ff176a31541bc8aab11c316b40bd817d0b4e05fc25080dd000a3f7a197c32f12e11ae60be817f0d722522425c211057e3cea35cc18102fe256403888da824305440908a3d10951a6e0f88378865f06040bd817d065e25ec03888f8865f06040bd817d00ee01d44704207865e0c54552869b06f22a344b087fd02f605f435c83f313aa13d42828207019207d45ef46b982fa05fc62a8bdb118a2f943a6469b865e25843fe86b9134e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4342db82a50b091a562db85b5049a1a5246bc00f0e8920be12482ad00a905b61f183e100d605b23ffc43f183d108621f882f0ffe108246ac2d70de20c9c12c48d3847e0302468c32b0e4d22ce3188c730c6922c62e38f29189e0aec81f88268e6b07ec0c587a90f4a1fec78488250e6a0f52287c50f039d229e18d812090eb0be402a454786c20d6c003854701c50d9e3b888750b3d00f601e8366910719b424c847089e70f1c526422f845e3d3a0b6c57702d90c7e0fa81fb1bb10af615e84f31ec905be18f816e81e703cc2c1816a907f154c40fc45101651f7e27982bd0d850a5e19082968b3f11242cf47d383ea07ec72347c988963ed23e0c2f3063a01523c7c29106951dd621b87d313890a965f0829104da0a9407d47538cc240523a1c7d50b5e02cc25f883e8e7316d4820473583f62a8436581ec8d9b113c0c846b98b86253a356c4ef089a02ca345c57b0c9919f666485d7197d19ee2bc857b0ca915f62be80fb09950efe1df80b28c7b0ccc7d84425884a02ca31dc3bb016518e625f80b28c4f07d400a88b28c130914328460780320f322fac2410c6516c619f82048b5b07ec0fa8e628b4f383470985031c41167e11c80b88b17008c24b83488a8314a47f480d710ed14f60fa87348a1f00247aa450183ea062a26acfd914f6130408c85630ae612dc63b8515016513262bb857d05c5074616587c0839b07340e88054898f112c1e18380898b15e41c0844b066912de238867b08e912263a181ec88f70f04030415d8042057223ccf7b04b110ee27084c4884f37941d6c5d91c1d0dae6f085d91bf10d6672d85d91c550d56301835086930d24238435384b2095430b82f300a901ce2db8a7b098201ca01ec03d13f10d2e01e8a1a869300f425b4335807a274a199c03d14710cbe01e8540865300f44f14325807a284a169c03d14690a9601e832884c700f44c3420f807a229a100c03d084d07e601e850e83e700f429e41cf807a0d520c0c03d153105fe01e833482fb00f4100417b807a2eca0aec03d0649055601e8b60827300f40e74121807a265a08dc03d0665012e01e804a823300f40fc40f9807a1352076c03d08f103ae01e82d281cf00f44d040b7807a0eb2059c03d06b1015601e8054811f11fc26c407588fe3d82039c03d1e8a15cc63b84710c361402038c0690c11014e01285f50b92055c31385f08093019c0b29028807b039c059805302fa05fc03a800500ce048406e84770e7e203c01e8b33007a023c05980e700ea019c090807111a61cfc3fe804907d20cdc5b9403d816e01cc04780e700e2234c0be817b007a13d409c8c370a060b6c62640b7811e02cc073807500ce048439f87fd0092024e1f4888280e701c4024807502fe05f4002807301b9023e05980e700ea019c090806b00e2234c39f880f02fe05f400280dd00920dcc23b80530b3e16c46288b3308ca30c4251881e80ef1dd4186407581ce01d415f820e80eb169c02485b100ee1054059805300ea00dc39f87fd07d202dc27a83d501ce083c05b8a870cea01c4029803701661d243df835b03da07d454e8bda80ef039c0bd817d1f7601c4024840701ce2484059805300ea00dc39f880f0e921efc0bd817d026e13d44ed875918c501d601e84f5016d01ce1b9839c809303b403b80eb06d62dac09080b300a601242d6859f16e6131c258873f0ffa01cc04984f502b901ce0be8aa516da055404783d500ea01cc4ce40eb80ee03b409080e700e201242d6859f030205ec0be834906a603e403589210126131c27a803d0232082c102878f083603ac0f98a23130201cc47e40eb80e2055c1d1818102fe03ac0f9811b11b907ce55f8052823705f40bf894b00e6258a075c0b300a603ac349411980e2014c197808f015e046407585f708f503e603880490b5a167c2d88aa508760cbc07c8087011e234c263408f80a60cbc08d80eb030205f4489407781da048407380b302f605f41c3803d09ea04e415f81f304c63cec1c3803d09ea024c552832f01660484029873f0ffa1d243df8085011e046c075817b02fa039c1c3803d09ea04e415f81ed03ea24fc22f80490b5a167c0c0817d07a601dc26488ec84c707cc03888d304c5046e0c0817f0d72046c31e4263870e00f427a817b02fa039c09c82bf02fe02cc4f88211042a30040db8137000a093406d41f3870e00f427a809301da05541b58b728127024c073415582f605f407384f502722db428182db170d04860388053030205fc01b81f281db039c033817b02fa03b409b41198d7201d42c540f982fa1f24475807500e6266a076c4f5007a039c0338a43184d02de0aa80e6807b02dc059873f007a03b4407807102fa05fc01188d3186e416406e40ed80e2128c41340e98baa03b205bc0e700e206040bf8121016e0a9408c403d81d204840738117007a03a424489e481d3039c01e806b124201c40c0817f016e098c08c815d08f60d2c05780e700e2014c0c0817b02fa0d241a9817f1fbe1ab424480f90046036c49381f5049a081448580e911e90d2e073892104c605fc0388181016e04640ae80af00e20604131817f016e046407380b311be14ac7f080e712421ab415f817d02fe060446a807104c602dc08c80b311b2235c0fd807718c6101c46d41f3805e046405b8b6a807b00f407380b3030205ec0be81f300ce) (ReplayFast.packedGroup 6 0x2aa3e8c2ad056627f213dc2ad04f501de1ff81fd00ee3112049c2c5012616962fc85c30b491f360e681b28f97189c55e83188f93172444c47c5810216dc1a98be104a91db65148fc3050e0152144c67304b21bbc12b82ff05560152133c97100aa099c1448fc287cb31941f28409016510be21780b28e6b0ed425c839e8e6709e46ea46d18596036485786d08e131db404a46fd87722c8234cc85b0f511a2e34c80350d151a6634c8cff0056320234cc031005e1a6215cc2b916091a660138c948d1700bc0148c8488b70c1422d468792360d0a32ccb77111118ae48d80d88b63176471f458187d218aa2b9c8d901c5153630b82588a93199c2f7409f813e3f4229cc1f51a4d09ee11e81af03c9044e13d811280c7007c03144db802a1cd2149c293009511d600a84748093166c02443d981ca282a178c5f913cd0bbe177886881430bc4050433587b20cd2263c67311a904b624f812c864b0c74192403f888e00fa22cc54d0f910f662e384c682bb09fc0ae43798b9a0de21b7c01906dd0c862ff89e8862315cc1ec4309855a229a17dc4e9107d07ce1dd81f281871704343863080b3116402c80c285df00942ea84db16862572166c35b1571097e00c81f70f521efc78e818b03da07ac14f822b04be0c2c3e8429988b202fa142c5d71ce909860fe8f06848b0fdc2818f22848707d44e540c187520d9a02fc0c100bd08ee1ff8732834715e4345417b80321bfa060c0b309ce030405f824702f5063621884f081e70b8418482610f8a1f3416640eb9ef2049a050c2ed0a920282073c7230165012e4a186610cd61c1c4a085cb0d320adc4e9835b06be17ec318804b031a05f42f88451082215343848321130d012e38385cb0cd61a6435f804b13a6250438385fb0b9618c41ad835d06be0bec1218f89133a00ec38385fb0b96001c00482fb0c0a19dc36282051f120cfc114823b0be2017432782c5089a1c8c5ca80e700fe028c2c08539111e03cc07286fd10e621ec3e587c70cb222fc45588b50532068c188828480970d6c1ae835f1282274c17d866b0b961c1c34c82b70bf6181433b86c5022e03ac31882451122012c7c48e590b621afc2f88055079e10441218229007614e42cb855b058a2e5403f888f0dfa0bbc43d889b0f8e1962447c8cf06ce223a025c32b009522461ad835f13a2261a122c7070b9619ac34c8941056e274c17d80eb0bf618c422889d681d717ec383866b048a03ac448805493a717ec2e587070581260e6f185d71bd913360fd830c88f3008c24b83498cea0d22145c4730a3e02ca032c3cb0756260c0ef8064836319d43fe874f0fe61e840fb8b7e826b15c426685a10a650336148806702c20a2c07d8135019a0b5402a81b10436091c05140cd84a6033423c4135828e0b3c09a491f8e7e1fac3fe891f0ad9236646c847084d309a41378054826309d450a88830932032406f81310aa2421a4e5c1fb1a5103463f3880d0cb901960688064937f0fc403a439588fe0e544d8c73f0ad926a61f9808e934f09fc79349a1909a003c1fb80af0fe61d84574405383be0f2c0294917805a245a4cec4130d72041c22884ef079d13161db84c4865b1c1c1964083821a020a344c0a50d12029a4cdc0111fe126663b08f1100fa0dc409f8aec932f07f41fb830c81730f841f1806b0a61020e002805e807f00fc1168083017125f633a829112fa0952272c4e309ca13da4a0c66b0b9625024c9d08304e2234c7e14249849207924c3c66b0bf626c2194c3e106523d124c0c9fd12fb185c0af496580461fb230bc2f30c2e02044b2497b8b8e162a4b8c26d1451123e2e4802111a511d61ff81fd15ae0dc2098c46b0262037a0fcc06903f111ce23a8473097e123c059496597c201524b1c44d08b202924adc2810ef513162e3839f098a0e7219ac5c70669256621a84d48703171c1c0494f8ce2162a237c5d1092a19b41be8ad91f610e5e1d48013005a0e5c1eb84a309ea0dbc23b846e929b043407d494ba0ae0dc24a4c5b708e10a960118af5021a0a942be8ba91f612516012820e884b10cc212493f800a073a49cc06b039d227e13a8be88b0b0d7c1ae8cd8838b41dc2214197838e09c42c2825704aa110c18d88d305ee173c0e2889f032d1d1e0a887468b0b09c42c2427d84fa015249acfb300a924c60ec819a838b0a540e28054924f351c6a482791a85249670a8e1104f23822490c5a91f3d02660ea80988aef15dc83a491f872e11841eb491388ea11c47a28c770ae6152c5aa80b292170bdc09889fa82430c74090490989de1b0a19ac5790669241e2e38751803e13ec1d58751041a13842a98579098e02ca131c5c904c61702469c31b033e06741568120813306cc1ad83cb003e17dc030845500160264469486587e621920d8c21b036123f60008cd291f30cec1a3822691eb0ffc0fd86148703209c82583b70af20e02479c151096231aa096c66f0ba21a841ad8023142a038c17c812d13f51dd61ff8a6a870708f40f2833d044d079e21b877503ce2cea031ca0900c603441c140bd848e02f2478c4071b4523b605788eb87ee1cca1c0c02307023ec4225833282df156c06e4137826e05bc09d48e98ca2237e468864c865f16dc293832f08e9237628a8f4a91b7125c83142fd85fa037246cc64301b90cbe2db85b50a4e01ac1978472854b)) (q (ReplayFast.packedGroup 6 0x36f20a5c1fb0dfd046e05984190ae20f8207ac0170eae0db202cc4290c0201641f085210a2e0e7421a84e30c75039e00a800f1961032e2ec8de6810f0ad42674059810e103c02c842909e224fc21a83730c8605bc17e4087881e0fa402c8429127e18044d7839d1e8a130c25e83bd03020dcc08d84090ab6156404386730dd1021e06e82b51e8a03dc07a80cb0e4a3d14251839d05320e8c7ec825b070e0afc17986170dc60ac402a850b0452199c13886490422021c073814b21261f8a0c2c1bb0311039e7378cd11c72061475a4087810e039c0f482f6830b06ec0c241e9802a062c3d28f0903d10bde0f487bf0eca1f9c0a58cb1061a34820a5c01706d9039e0fa81fb02f611fc71d408781ce07ec4f9891514ee29b42b580870ffd039e23288051e220da47388cd31a8e117471d4059927e10a41d0833b068e0d1419480e101c6121417b8305029601641ce818108a2039c7f543bd873a3d14261881e80b310a42428601135e0f84290839d086a02cc22b83bd0ca219347b282af044e1b8402c81b486e70e741b983be874324fc19483a088bb00c40088888877f0e74834845103020bec2a984bf0af610644c384a0865310a430083ed06561f54194855308310e8621484f10c02038c7e38f170ab60f820c2c1f7206a0612195c4290c02170c16287530cc20c1c468850f0dae18c42018409077e0e72183c4290c02068c2ba83a085bf3b5c21483071d2a07d40c1820d19e60b7c7838efb0f5217f42e1876506a219841628d6711660fa41864307860e0cac6e04441a1321eda195c015065606e418c8699135e359a195c9af03ea06cc108801503d61efc42d8d66860f07d400a906485bf07d416f87bf0f6e1e844198abb03720cac02386131d76195c627830686570b7c3df83ff07ee3aec77583ed060d0b7e19581f503d6084416f87a908810b7e0fa81ed057e07ac10880150eca1fec03e830d027e359c220845d1dd60f5427a811d05bd11060fa844088bb07ac10887a5104a184c32b86010e610cae1fb8eeb08ba1ea44cd832a88bb07d40f582110883098455d8b691d290cae6b389af060f245c76b42df9f3a385a158cfc10c12082a118c1f50f561d3c38241f3876e2c820aac29102a9061e11882b112120e7a099c1f507e6011c2af412b87e21852088c5c50cde05548158287051a0154134825705f21a82080cdad08fe36a2079c3711fe61f8c12d8f091f720532023c0150f7e1edc3b287e70f4201ec2558047030d02863dd8ff30f5211dc3fd90010c31016607980590656088c37385750db608f402a864b035e152c08880a10206040422081f313b102862dc80a0822314a42358583020503ce02c85b90656088c37386db047a01540d780f3014203ea079c1af0c961b6c07980590b720cac11186e70aea08f402a81110142040c2f189d881e7016432282230c9606bc294847109761bdc2c180ed01f604342f180f3017a1172079c06d059a170c20940a18aee04cc0958f33060e3e0c104405984461b942ba81af0b82142c1b084410aee04ac28c80590cee151a02cc223035e15d4372850b0b820d8422085770256045c37386db0d8a016444b80a1118d016611e832b00aa1b6c0d785750dca142c2e08361044619141af8a730d8a192c02c80f305bd110607d8c3902050b7e071814b028e14ba079c36106be152c21d852f0206045c09580f31182028444a405986c20d7c45b8059117622f416f854b087614bc08181170256028444942df917a0b7c45c85430e0221ec3e387ef115a0c040714059887e10f42208a9f00b2248a080c4e10201160e2c1822320e91a562da867305ae057c0a683270d2a2eea43ace770a0639ba08fc5b70ef6047c3ee418583ee0612429c1f7206d20be2758880904316dc84a827114de2a5c12b41978042065a3ecc02f0f0507362b681cc8faf1f9c40687cb90a60dba3d9c25b0036038a3cfc9710f3b40ac02a478388fe12cc82d472f84da124c3d9472188fe25ca1f5c47f07d51c0e80281ac8df312fc248c49101651aee134876c85a30cec1a382d10bfe0a22096c2750259034e00282db10ee14ac069465f8fc2197a341c5b500aa27dc10e81b3105e28aa32fc79b1e8915b61368f2e81af057c06b814c87d7119c402890316c90cc647c8fc085d714f41f587d90fae3e9c7fd82eb0d760cc415187030d090bae341868105d61c0a29ec72d0e5e1a021b2c91f06ca15b20bdc65f0f3e05ec3c1879d0df200641f98885104214f43f387fb0e420db41c5c38b07a514f63d487bf0a79197e0bd87830df21e7443a803910420fcc32f87ca90eb1c843e5c7bf0f521e7418c81a70abd1c863ce87210df119961f9866506311e26070908901b505ee3e588910f121e7c0bd837710f105ee3ce81f502f61be23c4c89b10ea223c3c448758b6a00bc01b887491371e740fa86f9003216dc00187410e9a1e84784825b063206e40d9821103d20afc12b488983ea268a3e5c8890f3a1be400c8f0d113621e4444879d0df200642db81730f5a1f2c3cf81bb042a06240d6825b050209523e5c8890f961e7244dc8890f3a1be400c85b506a220842ed879f1133000c3d087ca912317142e18cf4911f0a443e248898b6a009c016887590f20d4441048738e821cfc3fb883f8fd2408a2a6c54d04a91f0618e887485670acc3e040ab80ce) (q (ReplayFast.packedGroup 6 0xf8e0008df6875b1f147b440ff85921e6c16240fb81f62a4407f412984fe2a3424f81288497108c70783e30702092c6f943259f161aea125cdd51c1e092c1928e0d0bae37f42138019075a034438d43259c1e0c941f1846f0f52109c238847b88ee0d7408889cc88e31f5c1d6446f83ee3c72192c677084e06e41928ca70366175c6fe875d0782230c10643258372109c5a68d1713361c6a125ce0f1baa382c237824b194e0f8c21381d507821ae2125c3ad1c1a11fc1258e0b1c1e00641928dfd0f0a17e433080d10f52213c78e81f10b4a18cc1f486f308da1aa4340412184da094c09087c10c6511be7078e0b0bae37f422ec5f906ba2732125ce0b1c1e109c0dc824b08b911ae35c8a2f020d117635c8107145e06d2125c1b9003211741258ca688cb09a450a424b884e2d3468b86b904960f040198dfc88bb06e400c8427169a345c013824b8d720e8c08386610bf2172c2eb8dfd06ba271c06142498b8e17cc12485ec813700740ef820d10aa11ec04d824a88a300d43c14411868a110a207c55908210c961d4872084e7072c0e38273140a0534192851c881300841388408875b0eb42078dfc840308041ce444b8cea13044ac44358cea25ea1d6ce09075a37944c08287051a0cac25f85af086a19dc81587d500aa200c05982af0e5d10d619584bf0b5e0d8470689cd085f04443ea8490885300942624423875a379420bc021041d103e2eb8e0e881327f4469814c8807171428543e38bae37f20edc27703b50f8600b8736879302cc2128568831f0f240c743c58c2e09521dfc00d12510ef67d58054876b19c423843b391be029a1d0c1f5002a4082100c4b904010e1e43a8e6c86ff381477185071da90de668e841d1c1d0dce0018f0b04b6266208ec3f703f62aec00a87a909121d943fd807d023a0f521b4c41d0d250d5e56682f987d211dc1ea8f5d1fa90ba6251841b14c9042617c8108808b17342fe837905d2011431a4347884610ba062c6350c6201161818044810f008c24b834706fe0ee401180c5092e12fc260837f070a0ecc1cc85b708e602cc2a88086868f008c24b894907090cae33a891285ff13a42718880848f16ec32840c589160ed430d837c809f091c22a804f018905c60b8871505fe21a200fc01f00150ca600f8f62863f07ec0fa8e5685f7090455b423f8766317c225904c833718bc071418f878a02ca0b7c3b708dd029634480c520aa0cfc7a340519fae019c1ab80a5047e01420a5c7fd107d04be16582fa820b00440c74059935e1804214893f00b202e4114839d039e3d141d1806b02de128c1258657065617a410685df0cce066c1f681050296005c09785ad05ee35b47318cf90dfe009c44c8e9a82971804214893f04520cac1ce816f0bd201642ef819b039e01ac18f820d135e02e4125866707da041400b82090cae0e8c830814b05ee37620a5c2f71a3232a46f480af03762412082c209041a039c0828ca31ba2344c18f8027015e24140dd88991bc1041610680e71e8a128c0828221025e352c760814b1ced04167a284c320c20412183c5d91b490b7e2ec8cd484530cac05c86010852016411482df18a601ac21a84a307da0f841f489af060e04bc6898df703f62be41068ca2860f352c76081fb15f2083466b42fb8a0e206216fc429041a016449c80b908be10d42b885310a96154449f8429010d0ac62ec8d48810f038c04380dc8453180421480b908be10d411483e10ae22802114c4290172117c1b18228825f141c0974229873a10d422882b0825f0b2c5ec881910121c6478489510ca903be16589ce817310a4300835f01720d8c077822907c20e7421a845109c604bc2a9811b06261282097c12f0852180411483e1073a114421a80b901de0d8c158c32b0832165c500412f885208a4629839d086a138c30083e1074601ac05c80ef00b224fc1c384c3077a05bc0f4855b0cae17a42ef819b025d08a6195822908520e7449f860102de17a42e4819b8336105c158422980b2073c03580b901de10d42b885310a961544214839d074624fc1c3832b025e195c0b7412f802e04bc16f81f505ee384406c87b70f42038c12d87ba825f005c72b822903f604ba17bc3ff025d096612c82f304a90ad6300835f139908a61ff8e56830317646b2412f825e0db20b7c05908521804328864d060e2342082c727044e195205cc0b901df041421480ef073a166c02c84290c020602077c6190852146c28880b309723d1205cc32b0852180407783e100b20f8c21a85710172152c2a884f500d624fc1f68eb51d7637d40fd82cb03da1ef443686291d6e09d407140ef81de0fa402c8429135e073c1f6806b1d6a351475d8df503f60b2c0f687bf0eca13341068cd081df03bc2148605081205bc7a284bd077903be19580ee83d3102420180b2820b10a4300839d086a12fc23582fb07c103be07783ed00b210a4300810507c2146c288839d086a138c08d818188ae23a2082c43508520e7425f8429127e114417d84190ab6039406e80e3041a021a077c059127e10a44d781e904520604629806b073a10d422884a307da37d46a28ebb0832054401782cb0ab6154c0fd81ed0f721de408280ee8533176475c418188520604114c1e900b210a430089af07c60f8403584f507da37d46a28ebb02a20b2c0fd8f7c83d30fb475a416f91e2) (ReplayFast.packedGroup 6 0x92c2ba84c3024237747028e230a060b046bf84b1006e00547f042c184960a4411081b7010229fc108837901f63cdc15c82bf08b904861258121019614a416085d71af212cc04c857707d50b062eb852f0b760a440db8081111e088453f80fb0572043402a8ca504da182c1298e0105ea1f04160452f852215321f5ca2707d63292261c5750a1e048406584c30a5e3852261c5750a1e048406584c30a5f125c29745838966427a2bbc0110bae3292287c121019619cc1e2898d0aea143c6ee8e051c3635fc01b81f7173a004404c8caa8a1f092c09085750ce62634287457587020482242c1f5208911ee1ae90b8885f00cc179c5031e79093611882378ffa2752090c42f0242093411b85d71bf108de065824b05e6175c70d801907e21adc65581d50e362d3436f8d1c8437086c11b42f38bae0064125857505e632ac0ea8b4d0d7234741d18033123d0bce01683a9123d09362b28121885e117c065824b08f604846f882f30162289c00c824d1c020fc40fb808f06f6380c21ec2bf09a5093600c8e07144e38142fc8661049a34542428e0308fe3f54404880f1e1210ac21e8d78890b381422f878f139a132c6bc84b3119909361268a7f052235e2179ce050196092c0008e010b8617ec00c8e05078a35e425986612056121470182f30f0600bc68a42f39f161db46bc8e05049a13d453f8b4d05120a1c17983bc849b23240148b4d03aa3292090c42f0196092c090824c8ad7009c49443e38522182a126cdf9049a37ec1f182910c3e328c00885ac87c737e422f8d770bce12cc651909f002200a4405424d88e20f8a090c42f049a032c090824b003215dc2b5850311de160c2d388cb111a35ea2d3c88d1a31160e00c857b852216b222ec05506a709b41294121885e093400c824b0242388c22e88ff1c3d048612580cb085e093422e845f0032228409085e706a623fc6c08cad00521e0a1a9c45f0b4e346c4658d7c8243170c839829115e206d404083530b761984110812100a9147628184d989660fae0148fe0849b10bc065824b08e215ac7c5801906ba263c28e85ff20560eb43b6824d051213d41f5447b885e37446e98ddd0496032c22f857b1bb20fc43998a0d002e023c26c847b1bb515ee1ae824b08de377c22e8ddb002e23fa1e2c67305220f14573452f92fa14ba2bbc88d1c39150e2898f4a8a1f00042bd448b8e1a0152217c48b085e15da21ec5c305221e3c0db82110a1d10be245842f0b0637e2217c48b085e092c21e85428aeb106c4af8378887b092c28b843c8917122c21780cb049615d46fa85af111a38422d7c01908ba16b432f846b035e0b222d6c1f515f5010e02182528aeb032c0888803065626048158743050e0a34157872f00a904463ea85750b5e0cac37c81108aeb19b4201448b8aea122c2bb44bb8522187a245c48b0d8a10bc125862d09762f145e48df91c36097c70f44bb885e122c2ba84bb0b07175c6f844bb849618b433886c50af6175c25d457b8bae380221ec5d70879122e2ba848b0aef130c70a45758ae211c449245718faa1d0c24980f881db16bc7c58981050e1f5481580ed05a30b4402a456b9bf2223470d442f9bba375c21785290196374428b8803002e327c1258dd907e225f44148d748ad31634534442f9bae377421785288acb175c6ee442f86c219b42e285c1019619b448984bf0b5e10ba100c0b3077608022b0c1ed215e18a2286c02b15a10be61d582f90bed13060fa810485d3083417484fa890307f43128aba887b1244700425f87e2097c3f387fb0c0e12ac3f883d50902120c21e85610a1912ee00c8bb1175a380c32d825e891717147d2436980660da2065c4bb1bda032c2608ca1120e122a260c4bb1bda373c065824b0aca379c2608def121a122c1db8011164215a468844c19bda122c6f6835b0ad622c46f68661098115ae4a184c08acb10d406544bb8bb2032c1c084ba892b0d6c189437d8046293427b86b9093640c2188c675010e125c7a485bd110212fc299416f876e171c24a816f20960c441be455b86b6173485c451d800238621b5c6b9115e13da065c36b0196092c28e855b1bba37b425d835d0032388c281856b1c360fc426e808f08ee159470f456b8032388c28183131352387a2adc0cb0a3a117c12589550bb224342eb8de306ba156a2b4c929004e328427d83c109462d9484f455b9bde00642ad8de907e2137404784771bd615962e2866f113e134c13a86a106361b722adc019062626a46f545478ea60b147a281a311a1147628e8ddd1c2a092c2a1c4910a2e386a29dc1b903e214c635c885d0b4914be30c8135110114a62eb8dd28a3b092c2ec8dcf1bce145c2488de88a2f0d8433a85e48a1f07ac0f781f1057e138e4388252899f176c6ff44c38bae37fa260c0011bd112460fb83f10032124225ec25b0ac912ee2ed8e04892306c407983d5073f11dc27a8618840308041cf40cb8196124470285db1bd9124606585d90917175c6f1448580961c1c23b853b0c61108e1f4869a879b17ec02582690d2219a41968f890e51032e362824b131e032c2118bc5179237746fc8e1f003211fc2388e1b079a1f9c12f44238496108c238c35d08df19cc7c140cb8496032c6ee8ded1bf2385400c86710c5a046470d8d7f084f00d443940cb8496032c211c0010bb237a2065c62d0195)))) (q (q (ReplayFast.packedGroup 6 0x3c241f740bb8ce601dc09080610176078417585ff1ede0f3401c802b006a0c9c21b820d05bd0f362ff86731ede141439f903310823a9c1608ebe85d701dc03081210176078433985fb08e20bac7b78039005600d4193cccd00ba367a0f0c6730bfe3dbc0f08327005600d4667805d1b4107862ed83cc817701dc090806103c202ea175c5050e923cf426f87bf08360ac61f483ee83c3141415540bb8bb619cc05d85ff0562100c17581e08807078401a88a91b4d0ac62ff867300ba078401582b083c31cfc819880f0fd23b2432e84031dd9017600d805c817711c44b7405d8ce604343ad826703c202ec02e43ef858a21242d243278ce640cc19342eb80560baa1e6c6730bf611c47b78ea2864f17fc7b78eae85d700d464d42ab93aa1fcc3fe87a10e9e117212fc94f1da906ae4bd8ed0834f189c0d38318835306ac0d484410abd08de4b387ce830f18b47744173829e26ea085c99f041a0f04041810b204d018600a806082b713d40ad40cf87de0baa030c173030e176c33985ff1ede018403b80cf0242150436282371a9e2dd45b88d611a8a100c12f8d62846f01dc06781210ce617fc7b7887704b617646b58d491aaa07dc1f884030c423fca0c3c077019e048416d8fe9046e21da030c5db0ce6033c03b812110ee3fa416d82370bfe3dbc155825b0342085442984d317761c9414a85770faa061c104841300c202fc2ec8cf71fb63afa06ec5630faa02cc28c814901ba1bba11bc5c31eae0c9c23883f9046d0c9e2fd8673079a1c1c19386ea82e7176c0b943f99f9a11aa0b9c17300ee033c09085c50b8616dc2da8077034221dc7f482db05562eec1938723052a25bc2b187d501661464377845b01bb1554418813b000a03720b9c07710b225ba067c5db019e05cc1fc80110056402c31684f10e7e17646a480110ce2052c6b544f180ee05cc0d243f9802a05cc067807707f232240d08c8b0ce2402c31684d5190e323c345887282e705cc1fc80cf00320044338897b05bd05ce2ed80cf07f201dc27881bb006205cc3d68671042a1c0c79d44f18ce225ec2788031034213e431684d51f4a1a5410a8f3b057e280a27cc0310ce20d8466688730bca3372278c0310e823c2427881bb02e61eb4286825b1f860a0410a81ac89e318b44458ce687f301dc067811707f108fe24b823e89a30fcc2ca44cf841a13ec25c838508490fe61b0806d06e90e16338854286ab176467041398bee04e41d543518dd6153c38b42b18bb233aa067c015019d09862ec8eb0819f176c06742378ce6179416482c50e4624845ca82b709ed07f60bb8477070a0fa426f40cfa07a033a0c6cbbb04ad06062ec8ee8827311dc2c040cf819e14a41584061933e006c1e0820d0106042c03040cf8272063423880cf0a520602067c3f30a0a2bbc28283f30ce6137c01881cf04ae134c12d8d690f6207f406741cf857e24720c6c13900ee06346ac81cf045311c477241cf8062000c3b08a1d0f5207f413083ff0e6e311403d8ce5074606e438e418d80ee063401881a58bb2357a0c6c13900ee1d2400187450f521d847888f2b139219746ae89b71ab607f413088c50e7a3c2c6458477027e1eca09ec73f046d04e603b8117027200c401580351a9a353c6448d0307e6141400d810d15de354c4b888e082731d2405cc7bf0f52117203bc5db027201dc05c89b8827304f40c68138827b04e40fc8139034a01dc3018351099d04e60e7852b09e21c7c09c852900ee04f46a2806b06520fe20e7c077034a04f430181cf0bb605b42d741cfa07237d209ec5db00ee08a438f852b09e204e40e784f10a56106c0358019027908a60d280770bb600644e480b91a29073e05c8d4e80ef176c03b84d0827b08540188f3b137a073a03bc13d0bb613e403b83550ae904f60c680778bb601da069c06b01a501de1bb80770c0608a4278852b00d619cc16d813d0afe1bc209ecfe905b63e4c09e422980ee13e411485758bb238120e7c031042a1daa03bc4f90b5a01dc0e7806b0b5d073e069857480ef13e40e7806b06be19cc02c8076839f13e4069835f0ce6073c03bcd15194a06ec03b85a681a70d7c069800a8b5b13e42ae806b0b5a16be02c8df08b5b01ac002810d06be19cc4b88a1704b609d402c8e0303ea11fc7f983ff0b4f17947004575839e37c22aec35f06e913e62ed84f88a7b005c6904539802e38ea27fc0171c7d13e60d284d18bb20164725446180b2348a0cdc47708c2066a0b6c5250ce23d2204fc09f02d912be12d850c834b176c0d243f98a72041464643af88ee1862030c55d00c1069602c801503490dde3019038869f00ac64441a5895e0d3c3e981a506be180c82f9039020a0ebc1bb8ccc875f041403483af0f6a1eac39f81a91e390ebe034835f06ea337a0d2c35f0c06417c81c8575034a1bfc6a041a5820a11fc0d2880f0fd22144557846717f2129429e84ff09f20fe41ff84d1187a0eba0d2c7ab0e9e258478e8031034a16746a845778bb23b6a2bac5d91dbd14a600a89c8895f12bc02c850f8bb23b52257c6030ce218b47b780590dee11dc0fc87d3095e35046a884c3802a0ffc07944af8fa6005437f445d802a07d40f6818b057e096c40843eb803207d41f980f2847f08fc07c42b78d862cb415b825486f317343a842f58f521efc32c42c1895e3f82090c50f0196) (ReplayFast.packedGroup 6 0xe6a1d7c00d0bb200641ae86750bca112c1c2cd971d0e00bc819432b8bb239b218dc00d01da044211fd0331ddd03b622586c5063603b411f802f00ba19d4819862d1d0d0b46168854c834b069469a4321813a326a18dc0590032004475984cf199d0c4648485ee860f0b2c79d429b802e005471b423f9b1201746cb40b99ca6021e2ec8e2880c334d40308d2480e701b4005400d801a01cc1e8831108f2173433a8f49010e1164190400d80e602e400683af047e0a6a039c3070cea10240398327032d0c1e33a80b907a2039c4cf8913097212fc1e488dd00d90bf669680191a910a6e338838511b6125c7a483b50ae60bf425c8f17068a3d92141c017001e32f213bcd1f003234c2124c0150a7905be0b78c830032321a0b7c0110026348209bc9471c7d047e00a8e2480e719d4204827105360084039825506360c5a05cc09b017104667938115833a283c0cf40cb84ee045205cc0b9026e017429a80b902323e9409b805d03420f44805862d0a821a540908a0301960afc71f8d850506047a065c3d10a82048434a805d0ce2068450182bf0196363c0008d8c819710ac08f814b0506398205cc0b906ba032c18981370cea05bc29a84731ad612446a440cb826e176433a80cb06ba179422580b9026e342c6b584271a9102e605c813708e619d41ae831302de00c433a89c9049238fa05cc675026e032c05c8675019616c41ae86750bca00c42ec824990e63982065c8b11ede0edc31f839c817319d41e884d5026e032c183835d0cea17941e884d5026e00c443980b8819704dc19582490bb2128c1ae86750bca0f440d08ec31d7e3b1437a848d019615b43888209082607dc1fb8a68891b14243ee90050ef5092601883e482df05bc39a824889170fcc83d412b8dea04aa239c5d9026d117602a821d0f99116e143828d1f6605fc02a826b04ad110601783288847123421244039a7e00bc6ce4317862e0a521f2c675030d09f613e819e879b21341fb859d01122ba21dec0011a510eee37a83f70c1d0ebe33880730b150e7e33085f90b92169431882030e2504de04d813687371f5431c409b8b92102200ec35d003a026c00541378ae204da168cf8b050e1d0c815851305a10e6619589810946256a17ac1f705e9030e2e580c2855b0ab41de437d85ce0df21b7c35d07590bde00b82f6808b101c0224289898e0a22196c3f709b50c9e2e7882082e315640b842eb8bfa0f92073c01701cd0ade2fd832c828317140a042b38b92312a11ec23d056501760c1805c854b005c4cc428b85220a92026c1750099061625c818484931f54145415b8a123cf209bc1110cea0f4426a82491a3e38cc6c18293024225ec1e8867509aa360c68f802f026e0b8c0ad81ae826f38941e8867509aa0d8425c81370bca0e74716841b084a221c28a83ae826f12fc25c83bb078204da124c3d10cea0444193812112260f4433a84d506c212e42f282eb09220dbc0b78907076e0adc12487d10be50dbe6c98e77052634c2194c67520650bae1758d98864f19d448983270cea12e446e8424864f08340d7839d097e12e41e8867509aa0eec09b41af91020b8c1cd84e90a3e145431d41119302197c19584b90cea044415b81af07320c9c323883a864f0e640d983270bc218fc28543278e72193a0d7c39d035e177c2f4850b0c8206ca0d7cb3b0c9a06bc2da85ee86430cac25c8675209a0a2e145851508e5049e2c8812685d73a6c1498d3885bf17744ef41378166145409b8005029216ca09bc149026d0a4e165892e824b04940f6420180363f5a0c6c673031901464b180508353019c19440b98bb2371202ec05d0a8202e20c2c4bf040103e60fa83f31fe502e6030805d00ce0b3400a8293017201740d480f90bb6333207cc077199e11c407c40b98526017403080770172176c16f81bb005621dc7f4825b050217640c287a30f5a06b410881e71da902e605c805d037600ac47b887680a3058402840b985d60174030806701710bae030805d00ce01dc43b827519d211fc2ed8cd90b0a11c47968ce7082608240fb83ff14bd0b7e6728cdb08e221dc677825b03ee19e20d4c4af10ed069e0d487490f52069a149c5db052502e60fa82db07e602e2155c3f306e50a4e02e806110ee019c4cf825b00760aac1498326855707d43dd87a10352000a05cc2ab017213d43b28ff902750a4e01a874c80bb005481e85db00b9099e3a487bf0526012c15f847703da108c58e41e38e7e1fa4785853b1e1d02ee2fd804b0e0e11dc2d5863080bb01742b880ba81f323f466a40bb80ba01842ff89c5086e2c8442c85df064219343288a010e4a087c133405d80ba03e405d81e3199a00ac33883610bca40cc75341e38ce20d842f284910aed02ee05d850e80bb0184454805d01f202ec752867106c2179475380011d51017603088a901f202ec03082df03c600d402e8da883c70b7c39f87e90ffa17fc3399033173a21f476881f10cc2024c2988633044a087c0f1848a85bf0fac1cf82aa830f1cfc3fe83f31e0a275207cc2df00ee03e46678ea30ce611c401590331d5d03e603b80bb05be0bac07c802b006a339408c8c9a81f3018403b80bb05be0bac3ea8b21074617640c3873f0fd20dbc23b80f91dca19cc81942eb99b23b1c339802b1f4a40cc40e42df80ee01842ec88a91d9902ee00a80ba83c3)) (q (ReplayFast.packedGroup 6 0x145675b8ebb03ea023457d8eb50a270fe407f44e5857e094a20ac3b70912105427280592056144c5788291044241cc108805504da094c15f82cf03de246c090451389ca140c495809d0ad6325a1a9c2cf06a5139602c809d076a333a20ac3b7013a0ed466b43b7876e209c825841520762bc43c78647116110561db87d500b216845aa84e5082a4122287c6b10d4a2ad2286c2cb0a0e1d247f0886f0d5d12263398489078a143483e8ea31d4a367c754802f085612cc000880f106a3a9c0908f8305b63fa4004828102e514367c585ff06de142e143879e891319cc02c83c520fa034c2d78ea51b3e3aa401784b30ef60a044bb8fc2880f173420385f90912084a27cc033135a21cc2eb8e6087bb39a41ee8d8e85fb175c17e44f18bae0e546b744ed921217c21b2c41d00661cfc1b28bd0885f10742174411843a03fc04043058cc217e42d2863310e221ac182841087bb12c453241cd83ee07343b3830c865f0cbc4c8436989622ccc1ee8368883f0a943f943918e8a3cac281909f07223cf21fec5d71a150ce63ba841f11e90b0e1d49007094901163308044853f175c6b2417986be17140bc42178d6e0ce436c421381fe06da075c7d5010d02364cb83f70dea1d9441b81cc80f327d41088a7506860234075404d8022009c001876113361ea405781f50c4e0e843a6831915f201e4109821705860a7c1fe804c824f009c3a2878d024d13a64269051132d10ee7ea843b07a9134604c8ea283371d043c5850707b6066c7f04143828604ea06ac41b01a9030e1f480c2898f203c3f487ca8913198445941d583aa11ac30f444b80023372213c06b0ab90f361e68e3a868f252c18643098032004466642f590e61f22160c02f00523222156c3f305490a761b0866d0f2d09466d38daf000236aa0e6c1f70c29013e0e6804e849b17fc19285cb0e0e198c2fa41cd94fe0a341e28b4d036725c41564195889e39120bfc019046213420b2c067059904be2eb8eee824b14fc1c88696823b14841a340ab96de3f7406c404f91de013c05584d50242047453f8291169a06e40b28ed702fe370208ec04f0156135409080b11c8a39747278a0d14fe0b2c1488e5b0996362c25a88cd1596316412885e51cad02ae477811d009e1354058822314fe2d3409082910372132c055812512ae06cc00c8ecf030a0bd2092c165032a141412640ab899604840588a0d015604947218e4b1e3e04ba092c363024a175c6c784ff0d3d049614d86d91b110476477804f09aa04940908b4d037229fc148822302ca04720d9c1b902c904be165850714ca04bc565841b0e320c2414e87d314f1059600a81f50596122208ec1651d9e047407f8edc832b36ec0bfc319002a1a320b2c1650bae131c6e64125809e13540588a0d015629fc14884cb024a41e471f4125824229fc14882cb024a392c7218f1f18b22b2c72382510ab5049653f82910132109c165817f024a26aa0bfce53196a003c16041658bae3bda0a3c8851dd5037e0738e371b0a32c471f851d1c81033628181f515a62752051c3f32135013e033804f06ea29fc5a685bf051a0732027c2230146059402740b987b22992027ca7f051a088c0ca8b4d019a019c10d82ad02fe09b40a3804f027502ae2258e4c809f088c0ca8443009e14b42d0854b0172037a051c0670156028c36681b285eb3b3c7718ee11b6212cc41a88cd101a0c4c17a8edc89cf20247848b00898f005434f434b898e0d2a26dc5d71b7113560278978899f24cc38d44c7851a0a1c232c17f08c90c4618885f0809f01a42188223009e0f7a23ac6f508e9013e053804f036512fe339854c877b0ef4696417389661b540b988c881ab009c06a43978fd61ff43f4839681ef227c44180f7026112e630c8a8505c512be2eb8e3e8927175c6c7426984d22fa2092c505005a003c46b891709be1e343df8124887711dc1f4900285170a44086828b15ea15f421d448d801e32ea06ac00f01a911e63ac800f0e950d1e034834711c511ce24b900288b309b4221444f8bae396a225c5d71cd1109e01680371925108e73482cb1bb9103e7848342881311fc3f243c9803230921dac02711310ebe281856a810f198404385a4873b068c15c41a7802a069a041c10d01060e74227908a841b09fc08c413d802e04f2085c35d00363f5c02fc01b001a13ec1e0820d021615e481d85a900bd0e6e0fa81ec8733140c1f980ed105a426a063c503018d0e16017842b10b6000c3fe87bf0ec20f3202fc4e70b42017a195c01715250b462ec8e68839f003414c8e6e830b005c4d4400d88960032052c2cb18b100361688675001a244c25f8185086e168c33a800d11ba124c7a580a50aa200142b940a187e611dc050861904b613d40e7814c81db005c076431b87fe36d2168c8a900190ae616288d10ea5061e00b8186835f005c27641a5916621ac3194111842229d2076c3f31e32275205cc2b91ec9021e2078632801b026c1c080590019018600b8e40801b00340308d251ca602e408880868173112c6c480b90a82048414d839880c30034076806102220692030c00d01da19d4168806081db0034076831b06563ac400c8385035e0d7433a85e5024200c400c8675042a0c1c8198ef0870b0d7433a85e5089600341c2432b863600341d7832a835f19d446e839b1102108c0d7439b8972) (q (ReplayFast.packedGroup 6 0x1ea43df823705222bc40da8211037206220b4c16903c508de00c81f504622bec3f483710a260c6a0f1c0190af636da0bbc043009a040415a812102ee009c0f1897f0cde1534148832083c7006406887bf06420a44578821101f60d0c0868cec82ef00643ed850d1dea1e3c6dd416988fe006411b41018086013400c8673078a05a4144825102ee040443b825b03ab00640f14101820204820bbc3c5004e32647c586730a9a0a1c22e8a2904de0752080cda702ee099c080428982d2010c0268885078a19cc00c82892066009c190428990b20f143c34169805e05a44bb887682d30f14021804d0512132c259802f1f1617fc3398019024205a40a8903311460da47ab4289896600bc2ff801906de0a043bd812105b621dc12d85ff0032232478784f503723ea4144404d809a0b046b280590bae353a160c043009a0b04207842f0066006419c8eff13ea084418384271c290ce6021804d0582103c217835f003214c4300835f00860134160840f085e273477f8cf11df23bf437a8338885f00cc1af80190ce640cc2378ef8881f175c160c059009a010c00c857b1b52010c15ac0190a3d022e1e28da8809b010c160804d01160ad42eb840f1ae6342c148824f040a3472207cd0b0522088404082691add0f8e686878f1ae10ad600c80370f5e175c300835f139a35ba045c04d0582010c2eb8019072a022a10bc06b0d45022e045835f042e0ad41488221010209a41028e1e856b18041af89cd1b91085e0198019042e0a9e16583a0842f027c6e5866f062640cc6e3409f8522088404082691e05022e30080190856203c39d85d7011619bc36c8f030a0e387c0358427042e33ea045c3e3132101361608059008601346ab80590c02006415a8d5308fe022c1538d1481170b2c5b788091e120e6a026c2c10086013430080590032022c04f857b081d06260c481ef04b61392207c0191af20a9e03582310f6903be300805906be27346d6409f8c0201641af89cd089608146d6408b809a016400c80ef08fe022c1ed809f1dc5022e08b8027054e0b2c2838b6f1f2e2024045840e854f36c46718291036e043407d409f88fe045c30080590a1a1a8c58e905b1b620fa42518221013e0a9a077c05901de36bc3c78ede81df180402c835f01de2734208c0271b5a12ec66f40ef80321434208404d885e0064077802f0c0201641af89cd009a1f64351806b1c09013600c80ef00b2380c6218427009a337a225c9cd1c0510be017805906be006420887d91dc5104622c853b1dc10b0602183c5058210441fe867306be006401b85d7206611bc6b5441186be19cc7ab83e30066006481985d7078a11bc6e243e3806600642159033101e1cec0bd42c1878a19cc02c835f07c635546818411076a0b02208c01920661e0c24443e3878a01641f18411004e0ed464c4411878a01641f180190ce60d7c819846f1b550f8e00c805901a60d7c7ab86730c0200bc81983e306d300643ec836910350f8e00c8059005e19cc819835f08de3b6a1b4c01909661dec14083ac86a70a0444f425d9ade11fc11884c6849f11fc16584e716dd090e165844a82ab175c1da8cd48087055402186ab002a14fc021420585220884839825c82ab005404c804302aa40f4121829f040a175c2bd8dbe840b101c2ad85cd06b60c4c07285d71dfe3ba414981210822008c1828a25040a093c1a942438086055414f80430066055481e824306d219bc2eb90331df10da62eb8cf11df23bfc774808d1df9090e021803302aa40f42eb8ef91dfe07dc34789651c29055604c8043048605541b4855b0ce6175c6af8d730a0607d436c90651a150da61ad85d71abe32446b585c71eae35cc28186d907c6342a0aac043006605542ad86730a2908be16784e282ab00cc121835b045e19bc83585d10b8205542eb823f0ba20da21fdd02b069508be019903d0bae08bc2bd85c706d30da42178dcc86d310ac5e8880f07d20da2117ceef1dee3bcc37a81f718b608ba12ed02b06a60152121c53d0c0214fc81c84070486175c6b58d731ade32445c086f5005a08be39f862707421d3441c830b05c2097430a861107f608ba29fc0331131101e3009039080d14f6337861c80870054021444b8966254a20acce1089633621dac6731f1625c42a6828708b9010e02183b5082a3502244cd530626354220ac1f5082a4194681441581320b0444c43b5808601641db8d431a8a35241da8d4b0a06027464384d90af634021dac05906ba19cc7c189268087122420a8043076a3a9229dc66f2065093e143824f08850ed6815835b1dae0ed47688531862614ae10981f507f22bea1dac09919b6009c0fb868f1bfe0d2c769808d12ca3b1a021c4150912010c7548eab076a0a44447878f044241cc815854d0c3e01542dd8ccd004e14343058afb1be23a9c0f882cf0cc2138a1dac51f1b3d010e1da82910f1e15342dd85c715f607c43e986610b4a21c4319840d0085116677083131db90d165128205068a116228ac3a10c4e1d3415f821104b603fc12941278242255c07782cb0a2a049c64c43b581320ed20b9c02f02e50ed628f83b51931147e0178898808b0d6c18980448a333b8c4658db08a2b3b344658da6882b10541db80591d5a027466884890a321e3c28a4519891210541db8ebb013a334402c8ead2056368c14981210696) (ReplayFast.packedGroup 6 0xd842f2809f006e01e408d8249005219d42eb80cc813f1804014867500f2027c00683611aaa34546ab80a1024f17946a840a1801a028414e8d52819b40cc6b5409f809a00a2045c3fd1a0501e608d802900f2022c28b80150cea0cbc01985d7047e0ca40218ebe80f300a4045807912fa00cc00a85170cea175c8198dc480f300a4045867506c2046c04f812100f217940198675024e128c25a82e309ea051c00c80cc824f049c00c85d7019b3b140668eb0824f1dec140898080f301e400c801102a9027e019867506c2013404f84a3096a0b8c00a85e509ea19d409381478fba40cc1658f00813f19d41b085e5009a00cc04f80150cea175c093d0331c35027e0198015013d046e21a802881df0a34143856d08b9033e00682e30cf612e2066c41d05961d1a04fc6750ef60a044fe815f04b2096c16e8f0f063a164a045c08b005225f4006867506c2027c6cf80cf1b4e124406640cf92fa00346d7867506c20cbc0268d791b6203bc05080cd8bca36aa050c2cb03ee158437a80d909ea1b443db86190d4a208c23b8680813f00a44be800d011636bc33a855b1b5602846d380011b62033409080150362027a066c5090149028633a85c71321022e014808b008600a4050800d0cea0d8422f85e503563a9a050c029002a110204fc675065a0fdc426825b07aa106c0a689fd1e5e13d416a828705c601543f0821d0cce194a045c029011619d400c802f1001022e014802f0cea0034045832f1d46156c76480150651022e014808b005e19d4006809f1d46156c76490330022134466c409f8cea00344c8809f0b8e37c204fc0150cea00bc0069033054e3aac2ad8edc8117013433a800d00f20ed400883090ab6105203cc02f0cea2002026c5ff1f4a25f400685250dee29840b684b9145a13842cb859b0e46183408d404387d607d405040298052010c14f80430052353c026809f1ab1010e02680290116033c02180791dd2107401980191dfe056c09080cd1df217e433085c30202187c67883a920a60fa4487863482030a3414380ff0a26087423240cf80f2010c00c809d8ce60272066c41d15bd027601988008117175c03cc02900f23b540148079009a010c4428ee880f300a40218019011601e42bd8da880f3010c0268029011603341ae80790cde0c4c297888d1b7901e6021804d005201e404580cd028e02741028af104220a440268121016203ec28480bb8fbe143c0e8409d808600a44468dbd013a02ec64e83e90791033600c857b1b65022e03c80290086006404580cd1dae0a4c6ff83fb1dae3b4c0678ed1003214aa067c1f7025608c441c40cd813e022a05dc0190311022e017807900520134021808b02420fec77580191dce02ec2958ee481771bd41188093907223d2045ceeb00320c1c4b6821104263b9203cc029009a010c03c808b01260f1444684711b79024e1e28db280f3010c026802900f2027c01786730a9a024c43b825b000207547684093808601340148079013e00bc339801908562e7481987fd03e23b4413383f90125027e442804280f300bc76380190ce640cc1144029805202ec03c809f008601342eb8d731a160a4444f8d6f040a040205dc09f005201e42eb83c51a15027e04f802900f2010c00c80370962175c05d873f101e427c6b940bb8086006401485d7006e01e4339839520662e746b78d6b03e20c9433182b6813f01e40268d5f0bae00a603c8043009a0064014809f0176033c0668d568203093c09040cf8086013403c8029013e02ec446835d0032033c47f80c7024e341c1898d08819f00641f18d0d01a2049a05dc0190af6341204fc02900f2010c026809f110a0f14681409f878a3412014c0790086013400c80cf0052027c6aa8d7306ba223447f8d6b062635ba04fc043009a01e406780290966027c6ab85832136299440483e907e2106c78483ef1aa1027e021804d00f22214014cd4d1abe0d7400c80291aba0c4c05d40298f0600a404f40cf80f2010c06781011aaa223442c8d6b0b960972080c0cf00f2010c00088851aa204046a98325049a3ea2080c47f02fd033e03c8043009a353423880bb9ab6133c04fc09d191501e6021801900f20d940804079808601e408080bb019e006404f80cd1dc5027e446835d0032027c47f80c702d2049e1488af1036a084409341699b8a0c4c6e4409f803237341488af1013e06d410880d1024f06e40bb40cf803210ac3fe80cf1dc6140c4ea40cf803210ac3f4880f06ba2234495865d1e020c4c78140bb808601e408080bb078a36bc44684711b8902ee33986c5003200bc2159033101e21440938edb019e0c942e586630175033e62380191dbe11fc5578b1d095a12a40674127803200bc339903308561fa440788590cba05ea080c0790086013400c82b50af636e203cc5d70086013400c8101056a05a40f180790af636c42818019024e11fc04784dd07d236ac2818a8b08ce106c0f08808824f0fec6d64079856a078c00c812100f20a441108081036a06dc13481b9042205dc40687490efe104203cc12112ae1464093850d059601e20f1c0191b4e3b3c148888f044202042a68afb04d216ec0f881f71d9641cc764824f00aa1984117812082d3010c44281688313144c48785a482ef1ea43df818882d3010c0268101056a00640bb83fb02d2009c4bf847f01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x140c0188a1d0e7e1d0417987bf0ffa1d8c20d83d507d20fbc05140b99cce390403083f30d7902c633085f90a8d028e1f983cc8143103424e8a48812f140c1ab8a3e812b140c40787fd0875024604585d91c960164729408b803e00a2043c42d0cc2170c30081070d7213bc35681e912760baa040c0230802101403cc33309e602ca037c59b089a0ae2022c01f001a00a44dc8e268053176c4d2401f8052007c21a8029805201bc03c8d2d1a4e0034022407980de00a4045808700f2223c14880911cb6391402c8af110b2088404082111cba09a41028dd701f6283405880ba812300a4037808b010e25f403c4087805201bc0488e390116391402c8087012a12fc7c5850a812b375c72780951cb9021e04382db0ce63e2c430856d0f39021e048806f0052022c72280591c9e38e407280970b7616dc00b83f320fe179c3ea8cb7017e02bc043831f082608244884087a056040404381b5028e3e241294097812201bc014808b1c8a1534143828d00b2393c2b6868308ba015423d8cb713ee395c20d89a08123022c014800d1c6a00bc07280911ba602847218601009a005c72682cb012d028600686751c6a02847268fa5002e003401782f4814300346e98e35012b005c1494091802e003433a832f1c860d842f288731c8d022e01484af005201bc045844f12fa124a045c0290116024404a80170cea0d84050804d1f0613e2050c0e5006626b430085650bae39a42118097860e1f7410884f5019d025604883d10242005c20e842b0ee61cac04a4091802e19d404880ef1301024633a8091083a10ac04ac3971355024619789ac811700a4037844e80f3362c0068d8680df00a40378d2d1a4201e468785d7005234b40458cfd0966118469283f310cd022e01483c5052234bc2a6824f0cde34aa03cc02900de34b42eb802900de34b403c8d211a4611841ae8d25011634bc33985e50779022e01484611a4a348c2598a652136031c20d83e907e21efc1f78d2880f300a40378d2d0bae00a40378d2119fa0884148808104d234ac5708d2f1a461184692809102de23fa037c02900de01e471f808b1ca60d7c30089cd1cca13fc1ca408b9c7e01e400b836480f338fc725835d00b2394c03c81210116363c04a85ff075a0a0400b802f0ef62f3434b40958a0a21043c884231259022e11083c505220204134808a80f3392c02c8e531c7e01e46c7802f09fe10ac495880f0fd239a432e8e65136e1acc1f88e6080f301647298ae104420a4473480810a0609a40c28e6480df175c22f8097005201e4037809501ca028471a85e701bd028604a80a1002e028c7218cb30a3a3932051c017005e1e0c05183fb1ca1028e495902b0696399a050c0950966028472180a31c990286072845f0bcd025604a82051b0902560488017040a361c6498d89075e3642048c45f012101be22f8079012e00a4090806f0142005c04a40a19c82361471b8e35201e1a1a04ac02908be025c03c806f141a025405080cd1b0d0286090802904420a440db8081042203ec134810f00aa09b412982bf03de3cec3df8027101a32e43bf8cb4812b00a422f806f0123187c14885e71b0d01be0148097024201e4506802f096605444658469100e20243b487790f1603c40918281036e0844037809080f3025c00f802900f20f1404a8d891b0e000444e8858812b025400b8fe905020b6c0b987d900123d5c3b7838502f5025671a8e3710b2000435a4079812e007c01483b502420f1403c8d891b0e324c7bf884280f304842ff802f0966054404a836f01420a0400b80f100f238da04ac4b3012a38d204bc5d7012e016400f80291c9a38d40888017017212ec6c340b9805e02e2088c029003e016471a80971c9a180465980170d8202e46c38291044202041348e49049e085c6e940b980b238d4300835f07b225a46e9806b0d4627347244097803e00a42eb8059078a3c7c0698e351ba6361c04ac0170fb21dec1a98e48803f00a400f8d2d076e01162eb8d22803f00a41db8195076e00a400f8e4b006601144b28e53083a40f4734850307ae1fd43b480b91b1e0a440db8211012a025c057814f129a32ea022c029076e007c7258ddd008a394c20e903d1cd20f741488111036d011600f80291bba0edc725803306ee39a421188f31b1e0a440db82110516123479d401f876e046c00f85d7013200a481e8e4d1c86140c0228205024d0116659800f1195007e01483b7023640f40358045003e175c01482051b0d007e81e835b00d6007c29e80e5005e0f6426585d70285051e15f82cf05aa07bc02a821103a5050e1048e471c9232cc72687d30dea11e453e82bf0b1a050a08dc11b00da0b3208dc11b06b6171c7ab8099076e00a4203814705220884040907300aa09b412982bf0bae391c65986c108f1051e6c38f1f1aea36446498033001e25a208dc35b0b8e3d5c1db80290bae046a093c5d71b0d046e6e982431c9903366c4856b1925028602c84b30242232c3bd8a0d050212fa045ce3f1cd237741278e6480f31df44204029805201e408d808b013e028406680431abd03362eb8675001a0d846a68491024d02866a4800d0bae350204fc675065d022e04f8079005200344be808a813f00a408d8079013e028417e80370cea0d8481985d70bca35aa050c11b00f200a40068d410086353204fc0290cea) (ReplayFast.packedGroup 6 0x2a3406480ff06023c5a052c361004203247e780fe8017000c00580a50bb2176c02c8ea8814b002c02c89c306be008480c85d90bb603cc01080a50fda005c13880210b92067c7718e0503e21a3a065c47f07b5018630089c0806b1804351400b804200f42e480610016032c0108271033e07c41f980df00690406165850906f5037e15287b701b23ff42ec85db1c2a359407d8ed481970604005c00b00c20084138819f03e20fcc088802104e2067c0f8803587e609c40798021054a1edc7fe81ed03d617642ed82bf04223b8c6b989c303ce094a005c061004209c40ce819f002e002c47d80f3019609040f88271004211fc2ec8db90116270c01a88170d1e110c08083e9049605241cf40cb9dea36ec2288ef68017018400b802104e2067c0f8819d0006068406f811b0bb2032c7798ceb06ba00ac005868f0496019c04a8d5f08263bbc4da8331042a1bd41ff8a94823703cc50841118a06107c4ea406180060a64001811101e60084138819f03e2176c08d811d0bb23b146d28503006a1bfc1228d490042000c03080fb1d5223246cf411d800603cc08885db02360084138819f03e2068406f85d91d523354762811d0c5602bc10a8df911d6025475f406180061a3c6f8843700c104767548ec51a9203ec3158df88237000c00785d913863352030c0611bed037e0108271033a031c06f411180060982087c503035d0196154808b00ca0b12030c0610589041615287b681fb1f9c3fd80fc82033e240e240ff8932269a03cc72500f103f600b83f313c103ee1ae8fd681e7172406d40e18bb2176c75440db8042264a06ac02b11c9031e2e781db021a173c010819f01b60384101817d142e155c25084e102c603f203cc3510de101962e4817d1262089a030c08b0b920084112821f02fa09f2001c0610046000c02e84c501c9014e2c390a10d4d000e1c0800300c203ec001806d0046043c03c80530bb601842ec8d5519c21c8c10a80d50ea5000e03085db000602042cb80ff00ca17640798d5519c207ec50c4003818e018c2ed807f0baa01842ec80f30196097c67083f703f6003c01580030e823f944198f090fee184c2ce83d509fa1082063c0650bb6176407980cb1aaa338410a80c681ff166408e40fb80da008c08780790e4610e43a940e78cd6175424f82e71cb209fc7e94061886a018201cc039006a25d2066c2c50afe0b22052c0310199018603080ff0149032e2ed896e816731c40d240a58bb6018405283cb06f9029603080e70702032c24a80b30149032e24a80cb014b0d540dd85d91aaa07d451d831880c301840c180a501f501861c080f301ce0e0403081f70bb61764260801519c20fd437f8d5480c304b42e383810412040401d83cb0bee0eac1f484d7093a01e4296845508a6176c2f887d30372018403f81a912ae24641b38a8080c30e0407380610a523542030c0e700c2354c0828d5682030e0407385d90bb61f4c08041058dea1202080c10519c103fe08080fe80f3008c03c40ff8046014c045806d0baa09c40cf8443040605f47e382d504a60c8c07f410f88160f0c2b34095811609c404a819f04a60a3c0be410b85ce39642f581288207106c1544101811617540118271033e080c0be828f04a60c7404a8a3705910206040815715460f0c19940fb870203ce2ec85db1db502ce03685c700460df41e183cb078e0c141a280b3043e10e416240cb80da0d6c2fc85e50cc20df41e183cb078e02cc0d1843902ce091c081827b08d5029606580a501de17642ed83811aa9018e0ef83cb00c503c608a8442819b00e41a740a5819a0e04011835b01e23f5c2ec85db06fe38140528ecc81e31764311409584e20b5404a40cd87020332077c02306b64062073c38101cb06842ec80291c95037e0eb8271033e045417d820b01b6094c19d810d062d037601184050802063c31e40cb80fe032c02240658bee0c543af8064819f17ac0b883b0819b17642ed8ee2819708542ea80310c0a008c1388bdd033e06e40f881eb0f721eb40d6828105f6094a063c00f11d902fe00684b88177007c13b40a3802e047a050c01f0705025e0068a2c812b022c1694091809e38aa045c1dd0195013e027801e80ef005c1554075803203ca030c529008b011400f85351a3d01160228061003e0d62030c0750116007c0308077131e389a03bc061003e022c713807700c2022c00f8e271c5e0244712847f0fca3892048c0610116007c1c08e2680eb018400f808b1c4e01d403b8e330a060d7433784d3057e277462c8e2c80eb018400f808b1c4e01d403bc0591c5101d6030801f1c66140c7178075030a389203ac0230116007c0308e27012e38ca036c5cd0141018604589b906ba01b44d9806100b21764729406180da01d41ae831309a604b415f80610a72140c62c4075806224a428182d080db022c4dc807500ee01b41c08e371ca20a6c01887da80db01d403b8091133e042c0364091870201d403b803101ce0254090809109be0fcc71e409580ea007c16d867310c23fa42ff8471031a1c8c39280dd0529024601885d91c7e04dc34e4075811602440518e491c9a140c04a8e3508fe01d47ea8a8b07d20fc4404841b03c2391a04ac0910116028c7268031017232cc00780948173140c17c40958e7e091404a8e46814702441c080310172028c17480e68147)) (q (ReplayFast.packedGroup 6 0x2ce0fd8560812b044471940478b920252008c0eb0252034473983f3008e3a7c74e80b91d2e039c74881290a06034473980111c5e426c25184b304e227146cd805d018e02ca05cc0e71d2204a428180d11ce6004471783f12136128c4e2801d00ba02ce66380130ad5011e0088e2f01b600442e48e2e8023011c05c8cc70022044c02480b31cfe0d740068e9108de3a7c072805d004e03da05cc0b902530124089c05901d502e605c8e9101cf003407540b987a2011c07380b91cfe0de40948e728173039c74f850301da02e473940e781ce03ae0598e7e81cf11c4023c0b31cfe01640248e9703ee30240688e7307e2039c02381ed10c603ac3d482e10f7503ae09981f707e2011c0f6830b0032218c3328837037e06f43098f4f088a10fc82940e7816639fc02c80491d2e034473983f1003207dc6058c0910c641fc33287a903d607b43dd822b06160b840e040d181660e0473f40cf871e1cfa062c3e9147d02ce2eb8e9c8093031402481471cd901260a680b300923a22059c66f087a02cc714836304ea07d40bb8172816702cc0738e6c816702cc74480cb804200f2059c0b3018b058474240b38cee01240b38e78816317240674049809238a401082710226092c0658255091e095a024c0d1028e39b423f80190cee16ec2db867301963a2c746824b0226001400d8cc102ba365c024805d016211d474340b18ac600640c180eb016207c42128433029202cc1f483468167198431880c5060604ec05982970591012600d804882bb22943c14113828e39b423f867701f605740b6805d10ee16ec2db8e8b002e1f646cb805f1982044c714809502e1044e07d811300b905b60a38e6d02ba0d7412b82bf01be1794743415d828e39b41388e2904b611fc0ae835d1cda07d47f985e5140d05760a38e6d04e238a400c80fb00ba11fc33b85bb0b6e19cc74587d91b2e017c660811383ea39b47468e890ac6044c07580b10cc210940a4815d05e218c407186371f12041a0aec3e90aa626147f941139d0e281c37a81cc8197032c3398e8c8197044c660866f028e05747448e6d1cf2004c2c483a31642017401380ca822716dc0ae8e790ea239b4089816c81cf0574073417b809203ea0b3ce89002e0e52089ce8b02f6045c0c0817b1b2e059c23b84d3113e044c510416782f619bc00c9043101e05fc0b3417b9d1200641b184fb094611b40c2817b1b2d06161e0856306d6281a0c0c01b021a09d43c484d282ff0d741b181110fce2c8418983a3140e12aa0bdc1471cda00640bd847f01a239e401b89b081a3051c736801901a204420bdc66f0ce63a247458e8d08fe175c5b78e79101e22a40b341479d160e040a341778b8a11ec0a6417383da39b47438a0701be011c00d8cc082e339b47438a07016a11dc23f8e890042083205ac1fb0026204c1b887e30ec63c24574830d03d61d6405a87710616262a073c4291cf1033e07380ce82db270c7144167885601720b0c00d029905762eb8e8a82b7269471341558dda3a4a07cc32702b502ee2e7890080bb017469881711a6a059c69b815d02da11fc05d810f1a7d02ee02e8d3102ce34dc0ae816d08fe05c469a80bb0fca34ca05dc05d01f2055405d8d3102ce34dc0ae84f081f3059c69b81711a6a01746988d3902ba05b43c08d11137e140c69f887704b60b6c23f908301f201120aec05d02ba34c2067ce5904fe127c52480cf05cd01761c0805c82bb34f40b081671a6e0d7402c8d35062634e44d98d3f09a6227c15f815d12d607dc02241719a7a01640b0416f8cae0aca0b4c16f02d205c20b7c171001a007c0e3816f03961724188817305420bfc22b8945079d05ce81f882f0d8505be0b7817180f2059a0b7c273003d05b60b680791a7505b620b801e82d308d400f4167801a01720afc15f003e19c40b1c5ff04c505862eb8d3282bf0034005805d8a6e34ca005c00b00ba01120adc1c91311055e26a801e82ab173c06d41519cf62bbc73f4131805a04c20a7c0af1a61053674581478bae39e20a1c0171ced029e1d583cb09ee13ac1b5406780ce029a0a0c0cd094d04f6216806b0a46314a074ca9701d208f44344137962630d44344131804e34ca096c1f1015500be019802f1b2904a674483991d3d03b6076838f0279049e73f804b1d05048e1428e6a823f175c7504079834e01e208dc87f022103964e28437023501e6072805900160114454811f001617640228017024e00ac03c889f09a6212c0f3407980560034005804516420e8c09181291ca201e425241298016011459083a30915049e00585d91975048e0058e5a823f002c2ec80031c7d046e33085f9073903960d380e480c311fc03480608193227c06481311106006c15741118f7e1ea40fa839b16f61eea064c4d304ea050424c80c91216038a07bc2f30e7e1d2420d87fd0f7e046c1f7405786c2126413a85c5026203dc1ba82bd00ad039600580e481ab140c0c2407981aa1fa2003c67300a2001c088870b023e01e402a411f8b9207642a4866709d904762e986730bfe29cc01e407985ae17fc03c411b87d20d02088c5c904ca07740ce41059f1221c2028c5c91ead0126002800d086e2c844e2805100922bf2028c16106ba2c8421b805081e717f403580f307cd03fe21882b881e7148c15c400b8136002a06fc75903f60ffc08240a5814a) (q (ReplayFast.packedGroup 6 0x1bec0e1403387fe005c03a830b006200dc24185db03f60ffc003801715d201f411682e5028a1e4c3cc87c30eaa1f1c10c8771099a00fc17b403187fe005c0fd803101ea01f43b180ea806300dc1ff8017006223d441b87e70b1e0db2018c1fb07fe005c02682ed10f61adc3aa803106da0bdc1f087e300661d8c2cf8ae880630bb443d87c70eaa0ffc35b81fb002e0e9401f803115d21d9441b80410c2500fe0fd803f0f7e1edc36f88330b3e184a01fc1fb0b3a00fc3a488370ee2184a026c1fb07fe005c03d8ae9009a0bdc30980cf107101ee1ff801700eb1d8c07f404d87fe005c026836d00ea01ec3ac4075802e0ffc026836d00ea01ee2c787be80eb1b24365801707fe01341b683a70b3a0304224872d0a8a05d404480850ee2211c41586c7071a15ba026c239002e1f8c3f48f090b3a1d6418580790ee220f43e186c7043100de0fd83ff002e0dc440987e30fd21d8c5748079016a1b1c1b340078bae001c4be800700f6005c28b804d0cea3c046e681fb006e239c5ce8837019a39a2026c671000e005c03a804d006605a40fc8db90086058c6c7404d8a2e37143388873009a36e203ac671000e005c28b803711ce1cfc3df87e900ea01340c38eee80eb19c400b88c510e616743ba847704221bdc4fa8cea800f01ec00b85170cea01e404180070092010c74c8e3103f6052c3a78fb92105001e03d80790106145c0fc86f702be11dc74c81fb07fe01d400380f680f701ec28480ec80f7028403c807b0a2e175c4be8e9880f70b2c00b845f03f60ffc3ac87bf0f6e1d943f3883300f601f41b6837111ea184c2238545074e1bd411c848705b22052050c0a10196028416580790cea039c3ac87b7106623d437a80d281cf0b2c03c86750a2e366401b83a1132a38b2050c017014200dc47387bf01ce0d0c347821103e2055c2e481cb127a064c0cc40e7806e239c3df851705961d6409740a189b619d44c885c902ad025e04b84b68097170c330804b01420c42066c1fb07fe0f8430983a302dd02de02481f9010501b602e8049083a175c66480e71cea0024066806d057202dc1be410f808a080465740398bae3a62017c02f00720172085c0791c49025e0068135012d041e264816a811f003422f808f008639aa082c837025503e607c819681ff1f8c1b680eb871e1d02073c4e91d31038e28183410ff23cac231886d0fe6208c41986f50776185434086850da61b3c11981ff05461aa418782de80df11fc03740d382f2004204ecded0bae01646f1409587fe39f2005c01f0016027404a8048813b007c005805d008a005c02c809d1cf5025600f800b00ba011433981110ff60cdc08d8e7a810703fc033c0670106039c719408381c600540338023012a01740628ccb133e0ee43a880830b6e100c400409583e6019e73b8e95012a38cc01080d300ce00f400840d381a6332c0ef8e59020d034e06980eb0091025674a818301a60124082810b021e025400840478042011a069c11f01a5043e1f980170fce1fec3a4838b0655042e7418067002219bc08d80ba820f041400840958cde0252033ce83001a019a082c45f06c6050c1ca806681ff00340714007823a001a058c10b0161039623880e48063005c11d402b805604c2017c031005d03de03f804481e7005c1f240679d06019c74a40eb80260ea401687490e7e1efc3f48f8f1d3603ac20d82b10d6d03ae01680130e7e0ea41cb891f1d290316062815281cf009426280e3823e3a0a069c0591d05032e2ed804881430794050833f0281030e107804e8177016402440a7801a048a035ce75000201ac02440879cea01ae2eb80591cd5000673a80011ced014e1f480531cfa01ac1f98e6a80d71b141778473154607c473d84770155014e0358e7f087a01ac73f80a51cf6014c3df8f6b1519014e3fd880d0f62014c735406b8a120b2c314886f0ff620341ea83e907e239ac62b80531cf5012e19e834d044e050201ac2f114a613dc35c82bb1465001673d804b00de39e41af85fd139a170c73d804b00de39e42fe835f0b82005c3398e830cc2001471381f50156378c035813d01e603fc043851303721ddc15f810504a500163308011000a17f40308d33006a19fc16381df010d001674185fd000a01ac05d812d1bc501be08780ac809711fc73f80cb1c4e07d402587a51e1210f40f6404b802e11dc23f8e7f0196389c0fa804b06c6140418c825b037217e435c8661020e0e8c35f806f079e006c05380e31cf204fc1af80c301e902b61f980171d0602b407387f31e220dc423b812708fe034a073c0091bc6161c069c62d1cf502b67418e7d04f23a02053c3f303ea029c3db87f303da0f541a082bf09ea318474140a783ea00543d088450559023e048800d1c4d019e02c84090091016e0538cc8801319cc4c680790a820b6c841804f00120a142388e6a8013150416d9083009e034c02483f30a820b6c841804f1e4a0044069804910ee096c2fd805b0b86002202dc04f0146389428081f50f521e943b287fb1e1201ec1e9855f015a106c044821100ce34c2004c04f0146034c024887704b619cc16d808f09ea1bbc00486f3027e016c04881f520e2044202dc47f00b6217a047c04f01460f543f987a10a02013c048808f1c49002616d813b00123d5a068c0790091031e1ca80108173008c2ea82710231) (ReplayFast.packedGroup 5 0x24408781390241003e2eb8009013200ec00183cb05ce016a006c0630013000401180c300120fb400f800302b600240118979001a002400183ed010204f404e842d0b2e02c4008802300ba01941638137004a020c28382cb04e202cc0cd800f1989009621686010e46148432a80e91fd500261c0800100060d6c2e38031000601240068503003e00947138cbf001e09c44348e8103e213646ca80091306014c08040098006007c71380b100222fdc5f9800d0012011c05c8e7d08ee038a012c00d0006175c6648003001e00b41c88048803f07d400a8003003e012400180590b8e008c1ad80ef00ba0b1c01287ed13050096000868f0061007e001801f1992175c1c08cbe803f0f4400a85c7030600340118003004a175c019805d004e007c0fe812102a6002600183e907ee2a0c5568e7d001200d2019c00107a207d40c1800302ca048401987a70f7a12141cd80d904b60afc4088066806700042e3800306b63cac353847715060fa408080319eae019a012c3d1002a060c006800300460d6c012805d07023a0401681251fae0482012c3d1002a171c0c1800d0046000c1b1807f004e02bc0fe8121003e3a04036841d04221c242af401f80460312006c0030702001e0aa800180f200cc000801f000e0124248800c800f00cc006801f000207dc300829d0022001c04186f708ee130a003c435003e00040c180a303ee1bd40038092801b10d401b400780021eac3a7818b097a07b2000c00101360112000c079000e009428b801f000238b421a80431ce1001e00f8001009201c40348527059a001a000c4350a2e0094104801f014607ec006810b036200c41e883f707aa104c06484f50022186400081210a82035c04181092185000600f8509000100c600f800d010e0122006c1fb004a007c018808f01a202dc0388069013e13d400682cb0ac2015c008400d803e00346f080311bc500964e18024800f007c28b800d1cfa39c40038de8804b00e42ea80250692125c01cc01f007201241ef851700e2144420c845508a6146c0fc843100d218041d94039803e145c00680391cfa3314738802d01e500e601b801f014a004433a801f001a00c40fd80fd020a02b201bc01f014d00ce00f8517001a00e473e401f8cea2604019845b003e086c4c0828700660a3433a856d00a900ce4c0828d12fa041c01f8157003e2d341118041009a00dc4fa8032809b19d404b4041807e007c5a68981051a25f40d9403f8cea03e44c0828d050e09ac49a40378b46166c29980be8067064405440318062001c01b8483007e16740198758807f07ec1ff80170f7e1edc3b2883315d201f447a86130ee2)))) (q (q (ReplayFast.packedGroup 4 0xc00281cf00b2012428281171e7232f401383bf06ba01ca003c00300f200140e78059009214144e284a308fa0fdc0728e70800b01e40008003001a00240038049001e0054713800503ea01bc0568e7d002210f44b54015804200f40378010801f002402480070006003400780290042172401e80db0027004406a8082801f00240248003001a003c1c7839310c9003e2eb800f1992006c001800d001201240fa8076801f000c00680190012012401683a9091500260018009001b0384091400980f20d7c30089cd0012001c008867d0026003c1618007001a003e030802a801b000423f8b1d000a0252004c079003625e400489c30089002600080090bae3a4c00480150006175c1af8e750c0227340634009800200540fa801b12f20d7c0018e6b1cf6109c6f180050c0202544e6837302a20044017850708fe04340338ff312e2081a001c00106b6000c0048099001e00342e389070bee0f2c1d58e7b17e62fdc1f482e708ee126c0fa80111eae020c1b580ab1cfa378c0718049027a0372006c00f00120264001800d1c4e1bf4022400f8012018c0048003001e01141fa801e801f000c0048099001e07d41d5849d07960b9c2e382090bae008c1ad8f571d320044041870f0dea296c1c4838d14e20cd453e401f80020264024803b06b6) (ReplayFast.packedGroup 3 0xe0008007002e008401e801104e20014001887721060afc06f8e8f10ae37a2001c08300020f440018413000e0fcc00b8021007a09c4002801d011617245ee80f1033e04544da856303e20bec3ca907f04a612840f6865f0a960562003c001000a0d7400181cf00f2016402480071bc239d40048021003a09c401e85c900a22f7407d8cbd0506067c0088083070e02f40a784d91b26011c7388413136a24da004c00300f2001402c8049039e0d7471281f5001219cc337800d01ca017c025400d800200441c38083009239c4104841307ee1bd42b48a62801338942f28e7100d6140c1968b7b18b1001e03c800700ba)) (q (ReplayFast.packedGroup 2 0x2ec00080030122001c002811b0002000c0488007001201741f9800b01060014337801100be012c661808d1d1d002600080091bce00141ae800d840205ea004c00100060244003800503ea016402483f30202019c339811a8007001405d802104e2001c1f980030b9e067c0f882a50fe6022c1e9810302f9) (q (ReplayFast.packedGroup 1 0x1c0018005001e003408d8044801b001c004800b0092003c1f98003000a0d7408d89c50946219c0068dce801f19cc3378012801701640024009800a) (ReplayFast.packedGroup 0 0x2000c20b804e800701e400580490012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33292 : (runProg 6 (evenMask 217) (s33292,get4 s33292 0) p33292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h119 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1134,Z5236,Z1134,Z1134⟩,⟨Z1951,Z6422,Z1951,Z1951⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7456,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z305,Z3880,Z305,Z305⟩,⟨Z1360,Z5499,Z1360,Z1360⟩,⟨Z2150,Z6732,Z2150,Z2150⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7603 u123 123),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4780,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1559 96),Z5852,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,Z7058,Z2311,Z2311⟩,⟨Z3181,(R Z7848 u123 123),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5067,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1761,(R Z6161 u123 123),Z1761,Z1761⟩,⟨(R u112 Z2436 112),Z7306,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3757,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u119 Z1192 119),Z5278,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2002 u55 55),Z6550,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2773,Z7487,Z2773,Z2773⟩⟩,⟨⟨Z342,Z4224,Z342,Z342⟩,⟨(R u32 Z1425 32),Z5624,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2183,Z6780,Z2183,Z2183⟩,⟨Z2997,(R Z7632 u123 123),Z2997,Z2997⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4817,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z5934,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2335,Z7085,Z2335,Z2335⟩,(R Z3236 u55 55)⟩,⟨⟨Z936,Z5100,Z936,Z936⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6288 u123 123),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),Z7354,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3488⟩⟩,⟨⟨⟨Z152,Z3828,Z152,Z152⟩,⟨(R u96 Z1238 96),Z5310,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6584,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2817 119),Z7530,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R Z403 u70 70),Z4508,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u21 Z1474 21),Z5718,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2230,Z6810,Z2230,Z2230⟩,⟨(R u116 Z3093 116),Z7762,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u6 Z679 6),Z4903,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u96 Z1646 96),Z5998,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),Z7128,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3321⟩,⟨⟨(R Z1014 u52 52),Z5145,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1854 116),Z6338,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7382,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3525⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3862,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5475,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2084,Z6628,Z2084,Z2084⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7559 u123 123),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4751,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1520 32),Z5788,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),(R Z6854 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3143,Z7795,Z3143,Z3143⟩⟩,⟨⟨Z761,Z5022,Z761,Z761⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6116,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2403 48),Z7153,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3372⟩,⟨⟨(R u116 Z1034 116),Z5189,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1918,Z6384,Z1918,Z1918⟩,⟨(R u116 Z2667 116),Z7413,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3701,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z5256,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1958,Z6437,Z1958,Z1958⟩,⟨Z2749,Z7461,Z2749,Z2749⟩⟩,⟨⟨Z310,Z3885,Z310,Z310⟩,⟨(R u89 Z1389 89),Z5506,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2162 u10 10),Z6739,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2978,Z7609,Z2978,Z2978⟩⟩,⟨⟨Z590,Z4799,Z590,Z590⟩,⟨(R u32 Z1573 32),Z5864,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,Z7065,Z2315,Z2315⟩,Z3190⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5071,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u51 Z1771 51),Z6234,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2458 48),Z7312,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,Z5288,Z1201,Z1201⟩,⟨(R u119 Z2015 119),(R Z6562 u123 123),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2777,Z7493,Z2777,Z2777⟩⟩,⟨⟨(R Z351 u67 67),Z4248,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),Z5662,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,Z6788,Z2193,Z2193⟩,⟨(R u51 Z3007 51),(R Z7739 u123 123),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z646,Z4854,Z646,Z646⟩,⟨(R u96 Z1606 96),Z5960,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,Z7090,Z2340,Z2340⟩,Z3264⟩,⟨⟨(R u51 Z946 51),Z5107,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1822,Z6300,Z1822,Z1822⟩,⟨(R u112 Z2481 112),Z7363,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3495⟩⟩,⟨⟨⟨Z161,Z3832,Z161,Z161⟩,⟨(R u96 Z1245 96),Z5362,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z6594 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2828 119),Z7536,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u74 Z497 74),Z4596,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u21 Z1481 21),Z5733,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2238 u123 123),(R Z6816 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3109,Z7771,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z704 74),Z4912,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1650 96),Z6010,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),(R Z7135 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3325⟩,⟨⟨Z1018,Z5152,Z1018,Z1018⟩,⟨Z1859,(R Z6343 u123 123),Z1859,Z1859⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7395 u123 123),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1337 89),Z5479,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6646 u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2879 116),(R Z7566 u123 123),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z518,Z4758,Z518,Z518⟩,⟨(R u32 Z1531 32),Z5807,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),Z6860,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3152,(R Z7801 u123 123),Z3152,Z3152⟩⟩,⟨⟨Z771,Z5050,Z771,Z771⟩,⟨(R (R Z1733 u33 33) u50 50),Z6132,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z7164,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3384⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5203,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1924,(R Z6396 u123 123),Z1924,Z1924⟩,⟨(R u116 Z2673 116),Z7418,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,Z5261,Z1148,Z1148⟩,⟨(R Z1972 u70 70),(R Z6444 u123 123),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7469,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z321 u5 5),Z4124,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u89 Z1400 89),Z5540,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2168,(R Z6746 u123 123),Z2168,Z2168⟩,⟨Z2988,Z7615,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z595 74),Z4804,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1577 32),Z5868,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2326,Z7069,Z2326,Z2326⟩,Z3206⟩,⟨⟨Z922,Z5083,Z922,Z922⟩,⟨(R u51 Z1782 51),Z6258,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2466 48),Z7319,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1215 32),Z5298,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2019 119),Z6570,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2781,(R Z7499 u123 123),Z2781,Z2781⟩⟩,⟨⟨(R u6 Z356 6),Z4352,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u96 Z1446 96),Z5693,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2204,Z6796,Z2204,Z2204⟩,⟨(R u51 Z3017 51),(R Z7746 u123 123),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z654,Z4868,Z654,Z654⟩,⟨(R u32 Z1632 32),Z5974,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2344,Z7097,Z2344,Z2344⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5133,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1844 u52 52),Z6315,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2485 112),Z7369,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3512⟩⟩,⟨⟨⟨Z180,Z3849,Z180,Z180⟩,⟨(R u89 Z1293 89),Z5422,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2067 112),Z6602,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7543,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R u74 Z501 74),Z4720,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 Z1499 89),Z5745,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2247 48),Z6841,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7777,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z735,Z4929,Z735,Z735⟩,⟨(R u96 Z1654 96),(R Z6024 u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),Z7140,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3331⟩,⟨⟨Z1023,Z5164,Z1023,Z1023⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,⟨(R u113 Z2556 113),Z7401,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3872,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5486,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2133 u73 73),Z6680,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2936 113),Z7592,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4765,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1535 32),Z5813,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),(R Z6867 u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3157,Z7811,Z3157,Z3157⟩⟩,⟨⟨Z777,Z5058,Z777,Z777⟩,⟨(R (R Z1737 u33 33) u50 50),Z6141,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z7171,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3394⟩,⟨⟨Z1095,Z5214,Z1095,Z1095⟩,⟨Z1930,Z6412,Z1930,Z1930⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7444,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1173 u55 55),Z5266,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1976 u70 70),Z6538,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2768,Z7480,Z2768,Z2768⟩⟩,⟨⟨Z329,Z4172,Z329,Z329⟩,⟨(R u32 Z1418 32),Z5597,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2172 74),Z6770,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2993,(R Z7625 u123 123),Z2993,Z2993⟩⟩,⟨⟨Z621,Z4808,Z621,Z621⟩,⟨(R u32 Z1582 32),Z5883,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2331,Z7077,Z2331,Z2331⟩,Z3211⟩,⟨⟨(R Z931 u81 81),Z5093,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1796,Z6274,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z7327,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1221 32),Z5306,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2023 119),Z6575,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2785,Z7524,Z2785,Z2785⟩⟩,⟨⟨Z378,Z4444,Z378,Z378⟩,⟨(R u96 Z1456 96),Z5704,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,Z6803,Z2217,Z2217⟩,⟨Z3075,(R Z7752 u123 123),Z3075,Z3075⟩⟩,⟨⟨(R Z667 u73 73),Z4875,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),Z5990,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,Z7102,Z2348,Z2348⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z989,Z5140,Z989,Z989⟩,⟨Z1848,Z6322,Z1848,Z1848⟩,⟨(R u113 Z2509 113),(R Z7375 u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3519⟩⟩,⟨⟨⟨Z186,Z3855,Z186,Z186⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5464,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2074 112),Z6620,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7549,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R u74 Z505 74),Z4737,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1508,Z5750,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z6848,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3133,Z7788,Z3133,Z3133⟩⟩,⟨⟨Z740,Z4957,Z740,Z740⟩,⟨(R u96 Z1658 96),Z6108,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),Z7145,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3339⟩,⟨⟨(R u116 Z1028 116),Z5183,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1899,Z6368,Z1899,Z1899⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7406,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3618⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z3876,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1348,Z5494,Z1348,Z1348⟩,⟨Z2138,(R Z6704 u123 123),Z2138,Z2138⟩,⟨Z2958,Z7597,Z2958,Z2958⟩⟩,⟨⟨Z557,Z4775,Z557,Z557⟩,⟨(R u96 Z1549 96),Z5834,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2302,Z6877,Z2302,Z2302⟩,⟨Z3175,(R Z7825 u123 123),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5063,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1756,Z6150,Z1756,Z1756⟩,⟨(R u112 Z2432 112),Z7298,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3424⟩,⟨⟨(R u21 Z1104 21),Z5227,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u6 Z1937 6),Z6416,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7451 u123 123),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3688,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1139,Z5242,Z1139,Z1139⟩,⟨Z1953,Z6424,Z1953,Z1953⟩,⟨(R u113 Z2724 113),Z7458,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z306,Z3881,Z306,Z306⟩,⟨Z1380,Z5501,Z1380,Z1380⟩,⟨Z2153,Z6734,Z2153,Z2153⟩,⟨(R (R Z2970 u50 50) u57 57),Z7604,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4782,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1560 96),Z5859,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z7059,Z2312,Z2312⟩,⟨Z3182,(R Z7852 u123 123),Z3182,Z3182⟩⟩,⟨⟨Z883,Z5068,Z883,Z883⟩,⟨Z1762,(R Z6162 u123 123),Z1762,Z1762⟩,⟨(R u112 Z2437 112),Z7307,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3758,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u119 Z1193 119),Z5279,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2007,Z6552,Z2007,Z2007⟩,⟨Z2774,(R Z7488 u123 123),Z2774,Z2774⟩⟩,⟨⟨(R Z347 u67 67),Z4232,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),Z5649,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6783,Z2189,Z2189⟩,⟨Z2998,Z7733,Z2998,Z2998⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4834,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R Z5946 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2336,Z7086,Z2336,Z2336⟩,(R u119 Z3251 119)⟩,⟨⟨Z941,Z5101,Z941,Z941⟩,⟨Z1818,Z6290,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z7355,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3489⟩⟩,⟨⟨⟨Z158,Z3829,Z158,Z158⟩,⟨(R u96 Z1241 96),Z5312,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6591,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2821 119),Z7531,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z404,Z4512,Z404,Z404⟩,⟨(R u21 Z1475 21),Z5720,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2233,Z6811,Z2233,Z2233⟩,⟨(R Z3101 u123 123),(R Z7766 u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u6 Z680 6),Z4904,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u96 Z1647 96),Z6000,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),Z7129,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3322⟩,⟨⟨(R Z1015 u52 52),Z5146,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1856 116),Z6340,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7389,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3536⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3863,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1333 u10 10),Z5476,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6634,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2870 119),Z7560,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4753,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1521 32),Z5797,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),Z6855,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3144,(R Z7796 u123 123),Z3144,Z3144⟩⟩,⟨⟨Z762,Z5023,Z762,Z762⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u48 Z2404 48),Z7155,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3375⟩,⟨⟨(R u116 Z1035 116),Z5192,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1920,Z6390,Z1920,Z1920⟩,⟨(R u116 Z2670 116),Z7414,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3703,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5258,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1962,Z6439,Z1962,Z1962⟩,⟨Z2750,Z7463,Z2750,Z2750⟩⟩,⟨⟨Z317,Z3886,Z317,Z317⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨Z2164,Z6740,Z2164,Z2164⟩,⟨Z2979,(R Z7610 u123 123),Z2979,Z2979⟩⟩,⟨⟨(R Z591 u10 10),Z4801,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1574 32),Z5865,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2317,(R Z7066 u123 123),Z2317,Z2317⟩,Z3191⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5072,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1772,Z6238,Z1772,Z1772⟩,⟨(R u48 Z2461 48),Z7313,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1206 32),Z5289,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,(R Z6564 u123 123),Z2016,Z2016⟩,⟨Z2778,Z7494,Z2778,Z2778⟩⟩,⟨⟨(R Z352 u67 67),Z4300,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1440 96),Z5671,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2200,(R Z6791 u123 123),Z2200,Z2200⟩,⟨(R u51 Z3008 51),Z7740,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z648,Z4857,Z648,Z648⟩,⟨(R u96 Z1607 96),Z5966,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,Z7092,Z2341,Z2341⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u51 Z955 51),Z5110,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1831,Z6310,Z1831,Z1831⟩,⟨(R u112 Z2482 112),Z7365,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3496⟩⟩,⟨⟨⟨Z164,Z3842,Z164,Z164⟩,⟨(R u96 Z1247 96),Z5368,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6596 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2833 119),(R Z7537 u123 123),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 Z498 74),Z4600,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u21 Z1486 21),Z5738,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2239 u123 123),Z6817,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3115,Z7773,Z3115,Z3115⟩⟩,⟨⟨(R u74 Z716 74),Z4915,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1651 96),Z6012,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),Z7136,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3326⟩,⟨⟨(R u116 Z1019 116),Z5157,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1860 116),Z6346,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2553 113),Z7396,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3869,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1338 89),Z5480,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2110,(R Z6648 u123 123),Z2110,Z2110⟩,⟨(R u113 Z2924 113),Z7588,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z519,Z4760,Z519,Z519⟩,⟨(R u32 Z1532 32),Z5809,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),(R Z6861 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3153,Z7802,Z3153,Z3153⟩⟩,⟨⟨Z773,Z5053,Z773,Z773⟩,⟨(R Z1734 u33 33),Z6134,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2410 48),(R Z7165 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3385⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5208,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1925,Z6398,Z1925,Z1925⟩,⟨(R u116 Z2674 116),Z7420,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1151 21),Z5263,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1973 u70 70),Z6448,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7471,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z322 u5 5),Z4140,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1403,Z5541,Z1403,Z1403⟩,⟨(R u74 Z2169 74),Z6765,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2989,(R Z7616 u123 123),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z605 74),Z4805,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1578 32),Z5870,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,Z7072,Z2327,Z2327⟩,Z3207⟩,⟨⟨Z923,Z5088,Z923,Z923⟩,⟨(R u51 Z1784 51),Z6262,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2468 48),Z7322,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1216 32),Z5303,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2020 119),Z6572,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2782,Z7500,Z2782,Z2782⟩⟩,⟨⟨(R u6 Z357 6),Z4388,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u96 Z1450 96),Z5697,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2205,Z6797,Z2205,Z2205⟩,⟨(R Z3022 u57 57),Z7747,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z659,Z4869,Z659,Z659⟩,⟨(R u32 Z1633 32),Z5976,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2345,Z7098,Z2345,Z2345⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5137,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1845,Z6316,Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z7370,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3514⟩⟩,⟨⟨⟨Z183,Z3852,Z183,Z183⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5453,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z6604,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7544 u123 123),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R u74 Z502 74),Z4732,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1502,Z5746,Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z6843,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7779,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z736,Z4932,Z736,Z736⟩,⟨(R u96 Z1655 96),Z6026,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),Z7142,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩,⟨⟨(R u116 Z1024 116),Z5167,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6362,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2557 113),Z7402,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3873,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u89 Z1342 89),Z5487,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2134 u73 73),(R Z6684 u123 123),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7594,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z544,Z4767,Z544,Z544⟩,⟨(R u96 Z1546 96),Z5814,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z6868,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,(R Z7815 u123 123),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5059,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z6142,Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R Z7172 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3395⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),Z5215,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u6 Z1931 6),Z6413,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7445,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3733,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1180,Z5267,Z1180,Z1180⟩,⟨Z1977,Z6540,Z1977,Z1977⟩,⟨Z2769,(R Z7481 u123 123),Z2769,Z2769⟩⟩,⟨⟨Z330,Z4176,Z330,Z330⟩,⟨(R u32 Z1419 32),Z5603,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2177 74),Z6771,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2994,Z7626,Z2994,Z2994⟩⟩,⟨⟨Z622,Z4811,Z622,Z622⟩,⟨(R u96 Z1599 96),Z5895,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2332,Z7079,Z2332,Z2332⟩,Z3223⟩,⟨⟨(R Z932 u81 81),Z5094,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1812 u115 115),Z6282,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2474 112),Z7329,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u96 Z1229 96),Z5307,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z6576,Z2025,Z2025⟩,⟨Z2786,Z7526,Z2786,Z2786⟩⟩,⟨⟨Z385,Z4456,Z385,Z385⟩,⟨(R u96 Z1457 96),Z5706,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2219,(R Z6804 u123 123),Z2219,Z2219⟩,⟨(R Z3077 u52 52),Z7753,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z669 u73 73),Z4896,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1643 96),Z5992,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),Z7104,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3317⟩,⟨⟨Z992,Z5141,Z992,Z992⟩,⟨(R u116 Z1850 116),Z6324,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2515 113),Z7376,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3521⟩⟩,⟨⟨⟨Z187,Z3859,Z187,Z187⟩,⟨Z1307,Z5471,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R Z6621 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2864 u55 55),(R Z7550 u123 123),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4742,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1511 89),Z5751,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2259 48),Z6849,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3134,(R Z7789 u123 123),Z3134,Z3134⟩⟩,⟨⟨Z747,Z5001,Z747,Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6110,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2389 112),Z7147,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3341⟩,⟨⟨Z1029,Z5184,Z1029,Z1029⟩,⟨Z1901,Z6370,Z1901,Z1901⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7408,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3619⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z3877,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u74 Z1349 74),Z5495,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2139,Z6708,Z2139,Z2139⟩,⟨Z2959,Z7598,Z2959,Z2959⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4776,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z5837,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,(R Z6881 u123 123),Z2305,Z2305⟩,⟨Z3176,Z7826,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5064,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1758,Z6152,Z1758,Z1758⟩,⟨(R u112 Z2433 112),Z7302,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3427⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z5230,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u6 Z1940 6),Z6418,(R u6 Z1940 6),(R u6 Z1940 6)⟩,⟨(R u113 Z2712 113),Z7452,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5247,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1955,Z6430,Z1955,Z1955⟩,⟨Z2734,(R Z7459 u123 123),Z2734,Z2734⟩⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,⟨(R Z1381 u25 25),Z5504,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2158 u10 10),Z6735,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7605,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4784,Z565,Z565⟩,⟨(R u96 Z1561 96),Z5860,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z7060,Z2313,Z2313⟩,Z3184⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5069,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1763,(R Z6164 u123 123),Z1763,Z1763⟩,⟨(R u48 Z2456 48),Z7310,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u119 Z1194 119),Z5280,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2009 119),Z6558,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2775,Z7491,Z2775,Z2775⟩⟩,⟨⟨(R Z348 u67 67),Z4236,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),Z5652,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2191,Z6784,Z2191,Z2191⟩,⟨(R u51 Z3004 51),Z7734,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4848,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z5951,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,Z7087,Z2338,Z2338⟩,(R u119 Z3252 119)⟩,⟨⟨Z942,Z5104,Z942,Z942⟩,⟨Z1819,Z6294,Z1819,Z1819⟩,⟨(R u112 Z2479 112),(R Z7360 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3491⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,⟨(R u96 Z1242 96),Z5318,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6592,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2822 119),Z7532,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z405 u70 70),Z4536,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1476,Z5724,Z1476,Z1476⟩,⟨(R Z2236 u123 123),Z6813,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3105,(R Z7768 u123 123),Z3105,Z3105⟩⟩,⟨⟨(R Z694 u10 10),Z4906,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1648 96),Z6002,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),Z7130,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3323⟩,⟨⟨Z1016,Z5147,Z1016,Z1016⟩,⟨Z1857,(R Z6341 u123 123),Z1857,Z1857⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7390 u123 123),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3563⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3864,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u89 Z1335 89),Z5477,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6636,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7564 u123 123),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z512,Z4754,Z512,Z512⟩,⟨(R u32 Z1522 32),Z5799,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z6856,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3145,Z7798,Z3145,Z3145⟩⟩,⟨⟨Z765,Z5042,Z765,Z765⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨(R u48 Z2405 48),(R Z7156 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3378⟩,⟨⟨Z1036,Z5193,Z1036,Z1036⟩,⟨Z1922,Z6392,Z1922,Z1922⟩,⟨(R u116 Z2671 116),Z7415,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨Z35,Z3704,Z35,Z35⟩,⟨(R (R Z1146 u70 70) u85 85),Z5259,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1967,Z6440,Z1967,Z1967⟩,⟨Z2754,Z7465,Z2754,Z2754⟩⟩,⟨⟨Z318,Z3984,Z318,Z318⟩,⟨(R u89 Z1397 89),Z5508,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2166 74),Z6741,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2984,Z7611,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z593 74),Z4802,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1575 32),Z5866,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,Z7067,Z2318,Z2318⟩,Z3193⟩,⟨⟨Z920,Z5073,Z920,Z920⟩,⟨(R u51 Z1773 51),Z6242,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2462 48),Z7315,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1209 32),Z5290,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2017 119),Z6566,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2779,Z7496,Z2779,Z2779⟩⟩,⟨⟨Z353,Z4320,Z353,Z353⟩,⟨(R u96 Z1444 96),Z5679,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2202,Z6792,Z2202,Z2202⟩,⟨Z3009,Z7741,Z3009,Z3009⟩⟩,⟨⟨Z652,Z4858,Z652,Z652⟩,⟨(R u32 Z1628 32),Z5968,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2342,(R Z7093 u123 123),Z2342,Z2342⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z957 u17 17),Z5122,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1839 u52 52),Z6313,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2483 112),Z7367,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3500⟩⟩,⟨⟨⟨Z165,Z3847,Z165,Z165⟩,⟨(R u89 Z1281 89),Z5414,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2061 112),Z6598,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7538,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R u74 Z499 74),Z4676,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1489 u25 25),Z5743,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R Z2240 u123 123),Z6839,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3121,(R Z7774 u123 123),Z3121,Z3121⟩⟩,⟨⟨(R Z721 u70 70),Z4916,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1652 96),Z6020,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),Z7137,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3327⟩,⟨⟨Z1021,Z5158,Z1021,Z1021⟩,⟨(R u116 Z1863 116),Z6348,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2554 113),(R Z7397 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3870,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5481,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2130,Z6650,Z2130,Z2130⟩,⟨(R u113 Z2927 113),Z7589,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,Z4762,Z522,Z522⟩,⟨(R u32 Z1533 32),Z5810,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),Z6862,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3155,Z7809,Z3155,Z3155⟩⟩,⟨⟨Z774,Z5056,Z774,Z774⟩,⟨(R (R Z1735 u33 33) u50 50),Z6138,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z7166,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3388⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5211,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u6 Z1928 6),Z6400,(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7421 u123 123),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3712,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u21 Z1160 21),Z5264,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1974 u70 70),Z6534,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7472 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z323 u5 5),Z4144,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1411 u123 123),Z5557,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2170,Z6766,Z2170,Z2170⟩,⟨Z2990,Z7617,Z2990,Z2990⟩⟩,⟨⟨Z616,Z4806,Z616,Z616⟩,⟨(R u32 Z1580 32),Z5871,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2328,Z7073,Z2328,Z2328⟩,Z3208⟩,⟨⟨Z927,Z5091,Z927,Z927⟩,⟨(R u51 Z1785 51),Z6264,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2471 48),Z7323,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1218 32),Z5304,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z6573,Z2021,Z2021⟩,⟨Z2783,Z7522,Z2783,Z2783⟩⟩,⟨⟨(R u6 Z365 6),Z4408,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u96 Z1451 96),Z5699,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,Z6798,Z2209,Z2209⟩,⟨Z3055,Z7749,Z3055,Z3055⟩⟩,⟨⟨(R Z665 u73 73),Z4870,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1636 32),Z5978,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2346,Z7099,Z2346,Z2346⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5138,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1846,Z6318,Z1846,Z1846⟩,⟨(R u113 Z2507 113),Z7372,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3515⟩⟩,⟨⟨⟨Z184,Z3853,Z184,Z184⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5455,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),Z6610,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7545,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R u74 Z503 74),Z4733,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u89 Z1504 89),Z5748,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2253 48),(R Z6846 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7780 u123 123),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z737,Z4933,Z737,Z737⟩,⟨(R u96 Z1656 96),Z6028,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),(R Z7143 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩,⟨⟨(R u116 Z1025 116),Z5173,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6364,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2558 113),Z7403,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3874,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5488,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2135 u73 73),Z6686,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7595 u123 123),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z545,Z4769,Z545,Z545⟩,⟨(R u96 Z1547 96),Z5815,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,Z6875,Z2295,Z2295⟩,⟨Z3163,Z7816,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5060,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,Z6143,Z1753,Z1753⟩,⟨(R u112 Z2430 112),Z7293,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3397⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z5217,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u6 Z1933 6),Z6414,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7446,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 Z1181 119),Z5272,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1990,Z6542,Z1990,Z1990⟩,⟨Z2770,Z7482,Z2770,Z2770⟩⟩,⟨⟨Z336,Z4200,Z336,Z336⟩,⟨(R u32 Z1420 32),Z5607,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2180 74),Z6772,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2995,(R Z7630 u123 123),Z2995,Z2995⟩⟩,⟨⟨Z628,Z4812,Z628,Z628⟩,⟨(R u96 Z1600 96),Z5902,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2333,(R Z7080 u123 123),Z2333,Z2333⟩,Z3234⟩,⟨⟨(R Z933 u81 81),Z5096,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6284,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),Z7331,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3462⟩⟩,⟨⟨⟨Z146,Z3826,Z146,Z146⟩,⟨(R u96 Z1232 96),Z5308,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z6581,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2815 119),Z7528,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z400 u70 70),Z4464,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u96 Z1458 96),Z5707,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2224,Z6808,Z2224,Z2224⟩,⟨(R Z3078 u52 52),Z7760,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z670 u73 73),Z4897,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1644 96),Z5994,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),(R Z7105 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3318⟩,⟨⟨Z1001,Z5143,Z1001,Z1001⟩,⟨Z1851,Z6330,Z1851,Z1851⟩,⟨(R u113 Z2516 113),Z7378,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3522⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3860,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1322,Z5473,Z1322,Z1322⟩,⟨Z2079,(R Z6622 u123 123),Z2079,Z2079⟩,⟨(R (R Z2865 u52 52) u55 55),Z7551,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4745,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R Z1516 u85 85),Z5752,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2260 48),Z6851,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3135,Z7790,Z3135,Z3135⟩⟩,⟨⟨Z748,Z5007,Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6112,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2390 112),Z7149,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3352⟩,⟨⟨(R u116 Z1030 116),Z5185,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1906,Z6372,Z1906,Z1906⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R Z7409 u123 123),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,Z3620⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3878,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u74 Z1350 74),Z5497,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2141,(R Z6710 u123 123),Z2141,Z2141⟩,⟨Z2962,Z7600,Z2962,Z2962⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4778,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1557 96),Z5841,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2306,Z7054,Z2306,Z2306⟩,⟨Z3179,(R Z7830 u123 123),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5065,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1759,Z6158,Z1759,Z1759⟩,⟨(R u112 Z2434 112),Z7304,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3430⟩,⟨⟨(R u6 Z1114 6),Z5231,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u6 Z1942 6),Z6420,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u113 Z2713 113),Z7453,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3699,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1143 u85 85),Z5253,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1956,Z6432,Z1956,Z1956⟩,⟨Z2748,Z7460,Z2748,Z2748⟩⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,⟨(R u89 Z1388 89),Z5505,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2159 u10 10),Z6738,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2973,Z7607,Z2973,Z2973⟩⟩,⟨⟨(R Z588 u10 10),Z4785,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1570,Z5862,Z1570,Z1570⟩,⟨Z2314,Z7063,Z2314,Z2314⟩,Z3189⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5070,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1765,Z6166,Z1765,Z1765⟩,⟨(R u48 Z2457 48),Z7311,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u85 85),Z5287,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2010,Z6560,Z2010,Z2010⟩,⟨Z2776,Z7492,Z2776,Z2776⟩⟩,⟨⟨(R Z349 u67 67),Z4240,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),Z5658,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2192,Z6785,Z2192,Z2192⟩,⟨Z3005,Z7736,Z3005,Z3005⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4850,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z5958,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2339,Z7088,Z2339,Z2339⟩,(R Z3260 u123 123)⟩,⟨⟨(R u51 Z943 51),Z5106,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1820,Z6298,Z1820,Z1820⟩,⟨(R u112 Z2480 112),Z7362,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3493⟩⟩,⟨⟨⟨Z160,Z3831,Z160,Z160⟩,⟨(R u96 Z1244 96),Z5322,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R Z6593 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2823 119),Z7534,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u74 Z496 74),Z4548,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u21 Z1480 21),Z5727,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2237,Z6815,Z2237,Z2237⟩,⟨Z3108,Z7769,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z703 74),Z4910,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1649 96),Z6004,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z7132,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3324⟩,⟨⟨Z1017,Z5148,Z1017,Z1017⟩,⟨(R u116 Z1858 116),(R Z6342 u123 123),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7391,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3866,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5478,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6644,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7565,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z517,Z4757,Z517,Z517⟩,⟨(R u32 Z1523 32),Z5801,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z6858,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3147,Z7800,Z3147,Z3147⟩⟩,⟨⟨Z768,Z5049,Z768,Z768⟩,⟨Z1727,Z6130,Z1727,Z1727⟩,⟨(R u48 Z2408 48),Z7157,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3380⟩,⟨⟨(R u21 Z1044 21),Z5197,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1923,(R Z6394 u123 123),Z1923,Z1923⟩,⟨(R u116 Z2672 116),Z7416,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3706,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1147 u70 70),Z5260,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1971,(R Z6442 u123 123),Z1971,Z1971⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7466 u123 123),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z320,Z4044,Z320,Z320⟩,⟨(R u89 Z1398 89),Z5537,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2167,Z6743,Z2167,Z2167⟩,⟨Z2985,Z7613,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z594 74),Z4803,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1576 32),Z5867,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2319,Z7068,Z2319,Z2319⟩,Z3205⟩,⟨⟨Z921,Z5077,Z921,Z921⟩,⟨(R u51 Z1775 51),Z6254,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2465 48),(R Z7318 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1210 32),Z5293,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z6568,Z2018,Z2018⟩,⟨Z2780,Z7498,Z2780,Z2780⟩⟩,⟨⟨(R u6 Z354 6),Z4336,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u96 Z1445 96),Z5692,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,Z6793,Z2203,Z2203⟩,⟨(R u51 Z3016 51),Z7743,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z653,Z4859,Z653,Z653⟩,⟨(R u32 Z1629 32),Z5970,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2343,Z7094,Z2343,Z2343⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z967,Z5127,Z967,Z967⟩,⟨(R Z1843 u52 52),Z6314,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2484 112),(R Z7368 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3510⟩⟩,⟨⟨⟨Z179,Z3848,Z179,Z179⟩,⟨(R u89 Z1284 89),Z5417,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2065 112),Z6600,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7539,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R u74 Z500 74),Z4716,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u89 Z1498 89),Z5744,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2241 u123 123),Z6840,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7775,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4926,Z724,Z724⟩,⟨(R u96 Z1653 96),(R Z6022 u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),Z7138,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3328⟩,⟨⟨(R u116 Z1022 116),Z5160,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1866,Z6350,Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z7398,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3871,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u89 Z1340 89),Z5484,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2131 u73 73),Z6652,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7590,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z534 u9 9),Z4763,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1534 32),Z5812,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),Z6864,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3156,(R Z7810 u123 123),Z3156,Z3156⟩⟩,⟨⟨Z775,Z5057,Z775,Z775⟩,⟨(R (R Z1736 u33 33) u50 50),Z6140,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2427,(R Z7170 u123 123),Z2427,Z2427⟩,Z3393⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5213,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1929,Z6410,Z1929,Z1929⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7422,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3715,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 Z1162 21),Z5265,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1975 u70 70),Z6536,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2764,Z7473,Z2764,Z2764⟩⟩,⟨⟨(R Z326 u5 5),Z4148,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1414 32),Z5586,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2171 74),Z6769,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2991,Z7624,Z2991,Z2991⟩⟩,⟨⟨Z618,Z4807,Z618,Z618⟩,⟨(R u32 Z1581 32),Z5872,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2329,Z7074,Z2329,Z2329⟩,Z3210⟩,⟨⟨(R Z930 u81 81),Z5092,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1787 u33 33),Z6266,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2472 112),Z7324,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1219 32),Z5305,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2022 119),Z6574,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2784,Z7523,Z2784,Z2784⟩⟩,⟨⟨(R u6 Z366 6),Z4440,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u96 Z1452 96),Z5701,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2214,Z6799,Z2214,Z2214⟩,⟨Z3056,Z7751,Z3056,Z3056⟩⟩,⟨⟨(R Z666 u73 73),Z4874,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1640 32),Z5980,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2347,Z7100,Z2347,Z2347⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5139,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1847 116),Z6320,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2508 113),Z7374,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5459,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),Z6612,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,Z7547,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z504 74),Z4736,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 Z1505 89),Z5749,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2254 48),Z6847,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3132,Z7781,Z3132,Z3132⟩⟩,⟨⟨Z739,Z4935,Z739,Z739⟩,⟨(R u96 Z1657 96),Z6106,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),Z7144,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3337⟩,⟨⟨Z1027,Z5178,Z1027,Z1027⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6366,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7404,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3617⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3875,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u74 Z1347 74),Z5490,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2136,Z6688,Z2136,Z2136⟩,⟨Z2946,Z7596,Z2946,Z2946⟩⟩,⟨⟨Z548,Z4773,Z548,Z548⟩,⟨(R u96 Z1548 96),Z5816,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2300,(R Z6876 u123 123),Z2300,Z2300⟩,⟨Z3166,(R Z7817 u123 123),Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5062,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1755,Z6144,Z1755,Z1755⟩,⟨(R u112 Z2431 112),Z7297,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3399⟩,⟨⟨(R u21 Z1102 21),Z5224,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u6 Z1934 6),Z6415,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u116 Z2680 116),Z7448,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 Z1184 119),Z5277,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1999,Z6544,Z1999,Z1999⟩,⟨Z2771,(R Z7486 u123 123),Z2771,Z2771⟩⟩,⟨⟨Z341,Z4212,Z341,Z341⟩,⟨(R u32 Z1424 32),Z5613,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2182 74),Z6779,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2996,Z7631,Z2996,Z2996⟩⟩,⟨⟨Z634,Z4816,Z634,Z634⟩,⟨(R u96 Z1601 96),Z5915,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2334,Z7082,Z2334,Z2334⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z934 u81 81),Z5097,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6286 u123 123),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),Z7353,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3465⟩⟩,⟨⟨⟨Z148,Z3827,Z148,Z148⟩,⟨(R u96 Z1235 96),Z5309,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z6582,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2816 119),(R Z7529 u123 123),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R Z401 u70 70),Z4500,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1466,Z5712,Z1466,Z1466⟩,⟨Z2226,Z6809,Z2226,Z2226⟩,⟨(R u116 Z3092 116),(R Z7761 u123 123),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z671,Z4900,Z671,Z671⟩,⟨(R u96 Z1645 96),Z5996,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),Z7106,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3319⟩,⟨⟨Z1003,Z5144,Z1003,Z1003⟩,⟨(R u116 Z1852 116),Z6332,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2518 113),(R Z7381 u123 123),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3524⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3861,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1325,Z5474,Z1325,Z1325⟩,⟨Z2083,(R Z6624 u123 123),Z2083,Z2083⟩,⟨(R Z2866 u52 52),Z7558,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4746,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1519,Z5785,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z6853,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3138,(R Z7794 u123 123),Z3138,Z3138⟩⟩,⟨⟨Z749,Z5010,Z749,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2402 48),(R Z7150 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3359⟩,⟨⟨(R u116 Z1031 116),Z5186,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1912,Z6374,Z1912,Z1912⟩,⟨(R u116 Z2666 116),Z7410,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3632⟩⟩,⟨⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u74 Z1353 74),Z5498,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2144,(R Z6712 u123 123),Z2144,Z2144⟩,⟨Z2965,Z7602,Z2965,Z2965⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4779,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),Z5849,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2308,Z7055,Z2308,Z2308⟩,⟨Z3180,(R Z7832 u123 123),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5066,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1760,Z6160,Z1760,Z1760⟩,⟨(R u112 Z2435 112),(R Z7305 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3432⟩,⟨⟨(R u6 Z1115 6),Z5233,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u6 Z1943 6),Z6421,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7454,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33292 ok33292)
