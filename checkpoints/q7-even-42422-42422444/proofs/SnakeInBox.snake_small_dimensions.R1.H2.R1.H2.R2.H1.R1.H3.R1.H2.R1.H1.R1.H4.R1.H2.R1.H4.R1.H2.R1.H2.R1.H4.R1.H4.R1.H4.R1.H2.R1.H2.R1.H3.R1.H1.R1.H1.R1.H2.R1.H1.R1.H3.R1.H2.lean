import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s23116 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 9371864822732938641460) (lf 1597579) (lf 1597579)) (node (lf 137451705696443) (lf 141303217799278) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853197) (lf 1071984268756762728) (lf 14832853197) (lf 14832853197)) (lf 3162383)) (node (node (lf 79724190736521) (lf 9298140910026889052236) (lf 79724190736521) (lf 79724190736521)) (node (lf 1459212463857270853) (lf 882790198755753996) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 128108474212521) (lf 3539291)) (node (node (lf 15302230184) (lf 141296639754252) (lf 15302230184) (lf 15302230184)) (node (lf 8634058124478159274122) (lf 1098993767329726478) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8255365235) (lf 7600761199080276983824)) (node (node (lf 1071961176731410574) (lf 141298384584742) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785989) (lf 130857453863016) (lf 121510330785989) (lf 121510330785989)) (lf 114248065300118170422165562) (lf 9150512894450206359592))) (node (node (node (lf 10403029131) (lf 7527172404258653405242) (lf 10403029131) (lf 10403029131)) (node (lf 12685058221) (lf 76974940848136) (lf 12685058221) (lf 12685058221)) (lf 17114587355) (lf 3440925)) (node (node (lf 14362787998) (lf 9372026969911710318676) (lf 14362787998) (lf 14362787998)) (node (lf 179226167279687) (lf 945864782794768396) (lf 179226167279687) (lf 179226167279687)) (lf 8255266891) (lf 3228009)) (node (node (lf 57727112241161) (lf 17248141326) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989720716) (lf 16375824500) (lf 990906280989720716) (lf 990906280989720716)) (lf 136905641205973) (lf 9298239956233342550032)) (node (node (lf 16174686377) (lf 14094180394) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631495) (lf 1071964473789366340) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792889672658288700) (lf 9371765739143089799212))) (node (node (node (lf 112710479126669) (lf 9371927876426256826426) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819325103) (lf 137448081276936) (lf 12819325103) (lf 12819325103)) (lf 1810641) (lf 3326259)) (node (node (lf 981886983818403978) (lf 141300800765985) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 57729796874249) (lf 111060204470286) (lf 57729796874249) (lf 57729796874249)) (lf 1957999) (lf 3162487)) (node (node (lf 8560118009301034123400) (lf 1157555955648282638) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609439662223) (lf 1720362) (lf 122609439662223) (lf 122609439662223)) (lf 139654621749462) (lf 9297996768450533867548)) (node (node (lf 7986421815) (lf 1044942876494856260) (lf 7986421815) (lf 7986421815)) (node (lf 16711885015) (lf 8560181054193896308774) (lf 16711885015) (lf 16711885015)) (lf 140204578889967) (lf 9298086849239174463532))) (node (node (node (lf 113809185431691) (lf 9298140907827865796680) (lf 113809185431691) (lf 113809185431691)) (node (lf 1548465) (lf 78074720927756) (lf 1548465) (lf 1548465)) (lf 15638241477) (lf 3227975)) (node (node (lf 105014032031887) (lf 909815644542287880) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560262142083443769480) (lf 909805195020812302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1144046262788145326) (lf 3359103)) (node (node (lf 61026184060943) (lf 17248878696) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448465) (lf 127556637229126) (lf 14027448465) (lf 14027448465)) (lf 9445854497302812360888) (lf 9298239963929923944478)) (node (node (lf 12416639129) (lf 1157559257941311558) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356763) (lf 9002902928456405270596) (lf 138003676356763) (lf 138003676356763)) (lf 3219847) (lf 9371846805035894243374)))) (node (node (node (node (lf 40133852274697) (lf 9150666023434607001652) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548349) (lf 1157555961688080488) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 1108019662845558900) (lf 16980353237) (lf 16980353237)) (lf 3408145)) (node (node (lf 114908697043081) (lf 9298276018015710412876) (lf 114908697043081) (lf 114908697043081)) (node (lf 117111747322053) (lf 7305658327697637818380) (lf 117111747322053) (lf 117111747322053)) (lf 1117024664621449384) (lf 3473761)) (node (node (lf 30239724216359) (lf 1157533965281181708) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 9003056021156922195982) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867123) (lf 6420241635954756255760)) (node (node (lf 3288703017) (lf 141301338390566) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406084) (lf 135256305746036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 138004481663163) (lf 9298140890235679752232))) (node (node (node (lf 13624369291) (lf 9371846811632964010042) (lf 13624369291) (lf 13624369291)) (node (lf 16980091053) (lf 9002650693891923230728) (lf 16980091053) (lf 16980091053)) (lf 14967038111) (lf 3522847)) (node (node (lf 10330573028833030774792) (lf 9298276023513268551766) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 113263121064130) (lf 1044950571666964492) (lf 113263121064130) (lf 113263121064130)) (lf 16040943819) (lf 3244397)) (node (node (lf 11879653543) (lf 88520215838734) (lf 11879653543) (lf 11879653543)) (node (lf 52232104534087) (lf 107763280150566) (lf 52232104534087) (lf 52232104534087)) (lf 1117027413064843444) (lf 7527172385566955733016)) (node (node (lf 483381) (lf 141303216980010) (lf 483381) (lf 483381)) (node (lf 14430134471) (lf 1098987171065266246) (lf 14430134471) (lf 14430134471)) (lf 1153060609204125884) (lf 7527172396562072010796))) (node (node (node (lf 918820095555379338) (lf 9298276008120105762874) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 17114325175) (lf 1071931485487185928) (lf 17114325175) (lf 17114325175)) (lf 2105561) (lf 3375425)) (node (node (lf 10478164998020239958028) (lf 141303753916449) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114912455614661) (lf 134149948997646) (lf 114912455614661) (lf 114912455614661)) (lf 62129856700463) (lf 3449251)) (node (node (lf 1342130966965354539) (lf 1157562552718147598) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8781650092566125297806) (lf 16509747242) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2039929) (lf 8855419025868775440412)) (node (node (lf 12416639143) (lf 1157560357318737988) (lf 12416639143) (lf 12416639143)) (node (lf 14564368537) (lf 1098993768940339238) (lf 14564368537) (lf 14564368537)) (lf 9445881521099733975230) (lf 9150666019036560490540))) (node (node (node (lf 113811198697611) (lf 9372026963314640552008) (lf 113811198697611) (lf 113811198697611)) (node (lf 1515681) (lf 945833996468731916) (lf 1515681) (lf 1515681)) (lf 1876165) (lf 3539273)) (node (node (lf 270365) (lf 1157552656710696968) (lf 270365) (lf 270365)) (node (lf 12175328519692063703115) (lf 8781532962685419290638) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 7584211025) (lf 900827139535339566)) (node (node (lf 61027123585067) (lf 17249026170) (lf 61027123585067) (lf 61027123585067)) (node (lf 16174948553) (lf 137452242026566) (lf 16174948553) (lf 16174948553)) (lf 2056315) (lf 9297996775047603634216)) (node (node (lf 16711622837) (lf 141301338685514) (lf 16711622837) (lf 16711622837)) (node (lf 138003407790235) (lf 1071972173189333060) (lf 138003407790235) (lf 138003407790235)) (lf 3416479) (lf 8855364992568851546158)))) (node (node (node (node (lf 110511187435657) (lf 8043618185729653817398) (lf 110511187435657) (lf 110511187435657)) (node (lf 8389107765) (lf 1099009158747635745) (lf 8389107765) (lf 8389107765)) (lf 8523604059) (lf 3522833)) (node (node (lf 7674638256168252833928) (lf 8855401038958056620110) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1026932878649893058) (lf 909804095509184524) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1925227) (lf 3162467)) (node (node (lf 161631833538599) (lf 115459526590476) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912724082885) (lf 11141333030) (lf 114912724082885) (lf 114912724082885)) (lf 68727597867093) (lf 7379481334988652527632)) (node (node (lf 7583703057) (lf 1098969576328445985) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 891803996019802150) (lf 1761367) (lf 1761367)) (lf 1135045110511911098) (lf 9298275998224501112872))) (node (node (node (lf 42333143965709) (lf 9298077849736501100602) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341883) (lf 107761266884616) (lf 8523341883) (lf 8523341883)) (lf 761937) (lf 3506473)) (node (node (lf 120409073885339) (lf 9298276025712291807322) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933166964805) (lf 1126015364959780876) (lf 48933166964805) (lf 48933166964805)) (lf 8389533773) (lf 3309935)) (node (node (lf 128104984289447) (lf 891801246435426318) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028197556239) (lf 127554489745446) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511255) (lf 9372080980121890029592)) (node (node (lf 1378164162030911540) (lf 891820489163980868) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 9076798002144061571270) (lf 137453047595130) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69827243663455) (lf 9371846803936382615596))) (node (node (node (lf 1171471) (lf 9150503904843137646664) (lf 1171471) (lf 1171471)) (node (lf 516153) (lf 945864782526332936) (lf 516153) (lf 516153)) (lf 9445732885817342951584) (lf 3547567)) (node (node (lf 990895282853224602) (lf 10805641224) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 128106595147913) (lf 115459056844814) (lf 128106595147913) (lf 128106595147913)) (lf 13503521126143666798638) (lf 3219847)) (node (node (lf 4094009387) (lf 1318954) (lf 4094009387) (lf 4094009387)) (node (lf 5436448841) (lf 14094467140) (lf 5436448841) (lf 5436448841)) (lf 66528440295481) (lf 9372080982320913285148)) (node (node (lf 1107989974287311014) (lf 115462009045025) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 891820483057057834) (lf 1794139) (lf 1794139)) (lf 1056895) (lf 9372080991117006307372))) (node (node (node (lf 927837190414786698) (lf 8855365009061525962828) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 2105505) (lf 9395585036) (lf 2105505) (lf 2105505)) (lf 62129453998121) (lf 3293515)) (node (node (lf 1319069) (lf 1157560353292206088) (lf 1319069) (lf 1319069)) (node (lf 129206509478091) (lf 8560181040999756775438) (lf 129206509478091) (lf 129206509478091)) (lf 132507192074417) (lf 1144026468625399884)) (node (node (lf 131403519221927) (lf 141300398768196) (lf 131403519221927) (lf 131403519221927)) (node (lf 981902380739748034) (lf 134153975529546) (lf 981902380739748034) (lf 981902380739748034)) (lf 68727732068443) (lf 8043681228427855724584)) (node (node (lf 1531963) (lf 1157559258209747018) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1071972173323550790) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567) (lf 9150666020136072118318)))) (node (node (node (node (lf 109961364504713) (lf 9298140897932261146678) (lf 109961364504713) (lf 109961364504713)) (node (lf 12685107381) (lf 1157560360539963508) (lf 12685107381) (lf 12685107381)) (lf 8523604047) (lf 3490073)) (node (node (lf 14429905055) (lf 9298276019115222040654) (lf 14429905055) (lf 14429905055)) (node (lf 47834058006599) (lf 945863683283124236) (lf 47834058006599) (lf 47834058006599)) (lf 876587) (lf 3309923)) (node (node (lf 12215189671) (lf 1157559254048997388) (lf 12215189671) (lf 12215189671)) (node (lf 121509793800333) (lf 13557252170) (lf 121509793800333) (lf 121509793800333)) (lf 13724936103172250681428) (lf 7600959357463881646096)) (node (node (lf 16174686383) (lf 141300398063658) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 1098969578879221798) (lf 119311441748167) (lf 119311441748167)) (lf 8389615709) (lf 7600842279266732589100))) (node (node (node (lf 95117487743115) (lf 8855401027962940342330) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228243487) (lf 127552476479496) (lf 4228243487) (lf 4228243487)) (lf 1827033) (lf 3244331)) (node (node (lf 120409073868939) (lf 9372081028500401651824) (lf 120409073868939) (lf 120409073868939)) (node (lf 57729259986953) (lf 91268994875406) (lf 57729259986953) (lf 57729259986953)) (lf 1639378441600843852) (lf 3506545)) (node (node (lf 15637815465) (lf 115458251431950) (lf 15637815465) (lf 15637815465)) (node (lf 114912858267791) (lf 137450094542886) (lf 114912858267791) (lf 114912858267791)) (lf 13798732086666477846614) (lf 7379472334386467536924)) (node (node (lf 16443220149) (lf 115461875572804) (lf 16443220149) (lf 16443220149)) (node (lf 8120901705) (lf 945863685027954726) (lf 8120901705) (lf 8120901705)) (lf 115457138711704186634747998) (lf 9150503889449974857772))) (node (node (node (lf 43433863667727) (lf 9150512912042392404040) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564849) (lf 1071972169162801160) (lf 1564849) (lf 1564849)) (lf 1876163) (lf 3293509)) (node (node (lf 1288081174635479071) (lf 882794046778015752) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 119310502109321) (lf 945847190742679566) (lf 119310502109321) (lf 119310502109321)) (lf 140203773255855) (lf 3391869)) (node (node (lf 103365905588364) (lf 13557309514) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965201) (lf 135253084520516) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445145505848) (lf 7600959365160463040542)) (node (node (lf 8120639529) (lf 1044943976006484038) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 134154512400426) (lf 138003542139091) (lf 138003542139091)) (lf 2105599) (lf 8855274920576303972398))) (node (node (node (lf 9346855575561) (lf 8855401037858544992332) (lf 9346855575561) (lf 9346855575561)) (node (lf 1663171) (lf 14094008332) (lf 1663171) (lf 1663171)) (lf 1621357445551554600) (lf 3539287)) (node (node (lf 15369347241) (lf 10805673996) (lf 15369347241) (lf 15369347241)) (node (lf 120410416439435) (lf 9224263827654508593166) (lf 120410416439435) (lf 120410416439435)) (lf 1153054011328954544) (lf 1144052856904466556)) (node (node (lf 131403384938639) (lf 141302814687336) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 15973630062) (lf 1744981) (lf 1744981)) (lf 69827243696187) (lf 9150503887250951602216)) (node (node (lf 8254873643) (lf 141302815146088) (lf 8254873643) (lf 8254873643)) (node (lf 8389369941) (lf 9076897071433748742214) (lf 8389369941) (lf 8389369941)) (lf 3293449) (lf 9372080992216517935150))))) (node (node (node (node (node (lf 1589386) (lf 8855364995867386429492) (lf 1589386) (lf 1589386)) (node (lf 1126004373065261210) (lf 141303620452468) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353243) (lf 1099005866521034856) (lf 16980353243) (lf 16980353243)) (lf 3211535)) (node (node (lf 97316511015053) (lf 9150666036628746534988) (lf 97316511015053) (lf 97316511015053)) (node (lf 178125984563269) (lf 115459056828428) (lf 178125984563269) (lf 178125984563269)) (lf 132506789159081) (lf 3318163)) (node (node (lf 15302295720) (lf 882794047046451212) (lf 15302295720) (lf 15302295720)) (node (lf 1679437) (lf 1108000966584483854) (lf 1679437) (lf 1679437)) (lf 974963) (lf 6346391609265000529936)) (node (node (lf 8781505959783715618958) (lf 1157532867514368038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470319301) (lf 135255500439656) (lf 134704470319301) (lf 134704470319301)) (lf 114248139087094465260372026) (lf 9298086847040151207976))) (node (node (node (lf 13624254603) (lf 8043681238323460374586) (lf 13624254603) (lf 13624254603)) (node (lf 12685058205) (lf 78074452492296) (lf 12685058205) (lf 12685058205)) (lf 14967070879) (lf 3490077)) (node (node (lf 1253401) (lf 9298276022413756923988) (lf 1253401) (lf 1253401)) (node (lf 179226167328839) (lf 8560181039900245147660) (lf 179226167328839) (lf 179226167328839)) (lf 8255266859) (lf 3342697)) (node (node (lf 57728185999369) (lf 141297580097550) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 16510042230) (lf 1695823) (lf 1695823)) (lf 1135043461982748884) (lf 9372026932528314974224)) (node (node (lf 16174686353) (lf 17248698410) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068499) (lf 1098986071553638468) (lf 135804653068499) (lf 135804653068499)) (lf 139105067245789) (lf 7527109346167288709164))) (node (node (node (lf 112711552868493) (lf 9150666026733141884986) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325087) (lf 945847190340026376) (lf 12819325087) (lf 12819325087)) (lf 2105565) (lf 3391797)) (node (node (lf 981886983952621706) (lf 141302814277665) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 99135164195684672269221896) (lf 14094024718) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 69826572574827) (lf 3211639)) (node (node (lf 32438747504683) (lf 1157559254183215118) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 15570108458) (lf 131405532684431) (lf 131405532684431)) (lf 139654621749430) (lf 9150485866255372320796)) (node (node (lf 65424767508519) (lf 1157552660737228868) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384921) (lf 9002902911963730853926) (lf 14564384921) (lf 14564384921)) (lf 140204578889919) (lf 9371873825534146887724))) (node (node (node (lf 96217938927759) (lf 9371927884122838220872) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548449) (lf 6124958620587021942796) (lf 1548449) (lf 1548449)) (lf 1908965) (lf 3293511)) (node (node (lf 12819095695) (lf 1157536164036034568) (lf 12819095695) (lf 12819095695)) (node (lf 8560262142083443753096) (lf 7305793436785970806798) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1144045712696787118) (lf 3383707)) (node (node (lf 34637770743847) (lf 17248927854) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432137) (lf 130855172161606) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812229816) (lf 9372026940224896368670)) (node (node (lf 16711622839) (lf 1157560357452955718) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855819) (lf 9076689904751377694788) (lf 138003407855819) (lf 138003407855819)) (lf 3252619) (lf 8043699246124900122670)))) (node (node (node (node (lf 1188989886728896521) (lf 9298239976024551850036) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4094124085) (lf 1157559260223012968) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 1126035160866701430) (lf 1826911) (lf 1826911)) (lf 3440913)) (node (node (lf 6493974569610265067656) (lf 9372062994310682837068) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 125907840344261) (lf 945847190608461836) (lf 125907840344261) (lf 125907840344261)) (lf 1080992018976014504) (lf 3490145)) (node (node (lf 1324087980348211239) (lf 909815644810723340) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 6241755211) (lf 9003083042754686468110) (lf 6241755211) (lf 6241755211)) (lf 66528306159701) (lf 7379472327789397770256)) (node (node (lf 3288702993) (lf 1157552658723962918) (lf 3288702993) (lf 3288702993)) (node (lf 990910679573217476) (lf 137455329034356) (lf 990910679573217476) (lf 990910679573217476)) (lf 1144052860663447770) (lf 9371927866530652176424))) (node (node (node (lf 909811796654784651) (lf 8043699252721969889338) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16980091037) (lf 9224011622776840503304) (lf 16980091037) (lf 16980091037)) (lf 17114587343) (lf 3211559)) (node (node (lf 14563877001) (lf 9150666044325327929434) (lf 14563877001) (lf 14563877001)) (node (lf 117661167575234) (lf 1071972169431236620) (lf 117661167575234) (lf 117661167575234)) (lf 16846250187) (lf 3211631)) (node (node (lf 12416524455) (lf 141296773971982) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556295) (lf 108862791794726) (lf 61028197556295) (lf 61028197556295)) (lf 1135041811574325428) (lf 9371864807339775852568)) (node (node (lf 483383) (lf 141303619682346) (lf 483383) (lf 483383)) (node (lf 16577650899) (lf 127557442945128) (lf 16577650899) (lf 16577650899)) (lf 2089087) (lf 8855337969871575646252))) (node (node (node (lf 918828891648401546) (lf 9372062984415078187066) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226783) (lf 1098953083654062088) (lf 12819226783) (lf 12819226783)) (lf 1777825) (lf 3408193)) (node (node (lf 103914386186381) (lf 141304022384673) (lf 103914386186381) (lf 103914386186381)) (node (lf 119310502125765) (lf 135249460641806) (lf 119310502125765) (lf 119310502125765)) (lf 69826438094895) (lf 3473785)) (node (node (lf 1342130966965370923) (lf 1319066) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8781650092566125265038) (lf 16778215466) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528440393833) (lf 9150666010240467468316)) (node (node (lf 12819292327) (lf 1157562556342026308) (lf 12819292327) (lf 12819292327)) (node (lf 16711885001) (lf 8781695105466144456742) (lf 16711885001) (lf 16711885001)) (lf 9445881521099197104318) (lf 9298239971626505338924))) (node (node (node (lf 113811198828687) (lf 9298276015816687157320) (lf 113811198828687) (lf 113811198828687)) (node (lf 2105529) (lf 8559928838321111941132) (lf 2105529) (lf 2105529)) (lf 1908841) (lf 3162443)) (node (node (lf 270361) (lf 1071945231127920648) (lf 270361) (lf 270361)) (node (lf 1486246156383649867) (lf 9002893891570336563214) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 7584161873) (lf 1144021519950659638)) (node (node (lf 61026049810447) (lf 91270270894118) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399313) (lf 14094516298) (lf 14027399313) (lf 14027399313)) (lf 69827377979507) (lf 9371783751342576058408)) (node (node (lf 12416524441) (lf 1044946175029739594) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675210) (lf 1098993770953605188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3449251) (lf 9150512897748741242926)))) (node (node (node (node (lf 110512261177481) (lf 9297996782744185028662) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094009373) (lf 1157559260625666158) (lf 4094009373) (lf 4094009373)) (lf 6376054863) (lf 3408153)) (node (node (lf 12282224793) (lf 9150666037728258162766) (lf 12282224793) (lf 12282224793)) (node (lf 1026937276696404162) (lf 115458116501516) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 909419) (lf 3195235)) (node (node (lf 100617059377319) (lf 141301338177548) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849541) (lf 1261610) (lf 121509793849541) (lf 121509793849541)) (lf 68727597867061) (lf 7527055287578597376016)) (node (node (lf 11879702701) (lf 1157559255793827878) (lf 11879702701) (lf 11879702701)) (node (lf 65426915254343) (lf 115459862249510) (lf 65426915254343) (lf 65426915254343)) (lf 1144052309766652090) (lf 9372062974519473537064))) (node (node (node (lf 42334217707533) (lf 8855364999165921312826) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228309039) (lf 108860778528776) (lf 4228309039) (lf 4228309039)) (lf 729169) (lf 3522857)) (node (node (lf 102815008776331) (lf 9372063002007264231514) (lf 102815008776331) (lf 102815008776331)) (node (lf 57729259987013) (lf 8781695091172493295628) (lf 57729259987013) (lf 57729259987013)) (lf 8389533741) (lf 3342703)) (node (node (lf 101716168335497) (lf 1157533965415399438) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197523471) (lf 130853024677926) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511223) (lf 6346391615862070296604)) (node (node (lf 1482805) (lf 1157533969039278148) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 1071984264998666344) (lf 8120901719) (lf 8120901719)) (lf 69827243663423) (lf 7600977387255553949740))) (node (node (node (lf 25840603766799) (lf 9298077857433082495048) (lf 25840603766799) (lf 25840603766799)) (node (lf 96718788214909369626001440) (lf 9002902895471056437256) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 942187) (lf 3178821)) (node (node (lf 8117414157133615939724) (lf 17248092168) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128107132035269) (lf 1044919785475604494) (lf 128107132035269) (lf 128107132035269)) (lf 13503584176538449985582) (lf 3244411)) (node (node (lf 3020251149) (lf 2105386) (lf 3020251149) (lf 3020251149)) (node (lf 7583965261) (lf 127556503011396) (lf 7583965261) (lf 7583965261)) (lf 66528306077785) (lf 6862963501421172195358)) (node (node (lf 3825655833) (lf 115462009790534) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978123) (lf 1071964470836232234) (lf 67626206978123) (lf 67626206978123)) (lf 1056893) (lf 7600869301964008489006))) (node (node (node (lf 927837191354318991) (lf 9150512914241415659596) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9445588753034933305504) (lf 107761535320076) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 66527500509225) (lf 3342667)) (node (node (lf 1319065) (lf 1157562552315494408) (lf 1319065) (lf 1319065)) (node (lf 113813212455051) (lf 8781541969884674048014) (lf 113813212455051) (lf 113813212455051)) (lf 132507191877809) (lf 1080983770423492698)) (node (node (lf 131403519221903) (lf 141300801421386) (lf 131403519221903) (lf 131403519221903)) (node (lf 117661972979906) (lf 135253487173706) (lf 117661972979906) (lf 117661972979906)) (lf 68727732068411) (lf 9298059825442386935848)) (node (node (lf 4094124075) (lf 1157560357721391178) (lf 4094124075) (lf 4094124075)) (node (lf 6241869909) (lf 1098993771087822918) (lf 6241869909) (lf 6241869909)) (lf 3383707) (lf 9298239972726016966702)))) (node (node (node (node (lf 109962438246537) (lf 9298239977124063477814) (lf 109962438246537) (lf 109962438246537)) (node (lf 12685107373) (lf 1157562559563251828) (lf 12685107373) (lf 12685107373)) (lf 8523603999) (lf 3522841)) (node (node (lf 12215107736) (lf 9372062995410194464846) (lf 12215107736) (lf 12215107736)) (node (lf 1468220762757857351) (lf 8560172032700990390284) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 8255299691) (lf 3342691)) (node (node (lf 12215238823) (lf 1157560353560641548) (lf 12215238823) (lf 12215238823)) (node (lf 990906280989769924) (lf 1720474) (lf 990906280989769924) (lf 990906280989769924)) (lf 13724936103172250681396) (lf 9150485859658302554128)) (node (node (lf 11879686313) (lf 108862456250410) (lf 11879686313) (lf 11879686313)) (node (lf 14564384979) (lf 137449289236522) (lf 14564384979) (lf 14564384979)) (lf 8389615677) (lf 8855220876281263800364))) (node (node (node (lf 112709673787531) (lf 8855419042361449857082) (lf 112709673787531) (lf 112709673787531)) (node (lf 8523341871) (lf 130851011411976) (lf 8523341871) (lf 8523341871)) (lf 1827025) (lf 3309867)) (node (node (lf 837756402579759242) (lf 9372081032898448162936) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 44535120437257) (lf 9529802766) (lf 44535120437257) (lf 44535120437257)) (lf 1639378441600843820) (lf 3539313)) (node (node (lf 12416524425) (lf 1044923633766301710) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967695) (lf 13153894442) (lf 131405666967695) (lf 131405666967695)) (lf 13798732086666477846582) (lf 9371720694350722990108)) (node (node (lf 134153036562613) (lf 115461875310660) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 8560172046994641551398) (lf 8120901657) (lf 8120901657)) (lf 115457138711704186634616894) (lf 9298077842039919706156))) (node (node (node (lf 1215997190170869775) (lf 9371873840927309676616) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1564833) (lf 1098993766927073288) (lf 1564833) (lf 1564833)) (lf 1925315) (lf 3342661)) (node (node (lf 10551960982613844549646) (lf 1157532865501102088) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128106595131529) (lf 8560036925811680657422) (lf 128106595131529) (lf 128106595131529)) (lf 1144046262788374734) (lf 3416479)) (node (node (lf 1433647) (lf 17248632906) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 137452107808836) (lf 14027448525) (lf 14027448525)) (lf 113643749955257345633878072) (lf 9298077834343338311710)) (node (node (lf 8120639513) (lf 1157552660871446598) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139083) (lf 137453047332906) (lf 138003542139083) (lf 138003542139083)) (lf 2105597) (lf 9371783754641110941742))) (node (node (node (lf 82209907429036952849072140) (lf 9298122895628379537484) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1728707) (lf 127552744914956) (lf 1728707) (lf 1728707)) (lf 1621361843598065704) (lf 3359067)) (node (node (lf 15369412777) (lf 17248124940) (lf 15369412777) (lf 15369412777)) (node (lf 8634058124478226456770) (lf 9002920913168100835342) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 7986913395) (lf 5829873768000938803216)) (node (node (lf 131404458745999) (lf 141303217340526) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531274456747122756) (lf 16376283252) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 69827243499579) (lf 9298077839840896450600)) (node (node (lf 138001394393243) (lf 130855977467937) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369933) (lf 1098993771356258378) (lf 8389369933) (lf 8389369933)) (lf 3326217) (lf 7527172400960118521908))))) (node (node (node (node (node (lf 1122313) (lf 9298086853637220974644) (lf 1122313) (lf 1122313)) (node (lf 137451571470490) (lf 141303754670198) (lf 137451571470490) (lf 137451571470490)) (node (lf 14832853149) (lf 1099009165055918190) (lf 14832853149) (lf 14832853149)) (lf 3244303)) (node (node (lf 114908697059469) (lf 9298239989218691383372) (lf 114908697059469) (lf 114908697059469)) (node (lf 178126521434181) (lf 1044919785341386764) (lf 178126521434181) (lf 178126521434181)) (lf 136904835670185) (lf 3375457)) (node (node (lf 15302295724) (lf 1157532865769537548) (lf 15302295724) (lf 15302295724)) (node (lf 5436448843) (lf 1126015365093998606) (lf 5436448843) (lf 5436448843)) (lf 1007731) (lf 7379409277394614468624)) (node (node (lf 3288719401) (lf 1157533967026012198) (lf 3288719401) (lf 3288719401)) (node (lf 134704738771141) (lf 137454523727976) (lf 134704738771141) (lf 134704738771141)) (lf 139105067163835) (lf 8855419032465845207080))) (node (node (node (lf 10403045515) (lf 8855337977568157040698) (lf 10403045515) (lf 10403045515)) (node (lf 16980091061) (lf 945833996200296456) (lf 16980091061) (lf 16980091061)) (lf 14967038159) (lf 3359007)) (node (node (lf 1261056277933719577) (lf 9372081013107238862932) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 118211393167559) (lf 9002902897670079692812) (lf 118211393167559) (lf 118211393167559)) (lf 7181262891) (lf 3178861)) (node (node (lf 89464347826477860678582280) (lf 747686058359308302) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535523139655) (lf 16778477690) (lf 44535523139655) (lf 44535523139655)) (lf 1135043461982748852) (lf 9372080975723843518480)) (node (node (lf 3959873589) (lf 127554154201130) (lf 3959873589) (lf 3959873589)) (node (lf 14967038163) (lf 115462009733190) (lf 14967038163) (lf 14967038163)) (lf 139105067245757) (lf 8043618180232095678508))) (node (node (node (lf 112711552966797) (lf 9298239979323086733370) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292335) (lf 882780298319052808) (lf 12819292335) (lf 12819292335)) (lf 1810593) (lf 3424565)) (node (node (lf 1279055281669775372) (lf 141303216980001) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 99135754527527676485877768) (lf 127552879132686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826572574799) (lf 3252619)) (node (node (lf 10994736881380318609451) (lf 1107974028549603342) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8781650092566125297862) (lf 15972810794) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136356019486902) (lf 9371864809538799108124)) (node (node (lf 7986405415) (lf 1157555959272161348) (lf 7986405415) (lf 7986405415)) (node (lf 14564368585) (lf 1044950573411794982) (lf 14564368585) (lf 14564368585)) (lf 140204578824415) (lf 8855419034664868462636))) (node (node (node (lf 113810124972175) (lf 9150666034429723279432) (lf 113810124972175) (lf 113810124972175)) (node (lf 2105533) (lf 7231763265011608305676) (lf 2105533) (lf 2105533)) (lf 16443547845) (lf 3342663)) (node (node (lf 8191210140627843104910) (lf 141301338144776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663051) (lf 945863683417341966) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 3506559)) (node (node (lf 25841409253391) (lf 17248977012) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948557) (lf 134153707094086) (lf 16174948557) (lf 16174948557)) (lf 9445854497302006923448) (lf 9372080983420424912926)) (node (node (lf 12416622761) (lf 1157562556476244038) (lf 12416622761) (lf 12416622761)) (node (lf 120410684874907) (lf 9224263857341322543172) (lf 120410684874907) (lf 120410684874907)) (lf 3318163) (lf 8855355985369596788782)))) (node (node (node (node (lf 1188989886728962057) (lf 9372026952319524274228) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4094124077) (lf 1157560359734657128) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 9224480056511715786868) (lf 6376087639) (lf 6376087639)) (lf 3457297)) (node (node (lf 7674638256168252850316) (lf 9372081008709192351820) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 125908377215173) (lf 8560036924712169029644) (lf 125908377215173) (lf 125908377215173)) (lf 1117020815994978472) (lf 3514795)) (node (node (lf 161631296618535) (lf 1157536164304470028) (lf 161631296618535) (lf 161631296618535)) (node (lf 5167996941) (lf 9224470993237368012814) (lf 5167996941) (lf 5167996941)) (lf 66528306159669) (lf 7527046280379342618640)) (node (node (lf 3288670225) (lf 1071947978161569825) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269854716114) (lf 137455463252086) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1144052860663447738) (lf 9298239969427482083368))) (node (node (node (lf 1155085) (lf 8855355991966666555450) (lf 1155085) (lf 1155085)) (node (lf 4228341815) (lf 10335879176) (lf 4228341815) (lf 4228341815)) (lf 14966972575) (lf 3309863)) (node (node (lf 972878685320454280) (lf 9298239996915272777818) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 117661570228418) (lf 1098993767195508748) (lf 117661570228418) (lf 117661570228418)) (lf 137454927306954) (lf 3244399)) (node (node (lf 11342766217) (lf 882794047180668942) (lf 11342766217) (lf 11342766217)) (node (lf 43435743043599) (lf 111061815083046) (lf 43435743043599) (lf 43435743043599)) (lf 2023543) (lf 9298086838244058185752)) (node (node (lf 942135) (lf 141303753916458) (lf 942135) (lf 942135)) (node (lf 14967038151) (lf 130855977828462) (lf 14967038151) (lf 14967038151)) (lf 69827243729007) (lf 9150485875051465343020))) (node (node (node (lf 918828892453707914) (lf 7600977402648716738632) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 17114325167) (lf 945863683014688776) (lf 17114325167) (lf 17114325167)) (lf 2105553) (lf 3506497)) (node (node (lf 121506572230797) (lf 725156514947497992) (lf 121506572230797) (lf 121506572230797)) (node (lf 128106595147973) (lf 137448483930126) (lf 128106595147973) (lf 128106595147973)) (lf 13503584177088541573198) (lf 3506553)) (node (node (lf 1417261) (lf 2105498) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 108864805060676) (lf 7583965263) (lf 7583965263)) (lf 66528440393817) (lf 9298239962830412316700)) (node (node (lf 16577454263) (lf 909835987185123398) (lf 16577454263) (lf 16577454263)) (node (lf 14564270233) (lf 9003056034351061729318) (lf 14564270233) (lf 14564270233)) (lf 9445881518900173848766) (lf 9372026947921477763116))) (node (node (node (lf 783713206245908618) (lf 9372062992111659581512) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1450145) (lf 10335911948) (lf 1450145) (lf 1450145)) (lf 66528037642313) (lf 3195211)) (node (node (lf 270353) (lf 1157555955245629448) (lf 270353) (lf 270353)) (node (lf 1486246157188956235) (lf 9224254820455253835790) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 7584161841) (lf 927851487487967304)) (node (node (lf 61026049777679) (lf 141298385502246) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948497) (lf 127556905664586) (lf 16174948497) (lf 16174948497)) (lf 69827377979483) (lf 7527172394363048755240)) (node (node (lf 16711622825) (lf 1157552661139882058) (lf 16711622825) (lf 16711622825)) (node (lf 8191345281055680184474) (lf 8781695121958818873412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3482023) (lf 9298086850338686091310)))) (node (node (node (node (lf 110512261243017) (lf 9298077847537477845046) (lf 110512261243017) (lf 110512261243017)) (node (lf 8389107757) (lf 1157560360137310318) (lf 8389107757) (lf 8389107757)) (lf 8523604055) (lf 3424537)) (node (node (lf 14429708441) (lf 9298239990318203011150) (lf 14429708441) (lf 14429708441)) (node (lf 1026937276964839618) (lf 1125976880844193804) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1007723) (lf 3228003)) (node (node (lf 100067236446375) (lf 1157552656979132428) (lf 100067236446375) (lf 100067236446375)) (node (lf 112713566560397) (lf 13154598980) (lf 112713566560397) (lf 112713566560397)) (lf 66528305913909) (lf 9150422809263519252496)) (node (node (lf 11879702697) (lf 1157560355305472038) (lf 11879702697) (lf 11879702697)) (node (lf 65427317907527) (lf 1044926383350677542) (lf 65427317907527) (lf 65427317907527)) (lf 2072701) (lf 9372080988917983051816))) (node (node (node (lf 42334217805837) (lf 9371873833230728282170) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309023) (lf 111059801817096) (lf 4228309023) (lf 4228309023)) (lf 106390194915959185433296928) (lf 3162411)) (node (node (lf 120407194820747) (lf 9298276037806919712880) (lf 120407194820747) (lf 120407194820747)) (node (lf 40136939708425) (lf 9003083041655174840332) (lf 40136939708425) (lf 40136939708425)) (lf 7583932461) (lf 3457393)) (node (node (lf 128104447402121) (lf 909815644944941070) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300615) (lf 134151559610406) (lf 114912858300615) (lf 114912858300615)) (lf 69826975260759) (lf 6862900449926877265948)) (node (node (lf 1387172460931514421) (lf 1157536168062566468) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5973385289) (lf 1099009161297821806) (lf 5973385289) (lf 5973385289)) (lf 69826975227999) (lf 8043699245025388494892))) (node (node (node (lf 43432789811215) (lf 9371864833728054919240) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564861) (lf 9002920909869565952008) (lf 1564861) (lf 1564861)) (lf 23757471850) (lf 3195205)) (node (node (lf 990895282853224588) (lf 88519813185544) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114912455598217) (lf 7231871352502177021966) (lf 114912455598217) (lf 114912455598217)) (lf 132507191861423) (lf 3277179)) (node (node (lf 11879686285) (lf 13288874054) (lf 11879686285) (lf 11879686285)) (node (lf 5436448785) (lf 130855037943876) (lf 5436448785) (lf 5436448785)) (lf 66528306077753) (lf 7379481342685233922078)) (node (node (lf 8120639543) (lf 115462009528390) (lf 8120639543) (lf 8120639543)) (node (lf 1558312547588472923) (lf 115462277513258) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 1056889) (lf 7600896323561772761134))) (node (node (node (lf 927837191354310794) (lf 9298086866831360507980) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1614019) (lf 108861046964236) (lf 1614019) (lf 1614019)) (lf 1621361844068098120) (lf 3375445)) (node (node (lf 1319057) (lf 725157614727577612) (lf 1319057) (lf 1319057)) (node (lf 129207314784459) (lf 9002902898769591320590) (lf 129207314784459) (lf 129207314784459)) (lf 1153054011731607728) (lf 1135039060579942512)) (node (node (lf 105015105872015) (lf 14094180506) (lf 105015105872015) (lf 105015105872015)) (node (lf 119860996235458) (lf 137452510462026) (lf 119860996235458) (lf 119860996235458)) (lf 68727731871803) (lf 9371846801737359360040)) (node (node (lf 4228341803) (lf 1157562556744679498) (lf 4228341803) (lf 4228341803)) (node (lf 6241869901) (lf 9003056051943247773766) (lf 6241869901) (lf 6241869901)) (lf 3178761) (lf 9372026949020989390894)))) (node (node (node (node (lf 109962438312073) (lf 9372026953419035902006) (lf 109962438312073) (lf 109962438312073)) (node (lf 12685107357) (lf 1157562559697469558) (lf 12685107357) (lf 12685107357)) (lf 14967070935) (lf 3375389)) (node (node (lf 14362591384) (lf 9372081009808703979598) (lf 14362591384) (lf 14362591384)) (node (lf 1468220762757857351) (lf 8781532961585907662860) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 7449960523) (lf 3178857)) (node (node (lf 1384489) (lf 1157562552583929868) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 15570518120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13724918087124272185396) (lf 7600977371862391160848)) (node (node (lf 11879686289) (lf 141300532297770) (lf 11879686289) (lf 11879686289)) (node (lf 14564384967) (lf 115461875515460) (lf 14564384967) (lf 14564384967)) (lf 8389566557) (lf 9297942734051098345516))) (node (node (node (lf 112711552835723) (lf 9150566947541339553850) (lf 112711552835723) (lf 112711552835723)) (node (lf 8523341855) (lf 134149546344456) (lf 8523341855) (lf 8523341855)) (lf 2105567) (lf 3326251)) (node (node (lf 981871590655615114) (lf 17247322145) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 48933166948361) (lf 107761669537806) (lf 48933166948361) (lf 48933166948361)) (lf 1639371844128178220) (lf 3178869)) (node (node (lf 15637881001) (lf 1157552657113350158) (lf 15637881001) (lf 15637881001)) (node (lf 131405532717255) (lf 13288128554) (lf 131405532717255) (lf 131405532717255)) (lf 13798705064518622036022) (lf 7600842270470639566876)) (node (node (lf 1499191) (lf 141301338636356) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 8781532975879558823974) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186097745982) (lf 9371864818334892130348))) (node (node (node (lf 1216014783430656015) (lf 9150548940839411433544) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 2105535) (lf 1108000966181830664) (lf 2105535) (lf 2105535)) (lf 15705342146) (lf 3162439)) (node (node (lf 10671579279) (lf 891801246032773128) (lf 10671579279) (lf 10671579279)) (node (lf 8560262142083443769540) (lf 9002758783581515202574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1144046262788374702) (lf 3473789)) (node (node (lf 26941189349415) (lf 1720481) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448521) (lf 111063962566726) (lf 14027448521) (lf 14027448521)) (lf 136905775554793) (lf 8855419026968287068190)) (node (node (lf 12416639157) (lf 1071965573770756166) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356819) (lf 945864786552864836) (lf 138003676356819) (lf 138003676356819)) (lf 2105593) (lf 7600959373956556062766))) (node (node (node (lf 82209907429036952849072136) (lf 8855419052257054507084) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1613893) (lf 130851279847436) (lf 1613893) (lf 1613893)) (lf 132506789388489) (lf 3473755)) (node (node (lf 15369412781) (lf 141297580081164) (lf 15369412781) (lf 15369412781)) (node (lf 8634004080183119200394) (lf 1044950571801182222) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8255348851) (lf 6420169578360718196752)) (node (node (lf 855780697969049742) (lf 141304022646906) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544308438262711230532) (lf 16510500982) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 114248139091603013227069530) (lf 9371864816135868874792)) (node (node (lf 138001528610971) (lf 130855977885806) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369885) (lf 1108000970611015754) (lf 8389369885) (lf 8389369885)) (lf 3178765) (lf 8855355988668131672116))))) (node (node (node (node (node (lf 22541666230281) (lf 8855419039062914973748) (lf 22541666230281) (lf 22541666230281)) (node (lf 137451705688218) (lf 141304023105658) (lf 137451705688218) (lf 137451705688218)) (node (lf 14832804045) (lf 1108016364310675566) (lf 14832804045) (lf 14832804045)) (lf 3293455)) (node (node (lf 97316511015049) (lf 9372026965513663807564) (lf 97316511015049) (lf 97316511015049)) (node (lf 178126521466949) (lf 7231871351402665394188) (lf 178126521466949) (lf 178126521466949)) (lf 1117024664621449416) (lf 3408225)) (node (node (lf 1368103) (lf 891801246301208588) (lf 1368103) (lf 1368103)) (node (lf 5167996997) (lf 8781695092272004923406) (lf 5167996997) (lf 5167996997)) (lf 2007157) (lf 7526983229984559317008)) (node (node (lf 7583703087) (lf 1157536166049300518) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206597) (lf 134156391448686) (lf 134705007206597) (lf 134705007206597)) (lf 140204578791643) (lf 9150566937645734903848))) (node (node (node (lf 13624270987) (lf 9298059835337991585850) (lf 13624270987) (lf 13624270987)) (node (lf 12684992669) (lf 8781289765007005958152) (lf 12684992669) (lf 12684992669)) (lf 17114587351) (lf 3490079)) (node (node (lf 10330573028833030774792) (lf 9372026971011221946454) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 963883583378350274) (lf 9224281840953506480140) (lf 963883583378350274) (lf 963883583378350274)) (lf 16846282987) (lf 3195245)) (node (node (lf 10920940896786848227336) (lf 1157516373229092878) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 61028331806795) (lf 11140415526) (lf 61028331806795) (lf 61028331806795)) (lf 1135043461982617780) (lf 6862891440528599253016)) (node (node (lf 450613) (lf 141302814277674) (lf 450613) (lf 450613)) (node (lf 135804116164807) (lf 1044943975536721990) (lf 135804116164807) (lf 135804116164807)) (lf 1153060609606779068) (lf 9297996777246626889772))) (node (node (node (lf 774704907479523466) (lf 9372026955618059157562) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819292319) (lf 115457848066056) (lf 12819292319) (lf 12819292319)) (lf 1777873) (lf 3350935)) (node (node (lf 10478164998020239958028) (lf 141303619682337) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 99135754527527676485861384) (lf 130851414065166) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826572574767) (lf 3277175)) (node (node (lf 1342130966160048171) (lf 1157560353694859278) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8191291231262545068174) (lf 16375513130) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139654554370230) (lf 8855401011470265925660)) (node (node (lf 65425170161703) (lf 1157559257807093828) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 1071972171176067110) (lf 16711885013) (lf 16711885013)) (lf 140204578824383) (lf 9298140892434703007788))) (node (node (node (lf 96217938911371) (lf 9298239987019668127816) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515697) (lf 7305550241306580729868) (lf 1515697) (lf 1515697)) (lf 2007269) (lf 3457353)) (node (node (lf 270367) (lf 1044923633363648520) (lf 270367) (lf 270367)) (node (lf 50033081294923) (lf 8560172033800502018062) (lf 50033081294923) (lf 50033081294923)) (lf 7584211049) (lf 3539327)) (node (node (lf 61026049810471) (lf 17248993398) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432081) (lf 135253218738246) (lf 14027432081) (lf 14027432081)) (lf 9445854496202495295672) (lf 8043618178033072422952)) (node (node (lf 12416622745) (lf 115462278225994) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855771) (lf 1044950575425060932) (lf 138003407855771) (lf 138003407855771)) (lf 3350935) (lf 9298077843139431333934)))) (node (node (node (node (lf 92919001391241) (lf 9372080995515052818484) (lf 92919001391241) (lf 92919001391241)) (node (lf 8389107771) (lf 1157562558757945448) (lf 8389107771) (lf 8389107771)) (lf 6376087631) (lf 3490065)) (node (node (lf 7674638256168252850312) (lf 8855392031758801862734) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 954875284611965122) (lf 8781397853597086302220) (lf 954875284611965122) (lf 954875284611965122)) (lf 1117024664621220008) (lf 3539297)) (node (node (lf 161631833489447) (lf 115458116427788) (lf 161631833489447) (lf 161631833489447)) (node (lf 5167947789) (lf 9224480000436622770190) (lf 5167947789) (lf 5167947789)) (lf 68727329415221) (lf 7600833256674315042832)) (node (node (lf 7583703081) (lf 1157555957258895398) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854716100) (lf 882796796765044774) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1144052860663316666) (lf 9372026945722454507560))) (node (node (node (lf 24740957921293) (lf 9150503897146556252218) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341807) (lf 9127149576) (lf 4228341807) (lf 4228341807)) (lf 17114587295) (lf 3326247)) (node (node (lf 102815008792731) (lf 9372026973210245202010) (lf 102815008792731) (lf 102815008792731)) (node (lf 1646665) (lf 1108000966450266124) (lf 1646665) (lf 1646665)) (lf 7584178253) (lf 3285391)) (node (node (lf 15637749927) (lf 1157532865903755278) (lf 15637749927) (lf 15637749927)) (node (lf 61029271330891) (lf 14094221350) (lf 61029271330891) (lf 61029271330891)) (lf 69827109511283) (lf 9372026936926361485336)) (node (node (lf 942139) (lf 141304022384682) (lf 942139) (lf 942139)) (node (lf 16577650887) (lf 134154512711796) (lf 16577650887) (lf 16577650887)) (lf 69827243728991) (lf 9298059827641410191404))) (node (node (node (lf 918828892453732493) (lf 8855355999663247949896) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325151) (lf 9002893888271801679880) (lf 17114325151) (lf 17114325151)) (lf 1712289) (lf 3522881)) (node (node (lf 990879889489084556) (lf 725157614459142152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 110514274869385) (lf 882790198889971726) (lf 110514274869385) (lf 110514274869385)) (lf 13503584177088541573166) (lf 3187075)) (node (node (lf 3288703019) (lf 17248337958) (lf 3288703019) (lf 3288703019)) (node (lf 5436465169) (lf 111063828348996) (lf 5436465169) (lf 5436465169)) (lf 66528440295513) (lf 9372026939125384740892)) (node (node (lf 16577388711) (lf 1157536168196784198) (lf 16577388711) (lf 16577388711)) (node (lf 16711884953) (lf 9224480013630762303526) (lf 16711884953) (lf 16711884953)) (lf 2105473) (lf 9298276000423524368428))) (node (node (node (lf 927828394321764490) (lf 9372081006510169096264) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2105521) (lf 91268860657676) (lf 2105521) (lf 2105521)) (lf 66528037642281) (lf 3244363)) (node (node (lf 1319071) (lf 1157559253780561928) (lf 1319071) (lf 1319071)) (node (lf 1486246157188972619) (lf 945864782928986126) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 111225898279995991730552880) (lf 1080973874818842696)) (node (node (lf 97318524477583) (lf 17248239658) (lf 97318524477583) (lf 97318524477583)) (node (lf 120410953392339) (lf 130855440597066) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979451) (lf 7600959370658021179432)) (node (node (lf 16711622809) (lf 1157555959674814538) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 1044950575559278662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3514795) (lf 9371873826633658515502)))) (node (node (node (node (lf 92369178460297) (lf 9371864823832450269238) (lf 92369178460297) (lf 92369178460297)) (node (lf 8389107741) (lf 1157562559160598638) (lf 8389107741) (lf 8389107741)) (lf 6376054815) (lf 3473689)) (node (node (lf 14429905049) (lf 9372026966613175435342) (lf 14429905049) (lf 14429905049)) (node (lf 1630279) (lf 7305793435686459179020) (lf 1630279) (lf 1630279)) (lf 876619) (lf 3260771)) (node (node (lf 11678318759) (lf 1157555955514064908) (lf 11678318759) (lf 11678318759)) (node (lf 114912724033677) (lf 13288816710) (lf 114912724033677) (lf 114912724033677)) (lf 68727329169461) (lf 7527172381168909221904)) (node (node (lf 11879702673) (lf 1157562554328760358) (lf 11879702673) (lf 11879702673)) (node (lf 1540295950055702615) (lf 1071947981114949670) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 8389615733) (lf 7527055302971760164908))) (node (node (node (lf 1207006484530069517) (lf 8855392020763685584954) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8523341879) (lf 14093975560) (lf 8523341879) (lf 8523341879)) (lf 1827037) (lf 3195179)) (node (node (lf 120409073901723) (lf 9372063014101892137072) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729796874311) (lf 10335928334) (lf 57729796874311) (lf 57729796874311)) (lf 8389238829) (lf 3482023)) (node (node (lf 11879653513) (lf 115458250645518) (lf 11879653513) (lf 11879653513)) (node (lf 131405666967751) (lf 135251071254566) (lf 131405666967751) (lf 131405666967751)) (lf 69826975031351) (lf 7600770212876601507868)) (node (node (lf 16443187381) (lf 115461874810913) (lf 16443187381) (lf 16443187381)) (node (lf 8120901717) (lf 7305793449980110340134) (lf 8120901717) (lf 8120901717)) (lf 69826975227967) (lf 8855355984270085161004))) (node (node (node (lf 43433863553039) (lf 8855365006862502707272) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564857) (lf 1044950571398529032) (lf 1564857) (lf 1564857)) (lf 1925349) (lf 3227973)) (node (node (lf 1302559) (lf 141296371318792) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 7305658328797149446158) (lf 128107668906181) (lf 128107668906181)) (lf 131407411798191) (lf 3375485)) (node (node (lf 12684992653) (lf 17248600134) (lf 12684992653) (lf 12684992653)) (node (lf 5436416017) (lf 134153572876356) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445950812216) (lf 7527172388865490616350)) (node (node (lf 8120639541) (lf 141301338652742) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 1126010965704917034) (lf 121510733439179) (lf 121510733439179)) (lf 1056881) (lf 8043618181331607306286))) (node (node (node (lf 1187857) (lf 8855392030659290234956) (lf 1187857) (lf 1187857)) (node (lf 1630403) (lf 111060070252556) (lf 1630403) (lf 1630403)) (lf 1621361844068098088) (lf 3391829)) (node (node (lf 12148121769) (lf 1157503178955145228) (lf 12148121769) (lf 12148121769)) (node (lf 129206375243915) (lf 9076689875064563744782) (lf 129206375243915) (lf 129206375243915)) (lf 9445818464106941382832) (lf 1144046259834699888)) (node (node (lf 131404458746023) (lf 17248698522) (lf 131404458746023) (lf 131404458746023)) (node (lf 119861130453186) (lf 15570976872) (lf 119861130453186) (lf 119861130453186)) (lf 69827243696219) (lf 8855355982071061905448)) (node (node (lf 8254906427) (lf 127557443002472) (lf 8254906427) (lf 8254906427)) (node (lf 8389369947) (lf 9003083073541012045894) (lf 8389369947) (lf 8389369947)) (lf 3211529) (lf 9372062977818008420398)))) (node (node (node (node (lf 9597722763) (lf 9372080996614564446262) (lf 9597722763) (lf 9597722763)) (node (lf 16980091067) (lf 5239505895649074839560) (lf 16980091067) (lf 16980091067)) (lf 14967070927) (lf 3391773)) (node (node (lf 14362787992) (lf 9298239993616737894484) (lf 14362787992) (lf 14362787992)) (node (lf 179225630408775) (lf 9002893890470824935436) (lf 179225630408775) (lf 179225630408775)) (lf 7449960491) (lf 3211625)) (node (node (lf 31338833174537) (lf 10805690382) (lf 31338833174537) (lf 31338833174537)) (node (lf 990906280989769868) (lf 15973171310) (lf 990906280989769868) (lf 990906280989769868)) (lf 13724936101522781667380) (lf 9371864802941729341456)) (node (node (lf 16174686381) (lf 141300800765994) (lf 16174686381) (lf 16174686381)) (node (lf 16577667287) (lf 1044942876025094212) (lf 16577667287) (lf 16577667287)) (lf 8389566525) (lf 9371729710346070769708))) (node (node (node (lf 95118293082253) (lf 9298140900131284402234) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325111) (lf 135249057988616) (lf 12819325111) (lf 12819325111)) (lf 1826977) (lf 3277107)) (node (node (lf 981886983952629915) (lf 141300398063649) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 57729259970569) (lf 108861181181966) (lf 57729259970569) (lf 57729259970569)) (lf 1639378441197944876) (lf 3277173)) (node (node (lf 15637749897) (lf 1071945231530573838) (lf 15637749897) (lf 15637749897)) (node (lf 113813078204559) (lf 13556596778) (lf 113813078204559) (lf 113813078204559)) (lf 13798732086116386258998) (lf 9150422815860589019164)) (node (node (lf 3825655847) (lf 1044942872669356065) (lf 3825655847) (lf 3825655847)) (node (lf 14564384969) (lf 945864784539598886) (lf 14564384969) (lf 14564384969)) (lf 115457138711701987074490430) (lf 8855364991469339918380))) (node (node (node (lf 96216999387275) (lf 8855419050058031251528) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548473) (lf 9003083039456151584776) (lf 1548473) (lf 1548473)) (lf 16443580645) (lf 3211591)) (node (node (lf 12819095707) (lf 1157533965012746248) (lf 12819095707) (lf 12819095707)) (node (lf 7969930299079227113608) (lf 891790796242894862) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1080995317913600174) (lf 3506557)) (node (node (lf 61026184060971) (lf 2105554) (lf 61026184060971) (lf 61026184060971)) (node (lf 16174948559) (lf 14094483526) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812360920) (lf 9150666011339979096094)) (node (node (lf 12416639145) (lf 1157555959406379078) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356811) (lf 8560181070686570725444) (lf 138003676356811) (lf 138003676356811)) (lf 2105585) (lf 8855337970971087274030))) (node (node (node (lf 82209907429036952849055752) (lf 9150566957436944203852) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 46734412161093) (lf 137448349712396) (lf 46734412161093) (lf 46734412161093)) (lf 136904835899561) (lf 3490139)) (node (node (lf 12081004712) (lf 1157516373094875148) (lf 12081004712) (lf 12081004712)) (node (lf 8634058123378647646346) (lf 1071972169565454350) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 958579) (lf 7379400270195359711248)) (node (node (lf 1071961176731410598) (lf 91270269976614) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 119311307530437) (lf 16778936442) (lf 119311307530437) (lf 119311307530437)) (lf 114248139091603013227069498) (lf 8855364989270316662824)) (node (node (lf 104466222637210) (lf 130855977623662) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832853205) (lf 1126015369120530506) (lf 14832853205) (lf 14832853205)) (lf 3293453) (lf 9150503893848021368884))))))
set_option maxRecDepth 524288 in
private def p23116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbcc0468cb1112e1c8c3b180551245339e366868d0c31304e6738ce90566304c4c54ce9930a26740b389de99cf26644e28167130533660138002910f177c2ec817909b920764ed89ed065628223bac1cf0a85032610b80c88db7221c40e89b30572270a306c5df0bb218342368cd88c1b177c2ec877510d117b62f6860c8d0317c434046258dc618922f9c4350d0a17cc31280d8815302a436d80c88d871b443614ce5837a14fa671c12d19a133862ee85d919b5337e2ee85d904d609740e88cdb875e1502445c0390005221e40e82bf110d21562ef85db0bb2215444588b899b311cc3c74cd188ce040a662c9c9060e27ca3bac46f0ee923a62ed85d90bba22ec2ef88b9089a1124171886f08da0024474488b896a1f4242ac5df0bb22152443c2b513b5215625884b70f99200630c80a48f7b0b6c148472b8bbe177409a84888de317c4308403f8bb2176c44685df110e3364378803f0bba177c07e84890e551df614d874598561152395c5dd0bb2222c2ef8887007e1df438fc46f12c1178e2c6845503e2178a378c5dd0bb2222c2ef8887007e1df423785db111a2004081851308ce118c505403f8bb2177444585db111a177c443803f10aa11b425987bd01ee03e440085130422121c50542118bba176c292403f8bb2176c44685df110e00fc66d8800807f176401f80150e56004c38f85dd1116176c4468513042100fe66e85d90de2177444585db111a110c1388265007e144c40080f70c4232dc0684621889a09c4137804f009a007c047403f99ba00b42ee85d91116176c446844d04e209bc662871f011e007c01f8745009a0ff410b80f71002075c0748620807f33742ec85db111a177c443803f19b1331666e844304e2099403b8cc501ee013c025802101a133162ec844904e209ac4008cd1042317742ec888b0776075c2ed888d042203b40da86430bd2331266ec26f04ca05642ec85df110e176c66c888c99b703dc66cc4b30f79335e23185df0bba04bc2444cd583a2071430a4c5388aa314c17546db8c3e1b6c3094cd38bda1ad2668c0ad0e55237e1378265000603dc00d803902b1236e2ef85dd09120054243481f827e123a40ec8df11b60acc47446678d6e199a40bc26f04ca056230ac5d90bbe20742ed881f0c2a205a667cc31011d1e8622f838e8dd7008c00146158bb6176440f85df103a12cc3d086eb04de099466681588c1700a400145eb80fe182c2f58615014d333601e800299970a84664c285198f310432e48178962205a662c61301491b6636d86d8998730840a446598d06196230dc5f10c3533064b3854b12c132fe141865388aa194c3678690997b04b408c4cbb93ca0cac50b487f8bbe177443f84b11155030e01280c2997317742ec8540996f008400145f58d9e17d2634c5db0bb2162c1f3894c8c5f18bc63482a0996b0ea41564243804a000a059c24301660392659c5d50766103421a42ad84ee0ab2650c43d0bb23282658c25d087a0392657c021009532b60c98158920b0f141c644f98bbe0da427c4903920624141394cab8bbe13e2654c64b04a5307e22a8c1f028d329e27384d08eb3055c13947558eb2015c02a87548eb31d6402987dc994b09d414946498c92094a651c277000532861a3834b0952137264fc4ad08b932762f8868e8c4710d430f86db0d0d031631180c499371b6c33b468b8bde1a2c21a4c9988720d1a324c6490dc31b8c3704c9787961592364c4610525191612c825502b1188606481b50c421b243224c9588d20c6a311c62304a617bc326497f92fe26041394953847e07fa4a8c95112a609ca626c2eb189a0522649c407071d18ae22a862b0219324660c866c8c0b1b143024c8f88d21172646c5c10a8d322e253845c8b7f17442df4c898db6187a643c5d30bae12ea369c6c50da5321621a867b0dc61a12641c46708b9320631a86a58d9e1a9263fcc4d05d931f62ef85db0bb22274263889498f7176c3ce87e698f3059c0b6892a8cc713f422a46398d06198a2f1c6950bc618e263bc15b029518f60b2814a8bcf179c31e4c758c7a0a0c2f3865a98e70bbc638cc4d029531be624829e98db179c3174c6b8c5e0a8c634c5e70cc9180e368860298c70cb46314c678bbe17742438489055e047414f810d0cc61a0c3164c65855e0acc14889c898c7125c61ccc3908a919be362866e98c3099412e81ff0b19305624f8c1498bf1154315c62b0da21a4a62ec16d0221316e50a832b13c530de2ee85d9186d31661c185228bfb1b3c2fe4c57892e31562f282ec98a73074337463f8d5e18fa628c01f00e1313e284889498731a6433882ee8f3b177c2ed8c390f39310e6218282989b18ec338c6830ce1179633884550bca1a62625c2a31893197c3364c47860e31161768287188719ac620c6cf0ca530fe2ee85d9074e150261ec01f010201c261dc11d021930e62ef85db096a12dc3f94c37875615023cec79d09621e6a61ac32b09a1178631b85e10c560432619c45b1863007c0014c2f860e0a1a616c455054630ae349865f8da2197a31cc639029130a622a8c1f0295309e3628638984b1a5422a47d38bba176c3e987eb0a261fb2611c3a906ed305660a8c2188aa307e31c8c1d8d8a1a5260dc63718331b443154c1789fe280a60ac1670295304e4d38167141130460b38988981f113422482a505b9) (ReplayFast.packedGroup 6 0x176c2ec85dd117602d437c807d0ea20d5c01887d1111a03dc144880f114a14544b2407d84e2110c13280d30083062c001403b8bb617642ee88bb0ab618642ad818f014e0b6c02085d90bb600ec39280ed000a02a4346860f00fa01fc09286bb0ca218cc093813f0f290496016800f0bb617642e7844d088613bc2f88321136502a62ec85db00761c942ad80a70082063c00285dd1176003c2e786310d7213bc26082f7020e04d43ca81d9024900ee2ed85d90df209c4226826f011a00ec2f4888b0fa100ee2ed85d90df200ea020c0050bb617642ee88bb001e09c4226826f086610c41ac83530e4a223404680130022010c020802d0f2a1cc43e8875103b2084c05440a78ab6063c00785db0bb2173c138844d089210f4137893d05ba276c2f880a709de0d641a683530e4a2274446808d062a0d1a053c55b031e00142ed85d90bba22ec35a86bb0d6e194431980a70e6200543ca81d9024d029e30b88c30bb617642ee88bb03b60eec053418f801e176c2ec818f03221e5400987248ab7156c4b045f18bb61764226843d09820ccc1a5889c8ab717742ef881e85ef113421e826f04ba0d2c0c185db0bb2227400787f90992176c2ec889d0bbe1fe42708057128102d605a846b0a0e176c2ec85dd1176173c138844304ca0bdc00285f101aa1d4407486130e62076c1dd855a8c2702d417b846711b517c605a82f70c26119c395800508d6176c2ec85dd11761be400785cf04de097401685f10e62004400a87250f2a03b40c8835903b201fc30780030d1a007c31886b902fa04942778c790ff117c62ed85d90bba22ec1dd81db05ee00140758507016a11ac2f842f7816a11ac28385db0bb2177445d85cf04e2112413580ad05ee1cc2309c5dd016a119c2ef8486807700ec00140b584ca110c13880b501aa034401086098bb6176437c8002816b17642ed86f904e21134224826f04d6184c30480ad05c61cc443788e90db61c9466780b48c13184c2ec85db0ea203a42ee88bb001e113422480050c3e076c1dd860908da11bc437879505ba004c05a8725005a06441ac85ea8c13176c2ec85dd1176187c1dd81db000a18243a84321861e0c84446461f8bb617642ee88bb001e1cc430f80150e3e1e5230fc5d90bb6177445d800f10de11b44b0461983b2076c3ca80150e61184e1a7895e8c1303a428385f18b9e156e2ad86cd0d1a186405345e98bb6176400784b51119105e22f845c86fb0ea404e4357801e176c2ec84b3005e1d421aac277059e0a421a7c46518b102d605a8ca285ef03ac0ed83bb014a339c2ad429384ee308a05ac26f04ca056405a42398be218a2119c96f03f225f205ac233004e110c22680b48467062c137825d102e00ac05982f305ee07540c0844304ca09c4069800f0bb61764119875109661cea119c271089a09bc046800f0bb6176411984b30e4a1fe444e802f00ae23da119c00f0bb21f0c3cf84c912f508b600785dd0bb2212c237876a8423119422e41d58bbe176426d400f8bbe1764221827104ca33c400780d50e9d06d64b98067861a23f2007c067001e17a433b85db0bb2177c45c83fd19e2177445b844d088606d4190827d0512228428883b706f906d601f8cf104de09940ac8854831b11a4149418b889a110c1378265005203260ac80b5863e02ce42a803e80cf019c226826f04e233c42ec85df0bb622e41fe80e9001e17a430f80c90bba22dc10b8643016a20340598723011a1bdc46f85d90bbe33c437b844d0886215466e8cd9063d02ce2ef85d900ee00bc05987cc816b144c0eb81b4816703dc00d40678bbe176400785e900ce228430f85d90bbe1134137827119e2024439185db11720ff40748443019200c466e8321051221a42ec85df089a09bc1388cf101221c8c224826b015a234c004872e80cf17642ef844d04de09c467880910e4619dc30f85db11720ff407485dd116e110c28883b701920df4018827d06423372007c5d90bbe03a42ee88b70c26003c39783bb03b60292007ccf10bb217742ef88b7089a09c413780670e46024467a800f00220632033c5d90bba177c45b81d5114e0844406818b00ce076405a878e80cf17642ef8211101a0754453864b01d2176c2ec85df1172085c2e7818b04a61a1c05a827104d6112405680770bb2177c37b801b000617642ee85df116e0ecc2ed88b907fa03a467885cf089a10f40338763082e08e421a87f506aa0d3c66e8897124601a417982cf068d019e2ef85d9087a09c40498615045a08cc42387f500ce02ca05ac27104d6112405680050bb217742ef88b707661a1c30485db11720ff407486f70b9e00544348357086a32cc03e8417115e01443b18cb1016a000a0eac5d90bbe192c2ed88b9042e03a42ee88b70b9e025404b87630c2a075411a82530bb2177c108880d0bba22dc224827104d602b467b818b0e46003c67a818d891e25820c5c5df0bb206340c5878f01ee1f3267bc5df0bb2004400a8723031a1e3a67ac00f00221832108c5d90bba177c45b85db1172144c0d9896508ce0842660ccc112c902a607580a899e717742ec854298b317742ed8c5899e3177c2ec86f719df000c010894c99db118424348018bbe17642268ca109c117be07586cd0bde2002675c463090d263e0b5898e8c47188c06349238bbe1764226844304e209bc18e80270052)) (q (ReplayFast.packedGroup 6 0x17442dc40ed8baa155a03fc0ed00fd01ee076807a814b03ac05245a18ba61682323c68d0cfd189e34686268c83191c32045fb8c8e17ea2ffc6830bfd17e634185f88cf71b8c33d469f8d5e1afa34ec6c50d511a66368869e8bef1b442fb468f8d9e1af2344c6cf0d39115634c8454886b1a3c21a46878d1210d2342c68708691936342843484a7193412944d38b5a126c269485984ea30c206cc0e701b1036e07380da90ab177464b412781ea049a364c2750d91211e2198c7c812303d4048408b81ea022a047c0f5011d034607880d0852309d4148408d81ea0232067c0f1019d0bf613c82fc89ef177c27b44f58bbe13d2147c275051d0a5613a829486e709ec1b9437184f60dc241fc4a505d90aae13b82aa855309dc154437584f60dd217dc27905f50c0613c8300815b03cc05642ff84f20bfa2d4c5db0b51159e2ee85668b9b17642e645658bba15922b1c5dd0ac515862ee85608abf17742af40e581de03922e5c5d90b9517262ec85c88b4f176c2d340d384ea034a153c27709be0a9c27282af08e920d62ca85909067139419184de8c9f094c21a8c9d0c9d194612986510c9d20c606e806e905b007c040804a9057139426e46b5804a1ad240fc5030a0a302a40cc4e7099a1ab622a8c1d0d59205e1838282902712741754811860e26ca407c50114091a4634884548ff3179417783d10ff20dda406c49d18711fe61c88c2c8feb0f441bbc27b06ed1fbe62482ee8fd7142428788088fbb331c14147d181ba030a3e6c07900b91f1e2ee85d90a8615040de83910d25181e3418606851b1134224828d05b91ef64ce89a7056626623dac4e713bd1e6e2a5853c8d73177c35c879b08e611bc42b479b8bbe1774449847110b11e66090810e8f2b0f9418047938bb617641f1858a8d8f1abc36346d58d5e1b523c3c3e912991ae62ef85dd0d711e0608e862a8e571774395476b8f021dac4ef4771984218f2395c72b0f0e11b43b846198bbe176c30c478f8a46284a3c6c78d02ca05b44d4478d931e26023c5c2a30cbe18da3c2c59700111e061988333139d1dbe19686928ed70cb44f746158bba176400788b308de1e2a2bcc5790aea176c30a85790ade20623b2c5df0bb6003c456856f10751d8e39d86608ea3177c2ec82da8e9f006436d473b8d8a1ab2398cc190ca91cbe32982868d2b27cc2d680b28cc71a54331472b8bbe177442f88ab08e61e12392c89b0fd6131c44947238716148a35bc32302b613822bdc5df0bba176c2bd460d8bba1764007860d0d6e11c4436471f81ba028238ec4330bbe176441984c710691c660078009096200fa34bc69708a91c4e62f810e8df3139c4d346f7935a09bc12e826b04ca33544bf46bb894a176c2ec87ef0fda15bc2b68c728d731dfc3c0846d0edd1ade2ee85d90c1a1e4a35ac0dd00e91aae36886aa8d6316b4273800e8d370c8c177469398d60442340c1c5131119de50c8a05069e2722334c69b08a9192e34984548c870e44151457b916a1e3423988668af3176c30a88110ada204a2bac57b0aea00222b9c5790ae60022319c4b1107d18c62ed803f106215b4415462f860e25c2314c4a51899187e42284b5106118663f484b30fd9185e3cd84c50f31184e2808c248c1f054c47f45d78bb21f0c22682e508860c7c2ef87b30f7e1e6426385ea814f0b942218265014e113418f85df0bb6097410185d70c1e019c4168611896620c2307c5d7089a0b94221831f0bb6050c03387e70ade25f22ebc2e5036a0b94221843d07e2113418f85d712f9182615982828be3054c48b45eb861a245a2f4cc7f0295175e3d1857b0f69156e3d2856f0f8d1456186891c89df31fc0a44433899613240074431803e05621abc7130e3a01643834353869e268a05cc5db0bb2163405c858a8643220443e84b30f690c5622a8c2b053d0bde01f85df0bb621c426287b3096621d216dc7dd10b6131c42b42c790a61ea4259884e858b1d5438c4271893a134417586710d61063e1b1840108a1062e2eb84ee824f0dac04640d581e20352092c19d02b1034e23087bc81930efc212835d08a102d606c83d50d0218a2043c087026e006a054ca0902ce262a004c0090c12007c01380a7889a110c1378265019101f6317810e80830c7c147403b8bbe17741668cec801300242ed85d90bba177c138844d04de00ec392808f00fa33ac053403b801200ec03e85db0bb200ec054800f00ee177445d86f910de006c236813f008225e2054c005001e0d640c880ed00120a5c2ed85d90bba22ec016807f0c22194433480a910de11b41dc82c48153002403ec0b50bb617642ee88bb05a201f2053c5db0bb2177445d80b500fb3384660403b8bb6176437c8cef00f900262ed85d904e21134137803b011e1c94004807d91f6234c03c89208013176c2ec86f904e210f412e80090eca32dc07240098bb61764016844d04de09c401d808f0e4a177445d800f089209ac056873100fa09f4004886f05c21184490895700a601546338cd7129d00261dd8359032203b4236800900fe0b1c30886510cd101f62ec85db04e209ac22480ad0e62113416f886f0012234a01dc5db0bb2177445d800f000a00ec236846f10de1e540c7801500261cc439280eb03b60eec1ac85eb0bb2176c00785dd117600ec236886f08de1e540098725089a112423582dd005a) (q (ReplayFast.packedGroup 6 0x14fc4fe8a01178e059457f83391a462fa219cc66719c60b3419c834119651a6e1af82a88c930d6c18f8859069114fe23182a784ee322a117c12f022d025604a84550cb208bc64e8be8845f02541178bc702ca2bfc1538a2717590a9e1868859155508be04a89ff180227ec0ad8117023a0a9c183822f17d10a9e0ad811b037a045c08e864b0d861a64612869d0cde15a441f82eb111a103c19182a9055a0abc1c8847b11b614fc2a88151047619242dc422f88d21a44347864b0d3230946138a0113fe27ec4fe830306160c146268c5910b60a446028149078a0e1c15782c9045e114423d8479081615442a7818703e6193a04ac15b094e226c32586990d8631ac08381651ab202546848afd1602333c2a58323054e138c1c8869a9ab31a44347864b0d3211a46ac83030522357c26f834315fa31345804c6b9136192c361869908aa1964612869d094e31ac6b18307199e0c8c15482ad09be138c157839109ca16ac1408539124612e42888bc89ac72ee45f38d3b17d5358615f8816812b129c1a182a9055a137c1df84f906d20b8c0d081a3002e02540394d5f88d213e40d0819f0201289e13b8c250c9619bc60c82eb06460aa41678243160e289c6aec1211ab707140874d5988d23094613866f0d3a0bac4198323029a0aa426f81011aaf068427c4cd1827a06de0db8cd09aab19ac6208c2e9aa70c341838ad5950e30c456a4d5190b20c7a01bc153006d353e231813f05a2122a67accf50ce5353617584b509a133de183864b0d32309439d829709ce05c423b82af07720aa467b83230b6a13326a5c3230996352615683910a7d351e2a78d0708e935160a38d438bce1aca64ecc9d199d35061e88377072233b269fcaef10b22a825c9c1f115b22efc19582ef07a21f445c94d3d86f20dd269dc54b1055087e2c9858b043e16a269cc2250b5134de1918337054a0bbc17183d1078a0dc269ac2b5102d34ce15988169a630ab41558323055e0bac25a84749a5f0cb435f482b822e046c08e81bd10551afe35f829e85630ac41c982a09a5b30646968110874b0e941bb4835894e20d2696c15b124134ae1838c2508aa19bc32c8d2985da34961e88d249a4f0e441504d2586ea0de41434d23860e347a45cc323117134861c18ca487430e842284d1f999e11541918659117134761f383749a370bac68cc3231969345e1d482aa9a2b11941c182949a270cb46318d0f054534461c883769a1f0e443fa4d0d8d4a1a421eec3d907ba1142685c38106e934265dc816515c9341e15782a89a0b072408c4d038656314a47dc54b11f5340631c82a091b7192c22a8c250d8619c4613869d05da051c0a484bf07a2056c0f885950236236c2c74cff894e08420b8c4e708f104c60b88131022d033605e80f1019a114267ec6070c7533ee25e84b902a21682453c2ad05560c8c15788a699f3139c3258455184a1aac3388c270d3a133c176814b097216ac1e881f10b2a163a67bc64b184a1a643558c270d3a048a67ac5e7028d1a1e16482a88ccf0b3415443e1804a1ad43e880dd07c201b41b08344841f05ac0a3412389ce083c161814f02a20c2c09142c382d216dc267420f89ce05240a384bb097a08bc0af83fb041e048e182864f0d0e1544333847508ee048c1614cf1861a339a677cad710b22a22676c32b054533ae195829a99cf0bac26484bc8c4f189c1294ce586461ad2490c65f0d86248415141c782ca04420e1c1c70386193a671c2cd055533763a282a099ab0f446114ccf860e314a660c653102d32ce23086c905220ef42038450996309d4230845c942330940b28c27028d20d60a9830d106a0f44176423782ca051a0d2c1510a7a14e40de85d1046e16e408d81190dce056c08e814b08ee12cc0e081a50ca2146c5084ca385720a8241ac149097e07c441a4c9d8646325e15482af102d3166234814d18b2323e08e810098ff090c1a44c7d894e09d46474c6b84ee317e2538c8e98b30c0c25a8291055e11e2626c4690606216c1488379055e1b8a625c12d01fd312622c8cb68a3b152c28e4c2383f6308a621c32d18960baa616cce3025a06e408b8119048a09ca615c02503fb037403641fb83f607f2611c4a70b2616442e385a504e530760db812b19a1263e1918c52930311a4082436786ce023a0fec1fd04e525c60b889658252045a4b0c3190529255e0d980fe929f0ad415046d18a7211dc2d584e5096a1b4426d49238236045c0de853f0b56138c26e88e986be23a2490c3230a7e16ac27148fb8a7a06f408c811d08f611dc15784b50da20aa2474c1a11955236e2d58ce4905714ec23b85ab1055234e0de811a91870f442c848bb82f2045a45cc2a9055e0a0a419c14705d612f40ad8832916f08a42d448af86460aa2453cc4305d5229601088a184ea000a108c275042122762a5864b0d8614f244dc4a704ee320a44bc21b02b12236276814f097921be34586e490db165427284b890bf11d42d584e509b5216e23482948f2b054c18684be8dc7152c28c84b108e91b4619182ea8d9f0cb41508c4905d51b1614d86bf85d60abc35ec30305211abe13b8cb68d530c34175469b8b5614e2346c4e307a21a6a341c32d054519fe1e88834816b039c05a40c581d20312020c275008116f601487948ab317542ac40c781d2031a2ddc5d10b7516e62e885bc8aaf) (ReplayFast.packedGroup 6 0x230c4e98a6294af2a1c4e98b8e94a3344c5db47f5812a1fd429f8165184a309c337869d106a115432c892313fb0c1c69449b99186274c535492384f62a6c6188ae68feb0254253853f02b627444fe8c25184e19bc34e88350c961b0c4dc8923072230943378a43060e1fd41764a439536274c5cf49b997762f045468ccf065a0c8c4dc8ada93fb192c36184550cb2309434e866f13ee2eec5e68307199e0c8c27184df055a0aa42d584e507220abc25c85390a220a024fbc117124604b44eb83911a6e0aaa4ebc4df1aae0aa24eac3e70525274e13d8cb693a3129c13d8c8292eb2b6c5ca88c384f6090a29fc27b18bd020e61e8c510106050214cc1e703ba039404d41318442064c139409596f204c404a81c38c9630640e281108263129c04a82e518fa0a64231853f026204bc0e1822e8a7f118c5dc8ccf184a11541918c270cb2051c0a68101027e290c40b82af056a0aa45df429998fa129c04a88c3023a309422a8c270cb2051c29f812d12ea27444e98ccf1ac2294414c832d02f234224e9c4550cb2274431c8bdd05323004196817915c9274652b8bee92eb192c361869908aa1964612866f1136244c47d8beb1ac2296a489c4550cb232745f3453f8c961b0c34c84550cb230943378bc517720c1c66783230a7e18245df453f894e226c1568bc9072214fa461cc7d012a30946138147029605340f886910d1e192c36184a7020203fc23381b3122625c408b811902f205dc0de81dd1186100c2d589750a76152c5f58b0117e60cb466744038b2616342018d3892eb16ac26c8d4891872f9c4fb89f9060e09cc62b82251185244e5e28bc91772152c183851b0cfe315a47dc8fb0a960e44698491192262444139495792ee25d4139493989ea122249bc1c50215248608e89568f03152c28d4759828e053461d81008da31e041ca453f8a961b421f9c36519550e56080814d183d070e0bb81190386335c0978463082e00040818101183a08846568273057b111422780f101ea0c6c02442b182a6307a0e1c1030202077411081ba812b056c04a82b108c608bc0e18bf1178e059457f82bd17d2115432c8817055e0ad452c813f003602041f942bd812a0ac40e18bf1184a19bc15e4393833e13d215ec275180a2eb20e1c15b03860af40b1816502ba14fc25384630ad21a5c31f864b0d86306422a8639184a1a743378c27038a2484087893907260e5408e8323064a138c2d5853b0baa07640818101036605340d8883303e60c2c18389b70c9d14fe25382bd08c6309422a864b0cde18e435f832309be13c429f81c51a5914fe612866f08aa18e435f832309c616ac192832907261a5c31f864b0d863064612869d0cde309c0e2853b021e175408e81d9020604040d9814d044206c4419815903e60c2c3278859126d0af61178463057a2b6429f8bb9199e309422a8323184e19bc34e8659106a2a2c61e8d35148514fe1178463057a2b646128c270cde1a7441a885915150af61968ccf17720aee61284550cde18e469741c3894e056c117846313aa27445df816502ba2bbc29f8bdd060e333c61284550c960c8c613866f0d3a196460c84df107e20cc41a84e5029a054455084b9187a0fdc0808a51023a205c15e82bb021e103c0e1453f984a309c337869d106a14fc5d243f38202040c1108124856302540ad89fd184a1154613866f0d3a18e432c89d3106a129c15889d707e6308c0b2894d0eb20c8c6848c850646129c40b8a991373314404280831956137a3accccf05d6300414f89b915322b941818081055e007c036801b0096021c071813b0eb1308e1f98c6b0533192c361869908aa18e44918117023a04b414c8c01999e293415c829e87e72f9c1f98ccf065a2bf24ebc64b0d32115432c815b17de2a845ee8ccf0646275c08b84df023a04b42728a51057e11e24e9c4550cb230045f88d3317d10ac60ad8569184a1154337863913a6308c0b282b119ca24e2642c2b305722a6461e8a4c9273333c17582ef054626ec4db830b060a10341c98c8487e7115432c8be71552295c667832318790ac622a86590c7230943378afd15ca24e449b8307199e0acc14082b1107e0ca419283f3190b32141ea4c238c961b0c34c84550cb2129c6118c6b12e2248c08b811d025604b4684888714ae335414cc3230532137c272847899ab192c3618699184a19bc2538ccf05de26e466a8d6294af2f9c69a8a569a132bf46998ae498d7115432c8bb91a662f12611c64b0d861a642538051065a318c4008ccf07a226e45dc8d6312e2307461149d3984a309c337869d106a192c361869908aa19640ad8bef15422f741838ccf107e0c8c1e889d313af2efc0b28aef187a358452849d393ae274c25389711056045c2a5812b18462fca4fec9fd175a27f404a8c25184e19bc34e883518d611a4612866f08aa18e46978ad110b22a0a635cc25184e19bc34e88350c961b0c34c827502b62fbc6358bbf02ca34fa659cc3d14a131ae253882b1906152c5f949fd84ea02544fe8bf1184a19bc602ccb704862aac57f830d144f0cb417549fd984a309c337869d106a27f24ffcc3d148527f632586c30d3209d40ad89fb13fe27f40b28243196e29a24ffc4a704ea20ac641854b196e2ab24feccb7151527ee65b8aa88a7f2294550434184ea090a19cc27508b902560ad8095045e)))) (q (q (ReplayFast.packedGroup 6 0x115432c8c2503861a74337815b19ce054c1ea8d6107422bbc6598aa087ab244c5f74123878602540a8864b0d32309439d869d184e2f9c4dd89b709ce0f542688cf906460cac19781231a8e2f721eac9b71376115431c815b07aa2f741958a6318010f560ad864b0d863094337811b022e06f408e8d4b19ee0baa1e1c09502a2115432c8c2503861a7433783d507860c1c667832307b233e45d543c38c961a6461281c30e761a746138be7137626dc5dc8ae509ce059c26784d119f2051c2da832b06060c34091814d1532153c00f83c287ab02540a884550cb230940e1869d0cde103c1ea8307199e0c8c19583d919f22fba1eacc250e762f9c5dc83d509ce059c61a440f812a054422a8659184a070c34e866f184e0a5c13b83d5060e333c19183d919f2051c0a989fa87b30c1c0ad816719ce2b645e281531ac227fc54543d58c961a6461281c30e761a746138be7137626dc5dc8ae509ce059c01284d119f2051c1978303061a048c0a68a990a9e0f0e02584770102048452643a19a96056c469434d86560baa161c42b06890386070817500e9094e1e180ac82a3054404a8c25038611a413a8003058605340a98101023a04bc1298a8b003e2b62161cc2503861a743378c2708d205240a3815b02ce339c117830305220b345c9425382ce18aa0a8c27502a2000a0f4c5a10db232a20a8c09504a607a461284690386192c34c873b0d3a19bc0a6814f02a60544080811d069a139c62c847705860bac17684b90baa15442a7832f064e0fdc487864e869b29ac0128a8484a702540f48c25184e1a74337814719ce0c345418095184a1a743378c27028e339c0e1830d004a29a20f4cc250386008400f8ad083871cec3378c27066205ac0d2cd4d028d050e0b286d0812b069423181c3012a050c6128697184e18fc0a4814b029a054c0ad8105045e06cc1ec81c50361061e0a98cc282870694231846b038602542b48c250c96309c337869d183207a417582ed030e05340a981430202047409784d8830f103c0a384bf097a0fdc0c3834d07aa062c669867c83d30c0c186830704a6118c42d829107060b4c1d08101020608840dd826703d224e21d0c11d025e356c1ec437188c609ec3338ce3059a10940c68291070219220d2c1a503eb3094337830705da115432c8d25012906960e18095034a3094613814902a607d4129ca9d13a62e820facc25184e05240a9814d0296056c34b863f08d204140d981b1037a071458f811b04a506960d2837083e70e440e0c37906e506966128c27038602540d28ba107ce230c4e9837715d22a741c88153061a051c46d816517790696348868f0c961b0c34c8c19184a1a743378c270386025423483a1111a0bac17683d1081e07040f98147163e054c2b489d306ea0ddc1c18391156a152c0d241f3984a19bc17683d10286344446d41c1911a07d40f981f1038205340a981430202047426cc93707b32e5c129c9d3151d07061e88569190e12fc2ca83f70b1e0f542d5867b0c8e1b5c2d0854b0a7607140e0898d04a50e86181830d189a216c1c18ab513a62ed21b8c3711842070c04a83a1028d0dc60e18095184a309c1b881490743054c55989d317650dc60e181431766070c04a83e71186274c1bb8b0715660e440b2830d11b62f2a165c469029a04140d98303096e216c1bc851e843b11a413d8383031a0b2c164885507ba148c1b885a30741070e04a827b094e070c231845c8387087404a853f0386129c612866f0c961a6436186910d1e309c0a3814b03e2136434e883508aa196413d8c830b220f6226cc14d0a9613641e8883f096a12dc23b89210f01164618382ed07a2164c2c885ab0b2a171c25c44d98a9613622e3c37706ea0e441bc853908da0a0226cc5930b2216ac2ca85390a320e441bc837087b32a7c4e98ba2866f0e44115c3e706ed070e115821d038508ae10e80950a7e171c1838c25199e309c337869d02960bb441a83d10646129c18381f10b22165425c84e509be08ac19689b912ea05e4569422b860e129c0f885910b2a12fc0a6822b15462754542422b93a62e545d38307045619ac68d422b82f225c40f8830704f6129c64182e518821a9426c84030b26163407f83d90b2a04b42d484b90456139426d8337011e0c6c02744d989b2325a2e3c0950a7e3094613866f0d3a20d452142618056000a10ec0950fea08740b28c250cde115432c89fd04c10d960a68c8e84c314fc612866f184e1a7441a89f704f62b3c6188a80843b14fc4e88c250cde309c34e88350c961b0c34c84550cb2056c25389d70e0e20ac1838ccf1ac220cc1768323029a0f4427184df0b8e139425c85950b22287c0ff82610432087465580ff06ca0db408e804f08f20acc5284a1f9186274c52c8a1f14c704b408b482b8c961b0c34c89f71056295e5c789f79186274c532470782b614fc4e889d7184a19bc613869d106a192c3618699094e01444fb8307199e0bb4191832d00b2015c1e884e309be17142e384e5097216542c88a5113a603940ff826119560d941b6870694a32a9469d8a8893ef30943378c270d3a20d432586c30d32115431c84a713ee2944415c82b0a962e8a4fbc9d31a262a5a4ebcc250cde309c34e88350c961b0c29f84a713ee295c1838ccf10660c8c0a684df0552275c27c80ff14b7098413381ba94b3) (ReplayFast.packedGroup 6 0x15a42ee85d904ca09742b9856b0402212a293c87f094211b42b482af0bba176c2268443087a1e4429384e7096a222418d89230f9e0fac45883d90cd2309450085e70cde20fc4d147cf86f2113422185db0bba222418d827d09420d3c3e786770cd21a44612868f0bce19bc28c8a13107e26aa424c62b132520fe25085df0bb20bac41f83230aea31dc27047cf8ad217742ed85d904ca097442485408a4f17742ed84a10ad21764226844309ce149c44484bf06361a7413e8923184a0f6433b88b1107a1502293c303060e0a442ed85dd0f9e271448989990cf603dc27e8527138d19ee2508669184a179c337867b1243177c2ec81470d6e0bba489c4a106f2244c4e384fd0a321a3c34849138bb617743e788a381ee149243fc46d0ad20abc23585dd0bb61134221826504ba244c21589b5063609dc15f88e3055621fc444827f1146212641e88b10aea0804424487f8ad217742ed84b30b2e12c43dc89f1007e15b443f883d11be149a489c9131242125423682af0d2e1a7c49183790a321d9a491c2750319248627e87669227165c3b3490f83f2052a46bc4a50bb6176446b48db98e20baa46bc58b0b1a0f440f88c7291a7266415f88d68f230abc2ee85db0af611c42368790916704b4080486389f6283461f89f890c313ec22a48558226150a41ec443087a0dbc1f547898ca60a023b4c4a50ed11a8e63686a28ed333d4175476793d20d3c4f846158a9627c2116c767045a15d430a47678bbe17742ed87670aea15b4422884908de1da23b3c5db0eca20d423787890ade1d9a41ac5dd0bb622c42b7883c8cef13f433b48338bba17644598575109520ae61081448c2f185c4d448298aea176c2ec88289047176c2ec882310c615bc4304829905215b441346778a0219da407ca090566277a3fbc9af093e285a3fac5dd0bb2349c2a047878bb617643c347f185660c5229cc54b0a711f8624f81468fb71f6c50c47dd8c720a7a3edcc3f14051f6624f83148fab338450a47c399c226b23c3c7870b151e7e61f89bc8f3713ec3cd47518892110c1b783888e5b203c36fca1b09f61b7a392cc3312911c1e61983488def140c36fca1d187e281a36cc277089a09bc65b808c8da3121c4d346bf8ca60a12266c4cd0bbe17742ec87248cfb13143f9467b8aea05222eac5d50fa9199e1d782ac8bab177c2ec85d50fb51926137826b04ca097463c854d12fd191e4d5816b1285185e4d785ad1359175626287d88b8f25a42d689668b6b283c2d68a0c8987130c22a45a3935a269c2d68cd70ded16562528c528b23192c34c847a8ae31dac2b8457798de0baa2a7c331065624ca29fc26f04d6099412e853f0a9e24ac4bf85718f1a319a2a7c54d0d76319c4cb454d82d6059c493453f933a33a435d89e48787177c2ec83c28a77059c60f44d987a207c42c744cf8ad615b461c44cd8866177c2ee85d90fe213143fb442b93da273c15989b4881f309c2848c24881b27944e582b3141d100e337856b18490f662b8857700110f5625285db0bb20a0c32b86590cde115441f84fd07a2162c50b43c3872a185c3cf43a184de09ac132825d122a24241598902872b10cc2ef85d90f7e131c3e143718bbe17643a884330fbe13143f042c385660b0a197ccc7053d0b2e2f3814a85871f7414f421d807e15b4176420b87fe0fc20b4c22702b1057e0cc84f482a300540f580ac827b139c68684bc82170cc40b581a481ff24b449784508107020c0918095184a309c0e18151028e054c07f84630da2295a07fc095184a309c091808302a2052c0f8814702a6053432586991832070c39d813d1246139c26785ab0216047408080ff08ae119c201410b821614cc23b413d812a048c0418151184a070c5dd813d19f1054661281c30d3a19bc13d8167027a339c0a98ad4827b09ec6a94083812a020c0d2832b066204f42348c25184e051c0a986d119dd04f604a812309820b941b8808308d230943258c271832051c0a68101023a24dc0418095184a309c0a38153034a0cc4091815119f22b6c42c8a8c8107087404a816b02ce3094337869d01060cac56b88591512054c6784083812a048c10e80830d221a3c22a8639184a1cec34e866f184e057c0b5816902ce11a426082e505de0bac1e88303061a0c2c182885b0522034c68a8a5906f20dfc1c082d3065e0b2c0a48c8703e20e540818105027a02b445b858f0b561334258851f0a32082c0eb854d05861cb4075864f081a1b145c84395836634e428f858f096216ac266432f8d7e2f0a041cc250d3a19bc0b5816702b611a40a882eb19ce0c8c195814d02a62b5c080810515120794041421d85ca048c04a84c106e205ac0b3815b08d215a42968c250c9619bc34e869902a20bac673883f06460cbc19384c9086605340a984b90202041452c83f7023a07941ca821d07420f0c0418a8c8787152c23b43a18972174c5e68cfb132205c423b86df07721a2a10ec96b04390e56296892515b6087423b854b15b90546348868f0c961a641868a59060634545ca8c4d1731048e091839502a106966128c270cde1cec0d24395825e08bc0ad8463072905460918463012a115432c8151199e0c8c19583a1192e2efa0a8c0950246118c0a88bb90743059c368412382a202541e18123060e333c19583a119f20f521d0cccf06560c8c183864b0d86)) (q (ReplayFast.packedGroup 6 0xe446218724812f02bc2358097081a28742a580ff943602de1a78a06812f176c00283d10bb2163c0f8846d001e17742c5849108b6129c04b854b0a6614bc05b89e10a4a06cc3348641036102de236800f08b6129c04b85310a96113421e8345092211ac2ef8449016e1ef44cf89a913560cac1a783b1112102de15c82b7056611b4007852f0a621544226843d068a176c00283d10bb2163c0f883b9055e11ac22484430cd2192c34884550bce197c3528671016e053c341814902960a440a9815b0db603fc61e83a0829f0abc148842a816f003c20885cf089a110c181831f016e23044f784b9111a12f42db83f7042a193a05bc68305d6052c195815b128230f44764097889a10f41a2846d001e001420883b9015e177c2ed85cf119227cc4f18a1518b60adc632889506060fdc138868b04761b942dd400588da003c057844d088610f4002852f029e025c50e89f3135a278c15982b9139223c413a845d18ca129c181831f142a0d1462d827102b605ac61e8946812f053c002845308d611b405782af0bba176422684430a820e4405b8097081a27941488303063e310c42c8948812f30dc04b4213825a007204bc0050bb217742a08543029e11ac2368473055e176c2248443182e073c04b852300fe084c128827507150946224844304de097422e84a70b1205fc1f0825104ff22941c54251889a110c137831f011a0abc148874e842711ac2ef844d04de09ac379872b0282006465b8243011901fe2ed85d9088610f4132807e816f17642ee8541055e10ac65289e90bbe176c1a7836f016e27c428988ac829f11b400780050a5e17742ec814f19b627ca0a7c00508da003c29787c3000a11b4007852f015e0abc6708a1d029e114c154832305de19cc2f385db0bb2099412e82130b1e07c40a4815312361abc0ff421385560dbc502414f801e14bc2ef85dd0bb611342218ca50a460c6c6628a190a122212058c26f04ba05fc2ef89c71326284c18381670fc901fe1f689530b1d0016236800f07720abc23585df0bb6173c2268449088610f4137826b04ca097406380b10d2211543528671097212ec18183510522084c06c814f02a60944183830b12060bbc1918419086a1bc415486db13660014631807f01fe0204390425188d60abc18182910bbe176c456842b136a09fc44f82ab06de27a2058c0af018e0abc235844d087a02c418184b7052203a406c825107ea106c4da830f121a0aa422e84a70e0d106e183866908aa179c338814705de248421989c487eb10ac3348455060e179c33889b305de248419589c484a3176c2ec845b0bc503a64fa8307139503664cf83071331031e24b8499133d02c662a846d055e113422180b1063632943b385dd0bb2141c2a5851313e615044f480b78bbe09ac132836f0376201a058c46d055e11ac2ef85dd0bb621f4148842b055627a461f836f0a4618544f940af8bba176c2b48527001e1254074856f0ada15ac2cc859b0b2e02bc05880b7018e315429189f0818f177c226844306361a44620887d001e17742ec8379107a150443c8531050e272205bc0b7069e31544f440b798aa27c2058c00f0bbe17742268443087a22ac421888307e202c405b831f0e961d7c016823d0836031c37a861c815f03a4293800f0ade15a42ef85dd015e1f3c42140af855e149c18180e90522125400780af0832036400784cf1369036623582af0a4e0c0c0748291001e02bc2d78cc50b2e17742ed844908860c1c21589f1187e1c8a057c2af060603a414881d704260ee41a885990b9e1a140578c8901b1084e45f83071181075e317897281b315a41578527001e03a42b685990b3603642cb846b0bba176c0eb8307085627c4291883d0555075e00785df0bba176c2ec89b5138e0c3429180c7107a15043a385311989036618185df0e920a44063830f061a26d2057c0e90b320ee42e783510c9a18943458473096e165c293800f0ada0abc0eb80e90a4e003c2b685df042602bc058875d047a0362109c30301d2165c293800f0ada15bc2b482af0bbe17742ed8765052233142988839107a148c41b827f138d075e36686e5001e15a4221843d0a5a03b412881d70b7e130410983eb04f6327a109c5df0e561f1407b880681d31254293800f0ad2177c2ee85db0b9e110c21e88b5077212b41f588ad07b215d420889770d22211435284b909760d441fa80e90e9a02bc2f9876081d303a410980350c4517ce073823d0be51bd631280d8847308e421a44ad8bb6177c29386f508ba11ac157857b106615a4226844304de099412e84ad106a2114101887f13a6056418f87cb1036221243fc2af1a2d20d62ed85df0a4e1bd422e8569095a11ac1578833092a110c21e85730aea1a4445686a507e212e425d8d17055e15ec40dc9d31186176c2ee85df116a003c226826f04ba2004046817d0e42044c019881b0a66246a419c5db0bbe1bd424a8569055e17742ec844d0892110c21e8c3f0a8211743e788450ae615d434888ad0d4a20f425c8923113e09fc21589b3061a318c1d08c3301fd20be2b487cf84ca0974100452790fe149c23684e70966165c25887cf106615bc2b6884b0ad2099412e82010ad217742268443087a20bc41a831b069e0faa419c569089a110c21e826504ba00fc18d884b069e08041f58832909726ac33d8a128f9f) (q (ReplayFast.packedGroup 6 0x148c0a98449088609bc135826504ba244413f894c816f129c46b804582b61372021c0430bb603fc24b85df0bb20114612867b184e19bc0a381491242056c0f883d109c2163c1918c53016e03a2022c04301fe125c057844d087a0d144b1846b089a11246128c27028e056c03d82e106e1010e2ee80ff092e02bc23585d9089a112421e804305ba0b8413a834f08ba141405b84a7068a2804273800f00f6051c31b86350d321aac3528475194e12f4297832b18b60c342a08045121101ee137826502b60e540ac8a63187a1532021c0af0bbe17742ed804300f621ac10b886680f717642ee80af0bb614941a183b913c6150407f856b04a2139c10b84b100f62142128c5df089a110c13782650f560564022831b13660c1c4274043815e17742ed852506860ee428380ff0bbe113421e8043042e219c2b5825109820cac1a2885684a3177c377845d00f6213c14882cb060e129c4e24217815e17742ed85250686139c23782170f5e03dc3b94217877217742ed85250ad612c403d87a900ff03dc3b6407b8bba17642268443063e0c6c13a845d008a15041288a1c808b0d3c13a8449087a0ec405b8cf3196e01fa021c4970bbe17742ed826f04ca21943d6886b09d6139c27681590ad612c40168851008a010c3a1871b07fa085c2d086d70dba1b842f6855700f6105436743b98bbe17742ed844d0892110c21e852d0a6a14bc42e886510d60ec4258834f063621421a1c5d90c1a03dc3d840ff868627cc28180af133e12644e780ff06460d0c4f9864b0d2e197c34c869f07ee27bc0ea84a713ea0ee44f885970a96146c23d83e18366047408143b9815e273c1a189f3133e1264325865f0d3203fc19183f713de177c2ec84e107c2075425389f502b6115432c8c25184e17742ed8443087a148c1bc83b9001212c42598281007e05144da828903e215d41a783eb10450ee60ad89f3139e0ee44cf84990bba176c22684430296051c4f4856f096a0d3c18d888887ef02bc27383e1801e11d41dcc53105410d0e07f8323139e02bc3fa899f0bbe17742ec866518da150c0de82c1130e04440ad816709c227ba160c5dd0bb21dd207fc99f139e126405785df0bba1764226843d01fe0d144f784e7001e224c16089f30a820e4414d865d0cc21a2439d8171194e047419cc15b02ce045c4c342c18a5e14c43be40ff933e273c24c80ff13ea0a7c32f85050c9503fe2538338815f177c2ec8083015e03fc25384dd09b6056c19182c1067331a44f442c188d6235c19c87bc829f235c4ce40ff810600142ee85d9089a10f4137825d068a03fc266817f0eea020c137825d000a113421e834501fe13340c080af08d6110c160842b1aa2053a160c4cd02b6124c2ef85dd0bb60b0462d832b09ce267445a8503184a33e461384b7028d0b062ef85dd09ce224a07fc44d010610f41a280af055e11ac22189df101e27bc4d489c50572125c476829106060c7c07f8a150a06025207fc4970bba1764137825d0a82150c1c88c43128230f4040817f0226006a057c083015e0abc235844d088627d420682cb05220c7c4d784970bbe176407f8c2518a6309c1918cbb09c2056c503814b13a608ca07fc4ff01fd020e05782af010627d424b82cb058230fc50e8503184a19bc68d42cb86060a4407442c1815e281c041c2a710fe280443f8005055e020c2818ce11409020e27388af0212020c612864b0e761a64653847702b6047408b898902ce1f0a084c497092627ba041c26f04d6099412e84e7115e3094325873b0d321b0c1558ca708ee0e440ad811d0a7a045c084898712fe333c0414251894e2852063c78d1281025e1d4807e800b094404b846d001e001420880af055e11ac2e7826f04d6031c16588cb0dee265c1a1814111e61e441fb82c0868727d41a1898f05510b2e1e885db0bb2163c132825d03fe09dc226843d05520b2c63f434386060d5407442c18cd231b41dc847305821a2c315810f0dca08ec21a42cb8bbe1764137825d0686129c0be84dc84a3025c15782a904ee113421e84ad07c212b40ad8097055e0aa419180af068609444fa86f7135e1fdc0d28a1684a3025c15782a9068612b40ad8323000a0f4423685db0bb2163c0f88251133e27bc06384d105961aca128c5db000a0f442ec858f012e09dc128849108b909460f884ad012e0abc154834304a2056c191846d097626a44698291060609c225dc14b0c6e18ec355867109a20bac181830705222712256c097055e0aa4226843d097612b41a444bb812e094415782a9064602bc2ef85d909ba124425389f50dee23cc15f8c530d7a272a256c09702360abc15482ab068612b413b83a9048601fa256c277193d0946157809704ee094221ac5330b750f861a484d708b90946096810111be040a04bc00507a211ac23685dd0bb61764132825d012e09442c7858b0a86116c25383e10a4a07fc2268443039e10d465b831e886b09bc12e817f055e177c14886db1826237c3ce87e487c309442ec85db000a0f4404b858b094e12442ee85430b1e07c423582af0892110c1f08c17039e19a42f38435071a329221ac7bd1826052a1fac15b0c8e30f418f43e1986e025a1d0c16b0fd10d4642c8940856f177c2ed88950a12314a128c09708d602bc15785dd0bb2113422189f5081a2794063827505220c0c18f845d0a82) (ReplayFast.packedGroup 6 0x15c48b816b1201015e186815305ee26a2025c26f04ca056419889a90be21c3402b8796808b141c24b804300960364022807f0646333c15389ca81b311340258497008610f4137825d0692060405b80d9066227144d48a1703ea1f5206cc49701b2333c4e240d9889a110c18d84970bbe139c08580d910e102de2ef85db01fd012e02185df0bb6113421e826f04ba012c1a48181016e03fe27d87d509ce0cc462784cc816f125c02180b7066226a450b80950fa902de24b8c5306160c1424b85df0bb6173c612864b184e19bc39d869905de0f4405b88bd1352139c2668819194e22542aa8553082208ec0b0859f0c9d02de24b85db0bb2042c50b858f03e231640a4404b808602bc03f8323009501fe2838045092e192c3618699184a19bc61385df0bba1764137825d09c2136c0ad817d094e26bc0a3814d11f6040442a8a1c8097141c02284970d2e1a7c32586990892110c6298303052a0de437182a7143a30fc1c64045854e1b7a021c0af08d6177c2ec844d089203fc24b827f008601ec022804b00fe138426d815b094e02dc181829110b20b840c289af12920cb414f865d0cc21a246138c59028d06162ef85d909c209bc12e817d092e13f40c2832d06290616495867b029a22ca05bc5d90bbe136c25384e102b6125c05b814f12560c944a4414f865a15da05bc5d90bbe30cc26d407f808a09fc226843d07ed012e13f804500f6010c07f846b089a112421e899d016e0c0c14882e1029e0c8c1a3801f00fe02044f2804b09fa053433d414f933a125c2ef85d909b6129c14d89e4816f267403d804301fe125c2ef85d9016e136c25389e509fa3094613866f107d02de03d804301fe125c19182eb0cde01fc33189e480ff177c2ec84a709ba056c0a7404580f6010c13f80ff015e177c2ec844d08860c7c03f8323016e26744848185061a054c25380450ed102de24b85770bbe17641868901068602dc48e435182b6235a1a1c30d1202125c14d407f892e177c2ec84e109b6056c253807f061a1454480829b89fa192c33d869918b101fe24b846b089a112403f82e10536240448e832589fa309462a8c270aea052a14dc26f04ca056424b85dd0536165c4d781530f72103c0a3429b84de09940ac85df0bba176c135825d11121eec442846f02a626bc45984fd0c5625fa0c2c26f04ca05642ed899d121227940a9830d0b2e1eea03dc04301fe02bc2268443087a0d140c2831f00f60fd4186890880f709bc132815908d6177c226844905360cac17b839500f60b8214dc26f04ca056424b85dd0bb6173c48b85eb1352231414d8153007e0c9419487bb06a21ee20c2c44d087a0d14021827f01fe02bc23585df08920614170829106060d0c1ca846b089a1124170849705220c0c1a943518b2e16742a5855310de155a1a1c4970bbe17742ed899d0f6a277c43388650772215a0c2c5df04de09741a18185133a1ed44ef88591266060419883a0830b01ec1a884970bba176c0c284b509621f0444c846f0f0603dc402829f0a1a1d120c2c4970bbe17742ed85d9112622542a58509142a3094325866f0cbe15041c886c480f70c2c18284970bbe17742ed85cf09ce0cac0078893112a15542a984b70a26167c28487bf1006309432580f70e76197c3bf8ca719d6061411d807b082a22f432743f5892e177c2ee85db133a1ed44ef8883110a21c41dcc5970a1210cc67c8cba8687125c1a187b513be0adc198885912650ade2ef85dd056d0d0e24b834306a70a6c1a8c32d06a10a6e2ee85d918a60bac27d866d142a197c2a0839105350d0e24b85df0bba139c19582b7856e224a021c0ff092e010c057846b0bbe11342248443087a27841a982e107720d0c1a28a1309ce0cac43883f504e10ee6235844d08920d4c17080ff008626ac4f0827f092e177c2ed843d06060c3448c83b9068a284c273832b112a12dc03d8d45194d0ee64d589e10bb6176426083b9184a192c613866f0cbe34bc4a1801f0102012c0a6884b0292248426c8a1a8773113421e83b907ef21641a343b98bbe176426d84a70a0a286a1a9c04304fe03fc24b80af07721af41a1c9ab13c20d4c1a143b993c2177c226843d068a284c1cac4e70656215a1a9c9ab13c20d4c191857686a7177c2ec84e109b6056c2538a1b0ae60f642f443438bbe17646128c53184e19bc191832b142620fc26d84a7143509fe07f8043015e11ac2ee844d0892110c18d82dd06860e4413f89c7060e00fc42885311972286213fc44d08860c6c224846b05ba17742ec807f060e09fc4cc835309f615046624353892e176c2ec8c250836309c1e8814903e215d42c780e8868702bc22684430636112423582dd008603fc4af834300fe0c1c4d9899904fe13fc1a9427f8bbe176c13f4353892e192c20d865f05ce0a6a03fc5df0bba176c427885310a20944289846f0f5201fc3fd434384f61124226846b05ba125c137826513c2271c18382510d9e1ea44a182cb98620562021c0ff015e11ac2ef85dd0bb61134224844300860b2c1a9831b13320b74183884f10a21ea423788a30ed90b2e021846b089a1124165835305b90b2e02180ff015e0d4c22684430636266410bc30704a1010e057846b0bbe176c22684490886010c10b834f06360b74128827f896a12dc43342518bbe176c42784b310a5085e2ee85db0086))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec240844d08d20b8c096826f04ba05fc00984570bb61764132809700e200940ff858d12f608cc05a40978892113403d80e9090211a416e84590312000c05c8cb5012d02e622b80b8812f04f403d80e908921204226846905c6023c07d812d05ba119c0fa826f04ba05fc07c829b023a1cb404b825109260364324810906621f4c424425180f611a423382af011e115c4f78a13138a17ac1ea41f58892113403d80e9090211a467082dc831304f4047845904c104f6074844900f61204226846905c6004c07c829b088609940278caf01a1042634a89f480f703a407c808f00f604244f780e9023a1134221843d08d2119c2318c9501f626d44f889ed09ce04f40fa830f0d2224343448479057e10ac47182a9105a0d22076c31f10b20c6a058c44d087a09bc12e834903020f0a03dc46308ce03a4047844d088611a464a80fb00f6282450589c3060e03b401f813d10c633840c485b480f703a407d844d011e110c64a80f908d202c403d89c5060e08ee09e823d08da08ea11ec5dd0bb6222425987b8842b0c24629407b816203a407d844d011e110c64a846908b210f4137826b04ca0974273807b05520d2409e8307061a30c4481413d8bbe17742ed88851106144c3fe40b1847a11340478443192a11a424b80e91426271c15b84e7060e04b4007813d04a202c43de82a905020c8c10a8a1a847b03a407d844d011e110c64a8469047a0bcc17b84e7016226aa17bc4e703eb177c2ee85db03ea202c28688b485e708f4226808f088632540748469025a13fc15bc5df138e23bc2738307057e213a14dc08f089a110c145831a850316b43ed427f8bb2176c22b8c60842b17642ed84570b160f4440641f58bbe17743f541e990b224520ecc4d30a021ab20a2cd1905dd03a6226808f08863254231846708d207d424985df0bba03a44da89f113da139c0ec81e9096e0514284850f0f9203f440441e993da27c42ef85dd0bb6113422488b50af6152c16e89f3187e27a20a2c08f08d226d4249844d0886325423389f108c627b427381d908ae176c2ec84b70b2e27d42c681f1184a267c6138339028907662ef85dd051a220c3bb85090a2211cc3c440e9889a023c2218c9508c6119c23481f508ae177c2ee85db0bb203a450589c3060e00fc076886319c228342d68a0f0b1606244428883053614c43a88878831317642ed84570b160f4424984c50bca0ba2076c44d011e110c64a803f08c6119c50584930bbe17742ed843d068a207443a82eb10e621c43388509098503a62338469011e124c2ef85dd0bb6139c0768307138e01ec07488b50a961e7c66240e9860e11a423389c7011e115c2ed85d9096e165c074858b07a21e7c66284fb08362662076c4e7001e11340478443192a118c23384690926177c2ee85d90b9e112414688830eee0764239884f05ba09fc463828110ee0edc1fc8189143203b42a086cd181e21c420c83270d1506260ec85ad0b6e14bc09e8215031207a2140c9c70892110c1bc8389050230fc32c8a190a5e115213fc5df0bba220c22484430a960a6c284851107121a4461f8c41050227220fac08f08ae17742ed85d9089a110c4f7849703ea282413f8a150a8211a42338c95138a284c183828d0b2e285c2c5858d07a21d440f8829b135212cc277429b8bbe1774441851110ed0a362ef85dd0bb622143bd846f111109fe23481f5141208f404789ef092e177c2ee85db089a110c4e2831b060e119c509854b11121de44418691096611c462087b9050203f428b87fe847b13fc2338a12847709443d441f5811e27bc22b85df0bba118422f848f138a284c157830707aa26a20c2c2830cb2125c22a41619a1a12fa047c08f12bd042e00485df0bb619f43f640ff8d3a12f206cc949128e16b4007800909ce165c49e845f1285025e4d48617012e003c22f86f8812f26bc30b87851355023e22b879308b209bc132825d011e07542de82030466025c0c0897b016b1c742ea409788b23362047c4570f2611642ef85db089a10f4132825d011e0ea410080030052009c01182f305f208cc65080e5195a02cc05a846908c608cc132825d0402177c2ed80d9108a20ec60780970ada103205ac7a30f4e1e943a983fb082215b411e80b481b308cc132825d0402176c05bc4b50c21025e119826504ba08042ef85db104a209c2588820811f11641bb82f9000501ee260844d088610f4172834500f6023c1958c9508d220441fa408f89820b9403d844d087a0d14273846b0bbe17742ed889511261444289888f10060a3407d86b8808b1134221831b0606125c21e83490bbe176c175866d0cd61aac352808f09ce329c0078895056e12f462986470ad61194022408f889a110c18d8469089a110c18d8303092e09bc12e8181087a0d242ef85dd011e18640b589a70076121c4ce82af029d023e226844306360c0c137825d04d609940478769134e00ec66b899d0ae225fa047c78d02d6335c4d3407f8bba176c05b878e808b113421e834904de09740c0805700860aa40228497015e17742ed84430c321e3408b811d00fe0c0c18d828905d619b434c81710f1d01fe137825d0302113421e83490c32053403f89a905ee12dc423407f889a10f41a4878d055a09bc12e8181023605340b58a1714c6025c0478cae80af1134221826f04ca056418f85d70c32) (ReplayFast.packedGroup 6 0x17c2063c44d08860c6c03883d10aea256c2b480a70c6202a44e981d6814f010c13b826504ba32dc101407192b612842b48043088610f403883f107d630fc06380a70a0230943378144814f256c0218277061a32dc48d407192b612842ed844d088601c418d80a705da00fc2018880814f01c44ad80a701530c1c4de40a780d215a44ad80710f9e1d940218c3f09ce0c1c25a89c50cee19ea038c04312b609f406380a9187e19dc03881f10942029a038c26f018e0c0c06c826502b2176c3b280710165036606380a90ad2176c3e7876513a608cc31940c792b612842828c548153256c137826b04ca097418680a91221029e0538c24815309bc135826504ba22944ab40a78da6309c0a484b70b0101a6034832313f232d4021406992b6128403482eb12f20c3448a89d313f101a64fc866f12b612840218c3f01f5010e4ad80130bbe17742ec804300d2041c06c80a7134e276c50784a501d2056c05484e10646031c336866f0cbe0a8c1c8854101f7184c50640c78bbe03a40ad85d900d2041c0098043014e269c05484e10646256c25280c702120baa074c013008603640538a0f134e01a4083895b089a10f4137825d01d20d140bf881d0d7503a603480130086029c4ad89a7094a036450780fb0026010c053895b134e129406c8a0f029603a42b985e481f717742ec86370bce306408881bd0a862834280866881d3256c0098043014e269c06c8a0f018e042441f40a7818e029c4a640c781b201a4083895b0026177c2ec844d087a09bc12e834702fa138407d813d018e14fc4d440d981b201a4083895b0026113421e834703aa03ec09e80c7133a15c449540c7820e09bc12e817d0bbe176c06387e90fda12cc074413d92b6153c3b5894081f701a4083826f04ba05f4226843d068e004c021895b134e2074054861901f503664a680a70026010c46189f8814f009400985df0bba11342248489090e04fc45082de80d3256c2ef85d9089a10f4137826b04ca097406c8323068a0d1c03484a7110e13741a8897e80d301a409e8cd7132d01a609e856919ae004c2ef85dd027a121c244844d087a03641a3895b089209bc135826504ba25fc09f82df04ea2164001815900d20094053413d889a10f406c8347068a004c021898b134e05e40c4815314c6245442c813c8313004c021844d087a0d141a38887094e283c4ad89a7064604240fc86288213256c183830d03d2270a06cc013008604244c581f50312036410640fb9412269c137825d127a06040b580fa83ab129c0ea420d8026010c4d3895b0bbe1134224844304de099418d82dd13860c1c01f87b30ed221c4426815902b6131c40786db187a20020c4c0130086276c4ad85df0bb2207419684e102f224f206cc27503ea004c021826f04ca0364459818902b10366009804313b6269c4ad844d0892110c170829106060c7c42c893d01b20cb40ad876883eb004c02189a7029a054c48a88b3027a09d40c4ccb712f104f6226844905c2004c021895b08860c6c4e186db042d04264ad80130bbe1774226844904de09ac132825d0912121c66b897f027e0b7c084860f10b22614137825d02fa249c400832d0f1a1862084ccd7130a0974135826504de25fc4ad810902fa249c400832d0f1a03ea084ccd712b6042418688ff0bba177c0098489027e1134243844910b20b7a084ccd712b604244c488c312d904264c2825d04d60994137897f02fa249c400832d0f1a1da203ec391037a01f207dc5df0bb61fb4074c76909621fa206cc0130086276c4ad893d065a113422482e1087a0d1c4008a0906e2011414886da818f153406340b581a21882047c1f9185101ee00982a680cf00944184013811e256c047844d0886325405a84570bb2177c00984db064613740ad88d700ce11a4233846301b201ec1838067011e075c4e989bc80f7129422b85d90bbe004c26d832309ba056c46b84c10bba173c3b482eb007e053433586730d4a179c0a5820d046203a44658a0f1436223403d84110b721b9c3288555047a220a074c1f10aea025a06cc08f08b2110c21e8cb707e102d60338c4912dd025e2ed803f110215bc3184071896a156a033c4570bb2177c00984db064613740ad806711ae176c13f858b07ce268a033c067088610f4047807107e2113418f8497016a025c06c807a812f019c04b40d980ce176422b85df0026136c19183d918a502d622b85df0bb2004c26e8265195901ee2ef85db0641019e0338071811e1134221831f08ae177c2ec801309b60c8c234846708c602e401f807100f6282c50d8497051a15ac629407b80f601c4047844d08860c7c23480b9051a165c04bc4570bbe176400984dd02b6136c19189af123a054c3b4407b88d202e423185d908ae177c00984db0646283c24b84fd18a501c623480b908c6119c047844d08860c7c2ed80f900e2282c48a8a0f0b2e1eec0a989a680e303ec07c84690172118c047844d08860c7c224807100f604b41718097092a13f405a40b984de09ac132825d061a0c1c48140b58bb2115c2ef8013131e136a04bc515047501ee22c824304de115c2ef85d90026137412e817c80e30474233846908ae177c2ec801309ba056c26d8323138e125c18382eb0cda19ac60c8c411ac223bc096810d1325004e226808f087a004c1a4894d08b2090a009c0e90892)) (q (ReplayFast.packedGroup 6 0x10e1df804281d3066c10d801281cf03d4079812d002d036610080ba819b0ef4064c4250075031e2e085408173137427188e9022d02de1f182fe816b0c1c17540b387821592058c4a7082d02be1d58372815312640a340a7879e07bc0564099813200c401a870a81331ce401986fe812f048423d86a3021d020e1df83cd013d01fe1f1837480e310042038374800b0014098406b800a30b2034c0050199012e00283dc808b00140fd4043800a063a01fc005019100ee0028450802700141394009840a09541034005800a00242558786801f0c0c19182fc8013001413c801308ba002400284a912c500260028279002611744b4803f0aea125401d800504ca097400485970ada003c38c84e709660bc402182010e3a20aa021c0130bbe17742ed8449088626ac4d38523090e0a242d18c37071500264b4803f0aea177c2ed826504ba002402584c10012011430b80130bbe17742ed826f04ba01ac0bf80430fe60c8c27380690da101ae2ee85d90982002402287750c2d01a62ec85dd0a821304137826b04ca09740bf897f00861f1c152899c808b25a401f85750982125401d800504de0974034804502fe010c1788c7b029a20aa022c969007e15d42ee85d9008a1dd403540458bbe176c132825d008901ae00484e719ae16d2034c969001200fc2ba85df0bb6099412e804b898e011610088448087211c085403f84ca097410089690bba176401f85410086259c2d68719000a09e400985d908ba0bd40fc8840808701144b4403f92d200fc0218045935a1ac42d1404392d212540fc803b12d2309436985c70b0500fe2ee85d90a86099412e82010982110c21e826f058205fc61b89a3013200fc02183ef04661f5a021c00504f2110c1328029017632dc06a403f986e304201dc50512d10016022803f00861134221800500760c7a002c045007e010c002895b0a2a00ee357897c800b011401f80430dee012c002803b139606144ad404b808a020c01d803f008a0abc4e5803f008a256c24b80430dee32fa01dc045007e010c00983550886099401d814d135e054c48e86af016900ee022803f00861bdc01d8a0f12b6125c2ef85d90d221a9425e84e7142e115433486710bce26bc0a386b705d50016022803f0026177c2ee82af000a121c5074045808609dc001804b003e00940da804304ee000c025802500d609bc132801f02b2011438c895b0bbe23f44bd896f02a6025c3db404b8086004c153806904de09740c0804312b6099435786d902b2012c186879d0bd624040b588f680d3010c226843d069232d412e85db0bb2110c13283ed03fe163a022c06b00d2010c2268443063600ec4ad8497087a09bc12e8349030201141568cb5128224f449583af099a139c4a38071001d0116021844d08860c6c01d895b092e004c21e826f04ba0d240c0804505520ab465a89a914120a241d7807f02462852022c3310089025e26284c70ed1020e01f80430026177c2ee848710a2020c507405787ce02f2025c26f04ca0564226843d04ba0d240c0804b11ee250405881531255012e2268443063e256c025805680f7054c31440718a5e048a035c07b008501a6226844301d900fe01f844d0886010c034803b0636256c38c85ad00d6331461f80a880d701c401f844d0886010c034803b06361c642d680130bbe177424382af091204744ad84a10ad210f4035809707d630fc4e489950506195432b8c190cde043421982e880d701c401f844d0886010c034803b06361c642d985b10982004c2ef85dd090e256c2ed85cf04de09741e9856d110a222426384e9098a1f9c43a818300d60a94028875b10f6039c06d83b30471025e38c84c10bbe09bc12e887d098e05fc3f1407199ae01a201fc04300d200ec00985df0bba121c157895b19ae00fc04b8071014e01a44ad85010026177c2ee8487055e128466040a78a0217742ef801300d2122408e8487008600ec4ad84a10bb617644e389830b2e0024325862b1832056c08784e10a6e14cc059407180d2010c01d80710f3e2722038c95b00d211ac021803b0026177c2ee848709120474157844d08860c6c038804300d2004c2ef85dd090e0b444788c3f11c901c618384a1102e195432b85f70cde0034005821d0bbe17742ed888500e2222204bc4a11426271427e8cc080e3076c1dd8359032215640c58cd30d9500fe021806919ae337c00985df0bba121c168826b0ad2176c224803f0a4602b4149883d013d00fe021806919ae337c679844d088600ec18d856912b6176c21e83eb00e202a4502803f0d0215b440a4071808601a466b8cdf19e61134221803b0636256c41780970af20c1c66281c5130501a60388043014e30fc4d680b700e2029c0348013015e256c25085dd0bb614044d5834f0a4626641bc83070f1102de0388043014e30fc0348013015e256c25084fd0b2e26b42a5864b0d2e1a6434f847b07c21e02059c2a51151029e4d1807180d2256c03883d107b215d400980af094215a42ed80b9184a192c613866f0d32052405980a7045a20a408e8479096a05c405b883f05120dd450040b380e21134221831f04de09940ac80b304ca1134221831f0aea15a412e856d0402177c2ed861e817301c41ec895b0942177c2ed844d088609bc132831b018e02e40ac803f0ada1eec4428c2518a6309c33784c5107e) (q (ReplayFast.packedGroup 6 0x5c09a82dc86b307fc1ac44d9889610fc07780f304ee09ec04d809d039e0ec2162c0f501de0b12265c1d3089610fc0778263089e096c26c434b869608cc136844f195609f422582df09960b6c49d833313b108ce11988e7056a2762265c44f04fa112c16f823309ce0b6c3ef84cb10d10d2e227843f069609f422582df01ea03bc4ee88eb127e0ad4162c755058a1c4402c8704858b03d407782c482f310fc07a80ef089e01b4037817906891386225843f01de098c227825b03a601a40ff44d980d2080a26bc1ff03a50cfe231833e81f707d4082812901f506d60da856489ab065408d824b0025134e1598cca872b07d40748104816715940598394832b04640ca811a85c7118c17144d18042008c1f844cf848e027a1ccc2790c150db62348100811b0db40464169833605a206ac22301a907760ee8398888705bc4b243cb82ee08321dec443028d0ece09782fc81930ecc064415f86be13540af41a38d56134a046c1a301190ee61e5855e873b0e74056809a83c7031c6458c8d03c611842b340c9877a032211ac4a70771010e652829500860dd20bfcca505220ef40bf40db846a036a035c46700d5120613c848080e312ac03841ef84ce07ba25ac4fb0a71117e22f84b4850f00a4143430180520c02266c0810035131e13b8c30898b008c14d41a18342084a261c33d05590e4e1b4839283f7118c0fd433f827e040a0c6c027067e0632260c33f055912fe6538763053d0a1e2558286860312ac18044bd820604140958154897717442e9857e891b12340d084f4896f12a422e44b58aba148a1e2c4950789093e12785cc8967071462e44b18956320a1acc3ed03a509461288bd509422f6a128c4a3094a2ffa0a5c16b02950636154818d0559064e0738192831b094419f8359031912b60b38758891f15742a042298a5208a4292448b8a0a2f6a0c9c18314c604b445981190206064c12281e5002507ee117812f020607ec080400583ca001214dc4a905351206255845c88f3140c60344778a0614145c644738a062d22035c8b314c6064c035446f892e311a228c4ff08ce2fca226c3af0a89112610c81ba8887320425e44198926329a1f4c14d083102d66aa80b485ff127422a428787d20bfa07fc0ff050d10f624b8499167d09c61988270886b12642498b44886715242d585408857078c2b3441b865a1fbc3414419860620b220bc261032213cc27c44158b521632208c15307e9103e233846917d510362338bd8880b119c2318c028807119c5bd43ff88ce2ab21fec3230c850fee2e0859287f311a458a43e187c21a421fbc19f19550fd624c814887c33104304430187d20c02197c2b5065d0f7624a8b9a87b304b445d43d588ae0662197c32f02150f4e15a829e81ff03fc32b419188ae17040c88260879f0abc1c882aa86cf011c1b3804c8743125c1d043c58b2e16021e1c24d0a850e6611f8012842f0e6410b83728783125c15a8cc084ff124c1838d0281930c0413f80c8877317042c542fd839e046214dc33d06020a6c17e43b7856a0a121d9c3ff080e0bfa177c4a505dd0e8624c8ae0816f0ad4665407187c602dc0388300872b0f1c1b9438b87fe00ea1c4c3af05550e1e24b89fc870b125c695437d8a9215121b8c33d0ccd0d66021830081d712940a140db81d6036a04ac4a50129069624b81a48247125c0914355892e333a034c02100d107be09681ee8117022c103c0e7040d00fe234803e86a713ec28e41c3892e070a193c4970f290be61ad8326816b125c05a42d787760be2130c4a704c109be16b826e816f12ac05b435182a602a21a7c4a505d50d3613d85bc84a3009c128420581ce08120dac275036905461e68150868711a41484229845210242d3433984ee1172193c441088e0d74148828f08ca0e32192c33302da1a4a0bec195048a044c0be43218b12080217cc1db0ab10bde24f853a83b3126c0ec42f5983206ac08842f387560dda178c38306e90ba6013827900050b8e09f81008583117c2ae8486856f117c2ae848882c312540b041d381e203bc05f894a81b7074c31380da83d30a340f442a785663372152c3c901590a761c2838700750a6e156804305510a36155835d05590a06664829c84ff0bfc1ad830084e70b3c15540cd8956087a038c35b00e20ddc066837484df0dfc364426b89520c02132c12f091509862e084da84bb0abc08e848c84a303d4077833f00dd08f607780f306f905862cb84fd02c108ee22f855d091908e607980ef013508ce15f82b311b907960f281dd023108c601280dd0fa202ec20280d4845b0b44154421d893a0d3210bc3c5077a0aaa0aac15502ae004a0c6c027067e0bf201fc277054a00fc14884070319084e27c869b195508360e5811a811725c40454207825a22cc5318971020605dc0f78004840b04b4231822f020622cc0fdc119048a077400241f588d2040a0f7c1d5002e049c10941e985c60aaa048c3610121075e62581dd197907560f08118836b0f2c1e3818c8333136c0c8c4e3033232aa01fc03f084a06341de803a80871074021418f86120a0a0c5c10503ca04020c4c13b0201061615f8282801701e40054183825a05c20bfc407007505c60808221020505161d7809e827b04bc08c41338bf6196a098c5f50c01042e15a8282821304cc08a40fb8452004a076c3e306ed) (ReplayFast.packedGroup 6 0xd6c0bfc2d3052105f61c1800682f309dc171813f11160586168801a82ab125424b8bd6800f001c1b9413586ba0da4130406f87b600ea021c06f0525001e0038042800b001c00240fd800e05fa07dc00701f5032600380c881f3001c0ee40f5800e0e52079c00709a903c600384bc81df001c0fd406b800e01aa038c00700e103a600384c481cf001c14d40d9800e0a7205ec00702a900fe003803e8133001c074404b800e012a022c007008900ee003803a8027001c009406f8752001c156841f051a0dcc10b838a80d312542cb84fd0d2e1a7c36a8519086615f202cc1cf0232151423f81ed0a420f1c2b34057813a07840564055892a1152029c6710439010625288da807b124c25f4035892e1aa2018c303068500660e3863c800f001c4ae823d12a9001e00383d112ba09ec21f80ef04c6111412d80f3003202741c8800309a208040188055008100c621f8263088a08c417483f0803325740298007929603bc078895d017a03d4079823d006a09a404d825b013a0eac0e8805700320e441ba8379005200f40e982630402113c21f844b00d2009413d844504da00c408b8181000e02c41c74007888a113c18e843f068e08cc02c892d119e24d447a8309000d0166222844f063a09a407a80f104c609b412d80d90132240c485832d050100c607780f112ba02f407a80f3047a00d4134809b04b602741d581d100ae00641c88029087e113c012834702fa00c4119850f058a0e82018c0ef01e2257405e802501e6026c0be8375006a112c22287a101e603bc4ae80f1017a027413d81d304c6096c10080f5047a00d4134809b0756074402b8019088a113c014843f089601a418e8025068e00f4136845d0b0a129c27a806f01f2247c4ae823d087e113c1a3803111a1015e22580f5089e03cc09a82de806b257413480ef04b603cc01a809b013a0eac07381d080ab0f944a54041923e09a4131826d04b6254411c8958806b257407780f300aa00d41b7809c806b00d402a82890896257411e844f05c2010448f843f04c609b412d81d309c207fc100805700520d1c01e8cb1094e0604468803111f10156225895d047a113c01a82e108c211144a58057004200a418f829480a70f9c4a5404192ba098c42c804106ea32c402982311295014e131825b06410106077895d01e6027412d827b04c60dbc12184d6806b257407780f3006a0274029891f04c6113c222825b004a007c17481ff09d20102029c94b00a2257411e843f089e00d407980ef013a09a412d83ab00a60b941a3832d072203d400c826304da008407e88d111f2254403c84a502f2310a029c92300a600a44ac405384c6096c1b784d6806b252c02b895c80670c340a98160806303d4077803100f20d5a018c0f501de014c0188033006a1c0c02c8708806703d407780f10dfa016437d403181de03c4019805500621cca029c1790062014a0bcc0f501e21c3c01a870081f309a4131826d04b6233448382b5120501be162806e81b303d407787170eae0154426406f81ea03c447a8099058d00f628380d9007a01bc45d817901f213e2037c20300de036421f844f068e00f41658263088a09b422b845909da05640c884ca840700f428382bd04060b6c01e84f900050b6e21f80ef01e21114000827b07d602f215ec4d9191501be16583b30a0d00f6136825b087e113c06c834500de060428380e7089608bc17084f706920af41ac85cb007a0d0c11982c5126a24fc27582da8693113c13684f708960b8413a82330dda1ba437782c5099224fa15ec50701ce036421f844f068a01bc136825b030208bc08b80f90006112c22782e104da096c0c082630002117401e8159068613841198587058a0d2c496406f81ea03bc131826d086201ba06cc26304da096c06c83ed03fd036615e80d90596098c222826d02b2274c10184a71136170420a42bd887e113c16580d9074e0ab415e834881b3098c13680d907db056445284ee859703f4131826d0862141c07e82bd02f1001e07a80f30eda1ca40038716857b098c1368277059507660b581d88473129420d42338a0208cc4d840fd857a141c07e822f01ce08e41f6893511c227ac28489cd047a279a11cc507045e039c49488d5134a142411c43ed84c609b425283ed01e603bc04e83910a0e03f411780e7089610fc227823d068e0b844aa850d08ce3484287450d8896039c227822f047a0b8407980ef013a0e4428784690a1a3292287c44b089e0b8428082c5128a24ec4968503054d14362258445071e00f41a14239933608f44d040fd84da096c0c0823902fa143407e84f9800213e2286c1f509de252a0a3c4a5028d1426225843f089e0a5c15c834705c20b12283c2bd04d203bc131826d04b603cc04d809d03a20eac1f6c3ed02b113e627c845c812f152c04b45018466270415c88d8838f306c0e3403d84c609b401e815889f310fc131844504da129c0ac84cb89a2132a1acc20300ae0d62029c0ef01e21cf40298736857b09b4131815911420af2101c43f04c6111412d820289df098c136815900420af21acc43f04c6111412d820107d6074a06cc43f04c6111412d835880af03bc078826304b6015c06c420384060fc40e943ed887e111401083ec89db098c136845d02b211a415e420f893e083a275c32b066224c21f6c3ed09c113a61b781d2826b)))) (q (q (ReplayFast.packedGroup 6 0x1be05783ab03ed008e19e80e704d60aa426184a905f60d8c011806f06e20eb40cc80e9034211f40cf40e780de039c0148135098610741f78441067a0aa401184a904720dc40d0819f08c60f5411982128343120c0d0419f820205c40cf4259861e0d4211cc3710331079624a849917b5074e3988184833301bc19e84a909be136c1858238826b0cf465a40e9833208e42e484df04b20fca037c4a904f2320c037846303a501be19e82a909860efc25481d301d20794145819905f6171403740e9867a0aa426183bf01d201fc64981a281d30cf415481d3082e130c1c88301095203a415482af16fa2e74141865508062ddc36186990a96217c25a40e9867a0aa426183bf07220abc074830109520c0c17d83df07b600ec1b4813509b616ac1ad8347155a2abc27d835886b70c3c5ce4359896a152c36086c70d121a5c257847486a331d41a8430b89520c2c2614357839e207a0cfccad02b2067c26f4355825204ac0094353825204ac23380f1064306e40094049810201220cbc2a3079e0c82093c5a50a490446088832302b61ad202fc3791995007600e801700be065c093434f89461284548434b89461dc21a4c4a3038a07e400c4071805201c21a3c4c307522aa203ac02500e90ce613c86ea866f0afc005431982a60ca210fc457043d064623284610322111c0f1405d99fa01720eac1eb03a90a3e18c828e866b13fc2818bf885f3123424342c1860e30bc1418379055e0b02138c16d04e10b3e1ce80a0858f13c4244427384e60b3c17c82c705510be617c8686865312641de41e384ea078a190c4fb1139023e251808e81f711a407d41cd8876073218fc279096d03d623480f4840f0f641034065885a0192144c5030511093e217824e863b127c256431182ca0cb40868c91069d0b4624b82d08617109421384da860b0d7c27141cd888e07341d840d18446034216bc3c9013d076e0ed82d68097012c1bb42d785ae0eec2f741d986660762160c45f10da0b0217fc389039e0bf4242844c834712ac1f182fa8297126c0a5816b034618da166c035061a01e433585fd006d08de0b285e1046d0606166818080630abc018417d88ca05f2107c16b041e350c20c406584ee09e4032834683c3078404e42e78076012c1d242df862200ea0ffc3b90abe0dfc65241e5866a1a1a0cac195023607940ff42ab804e01c20c0c46105560aa40c08461058d092604f80a70a8908360ba820c817305dc05c82490235053e24b814e85b70ccc01e42d384f6322a168c30d18850b2e2238c9881f3086407c42c7884a03f20efc02300e1026611f81050206077c04c42c588d2064a15ec30f02150a8e27d854b0b210a760b387e084c317042538261033213cc1f9429b8a0613fc604426982ca04842f0863c83d3181c02e403f85520aac1ad803e811f141404741c189560ce2034c08303d101560348055163503261d580ec80ab010c23180c900d201542818b1d162e0acc0e0845509322c4a02ac46300d22c7403480c9052a0acc0e08b23019201a423383ab04d22c8458c84ff00aa03b4592429580862c5a142c20d0396092c04d41ab861e1cba064c3f900d306ac064806908ce010c1428b7116ba13fc14a839104562dd42318b6d00aa0acc0e0429588ce06ac064828516e213fc0218b5d00d2118c5b6843d054d0a4e0e08454851b0cb43fc42898a0a13fc6064285835601a4233838504d2140c27f8b88812f071404b4269892e09061d580af060e07de1bc837707a231120e0c6390cb20a841c881c10509061e24c8186835707dc1cc8069035609041348450848301a414081ab092e194c1208b5e85030e645b541ab873201a40d58b6b092e0c1c1f0414f860e053a136c32b0fba0bfa134c46708a6140c27f8bfb18120c1c1d788a684830c1c45c835483ef118c5bb41ab88ce06a627f8b7a801f18e432c829f001e0a0a034c06908d22d420d3c499168101a6064806908d22d3a064c3e501920dda02cc3ab00b202ba034c46916a2118c234849708ce01a40d383ab015e0ddc1bc8b57035209020d3c46908ce2d5c24b846908c601a427f86910c961a3c36181ab06f206a40d3839104820dda0d3c1f716b21e6c0d3835283ef118c5a941a9892e13fc61286d308aa18e4348868f0d4a115c2cb85190a3e06a41e2857f07a216ac1bb8391054633b4150832305ce12e4272846d09b62fb20d5c49708d2118c27f8c250da6192c36184550c721a44347806906ea34741b983d10722315461c8ced05420c2c182832916b6165c1e281a90a3e0ed41bd867519361b8427f8597078a15f40d581f70ba216fc3cd89bf0d0901a6021846717be2f8427f86910c96309434786c30da601a45f1826d06f20dd468e837307a22f941c8826884db152c27f83530a32069c2cb879b066e2f92034c043075602bc115837706f22f941e8806884d31e6c0d583c484c70eac1d48b6684b7115415c8d008193115c1f280290191093624c8bd484830f4411583e516b611bc5ba40c981920dd211ec5c1094e137211cc24d0b9108ce12c85c8842f2c8458c8a6d164a00cc58941d383a6039a052c61b0149012600f882d044e0122101c3a306ed07fe10c8241002507ee08b811903ea0db4002c245000907b61ae803a83c3133c07241dd81ba02ea0e9c001191507461bc839109a5071e25383fa8303) (q (ReplayFast.packedGroup 6 0xa4c25183ce835b063c0138111069e0a4a0c7c18f09320a4c088418f804e055415e4027835a009c0888a2d07ca290418082f314460d2451f4027835a044401384a305be2c92013c1ad02220ac417a8323031e0ee40b2834d004e2ada0d6ca71145e044415e82df1625063e19e8454822309341438b41146e29e415a845316d62c6c00c818f158619540d68110850f0f4c1438a36849b28dc5a083d307fa12941268287850e2c6a1fec2bd14f10f4e20183d2857b194c15e43d396820f4c2518b7e87a72d0420083fd1635044632f8c1902220f4a201c50516fd100651b83c116d50ff60148a3716fe07e460a800f09522de2176c10102e2049400b410b860e042c32a86570cbe19bc4a78d0f05d90b7e24882de87f70714389836519850cf61dc833c846710e420e823282670afc19b8133031d0fe6184806e87ef0d6c58c41d3835a074a1fac31d06561f72029c053063906ae0d58a6687e705943b742db863a18e433882da87e3118c64543ef817a04021f6c0dd0135084611e821107ed038e0bd80e300d90fae0ad817b02e618ac009811d02e10c9e24f816705e907a603c8165063a0cc40f441f18cd2179c20881f1094e309434e830d18aa19fc193403188d20cac18e86390ce20a7c018821c87bf32dc58c41e583ca050a0b4c10503ea05a40cd80c087bb07e420843db83f2061a1bec1210572328c23d839106f90f5e23480ea862b119c18a40e1804a03821b1c16506c5025e15c809687ab13ec14643cf894a2a9a1e4c4a3094a2dd210fc5c1043e0dd203dc30d00f50f161998b6e877b0cb401a40e78a062df2066c38107c603b406680e6876f12641ee42df876e0b7c1a642358a062ff210fc2350812087a1ddc50517150b7e19182de876f0f9469e83b685bf0b7c32a43b989220a4a1dac50316050ea619c806080d3010c5bf4015802a01a21bbcb3d05ff010c5a0406985fe01a21b7cced0542292415a8bd280bf0ddc02f837486b70ad41a3c22b00be34720ccc04304de06620c2c65303090a3e147834686531104223838c862b06e4295417f862e05fa007c2b5001d015e21c8425085a015a182c07903d10a4e15a829286070c241f0430184f6336202fc39100bd052e199814a85e30ad419987d8850f0c04143832306060cba129c2530e3d0ac63a283d28493073c1d58248834b059c0d242838c0a180c330866d1a5d09ce1f282f080970dfc02541f3856607cc153425985720c52007c00f08a907ce0f986be828b0de403f4077839e0512034c389075e073c034406780ee019a11bc30f02ca054c12c832908e208da030c04300c22daa138c04316d509462598c910609018603081ed80860154139406184a2010c1d383a904ee000c1a5806103da09dc0218003094a0ec428282830032009458241ed95062ac4012823914d1018613b804300060184252827103da2eac0128afd0032059425282b083db0c2413b8043000612941d884ff06b6009400c8b01113607b457f4019835e06b400c435b80862ebc44d81ed175909c613b8043000601845418aa9004a29a4183827106b62aaa1a5c04304ee32dc58d425180860e9c13b83b3196e0d2c549825109160dba1a5c34b0767010c58d43b18612129422a85950cb20c8c683818e87530ea40218b2e875301540c943a780862d4200ac38905fa073c00a8144874b0c14338831c87430c1c138c4e704e10d3e1a78a9483a7074c3cc42f782a60bda1cec05505a50e5609b81008727088c0dd438f82d6023a1c5c1f918290c76316863b063905a6081816902090e0e2f3863c86f7140c2828b0e86e3141427f8b0c86df0c2468f43698a0614145e7406184ee018400141a188d20682073c37f01cd0d8e251890e84cb118c132406586c201921afc1f90662052a15bc277048500f6159803c847708ec1c982b686b7015464542f58c960bd4614408d823a0232063c5c10aba031a18dc40106350d6611583ab15950d462818a5c869727545a041c7894e170434681c6860b0cc440942cb85a62b1a108c4a70b820c1411e41e385a62d120c8c2d316c505e62538275191608440f182cb0321031e0638543072205e216ac4ab04f20b52068c0d1009d0d1e24c8668867b0ad4007431989320c4e0a98a10861713fc580429d86661e2c14e40cd884e033217dc30f14d102de076807f07220de405b42ef893206aa170c32b10190b0e24e82c2834b0cac0d242df8cbe0f4a16dc32b19da0b6668782ee815f0eac05742d580aa1172161c32b08aa30e431c8d408583306432f85c1094e043c08681bd02b632341fe84e2846710841194291862e0a42147c5e707e90a2e27f8b20850714145d8425d86560b0a116c4ff1751082e24b86550d4e0b020bcc1bd04b90586184872e811b0abc266403f807e0d0a030c13f045a05e46a7816100c20232057c27b015e073c02c83770a8e11742108587041509ae32f8ca284bb197c60c82a104ba043a0b6c16d05b507461bb81d106e9053e159814e81d30b6407442018432080211cc1f90a0a0d2a119c5410856151a110c43708720e32109c3d71a15015e02b80a083ef108c10141ed89ce059c18c41a394b608840ac41a19302062c224419f86c60b720cdc19b112d066601d813503321184170419987020a3a09ac38112c103a616a803a81cf039c1c081a303da0a42073c31305bd) (ReplayFast.packedGroup 6 0x322c5c34095806e114c0648019006a13fc04a813702fa052413a8afb00620c120a4c4ff04ea05f40c0413789fe04dc0be822c826f230c0be8af4812b00dc2298019006a09d404a40c9806a09d401b8453003202da01ac037006a094428180c901da01c459140c9819203b6229801904f20256282811e806b00d413d80370a0a140c2298019023e011404a82db01da230c1ac40959632230c5604045957e090c58b4035806e14142818453004e00640d78b5f14f22c6c5b58b5116fe2df45618309008a014c0a68b79029200d431b82c1023a04040b88cad042100de02a803705fe00dc04a8b12824704fc11d82e2812b0e6421e8037012a048c0b38b408247025401b84550c7219c40918b3d167e34bc55d4123806e230c5a04095873200dc22a8671012a230c59e8a71167e2aec5138309167502565a0803780aa009c01b81ed012903b66458b1e819b322c5bc4095819a00dc04a811104a1025621e80cd006e02540768111163503b604a80ed006d02560668037012a2c5c58c8a6d006207c458f4095806e0334091834102862b040188263012a2b2a091c2750486050c55f40cd806e033458d8b2502fa128c10b82e902862ada066c037068203b41e480cc81db0b940b38190819b050c16f4037804e00dc0308399076500de01b80cd0359011601281890202041409b80450462088c0ee40cd806e058409181c505a60334076849f094a2c7c0388b6e81db078c0f480ed00e20e441538b1c838b29e45bb8191094a0c0a091c027006e0584171814d02460714066843503c607a417480ed00e22adc1c8829d163d07a617b8b6e83c709ec18482db163e08ac121839118862b1a0e2c32716f1048e169803516fa048c0c8416196be29d458b80711a3a2d741bc84a502c103361938a7c806f033401b827b14da29fc121823914c1033601b827b07b6047c592839907920c4a01bc0cd14f100d601a803683230a0458d40cd87b62dfa01bc2e303460cfa01ac13f05c615740b882c702b1009e02a8035004e00dc27f824d019a2914523817d1495033627f8a3104ea28dc021817d019a2954529803100bb322c52f4037806a28bc01b8035004e01740c8817d019a069e51a8a2d07ae230c5114191808606b20b4ca2d0486288a0b3c27302d100de01a8a2f004e00d4518827500ba05f45168037048628d41eb8a2280bb28dc01ac05d006a13fc229802702ce00640c88b4682cf09d405b817d03022b2205bc0b71635047e5928243159904460be80cc80bb009c1d380350a0a009c0d68b5a806b015401a804304ee009c5a081e91916047a01ac05d006a009c0d6811102ce03345a081a702862b0a066c0cd00fd059e1748111804e01740d6811102ce2d045898abb167a0f9c11582f307222d240e2832503c5059e1558b5d16d60b4c0b342ab85560f5c0b382d315850aae0758abe84c709d42968c8b05562d7c131822b162d0c166458b0a8223009c02e81ad04ea04441218b1b16322c5c16d82d3163d07966458b6e835b06b459d405d806a017401bc027006e07945a08b1302d3084c1f2802902d1079617482df03ca0edc0a141e5804e00dc17482df0052079410983e502d305a40d180d50342030216fca6107b62b3215bcabf04722da201bcb1516762d4401b8b5a80bb009c02e8b4104f62c4c59d8b3d167e055412182bb1575017601a802700ba09d410b8243050e0adc16f823915810b7e1eb82bd8066298215bcacd07ae2dd20b3c2ab16de29dc5608167063a0ccc18242ab80620f5c563428796e209a61eb8ac88303090c590405d962a2d3c5398b4d16a22d6c13d8243157a05941b18079065a017201ac0350086060444d81e9168109461cc8b1a83d3010c13b8a7916362de41cc824316d607a45614181806a010c5a08027023f010c13b8b1b16a22dfc25181f90302090c5bb8269158500d601a827502fa2d0453c8b1b04860c645614035804e00d40d6819080cf06fc08f810e806b009c58a819116b629cc5a68b5107ba18ec2ff8671006a2d3c01bc3e506020bcc55e834916b100d61868035077a00dc1918067157906b658a8b4d16a20f9c461807104560bcc55e8b4f072206b45ac4191968205f459d411184862c4a05bc2431585009e02a802700862d0401380b70086114c00c806996360adc5614027816e01a40138b3d0222114c00c8b5f05562afa088ca750a06114c5af8b5d061201bc5b34069816e009c28280690a0a2da205bc0b7022206442408043057a29e20c8c02714ea0444013819116be01c458b419196be2d7458b88c3061208ac55f826304a20642088c027022229d40218a78822302dc0138111050e0af602183b116d50a1e1ed8b6882230444011804316fe0e2c5bc411196be2da458b83e506020bcc55f834916cd02de1bb8027816e009c0888a2f08a6006451188c3145909362828a40816f009c08880b7049a0d6c536424d8a0a29fa05bc027022209341ad80b708a6140c59183f9163109360138111031e0934229850508ee0fe45ba424d88a6141400c83011599063e2828b4a804f063c510818f004e04441268287146a28b425283090456230c1c88c4314450a1e0388a2c849b063c51741ad838a0fca0c7c0270222063c149849f094a02dc1698b6e831f009c08882b5068e2c4a013c027144228bc1ed8a40804f009c088818f035a))) (q (ReplayFast.packedGroup 6 0x12416a843c80bb05dc11780b880a7119c60e835307dd012e00c8b2c809305541cc83b68077012c1b94035916e34e44c04031815a029c1cf85448033025c00c402d8a062aba013c2b30fe209b41968ac680330064138801916ba00b4013843d006900b60188019005a119c281850516d62dcc5ba82d30246009c51a808d07ee04e45a7817f026900c6013834b004e10f400c8031006b2dac0168467012a2b040a18b3e806300640188b4f16da2d741598027005a119c2828b6b16ea09ec0f2816d012a2b02018c019005a05f45b54019804e00c417f84970032010c14b802d08ce03ac01d401980862d042638019158500c601a8031004e01240298b4d070a2d7a029c027006a00c40298b41005a334423381a516a20f040758b79146e02045614053806a00c4013827b00a6032459d4053892e06941c2827b005a2d54058827b16b607e46188abd07060442024c5050a0600b4046804916be2d9c5b483ab027101262828497005a023402480e716fe15742e1805d0282150c063823f0cda071a024c5050a0600b4046846704f6019c024813f012a01f418380e300a60b2c566407d88ce2d645ad8c8b0275019e0168467169611cc169810e80931414016846700920c1c029806705a60332033c505092e042c520404984f611ac016846716b60b6c0624035804e0d2c0188497004e00b4233803516a22d7c5bb8b41060e0acc0a78067029215dc5618b79146e0c8c0838c3d02b60fac04780e700922dfa01ac031004e09ec03e80351676032459e4035804e0254016827b08ce00d203ec27b005a119c282807d16762cf45a18b4b060e322c12e8b4480fb141403e809501b62d345b08b6307422afa06dc0db16a6043456240db82422d540a78ac6819b125c0a38b5480fb09ec016846719162d6c5b48b85029e0254566403180620d2c013405d805a01f408e813a8063036c018802d08ce01745a0403184ea00b4233850516be2d045bf8031019905260e98184828f042c51d407d805a157423385c3027201f42a182af039a0be20a0c245078501f62ae85c3027201f42a1410f805a157409185c30272150c1c881bd02760474087862d183218e41b7820b17a104ee233823b020104e62e1848e826b0e8c0cc408d99a2119c05e83ef020a04e41904049805a041c233804906460cec046815b047a08441ca8caa809330f4130817302f601240094121805a119c16d40c7805a119c063408d894a023431b866d028e0fa4175410d860e038e0b2810c81030b8c05e801f0102038a088c32d0cca19cc16c8682821b0cb4016846706220d943b44107827606da06dc17d0059034e2348110805b00b404bc339004d00b60168b3f005a2d0404b802d004e09ec0218b3b168e2cf427f80c9887a3094183866f144e30c455d4097805a2cfc04b802d05fd025e0168469012e10f45a38b3d157613fc15d40c596a60fc45aa402d805a2dac016802704f60f7a052c4591861023660c865f053e0234086409790b2009a016c055005900ee0348b5e805b00b4013803b035203ac56181a9094a007c0408b1b05ea056c0fe403b804e00b40d4803b01d6025c0528ab70d5e2afa052c4c716bd025e51b83c116a100ee0168275035200ea02ec275007703ac05b402d80aa09ec013802d007600d665b80eb156d00b6013802d006a010c25284ff00ba0cd41208be080bb04dc13d803b05b613fc2528019060900ee04a8026806b00d413d83d710b232dc55b4035806a010c27f803b014a025c5fa809515ea0cc402e406785660fd202ec3a5041e070c3508c58807700ec01ac27b006900ee1448135000e034c1bf803a805b0154016804304f6019c02e8b6509fe03ac022405d84f6129402e80eb02d20a4c58a82431579017613d84a509fe01740858b56812f010c13d84ff19162fda02ec4ff00ba293c183805280cf00b4021802700ce025c5b284ff01d6216455f4097814a0f5c13d84a5012e06041434097800e0dfc09a809710b20b9c0bf8ac4814b13fc0644067947a13fc0d3405d89fe0172016c04304f6009c052813701b603ac0b4802d16d20f045ad402d894a04dc3348c6d00861a5c36a827b01d605a401681f9011e330c25d815d02c6053402281050316019c0dd82090446086411280c50e820f042cb8b5681b704dc252802d020e03ac34b863f0daa04840fc808f07f6330c25d815d02c605340d081050202062c0d98a5b037606c40a08209044609bc0bf80ad0332036c0df80c481b7102c39381db01b61cfc39a81f70ac5048642c8acc814b010c13d84a5004e029409b80eb0cd211543488c6d0c72196434481691aba1e646b081bd169a0df45ac40a5808609ec2528137014a03ac0a4809710b20ada04bc4550c720ae412d809708260a7a052c18104d1025e3348c6d00ce1a4434482b9024211ec2fd825b0aa6025c1cb8679014a00320a4c859144504de27f83ba81db061c53040e99302066c0fa40d38466080a01dc0e9052200ea04ac01f006f09ec001403585c633340694027804e00dc27f80350086018404a848b081a120204ac061008613fc229809508ae119c20783ff080a063411b830a812b018424080430a0a140c2298c0b00320ebc2608b04806b025401a803716822c4c1f382f308e5025601a818f006d00d602a8095006a00dc128811101d9032613a8b710062) (q (ReplayFast.packedGroup 6 0x45404382dd012601ca008c06b002207bc02a801783060232008c07f000604b41d48011003600e402a88b2802301fc65b8205002e022400882dd08720efc0f0401780fe32dc0968205002e0f3416e819f0882298c65e81d5048a02f40688c4a8087014405b401d80fa00740844023800e2d42007c0230952003c01d403f800e0064597403783f600fc0a8812b059200dc14281b506aa06e407d852301b203fc1d6809c8083001c5a0403d800e2cba01dc00716bd00de1c482fd02a201da019c12f022e0aa40af8264805f09e4258402b800e2df2000cc310012000408d402780f2002c098805a804b0084095812906aa02f406583668027107c1a2400982de05d40094007801209ec00c8043004a2cac65b8b3d005e0154461804501de00ac5b08b670a06009c5b1803b169a001c1c78b68804f010c012801916560024461802b16ce03bc5b0827b008a32dc53a802f16ba2cf402a806f01020f2c04582d3040e2d9412f817116d228cc2a58561023a07e403c81330e2a2d3410080f4804b00bc0048055006e0084013806f004a012c5b8808101de00ac103817116da2dcc51a811d017100960138009006e0094010801900aa00f455c8207006500f60048037004200640208a6f065a01540178025004e01bc01e82d3167207e403d4041865a0154017803700120084012802700de00f4077802b05a6081c23b804114720b3453d4041865a031c19680e301b628c201ec019164e2cfc55d8b4701de081c19684ff1686036c5174027801200dc012802f0032009c5938b3f157600ac23980d4804f002401b8025005e017c013804b16de2b04077802b06662db45b98503018d009e02f8009006e00940138d1d007a0de419680b4804f017c0048037004a009c5668ac70a0a09fa013c05f001200dc012802100320cb402080ef005611dc0138b8117060d7c5c24041966629bc59c816b061207e4020405f801200dc012802f0032017c0258b29157205f4038813701a9017e0048037004a00bc02a802b00be2d3c5b78ac1000e05ac0478b7480bf002401b802500560084017805500be08ac003803d07220b44539405f88ee017c04881f9014e2d640a58abc814f05f406a82bd1591024623b80b080bf0354563402f8732002600c8b11001203bc58e4009814e0a540048b1505660244282805f07c62c92004c29508d6029c00c8b11067229b4589805502fa034c109802b06020a2c5908009164a033c5918103156e152c0fc81d90e7e0a3c58f802f01161c52053c2950032015413d8b19162202bc591850301662c740538b1502fa2c8405f80e30ce22adc6188a6d061a087458f88bb07b2047405c8168814f2c7458c804304f6029c0628309186229b2059c01901de2c42038c071165a0d0406640b184f6035408f406f816603bc00c817d165209ec05980b100960064183806f06d20e12059c01901f22c4407c8467015e0204169825f037202ca07cc46713a603e404082d3040e097c0dc8249016702cc114810481f300640be804b11862ae459480431656053c598409981f20262062cb1d162e2c6455b832d018d00ee062803b16ba2afc1988b62807709f401383c5007503160638b5d018a29d2081c17d03fd03de233810281db095c076406b820e01aa002c0f70232001408b410b84ce097c0ac818a820706e409340ff885a10a415640b9857202e2039c35d00e503b612a824701e502360dd808c81d300940ee40cd82fa2ae41728b35008603a459b83ab05e605e41e884ff05c22cca024c32b02d603343e640278092009a075c049030903a602483d481c7012415d400f8092003a06dc04904b10356024828c819b012414140c98092065a037c04900dd031e02487f0818b012410a40bf8092218205cc0490545029e02483e0812f0124153409580920ac2036cc31003201fc13d8b2e80030004122824700d901fe22c819280b3012422a404f809232fa01ac0490c9500ce01989d3156d00ce024805900fe00d456483711576013c3488c2500663104337838714c9016655b827b196e01fc0be837104f62aec07681f9023d013e03f804315f228ac1e08aec8077012455e8ac5004e2b0201acab7009205f403f8019157200d4015837b1a562af201ac17d00fe006455c827b005632dc1bd8ac107ca0dd41bc8abd15760bbc530402b80b2025a003c27b02fa001c0018381007610ec01589d3062e0d0c1b5803502ae013c003838100760c5c1a181f501e20544142404f8376095c14c40359302062c1c9804e8057001c1c0803b087605f4169802b07ce00d44c081a10316035405f81bb049e08942c740358c8a00d40d185cd01d2163a03fc043157e00f61ce8ac7007a0b0c03f8ac0807b00f42818aca807b025427f803d08ce025a01ec095073a01fc5858afb0656029c5758307065e28a41028a631612056c01e40a7858a092204bc193049101fe04a804301a60f8c03880ef012e0c7c233821f03be01fc1bc80a715a6074456740a780922b8c57b85030355025e0a28043012e02540698ae301de2bc457981df14ce2b7c02484e702a60c3c07f409781a601c4567809501de01c41f181d115a5025600c8ab8812301240f9408d825a040a01dc2e7073600ea040c9710796004c0e483cb06aa0462033c02500ce06740fe407d83ce07ac08140678d6a02440fe40498932) (ReplayFast.packedGroup 5 0x1003200f4003836d000626040dc835508d222cc60e80050509001e00184690012001c01d813d006d001e003814d00820b140018c1d001203bc08c811b000a056c04f80a9072218dc1358012800f0b1400d400582a20a94491400384ea000c00380210009001e0048469000e2284096801d002d001e004846904ea042c003834310b60abc152800c800f001c00789230652101c005400f88d2042c0048275055e020c056800d8136046408d80d7023a056c00380b70036009c53c400b800e00242348221120a0e3407e82d68013001c004827500850026003800908d203bc01b8b7b001203bc0e781fb023a06f401580c9002500261628041000e22840e7803b08d209d4004800b003602dc002802916d6038c016881f009233fc5bc400b800e073c14d88a1007611a413a80b7000a038c0148b6a8013072c0e4846907de00940024001807e008c0008009001600ec008800d039e01040038a3701ce0bc404a800516f20cb45b58029001d002e0048001007e00540208007003e119c008800b005e070444d81cf076a0d4411a847906620b32017c00706ad007e00381cf0535002e13b800b000e073c0164015807e008c0038011002a0abc0198a37057e004a00ac015000e09dc0028cb714f10056187804e801732dc00240098002008c01f801102320474095812f0016046c16780ff002a092c07980e5004a002400f8013000e28dc00380590bf20cdc53c401f800e2bf451282fb01d5002e08c800b001b001c561400b800e00ec097811d0022006c15a8b1b003e0e44150865d0bea002c00680a30136037c0098007054219743448097199611ec2858b7b00a629e200fc12f0256047404f80a10146037c00683550bee00d401880088037001c51b4013800e2dda004c0070536207c07b85a50aca0f1c18a4001807e001c000801b00222c6c12983ec8003000400d80110026007c0dc80090072001c0dc8b1b0396020406e823100ea30ac100805706c200bc1a24039800e0144034401f8026006c0dd8219044603a40024013802601540824013800e2c6c009821b044e03a2009c001003600440048067000b001c58d4001814a000410680f08003001c00d8b1b000a000400f819502360024111804700c602ea000c0a5000a0404221801f0672044c04c800118a2038404283550446013418d80c08003029461880050202007c0008223008e019405d40019862116c263833906aa0004076805d010a004c061401b82563412008c01100da006c133825f02b2075a00dc01100da0ba4030812d040a01540c188b305da00240ac81250156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23116 : (runProg 6 (evenMask 217) (s23116,get4 s23116 0) p23116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h54 h66 h67 h74 h75 h82 h85 h89 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s23116 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5624,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6640 u41 41),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2376 112),(R Z7819 u41 41),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3382⟩,⟨⟨Z380,Z5809,Z380,Z380⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6936 u13 13),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2670,Z3741⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z6056 u85 85),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1923,(R Z7155 u41 41),Z1923,Z1923⟩,(R u49 Z2904 49),Z4760⟩,⟨⟨(R Z1198 u85 85),(R Z6404 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2167,(R (R Z7279 u10 10) u74 74),Z2167,Z2167⟩,Z3130,Z5394⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5708,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1556 96),(R (R Z6714 u10 10) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2430 112),Z3454⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5849,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7002 u41 41),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u49 Z2698 49),Z3795⟩,⟨⟨Z999,(R (R Z6104 u10 10) u74 74),Z999,Z999⟩,⟨(R Z1976 u118 118),(R (R (R Z7199 u10 10) u13 13) u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2986,Z4899⟩,⟨⟨(R u96 Z1245 96),(R (R Z6466 u41 41) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2226,(R Z7449 u13 13),Z2226,Z2226⟩,Z3181,Z5453⟩⟩,⟨⟨⟨Z288,Z5746,Z288,Z288⟩,⟨(R u96 Z1600 96),(R (R Z6763 u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2478 112),Z3561⟩,⟨⟨(R Z669 u73 73),Z5922,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1837,(R (R Z7045 u10 10) u74 74),Z1837,Z1837⟩,Z2787,Z3850⟩,⟨⟨Z1040,Z6156,Z1040,Z1040⟩,⟨Z2021,(R (R (R (R Z7231 u10 10) u41 41) u74 74) u85 85),Z2021,Z2021⟩,(R (R Z3046 u115 115) u121 121),Z5146⟩,⟨⟨(R u25 Z1364 25),Z6546,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨(R u112 Z2274 112),Z7599,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3248,Z5486⟩⟩,⟨⟨⟨Z330,Z5781,Z330,Z330⟩,⟨(R u96 Z1649 96),(R (R Z6884 u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2551 113),Z3645⟩,⟨⟨Z764,Z5998,Z764,Z764⟩,⟨Z1869,(R Z7110 u85 85),Z1869,Z1869⟩,(R Z2838 u115 115),Z3880⟩,⟨⟨Z1158,(R (R Z6212 u10 10) u74 74),Z1158,Z1158⟩,⟨(R u112 Z2065 112),(R (R Z7259 u10 10) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3100,Z5308⟩,⟨⟨(R u96 Z1445 96),Z6592,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2337,Z7738,Z2337,Z2337⟩,Z3320,Z5550⟩⟩⟩,⟨⟨⟨⟨Z159,Z5647,Z159,Z159⟩,⟨Z1519,Z6660,Z1519,Z1519⟩,⟨(R u112 Z2386 112),(R Z7830 u41 41),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3393⟩,⟨⟨Z392,Z5814,Z392,Z392⟩,⟨Z1749,Z6962,Z1749,Z1749⟩,(R Z2676 u115 115),Z3761⟩,⟨⟨Z941,Z6068,Z941,Z941⟩,⟨Z1931,Z7160,Z1931,Z1931⟩,Z2947,Z4799⟩,⟨⟨(R u32 Z1212 32),(R Z6424 u41 41),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2183,(R (R Z7290 u10 10) u74 74),Z2183,Z2183⟩,Z3151,Z5410⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5716,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1560 96),Z6745,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2434 112),Z3467⟩,⟨⟨(R Z591 u10 10),Z5860,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7016 u41 41),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u113 Z2719 113),Z3813⟩,⟨⟨(R u82 Z1016 82),(R Z6122 u85 85),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1988,(R (R Z7217 u10 10) u74 74),Z1988,Z1988⟩,(R Z2996 u121 121),Z5012⟩,⟨⟨(R u25 (R u9 Z1260 9) 25),(R Z6480 u85 85),(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R u75 Z2230 75),(R Z7458 u13 13),(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3210 u118 118),Z5464⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5750,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1605 96),(R Z6825 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2482 112),Z3614⟩,⟨⟨(R Z697 u10 10),Z5946,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1845,(R (R Z7050 u10 10) u74 74),Z1845,Z1845⟩,Z2797,Z3861⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6168,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2027,(R (R (R Z7236 u10 10) u74 74) u85 85),Z2027,Z2027⟩,Z3052,Z5183⟩,⟨⟨(R u75 Z1394 75),Z6564,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2281 112),(R Z7615 u41 41),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3260,Z5503⟩⟩,⟨⟨⟨Z342,Z5785,Z342,Z342⟩,⟨(R u96 Z1653 96),(R Z6894 u41 41),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 (R u82 Z2558 82) 113),Z3660⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6008,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1892 u33 33),Z7133,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u54 Z2843 54),Z4384⟩,⟨⟨Z1163,(R (R Z6232 u10 10) u74 74),Z1163,Z1163⟩,⟨(R u112 Z2073 112),(R (R Z7264 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3105,Z5371⟩,⟨⟨(R u96 Z1452 96),(R Z6604 u41 41),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2341,(R Z7750 u41 41),Z2341,Z2341⟩,Z3331,Z5562⟩⟩⟩,⟨⟨⟨⟨Z185,Z5658,Z185,Z185⟩,⟨(R u32 Z1532 32),Z6689,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2404 48),Z3399⟩,⟨⟨Z405,Z5824,Z405,Z405⟩,⟨(R Z1761 u66 66),(R Z6974 u85 85),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2681,Z3765⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6074 u41 41),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1951,(R (R (R Z7189 u10 10) u13 13) u74 74),Z1951,Z1951⟩,Z2958,Z4816⟩,⟨⟨(R u32 Z1221 32),Z6437,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,(R Z7414 u13 13),Z2189,Z2189⟩,(R Z3156 u121 121),Z5415⟩⟩,⟨⟨⟨Z262,Z5723,Z262,Z262⟩,⟨(R u32 Z1576 32),(R (R Z6754 u10 10) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2462 48),Z3514⟩,⟨⟨Z654,Z5866,Z654,Z654⟩,⟨Z1820,(R Z7021 u41 41),Z1820,Z1820⟩,(R u54 Z2748 54),Z3824⟩,⟨⟨Z1022,Z6134,Z1022,Z1022⟩,⟨Z1993,(R (R Z7221 u10 10) u74 74),Z1993,Z1993⟩,Z3005,Z5056⟩,⟨⟨(R u25 (R Z1276 u17 17) 25),Z6534,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨Z2236,(R (R Z7473 u13 13) u41 41),Z2236,Z2236⟩,Z3225,Z5472⟩⟩,⟨⟨⟨Z300,Z5758,Z300,Z300⟩,⟨(R u32 Z1628 32),(R Z6849 u41 41),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2487 112),Z3620⟩,⟨⟨(R Z720 u74 74),(R (R Z5962 u10 10) u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1854,(R (R Z7075 u13 13) u41 41),Z1854,Z1854⟩,(R Z2810 u51 51),Z3868⟩,⟨⟨(R u54 Z1104 54),(R (R (R Z6186 u10 10) u74 74) u85 85),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R u48 Z2041 48),(R (R (R Z7250 u10 10) u41 41) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3061,Z5192⟩,⟨⟨(R Z1408 u89 89),(R Z6573 u41 41),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2295,(R Z7643 u85 85),Z2295,Z2295⟩,(R u48 (R u32 Z3274 32) 48),Z5508⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5792,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1657 96),(R (R (R Z6905 u10 10) u74 74) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2647,Z3668⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6024,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1900,Z7139,Z1900,Z1900⟩,Z2873,Z4620⟩,⟨⟨Z1181,(R Z6312 u13 13),Z1181,Z1181⟩,⟨(R Z2130 u121 121),(R (R Z7269 u10 10) u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3111,Z5377⟩,⟨⟨Z1466,Z6620,Z1466,Z1466⟩,⟨Z2345,(R Z7778 u41 41),Z2345,Z2345⟩,Z3339,Z5581⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5700,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1546 96),Z6704,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2409 48),Z3437⟩,⟨⟨(R u75 Z557 75),Z5835,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1770,(R Z6994 u41 41),Z1770,Z1770⟩,(R u54 (R u49 Z2688 49) 54),Z3773⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6092,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1968,(R (R (R Z7194 u10 10) u13 13) u74 74),Z1968,Z1968⟩,(R Z2967 u50 50),Z4860⟩,⟨⟨(R u96 Z1236 96),(R Z6456 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2217,(R Z7420 u13 13),Z2217,Z2217⟩,(R u54 Z3166 54),Z5423⟩⟩,⟨⟨⟨Z276,Z5739,Z276,Z276⟩,⟨(R u32 Z1580 32),(R (R Z6758 u10 10) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2473 112),Z3521⟩,⟨⟨Z664,Z5871,Z664,Z664⟩,⟨Z1828,(R (R Z7040 u10 10) u74 74),Z1828,Z1828⟩,(R u54 (R Z2755 u50 50) 54),Z3831⟩,⟨⟨(R u82 Z1028 82),(R Z6143 u41 41),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2010,(R (R Z7226 u10 10) u74 74),Z2010,Z2010⟩,(R Z3020 u51 51),Z5092⟩,⟨⟨(R u82 Z1351 82),(R Z6542 u41 41),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2259 48),(R Z7590 u41 41),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3232,Z5478⟩⟩,⟨⟨⟨Z320,Z5765,Z320,Z320⟩,⟨(R u96 Z1645 96),(R Z6865 u41 41),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2509 113),Z3639⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5990,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1859,(R Z7100 u41 41),Z1859,Z1859⟩,Z2833,Z3874⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z6202 u10 10) u74 74),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2050 48),(R (R Z7255 u10 10) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3077,Z5269⟩,⟨⟨(R u32 Z1431 32),Z6578,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,(R (R Z7670 u41 41) u85 85),Z2327,Z2327⟩,(R u112 (R u96 Z3300 96) 112),Z5538⟩⟩,⟨⟨⟨Z354,Z5803,Z354,Z354⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6910 u10 10) u41 41) u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2651 u50 50) u51 51),Z3724⟩,⟨⟨(R u82 Z922 82),(R (R Z6034 u10 10) u74 74),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1912,Z7144,Z1912,Z1912⟩,(R Z2892 u118 118),Z4732⟩,⟨⟨Z1193,(R Z6328 u13 13),Z1193,Z1193⟩,⟨Z2136,(R (R (R Z7274 u10 10) u41 41) u74 74),Z2136,Z2136⟩,Z3118,Z5387⟩,⟨⟨(R u25 Z1484 25),(R Z6632 u41 41),(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u48 Z2360 48),Z7794,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3357,Z5586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5628,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R Z1516 u85 85),(R Z6644 u41 41),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2377 112),(R Z7820 u41 41),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3384⟩,⟨⟨Z382,Z5811,Z382,Z382⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6939 u13 13) u41 41),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2673,Z3756⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z6062,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1924,(R Z7156 u41 41),Z1924,Z1924⟩,(R u49 (R u25 Z2908 25) 49),Z4769⟩,⟨⟨Z1199,Z6412,Z1199,Z1199⟩,⟨Z2170,(R (R Z7281 u10 10) u74 74),Z2170,Z2170⟩,Z3131,Z5395⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5712,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1557 96),(R (R Z6731 u10 10) u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2431 112),Z3456⟩,⟨⟨Z565,Z5850,Z565,Z565⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7003,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u49 Z2699 49),Z3800⟩,⟨⟨Z1009,(R Z6112 u13 13),Z1009,Z1009⟩,⟨Z1977,(R (R (R Z7200 u10 10) u13 13) u74 74),Z1977,Z1977⟩,(R Z2993 u121 121),Z4900⟩,⟨⟨(R u96 Z1247 96),(R (R Z6468 u41 41) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2227,(R Z7450 u13 13),Z2227,Z2227⟩,Z3190,Z5455⟩⟩,⟨⟨⟨Z289,Z5747,Z289,Z289⟩,⟨(R u96 Z1601 96),(R Z6811 u41 41),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2479 112),Z3564⟩,⟨⟨(R Z670 u73 73),Z5930,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1840,(R (R (R Z7046 u10 10) u41 41) u74 74),Z1840,Z1840⟩,Z2789,Z3852⟩,⟨⟨Z1044,Z6160,Z1044,Z1044⟩,⟨Z2022,(R (R (R Z7232 u10 10) u74 74) u85 85),Z2022,Z2022⟩,(R (R Z3047 u115 115) u121 121),Z5154⟩,⟨⟨Z1369,Z6548,Z1369,Z1369⟩,⟨(R u112 Z2275 112),Z7602,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3250,Z5487⟩⟩,⟨⟨⟨Z334,Z5782,Z334,Z334⟩,⟨(R u96 Z1650 96),Z6888,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 (R u82 Z2552 82) 113),Z3649⟩,⟨⟨(R u75 Z767 75),Z6000,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1870,Z7128,Z1870,Z1870⟩,(R Z2839 u115 115),Z3881⟩,⟨⟨Z1159,(R (R Z6220 u10 10) u74 74),Z1159,Z1159⟩,⟨(R u112 Z2067 112),(R (R Z7261 u10 10) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3101,Z5309⟩,⟨⟨(R u96 Z1446 96),Z6596,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2338,Z7739,Z2338,Z2338⟩,Z3322,Z5554⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5648,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1520 32),Z6664,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2401,(R Z7832 u41 41),Z2401,Z2401⟩,Z3394⟩,⟨⟨Z400,Z5815,Z400,Z400⟩,⟨Z1750,(R Z6964 u41 41),Z1750,Z1750⟩,(R Z2677 u115 115),Z3762⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6070,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u54 Z1932 54),Z7167,(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z2949,Z4803⟩,⟨⟨(R u32 Z1215 32),Z6428,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2184 u74 74),(R (R Z7291 u10 10) u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R Z3152 u121 121),Z5411⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5720,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1561 96),Z6747,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2435 112),Z3500⟩,⟨⟨(R u75 Z600 75),Z5863,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7018 u41 41),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u113 Z2724 113),Z3820⟩,⟨⟨(R u82 Z1017 82),(R Z6124 u85 85),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1989,(R (R Z7218 u10 10) u74 74),Z1989,Z1989⟩,(R Z2997 u121 121),Z5028⟩,⟨⟨(R u25 (R u9 Z1266 9) 25),(R Z6484 u85 85),(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u75 Z2231 75),(R (R Z7468 u13 13) u41 41),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3211,Z5469⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5751,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1606 96),(R Z6826 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2483 112),Z3615⟩,⟨⟨Z705,Z5950,Z705,Z705⟩,⟨Z1846,(R (R Z7051 u10 10) u74 74),Z1846,Z1846⟩,Z2807,Z3862⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z6174 u10 10) u13 13) u74 74),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2028,(R (R (R Z7237 u10 10) u74 74) u85 85),Z2028,Z2028⟩,Z3054,Z5187⟩,⟨⟨(R u75 Z1403 75),Z6568,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2285 112),Z7619,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3261,Z5504⟩⟩,⟨⟨⟨Z346,Z5786,Z346,Z346⟩,⟨(R u96 Z1654 96),Z6895,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2628,Z3661⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6014,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7134,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u54 Z2852 54),Z4512⟩,⟨⟨Z1164,(R Z6298 u13 13),Z1164,Z1164⟩,⟨(R u112 Z2074 112),(R (R (R Z7265 u10 10) u41 41) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3106,Z5372⟩,⟨⟨(R u96 Z1456 96),Z6606,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2342,(R Z7751 u41 41),Z2342,Z2342⟩,Z3333,Z5563⟩⟩⟩,⟨⟨⟨⟨Z186,Z5661,Z186,Z186⟩,⟨(R u32 Z1533 32),Z6692,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2406 48),Z3433⟩,⟨⟨(R u75 Z544 75),Z5832,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1762 u66 66),(R (R Z6975 u41 41) u85 85),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u54 (R u49 Z2682 49) 54),Z3767⟩,⟨⟨Z967,(R Z6076 u41 41),Z967,Z967⟩,⟨Z1955,(R (R (R (R Z7190 u10 10) u13 13) u74 74) u85 85),Z1955,Z1955⟩,Z2959,Z4817⟩,⟨⟨(R u96 Z1229 96),Z6440,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2197,(R (R Z7416 u13 13) u41 41),Z2197,Z2197⟩,(R Z3157 u121 121),Z5416⟩⟩,⟨⟨⟨Z263,Z5728,Z263,Z263⟩,⟨(R u32 Z1577 32),(R (R Z6755 u10 10) u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2465 48),Z3515⟩,⟨⟨Z658,Z5867,Z658,Z658⟩,⟨Z1821,Z7023,Z1821,Z1821⟩,(R u54 Z2749 54),Z3825⟩,⟨⟨Z1023,Z6136,Z1023,Z1023⟩,⟨Z1996,(R (R Z7223 u10 10) u74 74),Z1996,Z1996⟩,Z3006,Z5058⟩,⟨⟨Z1307,Z6536,Z1307,Z1307⟩,⟨(R u48 Z2248 48),(R Z7475 u13 13),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3226,Z5473⟩⟩,⟨⟨⟨Z308,Z5759,Z308,Z308⟩,⟨(R u32 Z1642 32),Z6853,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2499 49),Z3632⟩,⟨⟨Z721,(R (R Z5964 u10 10) u74 74),Z721,Z721⟩,⟨Z1856,(R Z7076 u13 13),Z1856,Z1856⟩,(R Z2813 u51 51),Z3869⟩,⟨⟨(R u54 Z1105 54),(R (R (R Z6188 u10 10) u74 74) u85 85),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R u48 Z2044 48),(R (R Z7251 u10 10) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3066,Z5211⟩,⟨⟨(R u32 Z1419 32),(R Z6574 u41 41),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2303,(R Z7648 u85 85),Z2303,Z2303⟩,(R u48 (R u32 Z3280 32) 48),Z5513⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5793,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1658 96),(R (R Z6907 u10 10) u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2648,Z3670⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6028,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1901,Z7141,Z1901,Z1901⟩,Z2876,Z4696⟩,⟨⟨Z1184,(R Z6320 u13 13),Z1184,Z1184⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7270 u10 10) u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3112,Z5380⟩,⟨⟨(R u25 Z1471 25),Z6624,(R u25 Z1471 25),(R u25 Z1471 25)⟩,⟨(R u48 Z2349 48),(R Z7779 u41 41),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3341,Z5582⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5703,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1547 96),Z6708,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2411 48),Z3439⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5836,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6995,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u49 Z2692 49),Z3774⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6096,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1971 u118 118),(R (R (R (R Z7195 u10 10) u13 13) u41 41) u74 74),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z2968 u50 50),Z4865⟩,⟨⟨(R u96 Z1238 96),(R Z6458 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u75 Z2219 75),(R (R Z7433 u13 13) u85 85),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u54 Z3167 54),Z5427⟩⟩,⟨⟨⟨Z277,Z5743,Z277,Z277⟩,⟨(R u32 Z1581 32),(R (R Z6760 u10 10) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2474 112),Z3524⟩,⟨⟨(R Z665 u73 73),Z5872,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1831,(R (R (R Z7041 u10 10) u74 74) u85 85),Z1831,Z1831⟩,(R u54 (R Z2756 u50 50) 54),Z3832⟩,⟨⟨(R u82 Z1029 82),Z6146,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2013,(R (R (R Z7228 u10 10) u74 74) u85 85),Z2013,Z2013⟩,(R Z3021 u51 51),Z5101⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6543 u41 41),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),Z7591,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3234,Z5479⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5767,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1646 96),(R Z6866 u41 41),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2516 113),Z3641⟩,⟨⟨(R Z749 u11 11),Z5992,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1860,Z7101,Z1860,Z1860⟩,(R Z2834 u115 115),Z3875⟩,⟨⟨Z1148,(R (R Z6204 u10 10) u74 74),Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R (R Z7256 u10 10) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3078,Z5283⟩,⟨⟨(R u32 Z1432 32),Z6580,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2329,(R (R Z7672 u41 41) u85 85),Z2329,Z2329⟩,(R u112 (R u96 Z3306 96) 112),Z5541⟩⟩,⟨⟨⟨Z377,Z5805,Z377,Z377⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6911 u10 10) u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2652 u50 50) u51 51),Z3733⟩,⟨⟨(R u82 Z924 82),(R (R Z6036 u10 10) u74 74),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1918,Z7149,Z1918,Z1918⟩,(R u49 Z2895 49),Z4751⟩,⟨⟨Z1194,(R Z6336 u13 13),Z1194,Z1194⟩,⟨(R (R Z2158 u10 10) u41 41),(R (R (R Z7275 u10 10) u41 41) u74 74),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,Z3121,Z5388⟩,⟨⟨Z1502,(R Z6637 u41 41),Z1502,Z1502⟩,⟨(R u48 Z2362 48),(R Z7800 u41 41),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3359,Z5608⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5630,Z141,Z141⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6648 u41 41),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2378 112),(R Z7827 u41 41),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3385⟩,⟨⟨Z383,Z5812,Z383,Z383⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6940 u13 13),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2674,Z3758⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z6064,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u54 Z1927 54),(R Z7157 u41 41),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u49 (R u25 Z2911 25) 49),Z4774⟩,⟨⟨(R u32 Z1206 32),Z6416,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2176,(R (R Z7282 u10 10) u74 74),Z2176,Z2176⟩,Z3140,Z5408⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5713,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1558 96),(R Z6741 u41 41),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2432 112),Z3460⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5852,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1796,Z7006,Z1796,Z1796⟩,(R u49 Z2700 49),Z3810⟩,⟨⟨Z1014,Z6118,Z1014,Z1014⟩,⟨Z1978,(R (R (R Z7201 u10 10) u13 13) u74 74),Z1978,Z1978⟩,(R Z2994 u121 121),Z4903⟩,⟨⟨(R u25 Z1255 25),(R Z6470 u85 85),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u75 Z2228 75),(R (R Z7454 u13 13) u41 41),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3191,Z5459⟩⟩,⟨⟨⟨Z293,Z5748,Z293,Z293⟩,⟨(R u96 Z1603 96),(R Z6819 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2480 112),Z3566⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5938,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨Z1843,(R (R Z7047 u10 10) u74 74),Z1843,Z1843⟩,Z2795,Z3854⟩,⟨⟨(R Z1064 u17 17),Z6162,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z2024,(R (R (R Z7234 u10 10) u74 74) u85 85),Z2024,Z2024⟩,(R (R Z3049 u115 115) u121 121),Z5164⟩,⟨⟨(R u25 Z1375 25),Z6556,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2279 112),(R Z7612 u41 41),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3251,Z5499⟩⟩,⟨⟨⟨Z335,Z5783,Z335,Z335⟩,⟨(R u96 Z1651 96),Z6891,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2556 113),Z3651⟩,⟨⟨Z774,(R Z6004 u41 41),Z774,Z774⟩,⟨Z1871,(R Z7130 u41 41),Z1871,Z1871⟩,Z2840,Z3885⟩,⟨⟨Z1160,(R (R Z6224 u10 10) u74 74),Z1160,Z1160⟩,⟨(R u112 Z2070 112),(R (R Z7262 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3103,Z5312⟩,⟨⟨(R u96 Z1450 96),Z6600,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2339,Z7740,Z2339,Z2339⟩,Z3326,Z5555⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5649,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1521 32),Z6668,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2402 48),Z7852,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3395⟩,⟨⟨Z403,Z5816,Z403,Z403⟩,⟨Z1752,Z6965,Z1752,Z1752⟩,(R Z2678 u115 115),Z3763⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6072,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u54 Z1934 54),Z7171,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2950,Z4804⟩,⟨⟨(R u32 Z1218 32),Z6433,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2185 u74 74),(R (R Z7292 u10 10) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3153 u121 121),Z5413⟩⟩,⟨⟨⟨Z247,Z5721,Z247,Z247⟩,⟨(R u32 Z1573 32),(R (R (R Z6749 u10 10) u13 13) u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2436 112),Z3505⟩,⟨⟨(R Z617 u74 74),Z5864,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7019 u41 41),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z2731 u85 85) u118 118),Z3821⟩,⟨⟨(R u82 Z1018 82),Z6130,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1990,(R (R Z7219 u10 10) u74 74),Z1990,Z1990⟩,Z2999,Z5034⟩,⟨⟨(R u25 (R u9 Z1270 9) 25),(R Z6488 u85 85),(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u75 Z2233 75),(R (R Z7470 u13 13) u41 41),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3222,Z5470⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5753,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1607 96),(R Z6841 u41 41),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2484 112),Z3618⟩,⟨⟨Z706,Z5954,Z706,Z706⟩,⟨Z1847,(R (R Z7052 u10 10) u74 74),Z1847,Z1847⟩,(R Z2808 u51 51),Z3863⟩,⟨⟨Z1095,(R (R (R Z6176 u10 10) u13 13) u74 74),Z1095,Z1095⟩,⟨(R u48 Z2038 48),(R (R Z7248 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3055,Z5188⟩,⟨⟨(R u75 Z1405 75),Z6570,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2286 112),Z7620,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3262,Z5505⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5787,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1655 96),(R (R (R Z6902 u10 10) u13 13) u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2645,Z3663⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6016,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7136,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u54 Z2853 54),Z4560⟩,⟨⟨Z1167,(R Z6300 u13 13),Z1167,Z1167⟩,⟨(R u112 Z2076 112),(R (R Z7266 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3108,Z5373⟩,⟨⟨(R u96 Z1457 96),Z6608,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2343,Z7755,Z2343,Z2343⟩,Z3335,Z5564⟩⟩⟩,⟨⟨⟨⟨Z187,Z5678,Z187,Z187⟩,⟨(R u32 Z1534 32),Z6696,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2407 48),Z3434⟩,⟨⟨(R u75 Z545 75),Z5833,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1763 u66 66),(R Z6981 u85 85),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u54 (R u49 Z2686 49) 54),Z3769⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6080,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1957,(R (R (R Z7192 u10 10) u13 13) u74 74),Z1957,Z1957⟩,Z2962,Z4856⟩,⟨⟨(R u96 Z1232 96),Z6444,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2206,(R Z7417 u13 13),Z2206,Z2206⟩,Z3158,Z5417⟩⟩,⟨⟨⟨Z267,Z5731,Z267,Z267⟩,⟨(R u32 Z1578 32),(R (R Z6756 u10 10) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2471 48),Z3517⟩,⟨⟨Z659,Z5869,Z659,Z659⟩,⟨Z1822,Z7031,Z1822,Z1822⟩,(R u54 Z2750 54),Z3829⟩,⟨⟨Z1025,Z6138,Z1025,Z1025⟩,⟨Z2004,(R (R Z7224 u10 10) u74 74),Z2004,Z2004⟩,Z3011,Z5062⟩,⟨⟨(R (R Z1333 u10 10) u18 18),Z6540,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u48 Z2253 48),(R Z7483 u13 13),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3228,Z5476⟩⟩,⟨⟨⟨Z309,Z5760,Z309,Z309⟩,⟨(R u96 Z1643 96),Z6860,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3633⟩,⟨⟨(R Z723 u74 74),(R Z5982 u85 85),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1857,Z7097,Z1857,Z1857⟩,Z2823,Z3870⟩,⟨⟨(R u82 Z1133 82),(R (R Z6198 u10 10) u74 74),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2045 48),(R (R Z7253 u10 10) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3067,Z5225⟩,⟨⟨(R u32 Z1420 32),(R Z6575 u41 41),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R Z7660 u41 41) u85 85),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,(R u48 (R u32 Z3283 32) 48),Z5534⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5794,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6908 u10 10) u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2649 u50 50) u51 51),Z3707⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6030,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1905,Z7142,Z1905,Z1905⟩,(R Z2890 u118 118),Z4716⟩,⟨⟨Z1191,(R (R Z6322 u13 13) u41 41),Z1191,Z1191⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7271 u10 10) u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3115,Z5381⟩,⟨⟨(R u25 Z1477 25),Z6628,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨(R u48 Z2350 48),Z7784,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3351,Z5583⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5704,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1548 96),Z6712,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2428 112),Z3451⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5837,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6997,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u49 Z2693 49),Z3793⟩,⟨⟨Z989,Z6100,Z989,Z989⟩,⟨Z1972,(R (R (R Z7196 u10 10) u13 13) u74 74),Z1972,Z1972⟩,(R Z2970 u50 50),Z4868⟩,⟨⟨(R u96 Z1241 96),(R Z6460 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u75 Z2224 75),(R (R Z7446 u13 13) u41 41),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u54 Z3175 54),Z5429⟩⟩,⟨⟨⟨Z283,Z5744,Z283,Z283⟩,⟨(R u32 Z1582 32),(R (R Z6761 u10 10) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2475 112),Z3525⟩,⟨⟨(R Z666 u73 73),(R Z5906 u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1833,(R (R Z7043 u10 10) u74 74),Z1833,Z1833⟩,(R u54 (R Z2757 u50 50) 54),Z3842⟩,⟨⟨(R u82 Z1030 82),Z6148,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2015,(R (R (R Z7229 u10 10) u74 74) u85 85),Z2015,Z2015⟩,(R Z3023 u51 51),Z5107⟩,⟨⟨Z1360,(R Z6544 u41 41),Z1360,Z1360⟩,⟨(R u112 Z2269 112),Z7593,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3235,Z5480⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5776,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1647 96),(R Z6867 u41 41),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z3642⟩,⟨⟨(R u75 Z761 75),Z5994,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1865,Z7104,Z1865,Z1865⟩,(R Z2835 u115 115),Z3877⟩,⟨⟨Z1149,(R (R (R Z6206 u10 10) u41 41) u74 74),Z1149,Z1149⟩,⟨(R u112 Z2061 112),(R (R Z7257 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3080,Z5303⟩,⟨⟨(R u96 Z1440 96),Z6586,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2333,(R Z7734 u41 41),Z2333,Z2333⟩,(R u112 (R u96 Z3309 96) 112),Z5543⟩⟩,⟨⟨⟨Z378,Z5807,Z378,Z378⟩,⟨Z1712,(R (R Z6913 u10 10) u74 74),Z1712,Z1712⟩,Z2666,Z3738⟩,⟨⟨(R u82 Z927 82),(R Z6044 u13 13),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1920,(R Z7152 u41 41),Z1920,Z1920⟩,(R u49 Z2898 49),Z4754⟩,⟨⟨(R Z1195 u85 85),(R Z6348 u13 13),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2162 u10 10),(R (R (R Z7276 u10 10) u41 41) u74 74),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3126,Z5389⟩,⟨⟨Z1508,(R Z6638 u41 41),Z1508,Z1508⟩,⟨(R u48 Z2364 48),(R Z7801 u41 41),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3372,Z5621⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5643,Z158,Z158⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6652 u41 41),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2385 112),(R Z7828 u41 41),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3388⟩,⟨⟨Z385,Z5813,Z385,Z385⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6961,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z2675 u115 115),Z3759⟩,⟨⟨Z936,Z6066,Z936,Z936⟩,⟨(R u54 Z1930 54),Z7159,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2946,Z4775⟩,⟨⟨(R u32 Z1210 32),Z6420,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2179,(R (R Z7287 u10 10) u74 74),Z2179,Z2179⟩,Z3145,Z5409⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5715,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1559 96),Z6744,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2433 112),Z3465⟩,⟨⟨(R Z590 u11 11),Z5859,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R Z1812 u115 115),Z7015,(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u113 Z2718 113),Z3811⟩,⟨⟨(R Z1015 u18 18),Z6120,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1980,(R (R (R Z7215 u10 10) u74 74) u85 85),Z1980,Z1980⟩,(R Z2995 u121 121),Z4910⟩,⟨⟨(R u25 (R u9 Z1257 9) 25),(R Z6472 u85 85),(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨Z2229,(R Z7455 u13 13),Z2229,Z2229⟩,(R Z3208 u118 118),Z5462⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5749,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1604 96),(R (R Z6822 u41 41) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2481 112),Z3613⟩,⟨⟨(R Z695 u13 13),Z5942,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1844,(R (R Z7049 u10 10) u74 74),Z1844,Z1844⟩,Z2796,Z3855⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6164,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2025,(R (R (R Z7235 u10 10) u74 74) u85 85),Z2025,Z2025⟩,(R (R Z3051 u115 115) u121 121),Z5179⟩,⟨⟨Z1378,Z6560,Z1378,Z1378⟩,⟨(R u112 Z2280 112),(R Z7614 u41 41),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3252,Z5501⟩⟩,⟨⟨⟨Z340,Z5784,Z340,Z340⟩,⟨(R u96 Z1652 96),Z6892,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 (R u82 Z2557 82) 113),Z3656⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6006,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1873,Z7131,Z1873,Z1873⟩,(R u54 Z2841 54),Z3886⟩,⟨⟨Z1161,(R (R Z6228 u10 10) u74 74),Z1161,Z1161⟩,⟨(R u112 Z2071 112),(R (R Z7263 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3104,Z5368⟩,⟨⟨(R u96 Z1451 96),(R Z6602 u41 41),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2340,(R Z7748 u41 41),Z2340,Z2340⟩,Z3328,Z5557⟩⟩⟩,⟨⟨⟨⟨Z184,Z5652,Z184,Z184⟩,⟨(R u32 Z1523 32),Z6672,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2403 48),Z3397⟩,⟨⟨Z404,Z5819,Z404,Z404⟩,⟨(R Z1760 u66 66),Z6967,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R Z2679 u115 115),Z3764⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6073 u41 41),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u54 Z1943 54),Z7172,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2953,Z4805⟩,⟨⟨(R u32 Z1219 32),Z6436,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2188 u74 74),(R Z7413 u13 13),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R Z3154 u121 121),Z5414⟩⟩,⟨⟨⟨Z261,Z5722,Z261,Z261⟩,⟨(R u32 Z1574 32),(R (R (R Z6752 u10 10) u74 74) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2437 112),Z3506⟩,⟨⟨Z647,Z5865,Z647,Z647⟩,⟨Z1818,(R Z7020 u41 41),Z1818,Z1818⟩,(R u54 Z2737 54),Z3823⟩,⟨⟨(R u82 Z1019 82),Z6132,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1991,(R (R (R Z7220 u10 10) u41 41) u74 74),Z1991,Z1991⟩,Z3000,Z5053⟩,⟨⟨(R u25 (R u9 Z1273 9) 25),(R Z6492 u85 85),(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R u75 Z2235 75),(R (R Z7471 u13 13) u41 41),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3223,Z5471⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5757,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1608 96),Z6845,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2485 112),Z3619⟩,⟨⟨(R Z719 u74 74),Z5958,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1848,(R Z7072 u13 13),Z1848,Z1848⟩,(R Z2809 u51 51),Z3866⟩,⟨⟨(R u54 Z1099 54),(R (R Z6184 u10 10) u74 74),(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R u48 Z2039 48),(R (R Z7249 u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3060,Z5189⟩,⟨⟨(R u75 Z1406 75),Z6572,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2287 112),Z7632,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3264,Z5506⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5788,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1656 96),(R (R Z6904 u10 10) u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2646,Z3665⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6020,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7138 u41 41),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2865,Z4576⟩,⟨⟨Z1180,(R (R Z6304 u13 13) u85 85),Z1180,Z1180⟩,⟨Z2110,(R (R Z7268 u10 10) u74 74),Z2110,Z2110⟩,Z3109,Z5374⟩,⟨⟨(R u96 Z1458 96),Z6616,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2344,(R Z7776 u41 41),Z2344,Z2344⟩,Z3337,Z5565⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5679,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1535 32),Z6700,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2408 48),Z3436⟩,⟨⟨(R u75 Z548 75),Z5834,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1765,Z6992,Z1765,Z1765⟩,(R u54 (R u49 Z2687 49) 54),Z3771⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6088,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1963,(R (R (R Z7193 u10 10) u13 13) u74 74),Z1963,Z1963⟩,Z2965,Z4859⟩,⟨⟨(R u96 Z1235 96),Z6448,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z7419 u13 13),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,(R u54 Z3163 54),Z5422⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5734,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1579 32),(R (R (R Z6757 u10 10) u41 41) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2472 112),Z3519⟩,⟨⟨Z660,Z5870,Z660,Z660⟩,⟨Z1824,(R (R (R Z7038 u10 10) u13 13) u74 74),Z1824,Z1824⟩,(R u54 Z2754 54),Z3830⟩,⟨⟨(R u82 Z1027 82),(R Z6141 u41 41),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2009,(R (R Z7225 u10 10) u74 74),Z2009,Z2009⟩,Z3018,Z5065⟩,⟨⟨(R u82 Z1348 82),(R Z6541 u41 41),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2254 48),Z7588,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3229,Z5477⟩⟩,⟨⟨⟨Z310,Z5764,Z310,Z310⟩,⟨(R u96 Z1644 96),(R Z6863 u41 41),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2507 113),Z3635⟩,⟨⟨Z724,(R Z5984 u85 85),Z724,Z724⟩,⟨Z1858,Z7098,Z1858,Z1858⟩,Z2829,Z3873⟩,⟨⟨(R u82 Z1138 82),(R (R Z6200 u10 10) u74 74),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2048 48),(R (R Z7254 u10 10) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3075,Z5268⟩,⟨⟨(R u32 Z1426 32),(R Z6576 u41 41),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2326,(R Z7666 u85 85),Z2326,Z2326⟩,(R u48 (R u32 Z3284 32) 48),Z5537⟩⟩,⟨⟨⟨Z353,Z5798,Z353,Z353⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6909 u10 10) u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2650 u50 50) u51 51),Z3708⟩,⟨⟨(R u82 Z920 82),Z6032,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1907,Z7143,Z1907,Z1907⟩,Z2891,Z4720⟩,⟨⟨Z1192,(R (R Z6324 u13 13) u41 41),Z1192,Z1192⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R (R Z7272 u10 10) u41 41) u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3117,Z5386⟩,⟨⟨(R u25 Z1479 25),(R Z6630 u41 41),(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u48 Z2351 48),Z7791,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3352,Z5585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5707,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1549 96),Z6713,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2429 112),Z3452⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5848,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6998,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u49 Z2694 49),Z3794⟩,⟨⟨Z997,(R (R Z6102 u10 10) u74 74),Z997,Z997⟩,⟨(R Z1974 u118 118),(R (R (R Z7198 u10 10) u13 13) u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2971 u50 50),Z4875⟩,⟨⟨(R u96 Z1242 96),(R Z6464 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u75 Z2225 75),(R Z7447 u13 13),(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u54 Z3176 54),Z5430⟩⟩,⟨⟨⟨Z287,Z5745,Z287,Z287⟩,⟨(R u96 Z1599 96),(R (R Z6762 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2476 112),Z3559⟩,⟨⟨(R Z667 u73 73),Z5914,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1834,(R (R Z7044 u10 10) u74 74),Z1834,Z1834⟩,(R u54 (R Z2759 u50 50) 54),Z3847⟩,⟨⟨(R u82 Z1031 82),Z6154,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2016,(R (R (R Z7230 u10 10) u74 74) u85 85),Z2016,Z2016⟩,(R Z3025 u51 51),Z5145⟩,⟨⟨(R u25 Z1362 25),Z6545,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u112 Z2273 112),(R Z7598 u41 41),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3236,Z5484⟩⟩,⟨⟨⟨Z329,Z5779,Z329,Z329⟩,⟨(R u96 Z1648 96),Z6878,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2550 113),Z3644⟩,⟨⟨(R u75 Z762 75),Z5996,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1866,(R Z7109 u85 85),Z1866,Z1866⟩,(R Z2836 u115 115),Z3878⟩,⟨⟨Z1152,(R (R (R Z6208 u10 10) u41 41) u74 74),Z1152,Z1152⟩,⟨(R u112 Z2064 112),(R (R (R Z7258 u10 10) u41 41) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3099,Z5307⟩,⟨⟨(R u96 Z1444 96),Z6588,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2335,Z7735,Z2335,Z2335⟩,(R u112 (R u96 Z3310 96) 112),Z5547⟩⟩,⟨⟨⟨Z379,Z5808,Z379,Z379⟩,⟨Z1723,(R (R Z6916 u10 10) u74 74),Z1723,Z1723⟩,Z2669,Z3739⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z6052,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1922,(R Z7154 u41 41),Z1922,Z1922⟩,(R u49 (R u25 Z2902 25) 49),Z4758⟩,⟨⟨(R Z1196 u85 85),(R Z6402 u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2164,(R (R (R Z7277 u10 10) u41 41) u74 74),Z2164,Z2164⟩,Z3127,Z5393⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R Z6639 u41 41),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2375 112),(R Z7802 u41 41),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3378,Z5622⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23116 ok23116)
