import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s23897 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1116985074618228776) (lf 548875) (lf 548875)) (node (lf 16443154597) (lf 8855365009061525962828) (lf 16443154597) (lf 16443154597)) (node (lf 16711885013) (lf 108857154650138) (lf 16711885013) (lf 16711885013)) (lf 68727732019293)) (node (node (lf 7674566190327676371080) (lf 7896026202248525037592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228309023) (lf 1107974028549603342) (lf 4228309023) (lf 4228309023)) (node (lf 2105567) (lf 134155988795496) (lf 2105567) (lf 2105567)) (lf 3244303)) (node (node (lf 270365) (lf 9372080982320913285148) (lf 270365) (lf 270365)) (node (lf 13826064583) (lf 671777) (lf 13826064583) (lf 13826064583)) (lf 13429788193594314408012) (lf 3178821)) (node (node (lf 1342130966160048138) (lf 8043618180232095678508) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14027448521) (lf 9529671694) (lf 14027448521) (lf 14027448521)) (lf 139104664461493) (lf 3482023))) (node (node (node (lf 109962438312073) (lf 981886979388497978) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825639465) (lf 9372026971011221946454) (lf 3825639465) (lf 3825639465)) (node (lf 137453853442267) (lf 882795694166409252) (lf 137453853442267) (lf 137453853442267)) (lf 69826975227999)) (node (node (lf 1252047979033116695) (lf 6862900449926877265948) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516145) (lf 141303619682324) (lf 516145) (lf 516145)) (lf 1990891) (lf 3473689)) (node (node (lf 125906229502117) (lf 9150395795362336374814) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 17247862866) (lf 128107132035271) (lf 128107132035271)) (lf 140203907735727) (lf 3359055)) (node (node (lf 96768634421388) (lf 7896026214343152943150) (lf 96768634421388) (lf 96768634421388)) (node (lf 64327135158341) (lf 213012) (lf 64327135158341) (lf 64327135158341)) (lf 140204444672215) (lf 3539321))) (node (node (node (lf 95118293082253) (lf 1117024657037197379) (lf 95118293082253) (lf 95118293082253)) (node (lf 1531963) (lf 725157614459142152) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 134151559610406) (lf 16980353237) (lf 16980353237)) (lf 1056893)) (node (node (lf 50029859659787) (lf 7822194192156302082076) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105529) (lf 2105370) (lf 2105529) (lf 2105529)) (lf 1621357445551554600) (lf 3309861)) (node (node (lf 12215238823) (lf 8043681222930297585694) (lf 12215238823) (lf 12215238823)) (node (lf 121509793800333) (lf 1126034058066739316) (lf 121509793800333) (lf 121509793800333)) (lf 111225898279995991998988336) (lf 3440987)) (node (node (lf 855780697969049742) (lf 8043618184630142189620) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 48934106587159) (lf 1126008766681628692) (lf 48934106587159) (lf 48934106587159)) (lf 66528306077753) (lf 3506559))) (node (node (node (lf 9961593105864873598986) (lf 6346382606463792283672) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094009373) (lf 1157515273583230988) (lf 4094009373) (lf 4094009373)) (node (lf 14967038159) (lf 134153707094086) (lf 14967038159) (lf 14967038159)) (lf 3326211)) (node (node (lf 34636696870935) (lf 8855274910680699322396) (lf 34636696870935) (lf 34636696870935)) (node (lf 125908377215173) (lf 1157533969039278148) (lf 125908377215173) (lf 125908377215173)) (lf 7449976939) (lf 3309867)) (node (node (lf 128105521160359) (lf 8043618178033072422952) (lf 128105521160359) (lf 128105521160359)) (node (lf 131406606491847) (lf 891789696731086860) (lf 131406606491847) (lf 131406606491847)) (lf 68727597867093) (lf 3342691)) (node (node (lf 16174686381) (lf 9372080996614564446262) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621101254) (lf 1098987168514752534) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 69827243499579) (lf 711654507528044572)))) (node (node (node (node (lf 40133852274697) (lf 1080958476085649452) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 9150666036628746534988) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 671770) (lf 16711884953) (lf 16711884953)) (lf 114852675792889672658419772)) (node (node (lf 29139004497941) (lf 8043618169236979400728) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341855) (lf 141300398063636) (lf 8523341855) (lf 8523341855)) (node (lf 2105565) (lf 137454926381166) (lf 2105565) (lf 2105565)) (lf 3457297)) (node (node (lf 1319069) (lf 8043537107742221467678) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 15570575464) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 3293509)) (node (node (lf 7315267629) (lf 9371864818334892130348) (lf 7315267629) (lf 7315267629)) (node (lf 16174948557) (lf 108861181181966) (lf 16174948557) (lf 16174948557)) (lf 9298276040563618513076) (lf 3277173))) (node (node (node (lf 1812062219) (lf 1117002666804314179) (lf 1812062219) (lf 1812062219)) (node (lf 8120639529) (lf 9372063002007264231514) (lf 8120639529) (lf 8120639529)) (node (lf 6241869909) (lf 11006738468) (lf 6241869909) (lf 6241869909)) (lf 115457138711704186634616894)) (node (node (lf 84628054252200188107210760) (lf 7822131141761518780444) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 2105366) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15638241445) (lf 3293467)) (node (node (lf 125356406538405) (lf 9150404802561591132190) (lf 125356406538405) (lf 125356406538405)) (node (lf 128106595131529) (lf 1071984265468428392) (lf 128106595131529) (lf 128106595131529)) (lf 131407411798191) (lf 3227987)) (node (node (lf 1433647) (lf 9297996778346138517550) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 891803990382395412) (lf 64327672045589) (lf 64327672045589)) (lf 140204310192311) (lf 3277179))) (node (node (node (lf 94568470151309) (lf 7895891089861657165840) (lf 94568470151309) (lf 94568470151309)) (node (lf 67624193450011) (lf 1157532865501102088) (lf 67624193450011) (lf 67624193450011)) (node (lf 6376087639) (lf 9224263857341322543172) (lf 6376087639) (lf 6376087639)) (lf 2105597)) (node (node (lf 10404369013426366930954) (lf 8043564128240474112028) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9445588753034933305504) (lf 11007172644) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 128108474212521) (lf 3227943)) (node (node (lf 57727112241161) (lf 8043735266125826129950) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960037978252) (lf 9126969352) (lf 120960037978252) (lf 120960037978252)) (lf 1153054011731804368) (lf 3375457)) (node (node (lf 3288719405) (lf 9372026952319524274228) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 15972810772) (lf 47834326425623) (lf 47834326425623)) (lf 113643749955257345633878072) (lf 954842291477438480))) (node (node (node (lf 113260302041231) (lf 6420178589958019465240) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685107373) (lf 141296640294924) (lf 12685107373) (lf 12685107373)) (node (lf 14966972575) (lf 108858899578950) (lf 14966972575) (lf 14966972575)) (lf 3482023)) (node (node (lf 52231030431771) (lf 8043681221830785957916) (lf 52231030431771) (lf 52231030431771)) (node (lf 125358017413317) (lf 1157552660737228868) (lf 125358017413317) (lf 125358017413317)) (lf 1007723) (lf 3506479)) (node (node (lf 6789194545579406164104) (lf 9371864816135868874792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 999913480378695822) (lf 9395453964) (lf 999913480378695822) (lf 999913480378695822)) (lf 1675407239156768852) (lf 3260777)) (node (node (lf 1499317) (lf 8043735281518988918842) (lf 1499317) (lf 1499317)) (node (lf 8120901719) (lf 15972810774) (lf 8120901719) (lf 8120901719)) (lf 140204713140459) (lf 810734798842003486)))) (node (node (node (node (lf 1188989886728896521) (lf 918829986596020270) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16577405111) (lf 9372062994310682837068) (lf 16577405111) (lf 16577405111)) (node (lf 52232909905947) (lf 16375513114) (lf 52232909905947) (lf 52232909905947)) (lf 139105067245789)) (node (node (lf 1243039680132481045) (lf 9371909843336049639448) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325179) (lf 1318932) (lf 17114325179) (lf 17114325179)) (lf 1777825) (lf 3277077)) (node (node (lf 29140078370853) (lf 6715398556030482104350) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 15973228654) (lf 57729259986953) (lf 57729259986953)) (lf 62129856700463) (lf 3293511)) (node (node (lf 7315234829) (lf 9298140892434703007788) (lf 7315234829) (lf 7315234829)) (node (lf 12470404365078758056002) (lf 9530343438) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 9298276040562678857908) (lf 3277175))) (node (node (node (lf 24740957921293) (lf 1135019264605519939) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 9372081032898448162936) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 137449960325156) (lf 8389369941) (lf 8389369941)) (lf 140204578824415)) (node (node (lf 972878685320454280) (lf 9150296715071022415900) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564833) (lf 17247862806) (lf 1564833) (lf 1564833)) (lf 1099005867796758692) (lf 3490077)) (node (node (lf 1324087980348211239) (lf 7600896314765679738910) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8560262142083443753096) (lf 1126027460996972648) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080995317913600174) (lf 3391829)) (node (node (lf 61026049777679) (lf 9298086850338686091310) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400518164) (lf 13153894420) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1144050111280234678) (lf 3473789))) (node (node (node (lf 918828892453732493) (lf 6862900443329807499280) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 137451705696443) (lf 17248092168) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523604055) (lf 130855037943876) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 51129237069845) (lf 8043600157037493141532) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613893) (lf 141298250907684) (lf 1613893) (lf 1613893)) (lf 136904835670185) (lf 3424553)) (node (node (lf 89464347826477860678565896) (lf 8855419026968287068190) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535523106831) (lf 9002758780282980319240) (lf 44535523106831) (lf 44535523106831)) (lf 1153054011328954544) (lf 3490145)) (node (node (lf 7583703085) (lf 9371864823832450269238) (lf 7583703085) (lf 7583703085)) (node (lf 65426780905495) (lf 213014) (lf 65426780905495) (lf 65426780905495)) (lf 9445854497302812229816) (lf 756688304778575896))) (node (node (node (lf 1187857) (lf 8855148807692109463576) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 891801246435426318) (lf 16980091061) (lf 16980091061)) (node (lf 761937) (lf 9076897071433748742214) (lf 761937) (lf 761937)) (lf 3211529)) (node (node (lf 86441664369572614550798350) (lf 8043735265026314502172) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47834058006599) (lf 13288874054) (lf 47834058006599) (lf 47834058006599)) (lf 62129722712109) (lf 3350935)) (node (node (lf 8560118009301034123400) (lf 9150666016837537234984) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465225) (lf 9002902897670079692812) (lf 5436465225) (lf 5436465225)) (lf 139104664576213) (lf 3244397)) (node (node (lf 133053390700724) (lf 9298140900131284402234) (lf 133053390700724) (lf 133053390700724)) (node (lf 8120901705) (lf 134148204101654) (lf 8120901705) (lf 8120901705)) (lf 9372081034555501134010) (lf 774711499381112872)))) (node (node (node (node (lf 110512261243017) (lf 1080962874132160564) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802505322663) (lf 9372081009808703979598) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955625000986) (lf 127550597431322) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 1153060609204125884)) (node (node (lf 47832447000599) (lf 6346391615862070296604) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 141302814277652) (lf 12819226783) (lf 12819226783)) (lf 876611) (lf 3211543)) (node (node (lf 160532187676709) (lf 8043564129339985739806) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614661) (lf 16510099574) (lf 114912455614661) (lf 114912455614661)) (lf 13503584176538449985582) (lf 3490121)) (node (node (lf 97318390243469) (lf 9298276000423524368428) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 180244) (lf 1744981) (lf 1744981)) (lf 66528440148023) (lf 3424633))) (node (node (node (lf 9887652997286160605194) (lf 1080980466318344259) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16711622837) (lf 141302814277665) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 108862791794726) (lf 8389369885) (lf 8389369885)) (lf 9445881521099197104318)) (node (node (lf 32437539397643) (lf 8043537106642709839900) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548449) (lf 137449758998550) (lf 1548449) (lf 1548449)) (lf 62129453998121) (lf 3178789)) (node (node (lf 100617059377319) (lf 8855274911780210950174) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 141304022384748) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946281) (lf 3424599)) (node (node (lf 131403519221903) (lf 9298239972726016966702) (lf 131403519221903) (lf 131403519221903)) (node (lf 120960776315076) (lf 108858899480596) (lf 120960776315076) (lf 120960776315076)) (lf 66528440393785) (lf 3383707))) (node (node (node (lf 43433863553039) (lf 8043618164838932889616) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107771) (lf 1157560353292206088) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 9224471022924181962820) (lf 8523603999) (lf 8523603999)) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 7600896313666168111132) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463588810818) (lf 17248337958) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1117020815994978472) (lf 3162411)) (node (node (lf 128104447402149) (lf 9372026940224896368670) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322920488879407095822) (lf 127552476479496) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 16846348531) (lf 3195235)) (node (node (lf 11879702701) (lf 9150548930943806783542) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621101254) (lf 891820483057057814) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 69827377979499) (lf 1080947480969371672))) (node (node (node (lf 82209907429036952849072140) (lf 6641602569237720039448) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341807) (lf 88520216379406) (lf 4228341807) (lf 4228341807)) (node (lf 106390194915959185433296928) (lf 16375513170) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178765)) (node (node (lf 999903581619609742) (lf 9298140883638609985564) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762355195970) (lf 108862456561734) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 68727060930637) (lf 3473729)) (node (node (lf 7181017099) (lf 8855220876281263800364) (lf 7181017099) (lf 7181017099)) (node (lf 7583965257) (lf 134149814779916) (lf 7583965257) (lf 7583965257)) (lf 139104933028021) (lf 3342703)) (node (node (lf 11363716799950966136852) (lf 9150512912042392404040) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14564384969) (lf 891820483057057818) (lf 14564384969) (lf 14564384969)) (lf 9372076526007534436538) (lf 918826688061136936))))) (node (node (node (node (node (lf 17314627594) (lf 1134999473396146216) (lf 17314627594) (lf 17314627594)) (node (lf 134702591025317) (lf 9298086866831360507980) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368537) (lf 1044943972181000218) (lf 14564368537) (lf 14564368537)) (lf 68727732019261)) (node (node (lf 7674638256168252850316) (lf 8855256894083166552088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341879) (lf 1125988427059118094) (lf 8523341879) (lf 8523341879)) (node (lf 1826977) (lf 15972810860) (lf 1826977) (lf 1826977)) (lf 3293455)) (node (node (lf 270361) (lf 6715371534432717832222) (lf 270361) (lf 270361)) (node (lf 14362935495) (lf 1318994) (lf 14362935495) (lf 14362935495)) (lf 13429788193594314407980) (lf 3195205)) (node (node (lf 1342130966965354506) (lf 8855337969871575646252) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 16174948559) (lf 90169483231246) (lf 16174948559) (lf 16174948559)) (lf 139104664330421) (lf 3506545))) (node (node (node (lf 900812294652559497) (lf 1080966172667043898) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825639449) (lf 9372081014206750490710) (lf 3825639449) (lf 3825639449)) (node (lf 16779018459) (lf 108862657576996) (lf 16779018459) (lf 16779018459)) (lf 69826975227967)) (node (node (lf 1253401) (lf 7379409283991684235292) (lf 1253401) (lf 1253401)) (node (lf 1056831) (lf 141303753916436) (lf 1056831) (lf 1056831)) (lf 16242262244) (lf 3490073)) (node (node (lf 98967590600869) (lf 6863008537417445982238) (lf 98967590600869) (lf 98967590600869)) (node (lf 128106595147913) (lf 135250735710290) (lf 128106595147913) (lf 128106595147913)) (lf 132507191861423) (lf 3408207)) (node (node (lf 103365905588364) (lf 9150404811357684154414) (lf 103365905588364) (lf 103365905588364)) (node (lf 46734814781461) (lf 891802890870751252) (lf 46734814781461) (lf 46734814781461)) (lf 140204444672183) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 1135039055815114819) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124059) (lf 141296371138568) (lf 4094124059) (lf 4094124059)) (node (lf 16980353229) (lf 9003056034351061729318) (lf 16980353229) (lf 16980353229)) (lf 1056889)) (node (node (lf 50031738740763) (lf 8043555121041219354652) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 141303216979994) (lf 1450145) (lf 1450145)) (lf 1621361843598065704) (lf 3326245)) (node (node (lf 1384489) (lf 8043699237328807100446) (lf 1384489) (lf 1384489)) (node (lf 120960239378628) (lf 1126035157578367094) (lf 120960239378628) (lf 120960239378628)) (lf 111225898279995991730552880) (lf 3490139)) (node (node (lf 1071961176731410598) (lf 8855355988668131672116) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 48934106488855) (lf 671764) (lf 48934106488855) (lf 48934106488855)) (lf 113643749955258445950943288) (lf 3539327))) (node (node (node (lf 96217938927759) (lf 6862891440528599253016) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107757) (lf 10805673996) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 135253218738246) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 52228882915351) (lf 9150422815860589019164) (lf 52228882915351) (lf 52228882915351)) (node (lf 125908377247941) (lf 13154656324) (lf 125908377247941) (lf 125908377247941)) (lf 8255283307) (lf 3326251)) (node (node (lf 128104447402121) (lf 7600959370658021179432) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609439662223) (lf 9395404812) (lf 122609439662223) (lf 122609439662223)) (lf 68727597867061) (lf 3178857)) (node (node (lf 11879653521) (lf 8043681238323460374586) (lf 11879653521) (lf 11879653521)) (node (lf 135254830145734) (lf 671766) (lf 135254830145734) (lf 135254830145734)) (lf 13946306041455445884986) (lf 837755297094647836)))) (node (node (node (node (lf 40134926016521) (lf 1116987273641484332) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633159703) (lf 9298239989218691383372) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 15570108442) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 46731190542357) (lf 9371864807339775852568) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325111) (lf 108862456250388) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 1099005860212736104) (lf 1810593) (lf 1810593)) (lf 3490065)) (node (node (lf 1319065) (lf 6862963501421172195358) (lf 1319065) (lf 1319065)) (node (lf 40136939708425) (lf 17248878696) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574827) (lf 3342661)) (node (node (lf 3020201997) (lf 8855364991469339918380) (lf 3020201997) (lf 3020201997)) (node (lf 14027432081) (lf 9002902898769591320590) (lf 14027432081) (lf 14027432081)) (lf 9298276040563618382004) (lf 3309941))) (node (node (node (lf 122891) (lf 1135017065582231619) (lf 122891) (lf 122891)) (node (lf 8120639513) (lf 9298276037806919712880) (lf 8120639513) (lf 8120639513)) (node (lf 6241869901) (lf 130852890460196) (lf 6241869901) (lf 6241869901)) (lf 115457138711704186097745982)) (node (node (lf 84628054252200188107194376) (lf 7895918118056491204636) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 127554154201110) (lf 1564861) (lf 1564861)) (lf 16443547845) (lf 3375389)) (node (node (lf 125356406571173) (lf 9371765731446508404766) (lf 125356406571173) (lf 125356406571173)) (node (lf 8560262142083443769540) (lf 1157559260223012968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203773255855) (lf 3277139)) (node (node (lf 3154436111) (lf 9371783754641110941742) (lf 3154436111) (lf 3154436111)) (node (lf 64327135043605) (lf 11140382740) (lf 64327135043605) (lf 64327135043605)) (lf 1144050661371822294) (lf 3342715))) (node (node (node (lf 112160656195725) (lf 5829873768000938803216) (lf 112160656195725) (lf 112160656195725)) (node (lf 8254873627) (lf 891801246032773128) (lf 8254873627) (lf 8254873627)) (node (lf 6376087631) (lf 13154009156) (lf 6376087631) (lf 6376087631)) (lf 2105593)) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 17248321572) (lf 565315) (lf 565315)) (lf 136905372803273) (lf 3260711)) (node (node (lf 57727649128485) (lf 8043744273325080887326) (lf 57727649128485) (lf 57727649128485)) (node (lf 990906280989720716) (lf 9126985736) (lf 990906280989720716) (lf 990906280989720716)) (lf 1153054011731804336) (lf 3408225)) (node (node (lf 3288719377) (lf 9372080995515052818484) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003799) (lf 16375513108) (lf 65426781003799) (lf 65426781003799)) (lf 136905775554793) (lf 963849490866397200))) (node (node (node (lf 113261375783055) (lf 6862900447727854010392) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685107357) (lf 1157559254048997388) (lf 12685107357) (lf 12685107357)) (node (lf 778329) (lf 1098987168514850886) (lf 778329) (lf 778329)) (lf 3514795)) (node (node (lf 34636696838159) (lf 8043699236229295472668) (lf 34636696838159) (lf 34636696838159)) (node (lf 125358554284229) (lf 141300398391364) (lf 125358554284229) (lf 125358554284229)) (lf 16846282987) (lf 3391797)) (node (node (lf 8560118009301034123428) (lf 8855364989270316662824) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978771065200782) (lf 7305793435686459179020) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 1675407239156768820) (lf 3309929)) (node (node (lf 1532085) (lf 8043744288718243676218) (lf 1532085) (lf 1532085)) (node (lf 5973401625) (lf 16375513110) (lf 5973401625) (lf 5973401625)) (lf 139105067163835) (lf 837756396606275614)))) (node (node (node (node (lf 1188989886728962057) (lf 1080959575597277230) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 135802102669479) (lf 9372081008709192351820) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626341195803) (lf 16509747226) (lf 67626341195803) (lf 67626341195803)) (lf 1153060609606975708)) (node (node (lf 1243039680132513813) (lf 9372026936926361485336) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819292335) (lf 1056788) (lf 12819292335) (lf 12819292335)) (lf 2105553) (lf 3293461)) (node (node (lf 1315079681447624741) (lf 6862972508620426952734) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 17248927854) (lf 57729259970569) (lf 57729259970569)) (lf 69826438094895) (lf 3342663)) (node (node (lf 59927477723173) (lf 9150666019036560490540) (lf 59927477723173) (lf 59927477723173)) (node (lf 1522263958689046594) (lf 134149948997646) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 2023543) (lf 3309943))) (node (node (node (lf 42333143965709) (lf 1144026463994478659) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 88520216551438) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 90167201906724) (lf 6241820701) (lf 6241820701)) (lf 9445881521099734106334)) (node (node (lf 972878685320454280) (lf 9297870667660967264284) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105535) (lf 130852689133590) (lf 2105535) (lf 2105535)) (lf 1908841) (lf 3359007)) (node (node (lf 161631296618535) (lf 7822257243650597011486) (lf 161631296618535) (lf 161631296618535)) (node (lf 1679437) (lf 1157562558757945448) (lf 1679437) (lf 1679437)) (lf 1144046262788145326) (lf 3424597)) (node (node (lf 91277957943850287122137102) (lf 9150548926545760272430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 13288128532) (lf 134704738771141) (lf 134704738771141)) (lf 2039929) (lf 3506557))) (node (node (node (lf 1171471) (lf 8043492064049366286352) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 1157552656710696968) (lf 4094124085) (lf 4094124085)) (node (lf 6376054815) (lf 134153572876356) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 33537051025421) (lf 9371765730346996776988) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 1157559255659610148) (lf 46734412161093) (lf 46734412161093)) (lf 1117024664621449416) (lf 3457321)) (node (node (lf 97318121824421) (lf 9150566932148176764958) (lf 97318121824421) (lf 97318121824421)) (node (lf 52232104501263) (lf 107761266884616) (lf 52232104501263) (lf 52232104501263)) (lf 16577896691) (lf 3514795)) (node (node (lf 3288670225) (lf 9371873831031705026614) (lf 3288670225) (lf 3288670225)) (node (lf 103367511432038939215151126) (lf 7247970326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445854497302006923448) (lf 819738699561877528))) (node (node (node (lf 9346855575561) (lf 9371657641756916432920) (lf 9346855575561) (lf 9346855575561)) (node (lf 12684992669) (lf 10805690382) (lf 12684992669) (lf 12684992669)) (node (lf 729169) (lf 15570108498) (lf 729169) (lf 729169)) (lf 3227913)) (node (node (lf 86441664369572614550765582) (lf 8043744272225569259548) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12027664488512367419458) (lf 17248600134) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 68726792478797) (lf 3375425)) (node (node (lf 8560118009301034107016) (lf 9298239969427482083368) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7583965263) (lf 9395912716) (lf 7583965263) (lf 7583965263)) (lf 139104664576181) (lf 3211631)) (node (node (lf 1482805) (lf 9371927876426256826426) (lf 1482805) (lf 1482805)) (node (lf 5973286937) (lf 11006148634) (lf 5973286937) (lf 5973286937)) (lf 9372081034555501002938) (lf 783718698635870248)))) (node (node (node (node (lf 92369178460297) (lf 1116991671687995444) (lf 92369178460297) (lf 92369178460297)) (node (lf 1107989974287311014) (lf 9298239993616737894484) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12765696389844770185242) (lf 134148204101658) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 2089087)) (node (node (lf 47832447049751) (lf 6420178592157042720796) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 10805411860) (lf 17114325167) (lf 17114325167)) (lf 23757406274) (lf 3277079)) (node (node (lf 99517413531813) (lf 8855220868584682405918) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 17248993398) (lf 119310502125765) (lf 119310502125765)) (lf 140203907735787) (lf 3539273)) (node (node (lf 103915460010125) (lf 9372062976718496792620) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369477) (lf 134148203397140) (lf 48933972369477) (lf 48933972369477)) (lf 69826975031351) (lf 3449251))) (node (node (node (lf 9887797112474236461066) (lf 1135023662652096579) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12416524441) (lf 17247862817) (lf 12416524441) (lf 12416524441)) (node (lf 14832853205) (lf 891803991187963942) (lf 14832853205) (lf 14832853205)) (lf 9445881518900173848766)) (node (node (lf 50029725442059) (lf 6641602571436743295004) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105533) (lf 270362) (lf 2105533) (lf 2105533)) (lf 66527500509225) (lf 3195173)) (node (node (lf 100067236446375) (lf 9150422816960100646942) (lf 100067236446375) (lf 100067236446375)) (node (lf 12249124504285802504204) (lf 1157559260625666158) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 62129722695761) (lf 3539287)) (node (node (lf 105015105872015) (lf 9372062977818008420398) (lf 105015105872015) (lf 105015105872015)) (node (lf 134155184308437) (lf 1071965570347876372) (lf 134155184308437) (lf 134155184308437)) (lf 66528440295513) (lf 3408255))) (node (node (node (lf 43432789794827) (lf 9371864802941729341456) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094074925) (lf 1125988426656464904) (lf 4094074925) (lf 4094074925)) (node (lf 14967070935) (lf 13288226886) (lf 14967070935) (lf 14967070935)) (lf 3260675)) (node (node (lf 120958896832669) (lf 7822257242551085383708) (lf 120958896832669) (lf 120958896832669)) (node (lf 1459212463857246274) (lf 1044926383820439590) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 1117024664621220008) (lf 3195179)) (node (node (lf 97318121824393) (lf 9372080983420424912926) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929432590) (lf 9127690248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023667) (lf 3228003)) (node (node (lf 11879702697) (lf 9371909859828724056118) (lf 11879702697) (lf 11879702697)) (node (lf 122060287959238) (lf 13153894422) (lf 122060287959238) (lf 122060287959238)) (lf 69827377979483) (lf 1116976278525206552))) (node (node (node (lf 82209907429036952849072136) (lf 7822194189957278826520) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341791) (lf 1157555955648282638) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 16509747282) (lf 1827037) (lf 1827037)) (lf 3195149)) (node (node (lf 999903581619609742) (lf 9371927859933582409756) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762757849154) (lf 141300532609094) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 68727060930605) (lf 3506497)) (node (node (lf 7181033483) (lf 9371729710346070769708) (lf 7181033483) (lf 7181033483)) (node (lf 5436416017) (lf 1098955282677858316) (lf 5436416017) (lf 5436416017)) (lf 136905641205941) (lf 3408241)) (node (node (lf 93091568025198314593222676) (lf 9150666034429723279432) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885015) (lf 13153894426) (lf 16711885015) (lf 16711885015)) (lf 2072701) (lf 927833887450095656))))) (node (node (node (node (node (lf 1122313) (lf 810742495423397932) (lf 1122313) (lf 1122313)) (node (lf 134702859460773) (lf 9150566957436944203852) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885001) (lf 108858899480602) (lf 16711885001) (lf 16711885001)) (lf 68727329366109)) (node (node (lf 7674638256168252850312) (lf 9150404799263056248856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228243487) (lf 8657223700) (lf 4228243487) (lf 4228243487)) (node (lf 1810649) (lf 16375513196) (lf 1810649) (lf 1810649)) (lf 3408145)) (node (node (lf 270353) (lf 6862945487022662680606) (lf 270353) (lf 270353)) (node (lf 14362984647) (lf 1056850) (lf 14362984647) (lf 14362984647)) (lf 13429734148749316948012) (lf 3227973)) (node (node (lf 1342130966965370890) (lf 7600977387255553949740) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14027448465) (lf 7305793436785970806798) (lf 14027448465) (lf 14027448465)) (lf 134705544077493) (lf 3539313))) (node (node (node (lf 1812045835) (lf 954873077803057219) (lf 1812045835) (lf 1812045835)) (node (lf 8120639541) (lf 9150666044325327929434) (lf 8120639541) (lf 8120639541)) (node (lf 16779034843) (lf 11006525476) (lf 16779034843) (lf 16779034843)) (lf 115457138711704186634747998)) (node (node (lf 13745439023113) (lf 7526983236581629083676) (lf 13745439023113) (lf 13745439023113)) (node (lf 499761) (lf 141298250317846) (lf 499761) (lf 499761)) (lf 16443580645) (lf 3522841)) (node (node (lf 1026919682631073957) (lf 8043600158137004769310) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107132035269) (lf 141304022384722) (lf 128107132035269) (lf 128107132035269)) (lf 140203773485263) (lf 3162451)) (node (node (lf 103365704188044) (lf 9371765740242601426990) (lf 103365704188044) (lf 103365704188044)) (node (lf 64327135158293) (lf 11006148628) (lf 64327135158293) (lf 64327135158293)) (lf 136905775308983) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 1144046255204073539) (lf 112711552868493) (lf 112711552868493)) (node (lf 67624059232283) (lf 88519813054472) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832738461) (lf 108864805060676) (lf 14832738461) (lf 14832738461)) (lf 1056881)) (node (node (lf 50031738707979) (lf 9297933718055750565916) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105521) (lf 141303619682330) (lf 2105521) (lf 2105521)) (lf 132506789388489) (lf 3162407)) (node (node (lf 22542605918217) (lf 9371864810638310735902) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968211596) (lf 1157562559697469558) (lf 114362968211596) (lf 114362968211596)) (lf 111225898279994892218925104) (lf 3539291)) (node (node (lf 1071961176731410574) (lf 9371864822732938641460) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232641470487) (lf 15570108436) (lf 52232641470487) (lf 52232641470487)) (lf 113643749955258445950812216) (lf 684626312694005776))) (node (node (node (lf 113811198713999) (lf 8043483061248158040088) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107741) (lf 17248124940) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 137452242026566) (lf 14967038111) (lf 14967038111)) (lf 3416479)) (node (node (lf 34636696870927) (lf 9297996768450533867548) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026937276964864197) (lf 17248583748) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 893035) (lf 3391789)) (node (node (lf 101716168319113) (lf 8855355982071061905448) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532684431) (lf 9395421196) (lf 131405532684431) (lf 131405532684431)) (lf 66528305913909) (lf 3211625)) (node (node (lf 16174686377) (lf 8043699252721969889338) (lf 16174686377) (lf 16174686377)) (node (lf 5973401685) (lf 15570108438) (lf 5973401685) (lf 5973401685)) (lf 13946297033705294348346) (lf 981870486714081308)))) (node (node (node (node (lf 40134926082057) (lf 1135001672419401772) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512784544570728470) (lf 9372026965513663807564) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 67626206978075) (lf 884762) (lf 67626206978075) (lf 67626206978075)) (lf 114852675792889672121417788)) (node (node (lf 46732801155093) (lf 7896134288639582126104) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325103) (lf 141300532297748) (lf 12819325103) (lf 12819325103)) (lf 1777873) (lf 3522833)) (node (node (lf 1319057) (lf 8043555122140730982430) (lf 1319057) (lf 1319057)) (node (lf 57729796874311) (lf 1319020) (lf 57729796874311) (lf 57729796874311)) (lf 69826572574799) (lf 3162439)) (node (node (lf 7315234853) (lf 9298086849239174463532) (lf 7315234853) (lf 7315234853)) (node (lf 16174948553) (lf 9530130446) (lf 16174948553) (lf 16174948553)) (lf 9150688575524852891828) (lf 3211639))) (node (node (node (lf 221195) (lf 1080976068271767619) (lf 221195) (lf 221195)) (node (lf 12416639157) (lf 9372063014101892137072) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 134151425392676) (lf 8389369947) (lf 8389369947)) (lf 115457138711701987074490430)) (node (node (lf 118757994471560) (lf 8043492070646436053020) (lf 118757994471560) (lf 118757994471560)) (node (lf 1564857) (lf 141302814277654) (lf 1564857) (lf 1564857)) (lf 16443547813) (lf 3391773)) (node (node (lf 1368103) (lf 7379535385880762466334) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 1108013062487457896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1144046262788374734) (lf 3293523)) (node (node (lf 7449468967) (lf 9150485876150976970798) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 1044926379994693652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1144050661371822262) (lf 3391869))) (node (node (node (lf 112161729937549) (lf 6862891436130552741904) (lf 112161729937549) (lf 112161729937549)) (node (lf 16845873339) (lf 1157533965012746248) (lf 16845873339) (lf 16845873339)) (node (lf 8523604059) (lf 127556503011396) (lf 8523604059) (lf 8523604059)) (lf 2105585)) (node (node (lf 15944730714125) (lf 8043591149838238384156) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 1044925284308811812) (lf 581699) (lf 581699)) (lf 136905372803241) (lf 3309863)) (node (node (lf 57727112224777) (lf 8855401012569777553438) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 9127018504) (lf 1695823) (lf 1695823)) (lf 1153054011731607728) (lf 3440993)) (node (node (lf 7583703087) (lf 8043618185729653817398) (lf 7583703087) (lf 7583703087)) (node (lf 52232641372183) (lf 16509747220) (lf 52232641372183) (lf 52232641372183)) (lf 9445854497302812360920) (lf 981863889644314640))) (node (node (node (lf 927837191354318991) (lf 7895918115857467949080) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091067) (lf 141296773791758) (lf 16980091067) (lf 16980091067)) (node (lf 778321) (lf 9003056051943247773766) (lf 778321) (lf 778321)) (lf 3547567)) (node (node (lf 52228882882575) (lf 9371864809538799108124) (lf 52228882882575) (lf 52228882882575)) (node (lf 125358554316997) (lf 1157559257807093828) (lf 125358554316997) (lf 125358554316997)) (lf 16779165931) (lf 3424565)) (node (node (lf 8560081976655523119240) (lf 9150512894450206359592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092566125265038) (lf 107761535320076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1675405039931916340) (lf 3342697)) (node (node (lf 1990837) (lf 8855419042361449857082) (lf 1990837) (lf 1990837)) (node (lf 8120901717) (lf 16509747222) (lf 8120901717) (lf 8120901717)) (lf 140204578791611) (lf 981871586225709086)))) (node (node (node (node (lf 110511187435657) (lf 1116988373153112110) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819292327) (lf 9150666037728258162766) (lf 12819292327) (lf 12819292327)) (node (lf 67626072694811) (lf 16778215450) (lf 67626072694811) (lf 67626072694811)) (lf 1153060609606975676)) (node (node (lf 30238650343447) (lf 9372080980121890029592) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 2105364) (lf 12819292319) (lf 12819292319)) (lf 1712289) (lf 3326229)) (node (node (lf 160531650773029) (lf 7600842271570151194654) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135754527527676485877768) (lf 16375881844) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13503584177088541573198) (lf 3424585)) (node (node (lf 59926403915789) (lf 9298239971626505338924) (lf 59926403915789) (lf 59926403915789)) (node (lf 1522266157712302146) (lf 90162369576980) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 69827109511255) (lf 3375481))) (node (node (node (lf 42334217707533) (lf 1080977167783411779) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 10805583892) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 1098968476817391652) (lf 8389369933) (lf 8389369933)) (lf 9445881521099734106302)) (node (node (lf 32437673631771) (lf 9371657643955939688476) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 134151224066070) (lf 1548473) (lf 1548473)) (lf 66528037642313) (lf 3490079)) (node (node (lf 161631833489447) (lf 7896044219945569435678) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928820162629) (lf 141303619682412) (lf 59928820162629) (lf 59928820162629)) (lf 1144045712696787118) (lf 3539285)) (node (node (lf 97318524477583) (lf 9371909855430677545006) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206597) (lf 108857154650132) (lf 134705007206597) (lf 134705007206597)) (lf 66528440393833) (lf 3539325))) (node (node (node (lf 25840603766799) (lf 8855220860888101011472) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124077) (lf 141296371859464) (lf 4094124077) (lf 4094124077)) (node (lf 8523604047) (lf 137452107808836) (lf 8523604047) (lf 8523604047)) (lf 3219847)) (node (node (lf 51129237069837) (lf 7379535384781250838556) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953868503918762827842) (lf 1157560355171254308) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 1117024664621449384) (lf 3506473)) (node (node (lf 101716168335525) (lf 9298140884738121613342) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197523471) (lf 108860778528776) (lf 61028197523471) (lf 61028197523471)) (lf 16846332147) (lf 3539297)) (node (node (lf 7583703081) (lf 9371900852629469298742) (lf 7583703081) (lf 7583703081)) (node (lf 135804250415303) (lf 11006148630) (lf 135804250415303) (lf 135804250415303)) (lf 9445854496202495295672) (lf 918817891968114712))) (node (node (node (lf 44533509398537) (lf 6715371531134182948888) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980091053) (lf 17248141326) (lf 16980091053) (lf 16980091053)) (node (lf 1056857) (lf 884818) (lf 1056857) (lf 1056857)) (lf 3293449)) (node (node (lf 104464343359630) (lf 8855419025868775440412) (lf 104464343359630) (lf 104464343359630)) (node (lf 12027664488512367419458) (lf 108862456348742) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 68726792478765) (lf 3408193)) (node (node (lf 3154485259) (lf 9372080988917983051816) (lf 3154485259) (lf 3154485259)) (node (lf 5436465169) (lf 127552744914956) (lf 5436465169) (lf 5436465169)) (lf 139104933028069) (lf 3244399)) (node (node (lf 33538661720085) (lf 9371864833728054919240) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901657) (lf 90167201529882) (lf 8120901657) (lf 8120901657)) (lf 9372081034554964132026) (lf 810740296400142376)))) (node (node (node (node (lf 109961364504713) (lf 1135006070465912884) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825655833) (lf 9372081013107238862932) (lf 3825655833) (lf 3825655833)) (node (lf 137453853442267) (lf 91270471270436) (lf 137453853442267) (lf 137453853442267)) (lf 69827243729007)) (node (node (lf 1252047977422454807) (lf 6641539521041959993372) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 516157) (lf 17247862804) (lf 516157) (lf 516157)) (lf 1925349) (lf 3408153)) (node (node (lf 125905692598437) (lf 6862999530218191224862) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 17249026170) (lf 128106595147973) (lf 128106595147973)) (lf 132507192090799) (lf 3391821)) (node (node (lf 846773498580074636) (lf 9372080991117006307372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132995625029) (lf 137447140933652) (lf 51132995625029) (lf 51132995625029)) (lf 1684415537923154006) (lf 3473785))) (node (node (node (lf 9887797121270329483274) (lf 1080983764853276739) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16711622825) (lf 137449759055994) (lf 16711622825) (lf 16711622825)) (node (lf 14832853197) (lf 9002902911963730853926) (lf 14832853197) (lf 14832853197)) (lf 2105473)) (node (node (lf 50031738724379) (lf 6862963500321660567580) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 1318938) (lf 1515697) (lf 1515697)) (lf 1621361844068098120) (lf 3227941)) (node (node (lf 11678318759) (lf 9297996769550045495326) (lf 11678318759) (lf 11678318759)) (node (lf 100344827939109294114897932) (lf 1108016361022341230) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722695729) (lf 3359067)) (node (node (lf 131404458746023) (lf 9372080992216517935150) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098999269854716100) (lf 1098987168514752532) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 66528440295481) (lf 3441023))) (node (node (node (lf 9961593097067841052682) (lf 9372080975723843518480) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094074909) (lf 141296639574028) (lf 4094074909) (lf 4094074909)) (node (lf 14967070927) (lf 127556637229126) (lf 14967070927) (lf 14967070927)) (lf 3293443)) (node (node (lf 990895282853224588) (lf 7896044218846057807900) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747322053) (lf 1071947981584711718) (lf 117111747322053) (lf 117111747322053)) (lf 9150666052578913616040) (lf 3244331)) (node (node (lf 128104984289447) (lf 7896026211044618059816) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405666967751) (lf 134149546344456) (lf 131405666967751) (lf 131405666967751)) (lf 2056435) (lf 3260771)) (node (node (lf 16174686383) (lf 9372026953419035902006) (lf 16174686383) (lf 16174686383)) (node (lf 135254830153943) (lf 13288128534) (lf 135254830153943) (lf 135254830153943)) (lf 69827377979451) (lf 1134990677303123992))) (node (node (node (lf 82209907429036952849055752) (lf 7600842268271616311320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341883) (lf 1098966829294845966) (lf 8523341883) (lf 8523341883)) (node (lf 1827033) (lf 16778215506) (lf 1827033) (lf 1827033)) (lf 3244301)) (node (node (lf 1318945) (lf 9372026939125384740892) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 1107994370789785670) (lf 118211393167559) (lf 118211393167559)) (lf 62129722466349) (lf 3522881)) (node (node (lf 1342104577880981514) (lf 7822230229749414133804) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 7583965201) (lf 9529622542) (lf 7583965201) (lf 7583965201)) (lf 136905641074869) (lf 3441009)) (node (node (lf 16443187381) (lf 9298239987019668127816) (lf 16443187381) (lf 16443187381)) (node (lf 14564384921) (lf 107759387836442) (lf 14564384921) (lf 14564384921)) (lf 68727732084845) (lf 981877083783847976))))) (node (node (node (node (node (lf 22541666230281) (lf 918828887084392492) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675520925860) (lf 9298140910026889052236) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564270233) (lf 1098987168514752538) (lf 14564270233) (lf 14564270233)) (lf 68727329366077)) (node (node (lf 7674638256168252833928) (lf 9371765728147973521432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341871) (lf 17247158292) (lf 8523341871) (lf 8523341871)) (node (lf 1810641) (lf 16778215532) (lf 1810641) (lf 1810641)) (lf 3440913)) (node (node (lf 1319071) (lf 7895963155152276619294) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 2105426) (lf 1646665) (lf 1646665)) (lf 13429788191944845393964) (lf 3260741)) (node (node (lf 1417261) (lf 8855355984270085161004) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 107761669537806) (lf 14027432137) (lf 14027432137)) (lf 9298276040563618513108) (lf 3178869))) (node (node (node (lf 106507) (lf 1080973869248479299) (lf 106507) (lf 106507)) (node (lf 3825541145) (lf 9298239996915272777818) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 127554355527716) (lf 1810525) (lf 1810525)) (lf 115457138711704186634747966)) (node (node (lf 84628054252200188107210772) (lf 7600770212876601507868) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 466993) (lf 1318934) (lf 466993) (lf 466993)) (lf 15638241477) (lf 3277083)) (node (node (lf 125355869667493) (lf 8855256897381701435422) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107668906181) (lf 141302814310504) (lf 128107668906181) (lf 128107668906181)) (lf 140203773485231) (lf 3195219)) (node (node (lf 846773498580074636) (lf 8043618181331607306286) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132995510293) (lf 90167201529876) (lf 51132995510293) (lf 51132995510293)) (lf 140204310421687) (lf 3244411))) (node (node (node (lf 112711552966797) (lf 1135043453861691459) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341787) (lf 747686057956655112) (lf 4228341787) (lf 4228341787)) (node (lf 1826911) (lf 891820483862380612) (lf 1826911) (lf 1826911)) (lf 2105599)) (node (node (lf 10404368998033204142090) (lf 6862972507520915324956) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105505) (lf 747687708901818404) (lf 2105505) (lf 2105505)) (lf 136904835899561) (lf 3211559)) (node (node (lf 57727112241189) (lf 8043708244528061857822) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960239378572) (lf 891787497707831304) (lf 120960239378572) (lf 120960239378572)) (lf 132507191877809) (lf 3318163)) (node (node (lf 8781505959783715618958) (lf 9298239976024551850036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426781003847) (lf 884756) (lf 65426781003847) (lf 65426781003847)) (lf 113643749955258445145505848) (lf 756683906732064784))) (node (node (node (lf 95668115996815) (lf 6198817661073102192664) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107381) (lf 1157552656979132428) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 1044943972181098566) (lf 17114587343) (lf 17114587343)) (lf 3449251)) (node (node (lf 52228882915343) (lf 9371783744745506291740) (lf 52228882915343) (lf 52228882915343)) (node (lf 116561924391109) (lf 141300398178372) (lf 116561924391109) (lf 116561924391109)) (lf 909419) (lf 3359023)) (node (node (lf 128104447385737) (lf 9298077839840896450600) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065200838) (lf 891789696731136012) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 68727329169461) (lf 3228009)) (node (node (lf 12550856885) (lf 8043708259921224646714) (lf 12550856885) (lf 12550856885)) (node (lf 5973401673) (lf 884758) (lf 5973401673) (lf 5973401673)) (lf 13946306040904549089338) (lf 1080949679992627228)))) (node (node (node (node (lf 1188972293469110281) (lf 819750794189783086) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12416639143) (lf 9298276018015710412876) (lf 12416639143) (lf 12416639143)) (node (lf 67626341195859) (lf 15972810778) (lf 67626341195859) (lf 67626341195859)) (lf 114852675792886373586534460)) (node (node (lf 46732801187861) (lf 8855401009271242670104) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325087) (lf 270356) (lf 12819325087) (lf 12819325087)) (lf 2105561) (lf 3178773)) (node (node (lf 1351717) (lf 9297933719155262193694) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 2105452) (lf 57730333745223) (lf 57730333745223)) (lf 69826572574767) (lf 3211591)) (node (node (lf 7315365933) (lf 9371873825534146887724) (lf 7315365933) (lf 7315365933)) (node (lf 14027399313) (lf 127552879132686) (lf 14027399313) (lf 14027399313)) (lf 9298262528114529304756) (lf 3252619))) (node (node (node (lf 1155085) (lf 1117004865827602499) (lf 1155085) (lf 1155085)) (node (lf 12416639145) (lf 9372081028500401651824) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 135250937036836) (lf 6241869853) (lf 6241869853)) (lf 140204578889967)) (node (node (lf 118759605141657) (lf 8855148809891132719132) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564849) (lf 10805411862) (lf 1564849) (lf 1564849)) (lf 15369543845) (lf 3440925)) (node (node (lf 30239724216359) (lf 7527109338470707314718) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769480) (lf 1157560359734657128) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1144046262788374702) (lf 3342675)) (node (node (lf 7449468943) (lf 8855355985369596788782) (lf 7449468943) (lf 7449468943)) (node (lf 102762089264516544363790356) (lf 891820483057057812) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1117028513516011702) (lf 3416479))) (node (node (node (lf 112161730035853) (lf 8043483056850111528976) (lf 112161730035853) (lf 112161730035853)) (node (lf 16845889723) (lf 10805641224) (lf 16845889723) (lf 16845889723)) (node (lf 6376087583) (lf 13154222148) (lf 6376087583) (lf 6376087583)) (lf 3162371)) (node (node (lf 33537051025429) (lf 6863008536317934354460) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 1157552658589745188) (lf 680003) (lf 680003)) (lf 132506789159081) (lf 3326247)) (node (node (lf 89464347826477860678582280) (lf 9371909846634584522782) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028331806791) (lf 90169080578056) (lf 61028331806791) (lf 61028331806791)) (lf 9445818464106941382832) (lf 3473761)) (node (node (lf 3288702993) (lf 9371846809433940754486) (lf 3288702993) (lf 3288702993)) (node (lf 65427317907479) (lf 1126034055449444372) (lf 65427317907479) (lf 65427317907479)) (lf 9445854497302812360888) (lf 1080943082922860560))) (node (node (node (lf 113261375897743) (lf 8043492068447412797464) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685058221) (lf 1157515273717448718) (lf 12685058221) (lf 12685058221)) (node (lf 761945) (lf 1098987168515063878) (lf 761945) (lf 761945)) (lf 3178761)) (node (node (lf 52231030431767) (lf 8043708243428550230044) (lf 52231030431767) (lf 52231030431767)) (node (lf 1630279) (lf 1157562556342026308) (lf 1630279) (lf 1630279)) (lf 68727060930667) (lf 3359031)) (node (node (lf 8560118005452542083208) (lf 8855392010868080934952) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465229) (lf 891789699281633292) (lf 5436465229) (lf 5436465229)) (lf 1675407238955171892) (lf 3178861)) (node (node (lf 1532087) (lf 9150566947541339553850) (lf 1532087) (lf 1532087)) (node (lf 5973385241) (lf 16778215446) (lf 5973385241) (lf 5973385241)) (lf 9372081034555501134042) (lf 1080950779504255006)))) (node (node (node (node (lf 110512261177481) (lf 1144009971319988270) (lf 110512261177481) (lf 110512261177481)) (node (lf 16577388711) (lf 9298239990318203011150) (lf 16577388711) (lf 16577388711)) (node (lf 12765696389844770185298) (lf 7248429082) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1153060609606779068)) (node (node (lf 47830836387863) (lf 6198817663272125448220) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 17247649812) (lf 17114325175) (lf 17114325175)) (lf 9445732885817342951584) (lf 3162391)) (node (node (lf 160532187643941) (lf 7895990176750040891422) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135754527527676485861384) (lf 17248977012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13503521126143666798638) (lf 3457353)) (node (node (lf 90673421238059478307602444) (lf 9372026947921477763116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1522266157846519874) (lf 108856348950548) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 69827109511223) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 1135020364117164099) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 2105377) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 107763280150566) (lf 6241755165) (lf 6241755165)) (lf 9445881521099733975230)) (node (node (lf 50029859676187) (lf 6862945485923151052828) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 141303753916438) (lf 1548465) (lf 1548465)) (lf 66528037642281) (lf 3522847)) (node (node (lf 161631833538599) (lf 8043618172535514284062) (lf 161631833538599) (lf 161631833538599)) (node (lf 59929625468997) (lf 137449758998636) (lf 59929625468997) (lf 59929625468997)) (lf 1974385) (lf 3359063)) (node (node (lf 131403519221927) (lf 8855419035764380090414) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269854716100) (lf 1044943972181000212) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 66528440393817) (lf 3359103))) (node (node (node (lf 43432789811215) (lf 9371765723749927010320) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124061) (lf 1157559253780561928) (lf 4094124061) (lf 4094124061)) (node (lf 6375989279) (lf 1098986069003223108) (lf 6375989279) (lf 6375989279)) (lf 3227907)) (node (node (lf 85837127663781805736280076) (lf 7527109337371195686940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459208065542299714) (lf 11141390374) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1080992018976014504) (lf 3522857)) (node (node (lf 92919941079177) (lf 9371927861033094037534) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920488879407095878) (lf 9127477256) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 2007283) (lf 3162467)) (node (node (lf 7583703057) (lf 8855401025763917086774) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068487) (lf 90167201529878) (lf 135804653068487) (lf 135804653068487)) (lf 2056315) (lf 954846689523949592))) (node (node (node (lf 82209907356971112272592904) (lf 7895963151853741735960) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341815) (lf 1157552657113350158) (lf 4228341815) (lf 4228341815)) (node (lf 729121) (lf 15972810834) (lf 729121) (lf 729121)) (lf 3326217)) (node (node (lf 122058542678175) (lf 9150566931048665137180) (lf 122058542678175) (lf 122058542678175)) (node (lf 1468216364308684866) (lf 1157552660871446598) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 59930564993069) (lf 3440961)) (node (node (lf 7181033517) (lf 7600842279266732589100) (lf 7181033517) (lf 7181033517)) (node (lf 7583965261) (lf 9396125708) (lf 7583965261) (lf 7583965261)) (lf 139104933028053) (lf 3285391)) (node (node (lf 64324987297813) (lf 8855365006862502707272) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 11140382746) (lf 14564384981) (lf 14564384981)) (lf 9298289549712696230074) (lf 900812289283219496)))) (node (node (node (node (lf 109962438246537) (lf 1144014369366499382) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639543) (lf 9298239994716249522262) (lf 8120639543) (lf 8120639543)) (node (lf 14899970267) (lf 107763145932836) (lf 14899970267) (lf 14899970267)) (lf 69827243663423)) (node (node (lf 1252047979033067543) (lf 6715326497336932417564) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 516153) (lf 130852689133588) (lf 516153) (lf 516153)) (lf 1990885) (lf 3424537)) (node (node (lf 125906229469349) (lf 8043591150937750011934) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514274869385) (lf 141302814277714) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735759) (lf 3457357)) (node (node (lf 103365905588388) (lf 7600878309163263246382) (lf 103365905588388) (lf 103365905588388)) (node (lf 64327672045651) (lf 108856348983316) (lf 64327672045651) (lf 64327672045651)) (lf 1684412239320891446) (lf 3506553))) (node (node (node (lf 9887797121271134789642) (lf 1135026961187029059) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16711622809) (lf 1157502079175065608) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 11140743206) (lf 14832804045) (lf 14832804045)) (lf 1056895)) (node (node (lf 32437673615371) (lf 7527046286976412385308) (lf 32437673615371) (lf 32437673615371)) (node (lf 1515681) (lf 1056794) (lf 1515681) (lf 1515681)) (lf 1621361844068098088) (lf 3260709)) (node (node (lf 12215189671) (lf 9371783745845017919518) (lf 12215189671) (lf 12215189671)) (node (lf 114912724033677) (lf 1126030759531855982) (lf 114912724033677) (lf 114912724033677)) (lf 111225898279995991999184944) (lf 3391835)) (node (node (lf 131403384938639) (lf 9371765743541136310324) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1107994367903711252) (lf 1761367) (lf 1761367)) (lf 66528306077785) (lf 3473791))) (node (node (node (lf 9961593105863934074890) (lf 5829873772398985314328) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8389107765) (lf 738678858970333196) (lf 8389107765) (lf 8389107765)) (node (lf 17114587355) (lf 13288439878) (lf 17114587355) (lf 17114587355)) (lf 3318163)) (node (node (lf 17044242358287) (lf 8043618171436002656284) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907840344261) (lf 1125991177113255974) (lf 125907840344261) (lf 125907840344261)) (lf 1925227) (lf 3260715)) (node (node (lf 101716168335497) (lf 9371765736944066543656) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858267791) (lf 9003083039456151584776) (lf 114912858267791) (lf 114912858267791)) (lf 2007157) (lf 3309923)) (node (node (lf 11879686313) (lf 9372062982216054931510) (lf 11879686313) (lf 11879686313)) (node (lf 135254427492550) (lf 108857154650134) (lf 135254427492550) (lf 135254427492550)) (lf 68727731871803) (lf 1143997876692082712))) (node (node (node (lf 79724190736521) (lf 7895990173451506008088) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309039) (lf 1157559254183215118) (lf 4228309039) (lf 4228309039)) (node (lf 1827025) (lf 15570141288) (lf 1827025) (lf 1827025)) (lf 3162383)) (node (node (lf 270367) (lf 9372062967922403770396) (lf 270367) (lf 270367)) (node (lf 117661570236615) (lf 1157562556476244038) (lf 117661570236615) (lf 117661570236615)) (lf 68726792233005) (lf 3547567)) (node (node (lf 1342130966965370924) (lf 9371765739143089799212) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027448525) (lf 9529638926) (lf 14027448525) (lf 14027448525)) (lf 139104664461525) (lf 3457393)) (node (node (lf 12685058213) (lf 9372081006510169096264) (lf 12685058213) (lf 12685058213)) (node (lf 14564368585) (lf 13288128538) (lf 14564368585) (lf 14564368585)) (lf 68727732084797) (lf 1080956277062393896))))))
set_option maxRecDepth 524288 in
private def p23897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7416f819d1a7e25fc0188d559982234a69fc6470c9a277432589df096e257c32482c50576069c69f811b0b210676324864713c2192c4ef89d50ac219344ee82c5057629a453584fb0b2206744bf4afb8c8e19344ee837d0c96277c1fa810309120b1c15d802f00fa1a1c34486670cd21a7c37c874f015203bc06d88d281df192432389e10c7a120416382b30872099423c82a901de03dc495453f8c8e19344ee864913c2124c244853f09f227446a88afb1aaa0d0a6a8c6470c96277c24782c7058208ac6ad8d4695f7191c32589df13aa0fb432489e10ac219344ee853f09f2274427d897f0c7a0b1415d85c90f32199c3438afb14a6351452b8857094a075c2c8881f034e046c26a4afb8c8e192c4ef89d507da19244f085610c7a17243ce86690da61e6433386870c9a277429f84f913a213ec4bf849309120b1415d8d57103e0d2c0d382df0652043c59581510b22046c4af481f805e011442b81051aa114fe323864b13be19344ee864913c218f452a8b2706460ca46ab853f0efa199c3cc8d5b103e27542b083ed0b91207e323864b13be29546ad8b2706460ca45758afb060e207c1cc8d5907d20be416c8d5d99561c326adc2290456257c00c88869ab3295459383230652191c32689dd1aae14fc3be86670f32192c4ef863d091e12242e489d38abe0ef229fc6470c9a277431e8493091212042a2853f06ee0dcc1be850913a2274c42b834b00fe0db26abc1d503ae257c00b88569aab191c32689dd0c92278416e89d109f229541948b269aa7075c6a8c37d00f9353e0eb837d0a893536469804701b9352e13284390b92183c3cb87ad8f5e1eb26a4cd4510ae001c6a3c0b3110d351624982c7058a01140434d438d821c263a387089a7b34f44df4d418a82014c28481c49a7f192432389e10c96277c4ea8561162d34f608d82068d4b19b43524aa3954616d454c4d3b93a6115c4954d3985ae1c0624d87011a6f1e8c3ab4d3594d2062c5684cc189120b1c15d80dc944b29fc3238493058e0b1452b808500e6215a502c4ad118b155c660472b8c9a192c50284f91449196e001872b0eee196a337c7a30cdd1c3e36381368d9f1b3c38782f8917b07dc08c427f84fe096412a88c484ff22f413188e4843f0fa4321821f04fe166415485c71a361bda693c3871a4d346668c80d89a6712041b440f98566120407c4d318212036a697c4790c521edc3a44d2d83b2068a693c2dd0659117622e8d271a3d1546326838d0aa134ae2408483059134a632685509a4f10ec21e82ec9a4b1bd41544c9b8936326c0c04d238a72145a68fc3811a3e125a68bcd170551348608d81729a3f0c6c1b44d1d8cda1d5268dc6670f31346623c86ad0f5e1d2a3a8c7af0e6119ae335875108f1345e37987b78f721eda34cc7a50d3134563d786ea9a2710142e94d11894e0baa127c24f0aba08540f84d0f89a2175252fc1df04de046c5308a5f0591067608d819c9a1b042c681848f05911abe06c81fb0d5e1bb63cd86ec9a1715642514d0984de077c1644d07895e0d0a07ac10701e9219e083810b10cd1d6e3ad86989a0b157425140b18216101c0584d03821602c21e2c78f0d010f061e283c108f1340631785b099ff13ac251462d8c7e18b267ec64108720aa406c86f519f71ebc3564cf98c8a150c154877f0f021be267bc6410c8a140a67ac7af0ef51ca639487a78f1e1e9a679c4ad094533c62ad84a28e6f1ee439b4cef8ab616ba390c7b90e4133b636c876f8f461dba675c6c702651d663ac849a99cf1b2c34dc7770d351b76096864d0c92191c16282b30dba13ac2ae85f1048214b429781a903820d945608ce719d51c463a3871099d732340168ce1196133a64dd86c499cf13945874ce59596063458746638cc61b8a671c17d19c319743704cdf8cc61b3a66ec6cf05f61c3e33187128cab1954166870f05f5336e166864d0c96134c26a830702860bdc09987110e8e1b3266cc5550b0d335e32d8002902f1c3c3adc7a50e4d1b7632486470eb6205c2ae85ee8ca31c04328864f8c9e000a32cc6dd022a196435e4cd5859e0e8466646c38cc61b0a669cc9d02fd0e56167839499a326ec36c4c9f89ce327a667ccab0e4932ce0018cb302311a3e3d1868e8e5b1d1c396475d8eba126a666c49b072a1d763ae8ccb8eee1caa664c31d09a51b1e24d86c70f4a1d62663c0cd0125331632a86c70269330e3ae849a93771e8c35c46798f4619e232bc78f0cad166e2cd89ba9983192c32482010b1132fe5658147161532f636d86550d8e04ca65dc65700051d6e324864709421d6c40b85f299571e8c3804c8f80fe01aa561c2dd0685205e2448481083d203e65586c68eb704b415982c50386137c250864b0c8e090456185ad15822c4c58d81ad191e1b7432c875b0936192c323880f102e165c40a4cb989be197e24d875f0cbb197c32e8002996f045c65ac00319671ae43d1864e996300b40c24caf85f632b63878cab8caa194e3298002958732845614ca989360bec653c759194b1e943874ac389be2b0a64bc49b1936061264ac78f0db92b0e1048241192e2b0c0168c950309325e1048241192e2b02651c75b093532860d68b12993f323c64ec49b19371b7464cc78f0eb5325e0d68c8f192b04dc649c6db19231e943634c8f805a06b40c24c8d859a2bca1c8c2cf0721) (ReplayFast.packedGroup 6 0x1aba34ec2c709120aec06d40eb8c8e122416382bb01d6022406d88ec81d7192c3238a1107ea08943248a1304be1934506837d03ae04144bf802f021e18f424082c7056607ec37586650d0a1a7437a8079014e0aa402980eb01f625124bfc2c50576068c323864b14221934506897f096a27d425b896913a6216c3248a1309120b1c15d898909f629a401889d093a7124c16382c5002e021a4e8c0dd11d926fe325864d09a925fe4df86470952192c3268489058e0aec06e88ed09aa191c4bf89c5137e1924509864d141a124c16382c50236059c4c480870196216a4e7c4a90c9a192c0ac84d492ff192c3238a110c92284c2b1897f140a2cd24bfc6470c92284c3268a0d058a0aec4bf49bf85760b14323864d141a19245098b2712ff13ec0d1898892bf1c0416d48d38eae126a42bc64b0c8e28443248a1305820aec2af8563040e2712356c6ad0f5e1a7240fc6690efd1cc6059888a8ccf0b0415d82068b230b1415d819e8197032c0c384fb00620144534458b8c9a192c26a801909a51376326864b16562b4c0b384da854b2934524830914a506762e483170f3a1e0438b40ef8b22127c2c540638c9a192c32486470c7a123c24489e113ba277c03189cf06f20fc425a819d054a03bc4bf81d109f615143be86670e2a1374398831689bb137401786470e3a221c03189cf09260b1c16280050012021c42b44dd8c8e19344ee8063139e0de432589df096a19244f080ef12fe13ec31e81d10a8a1dec33286e5054a2cd42b189bf04c60b0415d819701f3043c10340ef8c8e0a9432689dd0c96277c03189cf096a19244f082c1057603e42b189bf01de274427c8b27040e1934325812102361372398c2d1077903be323864b13be1c74443822b0206018c4e783f10c9a27741bc873112be011c02288d310ae075c40f86870d12199c334869f0df21d3c07780a892bf1cc4323864b13be19244f080f90ac626fc38e8887045619344ee8063139e12d41f883790926122416282bb0696069c168810f02360c5c4af871b03aa054433686d681f3191c32589df0e3a221c11582a50c9a277403189cf096a0fc41bc864913c218f42498489166a172427c879d13a219a438b8731062e03e4168834a8e63191c38e888700c6273c00280091a8a215a19ec167024d0a96326864b00c60a9419e471f8236067a07cc02f0c8e19344ee864b13be018c4e784b507e20de431e822b0b921e6433380f902061a1c469804110ae075c03e40f9805e191c32689dd0c96277c03189cf096a0fc432489e10c7a352c07c84f910ae01144e8471d891e0b1c16080ae867b191c32689dd0c96277c03189cf067712d4585419d8c8e19344ee864b13be018c4e784b50c9227844ea8561033a0bac68884ab1655067632389d50912124c323864913c219344ee8063139e06741a189d0854b1294269419d89f20b4c57540638c8e192c4ef864d13ba19244f0833b13a213e403189d50ac22cd40ce8aeb16420e8c54e419d8c96192425589d280c7124c0ce8005091e018c19784b3144a0b44323864d13ba0cec4e883770c92278427c84350c96277c31e82c105762b14017833d0e3a1c7c33286690ef61ec42a282a503a20754307897f12be157c2b18d3c80c7289416886470c9a277432489e10676274427c8a3b06ee10d40ce80050c96277c31e82c505820acc18e8b27096e257c0b88141158a00bc19e87310e3a1994342874b0ef611e4031885703ae350403c40638c8e124c16382c5010a01940318d3a958b191c19d89d1033a001424982c7058a021c57d8856944b123c24483b886770674002864d0c96124c24784890676289416e833109aa12941de4a258c8e19344ee833b12be0674002864913c2123c16382c1144a13ec6a4897e944b192432389e10c96277c4ea85610c9a277419d895f096e2c9c59a84a514490cee0ce80050c8e123c16382c106762a740598887014a2ac2512c64b0c92274e2ab85868a7f0b741de433b833a0014323864d13ba19244f08493091e122427d8d5112fe351442b833b06960cc401780470966234c29f89d50e62274c07c4731833a0014323864b13be123c16382c107ea351a07cc6490c8e278413284390c9a27741be81d7020a192c4ef863d058e03e229fc6490c8e278413284390c9a27741be81d7020a192c4ef863d058e15841f680f98b921e5c3cc86650cce1ab4343874d01ae01e423c80e700a603e4495433b8c8e19344ee864913c213ec4bf8d51033a001432589df0c7a123c24482c705820aec16882dd13aa15841f68431067612cc2e487970cca1cc41d880b3110e022c6a6433b8c92191c4f082dd13aa10c432589df07da158416f864d13ba067400284fb12fe351442b837d020a18f416382c505820aec0b98171023605044df859104be2cac29c8b3b037e068c53f8a25008e234c0478ac501f23464073892a833b191c32589df0c9a277432489e10926123c16282c10a7e12cc25b895f033a2954198817309f613e4257897f13a2046c16e89bf0b22158c52b419d8c8e19344ee864b13be14fc25b895f0c9227846ab8019002e221c42b810306fa06744e8843509f22bec017807d0d0a199438e833a95f7191c32689dd0c92278427c8a69006635520cec6470c9a277432589df0a7e12dc4af801710ae00644438d5b1aae124c2448afb0696)) (q (ReplayFast.packedGroup 6 0x2a3619d83c094d30ce41a58a1292ff192432383d9858e123c16080af11290f063248647091e12241dc8a6914390cee3238649078227fc01b86490c8e192c19d8a308783191c3248ad1139624043258a31006e0b1c24782c1078202cc44a80eb07b2013c4bf8975096e2a6452985c3814a2ab21ecc6490c8e0b7450e808b15290f0632486470c9628c41e083cf845208ac4ba801911290f0618f80050abe1924323864b146200dc31e848f0902170c44a83f5078212dc4ba801710ba075c1be8b210b8a164c1ec8a23079e284c16e8a1d01162a5c5748a8c879f040421b803300fa1a3434486ff0f021d543508479079e02a2590c03706fa075c32486470c9628c41fa81010f321e7c3cd87530d0e1a8c03e80ab0066022c50982dd14390f0632486470c9628c42e1889507ea0c7c00281010abe00dc31e848f09022a6458f85c901161e643cf8a1d0f361d4c16e874d0d46284c0548377086e0f0457dc3db1445170e18f800502022adc2af86490c8e192c51880370c7a005400c885d12ea075c1be84b7163e2bdc5748b2f0b86154c3cc85870f360b743438a13006601f2574c6490c8e123c2408593078e2b4e1ec8a22833b0de425a83f103392b4655b864b0c9207cc2ab8588958b2b3c0c68b26956f129425586490c8e192c51880370926123c24483b9143a29a425a84b713fe25d41988019002e001444a885d03ae00dc1be86490c8e192c518822b07da0b1c24482bb01d600bc4fa8ab18116036c4804a6995322ba41d18b1e945f154c516c4a50945002e00589fe93e710e44c489f30c1d199633280ca944300dc324864709f600c448048fb863e0ba2398c6490c8e1cc447d8a2293e71ecc358c7530d6127261658d38927f154c25148fd863e008247dc099156d239e25584a2916b23f447d88e7018622d247ec8fd127e02dc4f946b785ba0d2a075c2c50576068c075466d8cda1ada075c49309120d1c06580eb161d255e18f801e91fb02f405a89568d5b092c0c140378c9a191c24482c705761ab401b80dd11f920ce18f801c8ccb03ac53440378d5a124c2448037068e199201bc6ad058a0aec01b89c914d100de356864d0c8e0b1415d8037106527260d180ea932f12bc17549598926122416282bb03460d1c449c0eb019520ce0d189968d5b1924323864d145e192c516802f0e3a224c08183f5045620cc4e489590d3a1ab24eec103087202244c449598c9a191c38e88931492256404b8a2113ba28ee247848114aa0f72419c6470c9a277438e889314aa07a451d883300c52a8e5518aa094ab192c3238217149b156c2d646d38f021b4a445c103111520ce323864b0c9a28b42478481156e0f74419469f8f361a7a524c481058e0acc07b46ad91fa10e404489890d5a029a37bc6f705512776323864d0e3a224c5548649145e192c5168489058e0aec51d89c90ac62774550808901b623f24eec71d1552191c32688931476192c324848f091203bc4ee858909560ee24eec64d0c8e123c24082c10566154c10d83dd13b928ee326864709020b1c15981e900c603dc04a8958944b129c2694a1186ca14ca506c64d0c8e124c699853293eb040c055807d13bf1a7c3cd868693bb288404c806293ab12a426946ef8f721bba4e8c7530d4507360e68544801712e400549c58c9a191c0df852e9313099406c46af844a1722152c6af054a2b841888ae892ff0b141608d20824312dc09049698d661d224a2c47911db1a7c3cd874c8cd319a434446b38f721aca445c0ab0d5a03623c6c7a50f191bae2c880ea8d5f0a9418986ae81d71934324864701d61bac517485b8942161a42bc4ad0251002e0058a529067166451047318c9619243238a310b32288a375c4fd13391b9632486470c9a28bc24982c7058a0aec04381a710ba267401a84fd14d103ae326864701d51abe1858af681d713e427f8996819703ac323864d141a192450980cb09f616444c440cb81d62b4406586471066192c32486af10ae2cd425285570b12161c0f983990dca050c3758aeb0deb0ca417446eb85b6350c08b46e5819603ac42b8b35094a26fa357ca550c8e0b1416082bb05662ac4686888b014a2a72342c66d0d19199616280eb0c8e1924509864d141a0aec0d3898909f634d2090c00714a5032e075859101d6191c3258a110c92284c3268a0d058a0b044c484fb164e12d425b89f512d205cc00b885b019623b40268cc081d7191c3258a110c92284c3268a0d01d625a425b81211312049c27d84a9164d0bce1798197994e126a090c64b0c8e28443268a0d01d625a425b8b0b0c96065c090864d01d613520cbc64b0c8e28443268a0d01d625a425b8649142627140948563095a12a459540eb92fe00bc08786470c9628443248a130c9a283431e80eb13ea0de425a81971312046c08e89c505d2158c33284d3165519963258649091e12241dc80ee832f074427d8263032e151467a86e481d725fc017810f0c8e1924509864d141a1abc002801710b604140eb837d00fa1a1433286e501d6271408d898909f6098c0cb40eb8c8e1abc00c888b002e216c3258a110c92284c2b180ea8d5f25fc323864b142219245098489058e0aec3578563138a046c06d804e8d5f25fc017810f0c96191c50886491426123c16382c10d3a23b4027843904ca046c4e282250d5e022439846af8202) (q (ReplayFast.packedGroup 6 0x199200ac6490c8e0b1c249848f09120b1416082bb002a021442e80ed0166037444a890101f6022c0208a1d033a349c1978a13139e00cc0e386651a5a28320cec0ed0c8e192424982c5058e0054042885d0c9628c401b89ff096a067453b8a5300e6299a0cec19d095e0cea0cec0ed0c8e192424980150c9a192c247832d033a27fc4ea82a4833b124c324864709120d2c3728a1281f72974521807314d903b63248647058e120415980ed01f6256a076c6490c8e1a74480802f09260b141638015010a21743258a31006e123c24082c10166225407682d106e627fc1bb800712ea0db4536805703390dde00a86470c92124c16282c7010a217434e890101da123c01b864b146200bc16080b3112a0b441b989ff065e129c3268a4306da13521b9c3f506fa075c08284b5001201f418b868d0dfe1c6a076c6470c920b1c160848f01662254075849309120cb41de89ff143a00240458a42802b1924323864b146200dc163848f09020acc0028015096a12dc4ff897503aa006400b889510ba040c11583f506fa03b403e86890f021a8405480fb12b6025c57d436d81d6192432382c1057624040458089143a272c16e820702360142076c6470c9200dc3258a31002a12d44ff84b712ea005c42e8019112a124c24784b30656075400282c709120aec01780ed02ae071c284836d01ba24040188089133a046c4e5436d805e00dc1be86490c8e192c518889507ea08ac08180eb0c7a02ac35187530f0615046608901144200cc4ce8a1302360b744e58a1d0aca2a82076c02f006e191c324864b1462005425a89ff096e25d400c889509660b14160816b0082020e07586490c8e192c5188a551545010607586490c8e0b1c24482c10576037410389010112272a00ac6490c8e192c51880ed079e03b40ea837306520ddc3238649002a2174082800500821d4c345807b00fa0db43c286ff0dae1dfc3c0879d0c9628c431e808312ea00640b3889507ea0ea42e4436d805e00dc32486470c7a124c24485430a8a0db45348ae0810700bc32486470926122416282bb02a2043c1a581a7142600d44ce40418c8e192400a885d01da0dcc194837703aa00143258a31006e18f436a87830a8614240e3812d02c625d4114814e802b03b41b9832903aa001407586490c8e192c51882c709260b140418017002a00bc4ba88950452040c1fa84730b16287438b899d0082240404584710156097435189cb0ea6199c36a810f02a11c5e3238649142603ac01b84fd166a2bac3758a9c8b1703ac2478489077911ce32486470c9628c41fa802f01d6123c24480450086267448082610b1611c6045843311150dde00280eb0c92191c3258a31006e0b1c249848f09120b14239847106fa0ddc42e8a130106005c00a8045008600bc4ba8895133a240411482611116022c2c5437381da075401b86490c8e18f4249848114ee2bdc1b687170a860dcc0ce471781da03ac59581d5000a1924323864b14620b0415d877f0f0a1e0437f86d70e2e225400c89750452054408787319532081c0fb89ca8e2f1a843ce8a3915ee1924323864b146218f4247848104560fd42e380a90b260f4456941d5806e192432381d503ae25d400b885c86db19243238493090214241aa836d14311bae07586490c8e123c24482d10756162a0e3c49309020b1415981c6875303ac32486470c9628c4247848905820aec10383bd1396159450e419d86d22862076c6490c8e27fc00280eb058e120415980fb12b61c7444a819d165629dc0768aac833b191c324871d112a27fc002864d0c96136c0b386eb0c92191c3258a31045603ac01b863d091e122416082bb040e272c1d4819d15420b44046858a8dd7191c324871d112a120415982c701f6256c4ff800501d6137455280ed14dd0ea6324864709020acc16380fb12b607dc5438a6d01db03b407f86490c8e192c51883f1006e12d41bc80eb0c7a123c24484810456025c51183e10b26171c3cc879d0f3e1e6c3c087530e9a1c5c3518479062e02ac1d482d10b170ef450e41c786da071c3248647143200dc4de85110c92191c50c864d137a14cc02c8a7a87831d4c34543b983ae0df403c41cd81f603b44ad40eb81d612cc55b855f0c92191c3258a310c9a18f41638489057607341e086eb01ba24042c5889504560fd42e487990f361a1c1dc89d309a90ee60808005006e192432382c50576217400d81d706fa059c1dc458b81d6073455b858a8dd703ac0e68ab70c92191c375858b11291bae01781cd000a03ac259855f0c92191c3258a31006e18f4081822b07ea17243cc879b0d0e1bac6a9885c8dd7192c0e680eb07822adc326801709a90cee325833a877301f401881a71339073607581cd07820c74324848f156e192c24485570772161a0e6c3c10c92191c3258a310abe0b1c160848f0166225411580eb096618f41fa85c90f321e6c3be8ab7006e1934249848105660cb41ed88c50aae161c16e8a1306ee25fc39889e10436135409c89bd0dd607324bfc64b0c8e16aa1e0c64b01d62adc19dc64d09a503ae16384890576036c0754121824225d2075c6470c92192c51880370926123c19d80eb066227fc25a83c081d70cec32386491202192c5188037091e1224002897f04560fd454684b5096e27fc4ba801701d6217401781d706fa27d404583b91439) (ReplayFast.packedGroup 6 0x20e08580828eaf09a469643b9820a0ee2043c10d010d02060868080810b043404240f7820e03da2a7c64d0a9d1536326854c8a9719342a545498c9a1522056c10b015902be08580ae8c33192430c45d58c96175231dc6470c75174e32585d28ba3192c2e845cf8c96173a2e6c64b0b9918e632386388c6f191c31b46358c8e18d2319c6470c65185e32486168c2b192430a46138c92184a0cec10b03391b463cd86d08dfb0aa423c8d1d0df91a7624d869d0ead1bce37982a88dff0aa437f86fc8ec30d94182475d80fe0132398c49b19321dd2394c4e1161d1b9e3dc86e68e37329435d471996360f1c58345438c96191c2d685ab04120efc2a146838e8e1a0a1d3c029074d1c5e2da859e8677193419d8717097612dc4fb47178c9a192c50a84b913f11bd63bb87908dd71ddc3d4433b8c9a192c19d42f7859a0bda372c1190d73126c69b86b88dc72c1c20a8ac08daf122424084208d9f19343248037144e17744f646c789c2330a357c56112dd150e16685428d471e3c3ba469d8f461ae408a468d89f2032a345cb1b161e18744494599882a1662344c6dd15b11376326864b0c9213722f3c5e70e520e5a340c2cf0e1d199625b84b91359195e1e88ca88b871b8c2f386f10f55166e1668cae8b331d741cb458b99620b3464e457f8d8e04d219dc96b12da12d44b140638c96191c19d80630b2e16544d040638c8e192c19d80630b3226d22b8c7a50ee5150e66e81368a231d8424d44dd945625cc25d89fc88e7143442a8057123511c64bc850d12ed117e4c085dd132110de2898511006d0f6602b805912310f3e24d8ca705ed0ea6065864d0c922804286898509f6280a1d3c0df00c2000c32b868086ef0404045822701550dce2b8857f09450db622f863a8677268c2cd89b2862b324c0bf42c7870e10f424b42a58c8a150a0eac649047215e42e841cd84ca18320e3c4a70de90676118808281f711ec23f834681db0fe42308381092d03ae23c896901e5036e0828033086e0362059c22b07ea11e447680a681070ff4057400b8c92191c34e8901001603ac3248647091e12241de8a1d0106022c1ec40838c92191c075848f001612241de80ed1439005636781348017036c00580eb0c92191c3258a31058e123c160801515420ca40598895010628742b289cb03d229244f08a87012a256a06dc00b0c92191c163848f0582005419480b3112a020c50e808b0d3a240200ac00b094e0cea005c00b00a61924323864b146200dc1638493091e122415d8015010628741f680db096a12dc4ff8975065e005c00c800503aa217444a810506fa01ec11586890f021a8455880aa81b72a643238649010628740758b2b074a2c7a041c0eb091e12241dd4041868e0b9a00ac0370c92191c3258a31002a27fc25a80eb091e12240ce81c6802b191c324864b146200dc00a84b712ea0c7c07582c7091e122415d871d077603ec06d8895143a022c4804015863e294c3248647058e123c1608a990166170c44a400b8c92191c3258a31006e0b14160801500160104041812114ee12d425b89ff12ea0c7c0b941218c9a192c18e8a24810703ac0208a7f00160ea2020c00b002a01040418323063a03ac3248647058e123c24482c10576081c05983a9077a272c44a81211541020e020800b002a03ac32486470c9628c401b848f09120b1416082bb040e071c4e584b712ea05cc0b5831f0032020c1de88950243023450e404180161924323864b146200dc4ff84b5008204840e3c0eb16562b3c324864705820aec3984121806e192432389ff06f2192c51883f1002a0bbc25a83150e321d4c3cf800b01d6193431e82c10576134c253820707521abc4e540418c92191c4ff82c709260b14002808510ba01cc02040dd84520542005c10f002a03ac32486470c9628c401b82c70926123c24482c50016217404280dd13fe12d426e8121033b0eec4cb40dd81d61924323864b146200dc18f8323002e04844ba84b71655002e00a80eb0c92191c3258a31006e0b1c24784890576002c0ce80dd1202071c18f8323077a048450e8b2b154229ac04784b70062272c4ba811b1339071e324864700160674002803706fa0054177864b146218f44ff84b507e20c5438c875312b21e0c6a7419d800a00dc1be81d7020a005417786490c8e192c518802f00fa1a3434486ff0f021d5438d86a1033a27fc25a83f106290676002801501d61924323864b146200dc31e82c7091e122424082b3063e0c8c1de8a1d07da03b40908a7f16562bb425b83a712ea11e400c88950456073405441218c92191c075848f09120ef450e80ed074a1bac57340ed95420484544400b802a03ac3248647058e123c24482c101662254005802f008227fc0768a431542001c4ba80fb063a0ef45448a1d02430e8454b40fb81d61924323864b14620b141608aa314aa05c2076c6490c8e00bc02089ff058e0b0424780b3112a01c400a80eb0c9628c401b84890d3a24040458a1d077a0c741b681208083191c32482c70582123c059889501d6192c518803700120dcc52b86eb1485002e3238649058e0b0424780b3112a043c075803709120aec06e80fb1202022c0448a1d13960ef42578041006200cc4ce8a1302360b744ba89bf0015010616886490c8e192c518803705820acc51f8373000e27fc4ba82dd14be)))) (q (q (ReplayFast.packedGroup 6 0xc1c0c48a3b06050c3669a818d032229820c4c3910816192c32486470312098c2f985590b5a0c340f38588861b12cc183848f0912263c1dd82ea84c7011c58e4189991a12d401b8047060e12cc0c48b3912f62d1427282eb0b2a0e646618ccb07262c920c4c55d0c920e4420586470bde2bcc2758b1b09be0c3425a85bd072232341f884b311a61dbc0c4830705d2263a0c4c037089a18f41998b0f146e2c4c28081890a0a188c21682630df90e46587804709ca0c1c259840f06660ba458e898f15ca0b2c6618ccb0721103e18384930912103c4da8342881f011c58e84b5060e12cc326882d19860ba4665898f15ca0e4618183bf160e192c324839115f60e6466c8b16808f103c02380370bb6175c244848105760acc21082510d9d103e02383e78c9a192424485d7090210743718a2686f327cc28340cb8e9e234a023c4b50972192c324849309122c3c271804715ca0d0c16580cb141e13f4169851119861b0c3b181150ad22b2c5028b1681972c3c2eb84f90196176c36b872a808f2c3c2718a37096a0de42eb83070c96191c31e84930912120465484fb0c02180c27c8ca7164e266c0658cc305d60d1c583841d19960e640178047145223fc20a840f01ae0e4c67d83e70df532a658784e3096a0c1c3258649108e330c46987630ede0bac1cc8569162e0ba41998507140a3392653cb0f09c6176c4dacb27160e330c66589b505d532660a381329927055c0934b3b83ee045a59ac147022a33a40994b3382661db666f876c965f107c2f74b27859e2c1a590c5b516352c7e247848107b91c6638c8af28dd732ac16c459d8b6a1672030c0df00c1170e2e181848dbf1bac36f4aff8052197257dc3a107212bde2b08aef8e020b62576c1ad0265196632c818295d71eb437d4ae996262c1c56c82cf035a1c3a493c50d1371220e4418097124d2b9e599861d165d142e285849a95c3331435d4ad38eb21d542614ad1901e04d2567c2f7156f19dc38944718c9a191c2384ab1835a326a556c40b048217ca555c1570279263e5858af306122b924bdcaff15de0c245994471931e11c44bd498f886e1934323898b0a1e263a552c0270301187e6ae82f68c1f02bc00d454583ae0df4132843902021ecc3c1860d0c1e15042a285c10c3e0aa2551c52b0c752a8611985d2854f04143a587490cd21a7c03d82a701552a760ee854c8033006411d8d02953312ac1d9831b05d52a5e29c89f30a092a362da84be951307a40914a87955a2aac1644a7f8c161eb469246a7841604d2063ccd70d4e031a53dc26f03b20b2253bc3a10add15ae2da856a94df12bc52481e505d229b61c48d2894d7100c0574a698712299e0f0854c8d971bd43654a5f8c0e10b437e4a5d878e0be252bc3830601294e68b862a949312bc2a881e503c2049a521c393060e0efc1814a3f8652344251cc37f05c928c61ae89ac945b32d408a4a2584e21862511c2330ba1288616b8a1d9a86045250cc14319d5284e18482d69403012c0ec8273033d27fe1df82f893f3129c18e82e893ef08ec0b549f38ede234a4f0c3070601194632882d693ab07cc07749d389d61e3a4e5c539098126fe1d28392937b155451646838d061b824dac399072926ce18f82ea935b0c6418045f5863a0c022f9c5f5094217ca4d1c145022926760d78c9a8d6b1ad415449898efe1e4a4c2c55d12d925fe18e830292f3065c17c497787320bb24bac3fb0ba125be668818092db129c251496b860e0e641754969835606024b1c31105f1256e0ab812292b31dfc24d491b85f2205c1c94901814a027c34d8cd68407080c0aa885691db12bc09548e7871602123cbc7970f5a182a462c34105d922560c6885491270bac18382f891170e0c42ec1e51a5121560a681148f731cb436047af837e04f23d2c141027e06a40a187a48f570c1c3d4c34d06011e9632c81808f470ccc1cc82e68efb0e8c3be479b8cba1b04370811503021e660a18791835204f23c7c55511cd1e262da87590f1a167a29ec2690345062629e81890a091e1e33587c08f0312bc176477f8e5a0e4a3bec393199e0b6a3bbc55519e5179e16785e688e7144c23940b3820602ca3b8c10113e51d960808cfc86ef0fbc1bb41cd8c8207323a9c10113111d1e11a8d088e87192c68742db85960b6a2e4c6430b91171e32185c681af040406b40d982020362314c63f0c5118ae31f862a8c4b18fc31246278c7e189a03bc10500ed0b5616582d485b30b2c16c42d785960b5a2e2c6430b891826320860885eb0b3417a42f9859a0be203ec10500f901e608280788a8b19142a240ab820602aa053c103014d02a608180a88c171904305460f8c82183a306c6410c19150632285408de31d4c3a146b58ea61ad2001c6f100051a5637886948cef1bc433b46a98e8e1aa2349c7470d2519d63a386748e731e6c39c47338f361cca38ac79b0e291cfe3d7873e8e7b1ee439e47638eee1e22353c7770d4d1a463bb86908ebf1e3c3b8467d8f1e19f23aac7a50ec919c63d286708e9f1e8c3c3474d8f461d8a24dc75f093511e63aa84788e971d3c23c47498e9a11e237dc74b08f11be63a4847885531bec15446618df20aa2001c66100051dd632686470a590e4e1678392872f0b3c1cb40f181fe03c203dc10500f50bee16682fa81e703fc079436d8c8e0db23b9c64b1a25) (q (ReplayFast.packedGroup 6 0x138c08884af094e12ac5658b0b162e17f408f819f031a29545908998823f12743268647001614bc0d48649058a0b0456c816b197e200c6754111961e2c74271849d0c9a191c005852f035214b41a6864b15ca0b2c0888a7506ca27145798ad919d6126c0a1871105ee0c1c26d898e82232b941658b0f163a138c120849d0c9a191c005852f035200ac64b400b8722002c247811f0992124c257833102ae1a2408f800b07220ea408e811106190ea6589811f0016123c2648493072212bc198849f02ae192c32385ad04121ca45744391893e127432486470912120459782c5023e002c16084c902d6295408f811105760b140cf830d96261a2c58e422985961a7208fc00b023e04742c8411f961e0fc4589800b0286124c2448481061a12bc25684a91a0e047c5728b1716160b2c29c82290672234c532874d09820c4c4c78a5106021d741b5430d961e0fc4589864d09261224565818d081e0c341998343094e2c2c29c8809152d0c365878acb031a0fc4589800b028619343258649058a0b041d48b0b02e614e43ae830d132a264c404839114c9103e2498481058a0acc1b581c508e10e46587833915ca0e442558b1687532c3c565818d0016050c2538ae5059604544dd8b0f07e2234a1c8c5630d72045a186c00b058a0b040b9864d092612041598987061a1d741b581c5075210dc4d742298c9a192c3248a0b1412158c4e1400b961e002c11484fd162614e4380872915962c2c25384a515ca2c5c16585110d8622f454a4229962614340058b0f0a721ca4326864b0c92124c2448b0b094e136c1a18ae5060e20c469c411189261224032c2df0685002e286811100ca127c326864b0c92191c50b800b0b560bf426d84dd1615002e324864d0a1a044450b80650e022c4c00584ab081d002e11486490c961934515800b09622c6c26d859505fa287a114c6490c9a25cc3258a2b0016129c1c882e1063e0bf450d8a1f0452165456a814d14b10e46253800b093e1274324864709ba0e44573450d8a1a1614207c4a516262c3c5858ae5059604443948ca30d46103c691458596261c04565850d15ca0b2c58787290c9a192c2588b170936136c384830712ca13fc16b450d961e12ac58b85fd163a0cee24e860084531924325864d14562cac2b28667138d064e68d874882232c4c1a68065161e1c043268649146e2b2c19d800b0a1a1154421897306020c1c3468ae502222c2c2528b170326286c1d58a9483272b9458987290cad04463268649092612241a18a0b066a0cdc3258a2b04521ca4259814b0962064c1cc858505b2271c38281110ebe140a0c9c55f0c92192c3268a2b1086002c31e8a1b01de0fb40f9866b08f21e7c2e286230dca064c37f468d894e0c7c585814d14a10cee3808acb069a01945878b130c9a192c19d84a709562c2c58b853906020b8418f8a51029a1abc4b8433b961e2c4c249848906860cec286868c86771c045658ae5161e2c4c394864d0c960cec58b84b109b60c1c4e484ff12cb0b2c28888d30d8632ac08c856705b10cee5898ae50596124c2448343069a2c3c394864d0c961294585833b09fe259450484bb1a710cee57287011596019458987290596192c32488d30dca32ac0f980ef0732278416c4065961e1c045898729093e12743248647191a01942f88241067610dc565818d19a50cee38082bb058a067c249848106ce2c3c589864d0c92122419d898d142e14e427e8a030686129c562433b8e020aec162819f092612041b38b0f162612244b384ff07520d0c16f84a706762b124b3c70105760b140cf849309020d9c5878b130c9a12244c5853909f20ea41a184a71615019638082bb058a067c249848106ce32345878b130e520acc5658af3031a11c40e18065161e1c04565818d163a0aec162819f16261934249848f12ce17f458b84ab094a0cac585898f0a72260a4b3c64d0c92002c28689948e032c3c25484ad095e2c4c58585390e020ede58b8ae50c9a19242478489160e0edc1d08a1a8e0312bc57287290926122468384ad162e12a4585853905aa0b2c24f849d0c92191c27f85fd163a17c41208ca3192a05fc207c1a9035a103a16ac2cb0c9a192c4b38a0912ca158425d870105a9259e326864b0c92282c4b384b7141d249e25c811491ff287416c47a98056017a395c00b0c9a192449389b08dc724d4491809910d51b5e00d84c900391b3e30386fc879f0d341e7465787322bba178c04705e22c3c2728c8d0eb23294579871905f10bc6579804705e2156c179c64b0c8e27fc2d542f1961e1394646819684c71654179418996262c3c58e84ed0c3a17f42518b1b0aa62c5a032ca551636195c55440478c9a191c2498481060e011c6468263031213ac297852d03520da44e28065161e2bcc56c84e50622294450c801e8313011c0c4849309020d9c58984e7191a0c1c259864d0c962c3c4c78af30a720bac50a839919860bc46658393160d18062ae86490c8e0e462448481165d011e0238391163916f6325864714990e4618385bd0c9a191c275852f06060efc3ba836503522c3c2728b0714ea0b3c01583908b7b0c1c0c48b13160e0b3c3d48b0f07e214e465187590d461d5469184bf035206b40a1840f827a2b621f8c4e116250e4632486470a22330c3318ccb030a2ab41cb41898312011c3448b1c8313) (ReplayFast.packedGroup 6 0x24436ec6950e151abe1c185488d3b12bc094468d86620c0a200c4050802265a345c29b08cd1a262f985f90aaa1862340c2970c6d19fe296867b8a6a199e0ee8d2881db03b4230899707ee0ea2163c45b058d1996575860a82cb0594094454f871a153a32bc15704dd19360df81408c9710fc1d4426f824e09bc094434982b204fa1a2c349090e0d12324c5ad0b620fec2ea464784d6012231ec6770e15188e008866f0cfd183e11e84c702e5119e2338aa2880f02940094019880e0062300c4d102e516f618482d88b5709d416445a98dea1da2163c3f9058d16460ef82690591161634a872e8ae7043408581570035150e39783928a5300ac001451d821a041c085888d1092015c4364015859a0052286c38d0a9113b62978535111604f201ec03d002219c433d44dd840207c2139c07f0eba012c1398d3089b71694511449789f6125a264c3fb0ba5131627589bc88ef11bc23a84770bba09f453f44bd847a1d0a112c2250ac6171224bc1d10a81124e23182970b5218da247c4e5154912260a484c30eda04d2238c4710946120628e854c88e31314694445d9a52153421bc61709d6103e4de861883f334540fc4409881217521f8c57304e2128c2758616864f0c9c26c416182c2084c09f400b801629ea163c00b058d03b600580ec87cf002c22e43cf80161d1a1dbc00b1a3d0ea600584968593002c16443918222255219dc0b711c90c364d489ab0bb6269a179c7b907290bc60ab813e85ab0b2c32f42c588b20a2469742c1851218aa159c7590eaa272a114c8eb128602d44f241899132243405e890a824301fc00e4063829204ca023c18d022900561e8820b002900de481895d012e21d2005c00b00c600dc1788b0b0c9a192c4e78acb09aa050c587818d022a26ec2728c8d11a500de005849309121204114803715ca011c18f88fb06020d1c1b5807f0e3a0072023ca5103122c5c593822902422c2c0058047161e0fc40318a550aae281458d8acb029a0c345694189964e08a45898b0f02422c2c29c800b008e0fc403188d30e9a12f42da8390806f08a45898b0f02422c2c29c800b008e0fc4326864b0c92124c24782cb05a200dc58b8189066227ec57b89fc831300dc58b82f31596124c24482d1068608a45898b0f02422c2c29c83f100c6123c16282c105662aac0ab82d5067229940e2807f0c1d00de165822916262c3c0908b0b0a7200dc005804707e2192c324849b0e120b641cc8587067615540c442f3859608a40908b0b0016011c58783f10c9619241798b170752126c38482d705b213fc1cc89d50dc90ea61798b17059608a45898b0f02422c2c29c800b008e0fc4577833b8c92192c00583990b0e15541f38b1c85e70b44165822916262c3c0908b0b0a72002c02383f10abe126c46987090e9a0b6425e8561076d04860908ae50596018c4e78acb0016193432584d3060e13540a18b0f04520fc4324833b09361b0c3848115022e0b5c16c81f309fa13fc1cc80ef1456159458b422980c62c3c27282f3027a050c1d48b0b139e04845658ae5031a08a21d4c64d0c8e0bcc2978b270016011c2508063027a050c58784e511a61d34261830d0723295458d430d960e002c32586490b6a2c5c2c3839912b20f2c55442f380160c342518529060a0bcc58f430d80c606fc53a802b035215745838b1d161e139416785110cc60c32179ca5500c50aee0c687a4823f16d429c884080c7047c16282b303860bcc15d806306ca2c7c18242f38576047c03183650eea128426f81a915b2192c32385ad160e082434042bb823e06a456c800b0c9a192c16282b315e60bc40e18b0b09aa134c66d8143060e0d3409987750d9a128438882f905e61c6208fcad9161e002c326864b0c8e047c15d8c8d15e60bc458584e5035a134c5898307079e14ca19dc2cb0a210aee031811f15b2328432686471421047e56c800b0c9a192c08f8af305e22c2c26a84d302860c1c09986cd0e220be455483c9160d047e08f8b13161e139415d872b15b2002c19d8b0b0a7200dc36e818886772b64005864d0c960cea15dcad9023e2c4c005864d0c96124c240836705762c2c19dc4d50242050c57282cb19d50aee1a68b0f0c9a14e469188130e61047e0318ad900161934323853306ca0d3457982f119b62c2a031c689163a2b6453a81ab058a0acc0e08b0f0016193432384930902018c2978b1306d61cac2fe8b170aae128a031c68914ea2b640d582c505660704326864709da28342998b07163a2c3c272800b0c9a192c2448481059e107415d811f041216f458d806305fa134c585866519d50aee3268649006e26e42ed89b6823f1394387411193e202d447c406180520182005c647093a044458d811f0016193429683650a5e0b141598a550381047e0888b1b093a1934323800b0a5e06a4296834d093e124c240836915e627142a18ad882232c3c3238649093a127c08885f1163a138c08f800b0c8e1274326852d05760d9453a802b161e192424f81110be22c74271852f03520c360c2824b1581047e64a811e8577191c324849d093e04442f88b1d0b262c3c271864d001614b41a68c8d15e6126c388871905f5044619d8110823f047c57282cb1945047e58784e50c960b1415d84af094e12ac565819f16162c5c0c685b51016328a088cb0f0c96192416282bb163a))) (q (ReplayFast.packedGroup 6 0x9643208107021222b413d810d109e098c03a80fd092a0b0c2c985a311a2025410e8ab90c5e153447a81d70de61bbc106407589060ac42eb80770c6e03cc2d185a100ea092c083810b09160ae42eb8617021a03f40848495058624dc42c89f111be22244f589cd0c8210e4132809b07d6114c10e8281155e17f455a85cb1a5227b40eb837d0df901d62eb8483056218dc2c9863909160ae430b810701fa042c206841508260914186833b0c8201d405b83910dc624d41f587490e720f4a03ac641020e043407e81091142213446788dd012a087414083eb07a62abc39d87370c061a9437986f900ea02a2122c107021215ea079c07709160ae42eb8617020e042407982450af7030c05e85df116509162eb8483056218dc2c98639021a042426682450af60e4405b884d06fa0dd4470851f11b115ee18683f50456122c15c85d70c2e0cec3208413081a043407e8109092a0b0c0c9866b09661e7c69485c50bfe1bf422f80b7109a075c470445f821a041c42881d71271091624582b90bae185c19d830d09060ac431c85090c6e164c22f8244899b041c084893b016e238a19dc10702120cea22fc10d02120e4405b8285109a231c1be852111c10e46086810710a20df41ba89390a3e24c2186c1070212042c43180b710d50916150829f0546104c206810701fa042424a82c307ea064c33584b30f3e1e0c69485c50bfa150449c80b711c103ce2eb8483056201dc31c85090c6e164c24582b90c2e043408380fd092a0b0c08580f31a52117c122893710b227c444489ef13da1904132822b07ea075c1be830d0d0a1a9437f80e501c209261dc80cd014d0916086810701fa09141248263016a254c4aa88530722254222fc10d01fa042408588df11f223dc427886511ea091412483918c8208ac1fa81d706fa1bfc186c7a10f0a17142fe854081e7175c24182b100ee18dc2c9863909160ae430b84b3049603ca153c0b508722552131c1070212042c43780b510c9064e321822b07ea064c2e340f38a12043408380fd0212042c49b885913e2237c44489ef0c8210e411583f50b8e1e743cf881f0e8627b428f89e708ae0dd4335407789160ae42eb8617021a041c07e8109092a0b0c08588b50c7e0e442bd893710b227c446f888908b210e40798263039e075c0e981cb08be27b44b0830d14ce34a426684cf0a4627bc4f189e707ea00241bd80570e960a9c33480cd00ed098e08488df09160ae42eb861713e210e41328107126e1164144810b1112043442c863f01fa125416185e105521bfc3e187a10c5a164c30789ed1a5212cc13189ef0996278c1bd83f30df9098e08488df09160ae42eb861713e210e42ec8107126e11640858889021a2164410863f01fa16541fa89eb0cd617241bd83750bfa278c13189e705fa2be2307c0fd0dfe1e140858889021a216424882bf06fa1d0c37e84b307ea174c4f745e1820e24dc22c82890216222408688590c7e124415f80fd044e0874115822312c227344f789c10bba27b41be85e10ba626342c985a513d218b44f583e50f0d178625984d1054a278c3c183f30cd5177624a82c3099a34a2079c48b0572175c30b8107021222d41c8857b11be27c4132893708b20a2408688590c7e125416185090a9a27b428781d706fa0c340858889021a2164083893701fa0b0c15881c3038a014c07989cd0272258400382270bb701ec334866081e7025410e86b501e50e4608381090bc217741c8457b820e04242ed833b867624f2263c2b90586067a127c2170ab613ac3178d010b5a1da41fd857b049e050409f84a3036e08f426382c91a56020c4ca810d07b61ddc3078551003a0bf4296457b8ab6085c275862f0b5a08e409f89950af6128a4cac2170ab618bc2d68d0107f6175427584c709451da6126876904e207c24c1c3c7137d1c661808305060e0efc38c497988d203dc15582ad052a0a3c10381f08cb7196c1ca496983160452346c9830d19040e015896881ff040c07f83c901390416166830912f104060808105004e00e21f6c3ed0ac217124c9c637098a18ea4c7c46501ed263611c857d0ba90ed6014800287670ecc1da83a893170c141638300930f00b4001498386060e0418246eb917a07dc24d84f589ea15ba17ac6eb05e925ee3aa86ba92e70c7c181497189ce126a4b3c2010aae163a4b2c4a1093a161c11c858e92bf1384469494f8316331c08c894d8d221afa108c2cb12bd07f610881fd03e1250e65186a31a4524361678ccc92170c7425384d691d71254245834311d5195632a87269207065408a48eb821a042402548998c5e14b242bc20110ad22462708a96911f041c08589d7129a0254447488d820e042c4ed894f012a2242445c02b14e521b60168abc9093009c53143798bfa0de23bac69f0ded1db6132860a8dd71bac38647698aba09342f8422d846a08b409f474786460c020d2cad704162a9a0d0c1a1056e06923a1c1d706fa0a921f1c22b07ea02a44ef807a87bf0f8c23e83de8e63015414280f28e5708bc0ed813902e11ca611585c48e3b0b2c62245b1882a0e521ffc3ff07ee0c0a0f6c5b10b5a0f542ea419b893e07b409541998332066c164471987261c3e66782d881db0bf407682e9087e265a380c3050a6214cc27584928aa3154452b8d288b9b0fec2e646f587920e4a372c3ab05b2) (q (ReplayFast.packedGroup 6 0x174206cc107021209dc13e892507a622d205cc10700ee02d4086885304ae098c03a82bf01fa042415c80b91212001c0e9822701b222d40ea89510c8a0df40e78277124a0f4c4a984b703f627d403e80890d0e247c68d86d10b9203742af80f883f7089c0e98007020e042415c82c3005e00c406681890156069c350810f0da603720e7c22703a6001c15481cf078207ea0eac10d020e214c07e84950586153428f80bf128e01b448c837507b209e451985da81b3098c113810d020e02d442981d3000e095c07e8495058618fc13e81cf0dfe0aa406687c3078201f4236837d0c562544284854c8173041c03b80b5021a214c131807501fa042415c848b01b202e414f821d0456088c4928953123e17744a8837d07a622d40ea85930b4a252c22886290f8219ac15383ed8af218620eac107021202d41e988b5021a214c1be825709220afc07e81d50ba6288c15389550be612cc2af8b430c161ec43d9881f0cd618843a143d38922120c15f82b10b46174c4c98a228173091c05c424589060ac4122863687630b0c15881c2872304e415f82b909160b0c30b86190bd203cc1e940bf892a0b0c290854c817301dc05a80d9021a041c429807501fa042415c849509160b0c05c81cb03ae24644a884810a9a095428485230a4225044a388b50d120dec22a86170c560a9c3c340b980ee02d406c810d020e214c12b826300ea124407e86ff0dee0aa43da869f078208a44a080bf123e02e44a984bd0abe15e4153827b8c16255205cc077016a041c05f891f04c6043442980fd01b2095c37b869f05520f04114894104aa254435886ff0e6a1ed43f680b90572122c13d86190abe160c4a4843301b502fe07e8077016a036412b86f70d3e098c04480bf0155036e04580db0ca20ec213dc07704ae02d403a810702120ae416182a712aa0734305856309f6247c38f818884ab125416184cf1a5108a6004837b041b02ac0fdc0cd00f9036608386450c8625442ee8952817f041c03b80b50572125424582c3017e1914320895108ba255205fc077020e02d4131810d10a600244a0808904ae03f4084849509160aa435880db045202fc5618948817f1254245843301b200bc1a3407784c60afc086810701fa042415c848b058622b4427827b00ee23e430c855f017e15e42bb88cd11e2094c111808d07de28d40e788b90bba23d40eb86f70d3e1bb405581fb000a0024087860111d1073e00381d30eea02aa05fc48b0572042403b88f90c32157c08388ad017e09ec086884f04c6125416188f704560fd40e78d2911ea075c1be820d0722095412988c3119a0fb445c8007096e17243ce82010cd2069c017807c87db0ae4161871e87230424086884f06fa075c1fa822b0c86157c24180fd05621bfc37982a90f421e1435986e70782172439484b5096e164c474863b0a1215041c88109021a213c08388ad0922125422b845301ce23bc479807b05fa0014197439189ca04243f283910a210f4e3bb816a8723139424182b10b2618ec2848109021a213c0eb8107115a337c331839111920604233819111de015c1dc43918e62015435381b2841b0424086884f0586125403b88f904c623dc11583f5039e34a447a81d70c86122c15c86190abe041c456827b00ea03f445a845904861bfc3e187a10c56172429c8b0c839f042447b864309160ae430b86190abe041c456827b021a213c07e8495058612cc26284a50b9215343d088f503ae1bfc12a82531186233438f84d481e7120c15885e9145e264a03bc107021222b413d810d109e098c24a85fb04b201dc47b822b07ea03cc2f9820d09660e440e781cb03ae230c46488f50a42299a1c8c5fb0be60fd41158641090603f415886ff0f42171c2c9863b09d609162ae85f6841b17ec11583f501e617cc3208109021a213c24180fd092a0b0c1588d2911ea075c1be86ff05521e841e089d1041a171c67c85930a1218ea106c7b502120b0c24a8d2911ea01d4083848b096a23a410686090c1a158421a88f1158608a2106c1090586125469488f5096a23a43da810d109e0df41fa822b0c821f9408388ad00ea03f427c84ef0452083430584790ac2158c07380e30a220ee40538695198d08360848495091610c456188f081e71904084810d109e041c4568075090603f424a82c305622cdc0798637116a116410684b31a5223d40eb853914a508360838109115a1164320810d109e03f410688f503ae0df437f86fd0f4218142e4420d820e042445684590c82043442780fd092a0b0c2a685090c561ef43e087c31a361bfc2e481cb0c0a2324335852306ea23ba079c641021204344278075020e03f424a859301e612cc2e387950f421edc37f81cf0396075c46188c911ea299c29085090c4e22d2079c59300ea2cdc3208109021a213c248810701fa125424582c31a522cc447a81d7096a13e437f88e904521e842e283ed0abe14fc478407784b219042fd8107021222b413d810d109e098c03a8491057e03f424a82c300ee17cc45a8b3701e634a42e985d5166223d42c9855f0a72075c31387bb0f861eb437f860b044610c4466857d11e103ce03a8109021a213c00d8a5b0012001c47484d11171006e086810b01e6134400d40f3821a042c00e40a98046001c52d40778bf6124424182bf056201dc31d86370ba213ac2aa85f680ef) (ReplayFast.packedGroup 6 0x1fac15c848b0eda24f430c85770af224cc48e822304ba08a406d401b80ee0c3408482b9091602dc00d861900ae13342bb857911b6232c0468a9080af122c15c801b0c2e015c344849d0c32157c0848077016e01b44708107116a18fc227830d092a08ac1fa80a7161212d446a807b021201dc05b806d11c2113c0838057116a18fc086884d06fa122c15c801b0c2e1a2418683f509be1f8c060807501fa19ac3e0851101a2198c2878184814f16cc0868109109a23841be80fd092a122c25984d30b921e7c335807b885610a446b8ac311b5006e03d810d021201dc05b884d00da23841be81d7020e015c45a863f014e113c186807501fa0cec2f9842d166e2cfc29c8b310036133411583f50dfa19ac303879f0b91006e0868109109a006c52d8009000e235426888b680f704340848077016e213403688e106fa075c0838057116a18fc053844f061a01d424882bf01fa0ae424585090c561efc3e0881f054a12cc0548617067610b433583f5099a01ec2ea40a98572122c275868880f7157c3dd87ad0f8203f4084842d0c1619ac12f83ef119615f446d406d820e042402b88b50c7e029c0868077016e2134227830d00ea1254161810b0a9a34a428484b3016618ac19d85f30f7a1f043e1842d166e346c03684cd0bba132c05488b680db0434084884d01fa08ac1fa85c90cd6181c1ba86ff11b2072c29188c680af029c086810900ee02dc426844f00ea124415f810701fa1254161805711c2153469480bf0a3e146c05988c711b201b405c833b039601541ba8a791506190431784c51502174453e84cd0b6e16e43674057814e042403b80b7061a01d42488483057e0ac402b807b01a613341e988cf012a2ae431781ce81a714240868109016e2134463805506fa075c32287e30182113c18680fd07ea034c33586f90dd21e0c35981b3054a1cc425b809515a1034e08482b9091610b447280d50c2d01ee03b80b70212029c24182b100f5015e0538077016e120c08482b100ae01ee31d86390b2601ec26680d3085a239406ac5e90171034e03b830d07ea08ac0868109016e21341be81d70c8a029c22780fd0572122c16181930dfa19ac25b879f116e17142af8619067609fc12f871f119501ee24182b10c76043408480b7109a0df40eb8645089e0c3415f80fd0572122c16183d303aa233c46e8095043a2abc1f58ab30a722a1c2e58619156a297c19d4057821a042405b884d06fa1914227830d01fa1424293852b11b2015c05c807b099a0f4c0ea88cf11ba02541f580ea80f70fd403d40b982120ae4245842d0852239446d80b586e6186203dc10d021221341be81d70c8a124407e84950cd61be423c87830e421a14152835b00f612cc25a82ef000a0cbc46a40a7821a042403b80b7109a1f8c060830d00ea041c150828901ca03841428281116a231c46780bf07a62384266837d07c6001c32e88b70d9a0e4409c813107622b7c293862f048901de083810900ee24dc05389ed016a0a2414288b5017e269a05ac10900ee237c0838937092a0b0c05389ed0a9a34a4059811104ca10e4284810b111202d44f783f5045602e4086885900ea03f406988b508b218ac3e087c30cd61bfc1ba81cb13ce148c4d340d3892a0b0c2a6810d10b2041c49b80fd017e147c4d389e70396115c1ba86fc81a3116416040cf8f2e1722059c2b9091610da053c10b00ee222405a89ef07ea08ac05c810911be043442c8107126e03f415c848b0586075c1be80b30222185c30c80d1014e097413080cf01a627044c089f5000e1c7c4b040d1821622240868859020e24dc084828901ca03841428281116a0f8c4d389cd01e60014003872b12c1029e06c837d03ae1bf415480d101aa0f044e883b901be029a06cc1d701b102ce0eb83f50456099405980d981d2039c07182a90782274412440b384ca10e41be81d707ea08ac37e847901ca038434283b9019a02ca05ac0b900ee042c444810911be043442c8107126e01d424882bf01fa0ae42458257016a089c10e822312c227344e085dd07a627b445a837d08b2036430c85d1097a04442c989e308720fcc16240d98216222408488df020e24dc07e855f0afa15e44f4811108660fbc33240b980ee041c49b807502120ae424a848b0586191431f8641147a27b445a81110bd2103c69440b580ee098c12b80b50216222408488df021a2164083893700ea124415f80fd0572122c16182a91a4a1bdc1e089d101b21eb436889e303f62584003837713d202e430c85d5022212cc2658439039a05444f6810f06fa13ec03e8981005e069a0fdc07704c6095c05a810d10b201d42ee81fb06fa27b2131c107126e04241448281116a0f4c4e64257821201dc46f8107126e0ae4245825d04ca27041f6811083f7042c444810911be043442c8107126e124407e82a91a4a27443d680d913c612f405c89e908660fbc04586fd01c6029a06cc9d107820fcc11440b98abe15dc08884390c1502d6086885903a6075c4b085dd13d901de03a810d020e03f4084826300ee02d412b8853017211ac23a846f07de0fac1f983f51292252c4a0895301b2075445a81fb04f21bfc0e981d7121209544a842798922041c11382231212247c2be84bc83f7124415f81070f861ed431485930ba2157c2bb827a83ab124424182bf056216840e7c5d31326))))) (q (q (q (ReplayFast.packedGroup 6 0x19a430684f909f622940c48347033e00bc08d807d000e225a02cc01b020e01dc06180bd0212122c15c86191166096421680b9021a212c00488af06fa075c322810b10be120c07e82b10446016431d859300da1d2437e8d1b04ee089444f83d3116101b608481070216217c1f583f511560754458405980ee006c06181070216042405e885f0446122c15c86191166096421680b9021a212c00488af06fa075c32287e100ea03f445a85f304fa2cdc5a082a90dfa13bc2b386f107d6256420b40578172042403b801b0186043408380bd10960024457837d03ae1914085885f00ea03f42af8057116610b412c860b0f6619ac1f783eb07ea22a445588b10afa075444e88b5044611da02bc0b9021201dc00d80c3021a041c05e884b001222bc1be81d70c8a042c42f80fd0572122c30b855500ae15e42c18581116222a4251822b07ea10a42f4866b116a09f412182a880af122c15c80b9021201dc00d80c3021a041c05e884b001222bc0eb86450216217c03a80fd092a0b0c158889d04a6088c02b88b504fa0aa437f83c10f8618ac287889b038a014c1dc802f068e068c45280350311015e0848107113a122c15c86170aaa0434425837d0216217c24180fd056218ec2f4859309460dcc2ba88a9116210a40468a9b032614e454f40338b020fc2004c077003602f4061810702121254161854d0012113422588b50a3e229a004c0770036030c05e80570066041c08484950586153469480b311660964216864109660434425810b10be01d424882bf01fa19ac3a487b30daa1c54305855f00b2228c004831705a201b445885dd0ba2008c52d862f0be501b62af8107021212442458561077a22a202cc55f020e042424a82c30a9a34a405988b309660434425810b10be0afc15c806d04aa22c444b8563000e074c06e80f91139015e083810b0212217c1f983f5114601b445840338036041c03b80c3017a042424a82c30a9a34a405988b304b21904284810d1096042c42f807501fa11b41ba837b114e228c053852300da22d444d88b104fa072c1158a52803701dc03a810d020e03f408482b9092a122c161830d0036228442880c100ae1334115803308da0df41ba893912621534053852308ba142445a891306760a1c0e5826514a500ce03b830d00ae13341fa822b0182041c084801b114210bc086885100ea03f424a82c3006622d4226866b08f21f0434286a500b21534284862b054208a4067892d000e0954482405980ee0c3402b84cd07ea03f408381090036228421780c1006622d4226866b0f061ecc3e080bb021a21443f580750572122c49c865d00f2016428480a90c56189430b829d0b6a182c19d40798a161d0a02cc107021a006c4288077061a04244508057099a0fd4060842f01fa00cc45a844d127219ac05d87eb00ea0ae424580590c2e32e43444059820e042445a833b0be6151429c8b3e806701dc1868057099a0fd411580c1020e042400d88a1017610bc3f58075090603f415c849509160b0c15880b90cd61e7c3d980330a9a18ec49c85930b8a157c30c833b039a13bc32f4033818201dc1868057099a0fd408381090036228421780fd017211e435286850cd61e7c115810d10a2125416180d1126201ec69480bf096602cc48985c90676072c02c8561045201e44998033125901ee083801b01a224c428480c100ee0c3402b84cd07ea0424450842f01fa02e423c86a50d0a1be4390822b021a2144248849508be01ec11480cf125a001419782ef06ad034628480c100ee0c3402b84cd07ea041c084801b114210bc07e80b908f21a94342866b0f0608ac08688510922120c15f849505860ac405385250a5624e422f807b054a08a425b892d120a033c0028173066205c425781410946169c2ae8636819f1a94342820c817301dc2088b0280f712cc00d845f020e24e403b830d00ae13341fa822b02122284217810d10a201d428480b30e860cec3c1877b04ca0f043d680cf039a157c2b0856309f213ec499891d125e01ec0c440a7892a0b0c28f854c80af0304083801b00ee042405380b900ae1124226893503aa22d2060c107003601d408482b9092a122c16186450c7e190451e8939116a24f469480f30c3102e6083801b0212228403b830d09220afc1f783eb07e624cc49a892d03aa22d4036845f006602e42e985d5131a16942bb891d12460cec12f808904460a0c3b240b980da117c0838939014e043442882c3056212cc2688905000e089c03e868707821b443c1814f054a04b4284850f0386244a019c107021a214408488a1092a122c01780330d6e24ba036c495058601b2053c107021a214424a82c306fa0dec49c892d00db132c694405780ee041c084801b114210bc0868851061a03f424a82c30cd61bec23c87b30daa33ec3a886850d4a015c49c8d290bba132c482892d03a6089c114405780ee041c084801b114202ec217810d10a20c3403a8491057e0ae424a848b0a6e075c02b855f0c32175419d84b3039a13e427d892f031201b4499807b123a088c4ee8229005e1adc496407b820e043442882bf057201ec017807d000e081c08d890480f70ae424a848b0586069c1a584a902360b7426b406d820e0434428810911420ae4161808b0ace1d4c48e802f034e043c08d8905000e089c0a84057820e043442881091142) (q (ReplayFast.packedGroup 6 0xe8c13d41fb859a2d741248b4c839f0ff405641b9859a2e945ea8bf3049230b205ac2cd02a101960fd847b08fe11f4139806500fe02d2057c34d015e073c25284ab033e30945ab8bc303722f8a0e7c0af069a01246128b5718f22f0c5f181f7014a062462584a7037331cc1888acf0515062618586e48093127c4bc8048815f02bc1a68189094a12ac0cf81b90556073c5e38bc51762053414482790e19073e1e48281189a0c2c1d182f483732d245ac8b530612073a0c4c0af069a127c4bc80490372129c13f825517322f945f5814d0622062459d425585b60f2412a8ba085b70a1c640828185162adc144427f96962d245ae83a5050106e60dc827f05570aac5ed42c1874a196a155c30b1732073e1d181ce84ff09fc6298bb1050f02941d281f70dea1614048427f87920c2c17a83a107462f2a0dccb4b16a62d241d18b5d04fe2d6a0cfc07f0372019c23480f705560abc0cf804c837301fc162837f06861214160832b037e06e409089f7003d02be1a68bd5050e2fca024c07f00ce0b141bf8049094e0b7c090801f0476076c0b580af037e11f41b34049809212c205ac121016a007a024c07f00ce0b141bf8343090a0b0422281b90092067c15a80af0dad0b1603f8a010eb90b0623d848706cd0ace0fb83ab01221b7416d4231829a0a2c1188b3a855306340168cb5117901ee28b807b19310a9e65a8894854b139432f42a1874605340528313017218f4009429f924e141214ec2170b5d0a6624e862f0cf60382145c311029a101a144c3c905f50a1e1e4825485070e841d18bbc85030f2432a86f484ff1bd40e2872483f701fc647806902f70a6407b4179971a05e40bd84ab170d05ee5c48b7f079205ec08d8b93074a2df20bccb8d02f212945bf8b8903f60e8c5be427d87460c2413dc2d91aba098a13cc309137632ac3a68115142609de27e84c084c70f2417c425f841e050212cc4e504af261c2884255805a166a129c2cd04930e940a8404d809201342228d30848b290c16c404f8092239c02742438472175211fc109021a0122118c6750d81064e347809083131c6c17b416f831205bc0c9422b930e139c2884229853616b2113c28b051a0502112c62f0bdd088e0af813e8423261c38582d8841b08c405741fd89c2126a0fdc6f5171e0c2438741c59956071416d41f982c600820ebc23d0ba907560e6830283a7051c0d3c20b026a1b2c38b41799706069c0bc41cf8c3e0b620bccb9302f205ee2728b9082f32e440c481f716f905de0a382cb02f2073c0bb817b1459073e288865f0d8605d408a4179828e326467586cd0d8a19744dd8179022907361df811a83970c8c18141a7834e2e4a0e2c1f713761d3c0d9c8bd09fe29da0d3c3ab16f9064e16d870b0e0e1b0c3b184f5023106261658cc30a2208443b186c30ade13fc08c416f89ee13cc08c8a770ec61afa0b6c5b30b5d05461e489870a85053e27287a4826313844a1412d84b207e208dc2cf12b10446165865081fb077423840338066289207cc4e1056503ce27485c281db12bc07640eb84ca1dc2054c37f015103a62758d0a81cf129c19340e5895a259a071c16f057a05b2070c4eb113103762ab81fc81b7064424740d98ab2340206ac55709b9034e14a898e81a30b3438e40cf880a12f2062c23f081103061fd84da817f12bc17440b986260b6205ac23b015d02ce13a84410c2d02a6243848d07020ba417384ab0775029e212847b084501f61d2890c80f71a8c36440798aae163203bccc70d1e193a03ac4e7156101b639e86aa80b313946514057885a177c20d402f894a172c269401b894a172c26a400989c60de2002c0051579001e0d48066800b124415f810d020e03f408482b90916042c03a80770036030c05e885f10960024457864503ae0df405c80070a12001445a80a904fa185c31588b30f761efc3db842d04b21eb440f86f90c160a941fa855f096617544584005800e142405c810900ee006c061810d020e02f44258009115e0df432280fd0572122c03680050e861e0c335842d085222cc45486170c3217a41b9400580ee006c06180bd00da001c05c8109021a041c4258009115e0df40eb86450216217c062807509220afc07e82b909160b0c25980050b2618bc30b8b37116610b412c84fb0df61d2433581890f5a346c305855f0baa22c411584b7044a0aa444b889d04ee046c44f821702d50016259806d0212041c085885f0922120c15f82b909160ac431b85d309d622c411584b511460014017842d085222cc05a88a8805f01b42848109021a041c425837d03ae1914085885f0fc203f415c848b0e921d2c34f8669103e02ac03e8541197619f401788b30c3200cc1b9889d011a22a2017c49709f200fa002c109021a041c425837d0c8a1f8424880fd057212542458005066219743c78619116610b412c849b0df613bc3d6860c800f02e408480770036030c0868107017a212c00488af06fa075c322810b10be01d415c84950916015c30c88b3085a096400388b50be609f459b84f9114a00bc1f783f311522b0c451402f820e042c084885f092203f437c86fd0f6e08741158629113e22c42c98a22800f042403b801b0186041c05e8059113a122c15c86191166096421680b9021a212c00488af06fa075c322810b10be01d407e8495058601b437d874b0f5a) (ReplayFast.packedGroup 6 0x2df408c8bc90042027419983390286011a0bbc16f09ca007c5d1802106722d84024802502ee2ea20b7c0ef059605bc05a8987174105be12e814b87422f2a096c365037e1ebc08c828700d504661b281bf0f5e01ac00b8300820b106c39f8abb157e1bea080c9890e2d03be00f8bb281b30a4c0e040d38a5202d6397870b0489028e1d182cb01460e42057c3cb0235027627082cb01f20274051c30703a901be3b081bf0c9a0d94069806e813b0e64165895f0ede1d344dd853901f212fc08b82d30b6607cc28085fb01dd00960c68024808f2d8c162813c804b0b2c015879a80430b2c272818d02f1007e010801f095e2f6c0108be3003e12b40108b99065612a41668be717ca2fac5e882f50e0e32ac66585b10726260c1ca8bef077e2fb4205802512be2fa2012c49f093a0092010c021003e12bc0238c4a80ef02940a48012808f008400f84ad09520b346048bc318f231cc18483ab04210086010801f095e2fec03b8253008d01de010801f095e12b46294047803e12bc5d84021803e12b4254810f059a008413e8375064e1cbc4c38c0a80432f2c13d837c803f011c010801f17ad011e010801f1866008400f82cd008e04040968249174d011e5d383a3059a05445fa4021803e2f9c00f8c75003e0b346068021178e09f41248c4f09563212010c01f181a0bbc1668379178e0e9418680770e5e02bc5bb401f803e00845ea403f874a0e52012c62f01b207bc2fc4021803e30945d2802104fa307c2558c2d074a02d45f94021803e30945f98ba5059a09241b9401f803e2f8c010803f0956007c5e882ef059a2fac0fb83a505161a4c14f8cc700922d92010cb99003f007c082803f05a20b340a583b8803f0464082803f09560bbc166816f004201241f182cd16f207ec0128195019a0dec32e864f060e1b0433c8115003e00e2010c3c9059a00a414f80df06f6335c360830706221a6c04e80a305162d740108143008d05be01f84ab17962a4c5478119020a0bbc166816f00922d8c01282a482df0f24166802901be09fc2cd837b19ae1cbc1a98351061e0c4434d86f5073e02aa08cc105007e129c25582ef059a32045e283a5061a01dc39780af16e90416604803f09560b345d083e3182100fe082803f17b504460a38a2c807f00fc5f18111173102be13f80ae82230e840fb816e807f0bbc5f18b9917d62f441d184a517ca0c2416c870b0d8609fc024818d16ca00fc08c4105820a2fec27283d8820b0b3408281111812052e1548bc282230b341d0832702a21c940e28ba0820b0b34082835b18122c045828bc309ca06340168987061219743278cb302221c4c3708279044207d419b833505f2060c0a583cd0786091c37e41058792041417d8309005a0dea17dc3c905f60416082833a80f714e403d43e3861a1cb414542fb87920bbc17d83a30efa1bd419c872f04fe01245bc84a516e90f66166849b05de197c14f802500922db21e9cc4f078312bc614439f873e25121dec4a717890ee662584ab18f10ed62558bca87630ec464084a718a50ec625284ab18990e461d18aee87030e8c08d437386e612a42568c8086fb2e942548bc4809b191c026437b859a32b4131437998fe129464243778e22098a1bacc7917962fac13e8c8086e730b42528c2686b731cc2528c78867730442528c0a85f72f2c12ec4a5178904b619d8bf4820330842558c34807f0c240c5802709ca0ce417d8a210e0a08840a5867d192a1d7c080803f030633dc283825d019a091c0968d2481ef11a407b43578d7222f21a5c14712d10cee2578bfc85171e2c360828a865f062c45e432b87460e845cd432787421bd203bc02503ee01da191c263102e1bd213dc30904f50c5e37887b286270784694430d874a1bd217dc33914250bd61d085bc85e3009432e42db89ca060a16bc5390567052459984c08557138432f42a195c2045a00fc14300e2007a14fc2cd15fd0a2e1d286ea850f078c0dc427f859a0ed213bc21705e104162728104843b14a438940ab813a028410e80aa84ab127433f4231814602420dcc13d028208bc0b9418989ca1d620bcc49b1946234c384875f13760a7c16b406583ee0e940c4404982f202bc0248065094a12ac62d8c2317662d545ee8c4505423172032c06518b506ce0a68cb680cb012403284a718462ecc5aa8bdd18c231740cfc0a503ee0e940a681898122253459d406598b6308c5d98b5517ba318462280a503ee0e9415980910d221a4c35f878b0366317a024c06500921294255819e815f05e405780650372062425284ab184a2f0c5ab8be318e6312c63a814d06220a2c33886750d761c0c3b5885504ee0b5a0c4cc2518f22f0c5ab8be303ee02940c48c4b094e08c463941b982f202bc03281b9094a12ac143825516962e645f28bdb17ce053418883a3031a23fa12ac2ab04aa2f145d88bc7029a0c4413c870d04c5095612a827f18990aae5a48b5904fa2d4a143cba517aa2d3c12a8c1e837307ec0dc4281832e098a0fdc2cd03f62d2c5e88beb173207dc1d2828117b6129c5f2814d16761b04349872d0cba024c05d839485030b34185821083f70b340fd8b4917960a045d884a7178a2f1c0a6831104c61c3465289bb0e9a1d6442a84f109810a06185827b874209ea0fdc1fb050e095462984a7190209fe188828b04e72adc13142558616))) (q (ReplayFast.packedGroup 6 0x91e18389968487221404b89d8834b0e644cb41a3866602fa099c80f0265047608e836315b504760a281491599023645d8861011a2302067ca6315222c541978ac8809716b428d84d2800f001c06784c7030e043408482b90586156c10b8141027e06a408e81590946137c436835f049e068c025833316222c2458685390295033e2418491000e0f7406784c706e615cc0c3810d02120ae416181a50ec209fc12381a300960ccc5888b0911222c320d2c0cf0486001a067c4c7000e15cc2488483092a06941ee830506d6033c13fc4af095209fa0d2caa7098e001c248848307c212541b48573034a293c54881af014a147453941af87920f4459141a5949629c457e8a8b15ea02941e5851c8277056409d417d910a22042ca8886819f09241af4007834a04340838007019e0dc40be86e110da19720bec18710da05f20d2c0cf06e2061c4458a7315ae06ac670817d86b62c3209bc099013621a2067c35f0aba033c58884eb0349033e06782c3056214240e1810d020e019c53940cf85861424263818709060ae424a805306d605f42ad81af06f200141208137041206942f681a311d616b418082bf05860d4c42b80ce86f3120c245841e835f120c02981af1116061c2458373083a00141208ce2834b131c15c82c30946068c25788ea82fb12542848a67034904de0d7805311162b5c09b86c9192a05f20d2c2b10906142431d81af092a014c1b582c303860afc083810b0436069443e8915133e025455341a5857e0ac410d810d020e11cc58c81a513490dd60d58b3486bf120c245842106bd0dce1678b0286e30b345784367859e32ca112c55904490d8e0a68149158d0d7e00282b9056209421adc4e50301090e241810d020e12540338069037e0d9a02dc4a900b5033e20080cf063a090c34e42918b5a17b4148825086a70c7c18e8170810708ec04140ad880602b21a8c43f07750cf60aa813e86771a7409581530b550cde25384d882030e94080433588c20f72195c4010ba501e610084ad00f10c9e347809086431a742c8812a862b085c187c13f03b60502106c4030419021e0f18086861712a419e430987ee11041d4425d97fe097462d42fb88561bec39f841a85eb12bc09340438716010c222834685df0b3c32e414b8296060216ccbfb1896105462a42d597e630c420a8c2485a70e0c2918a9c824b0804256812485a30f7c1ee83f9060103de03380f700d50b162ad855d0c6908962758224854710ec1fb845b07510a2617582e907ee192a143c32114ae134a0fdc18d166903f61c680fc814713a4051416389ce2672094c1e50aa103fe0d48c9681e3058c09f405b82ce04a2001c1fb17a2000c010805b0157137c682405b850e0f241c08287079207ec00185d70596046c661849b0cbe0e741cd869b19961c4407f83970512098c22583710616106c3a2873d0d4a19b437c80ab0546016c078428783f60a1a154c3cb18e107ee0fd800300423412152c1290256050c0c38315026509e6094812b02aa06620ddc219037605020e6c3c90235054626c80e583ca1532069c4e504f103261e38392814700b4356400380062e840518003059603241e480d3005a039432f83a1179e155c01080eb89be128a072c4e90b31034e06480a305960542064c00305962e74542802d09d21054125890d0936328c66a839906561aa464a87a70192060c2f285fb01ca2e540c6818b01d5028e00180a3178200b427482d480070a9406983a305962f441e486f50e5e046c00184e903990a96069828781462ffa069c28707460b2c0a88bef09d2034a143c3a30146097448684e918c9097620a8c64834f0f2c0d341f599a2044a0e6c02d182902d630885f28147008405a81f5050e128c2ae80a309ce13a464440b5839a0b2c5e3825d016a14a41b28b90853f078c042429988c618ca145c671080d0a1e26f80a284ff120c24883dd0d1909f6052809e84f7107c002427989d2321a13bc1af030907d65e381cd89ca07d40e641d588c618e20e6cc09039a07545d040a18052037c66b869b0141055e2b9815684b3154c12c425d87461c6212cc5cb0b19095e183840684a70f2c3bf42498aba33fa123c159027e07a409442458b9604ac2c680b30b11055e32b8aab02ae324c09f812903b20a4c11682c8847308b4005422186ca06fc380864c8423163c2c38239099107ee16584df04ad008600f802117ba07ec0108b9883f707ec0108be683f707340108be283eb0b2c12b41ef869a145a0eac2cb04b1073627280a2816b0e8c05a41c583560e9a0bcc4e7190505de00f8c2282df095414c846307b9052e6768504804300840a5802d1811052e0108c7509ca0b5208cc4e11a4503be0c6818080f7138403d4091814a024205cc97b139502761b1835f0751009623280688043027401280ef004202e438c83651906139c01080a3178d03be0108b9081a710544864025813a009405cc02107462f1a04ec021003e317a010c4e500420b2c00f825717fd011e0138b688043028c0778021021e0b2c272837d008e2df404e80af179a034c5e4895f023632ac1df80b9060a2d241a68277026206b45d540d3839a1d8204ec021095a052a023c02101de12b40a580258596034a010cba502de2e84165818d005a00840888baa804305dc0b78ba1005a0b2c1538b4909ca0b4425984b1004a) (q (ReplayFast.packedGroup 6 0x161c138825881cb16bc23185ac802f0e3c00b829e80270c440a4801312c500be17480ff005e172c23f80e5066d027e65282f919221a6404f800d026906ee23084630a5906de1ea8096836b0e6408d41a383be34820cdc43d08b6025a0bdc219042602520b5c539060e14343ff80f882cf0bcc45e4023838e28fc194830b00b6059c0228023046e29aa0b4c07f01ed03be01580ee81e70c74079406b860e068a034c06902f601aa0afc1e502d504e623f848d07b504ae2e5849d005e13640f28168824f0b3c4694125859a126a091c7990261043e24e84a10b1903fe175802f071204ba079c4a706060c040e280d1894e091a063c303066a0c02053c66f0d2d013e0dd830f0129011e0de84ed052e0502005c2930536031c00581b7012a08e413480470272048a023c00b018e0a6c14981b7012a09a4293826d0472256c135824d037e14ac12081a90c36043c1a4812b093e12bc256815f0042013c16c80d3014e0d140238305077e034462a80210449034662c85e718ad011e16c8bf91892011c079400b80160a6c162829301a218e40ea863508fa085c14e83490baa12b4100812a81a30344063829b0386002c07f81db05ea049418a863b0d16118c18281d881a3031c14d81c3036a09040d4861b01a22e0407f8c0f06aa14643bc8663024d034607f858a818f0a6c14980c7058a002c06881ff033602520eccc4517ba316c6318283015d066e0f4830e81a307c409c8a88818f0a6c14981b7012a07fc063855d03e204e4544810d04ea0762063c29b052606dc04a81ff0a4e06fc29580d103e204e42498a89060a043406340d185360a4c0db809503fe14ac0d4849f0aae156c09b863708f611f4231830503360eec0c380fb01a60bb40688c9b008f00b402340c78d3a0344137815f004209745b58baf17f22f645c28027018d076629381bf0a5618bc2ae863103e217dc0af82d10272102c12483050d3a00845b58c47175e2fe45ec8b85004e0b3c063400b85360a4c0ec809504ea04343ab800b058a07c410b813906da18d4137849d0bed070e126809503860a4e107833c851b34a4262854c851310142e84277859e194a123c4610371072e25381cb147e23ec3a383f7087e11840e2809682af12bc0ab40518652014451f4127805609da048c4af0256049c0f981430122101c1cc824684f7076c0e082ad02e109e62da8ad284cf0c04181837f01d9004e55b801284ab032c2b6408f853618da045c1e5099e153a044c08910f2022c4be4089811e022443d4243893a216a0c5c18d03162dba11fc42d0c160c5c20b423984ce0a3404a4225988a0f4c2a885fd144e264427e8a06843714e427089cb0a0a1d7c3b34005827a04fc34e82f505260012106c25505d902e60a680b91129065e166819714b907e61c2808683d7112c1b7835883cf112c1b782fa818f0334063415f803e128a079c24b01e5056e0ad815f012907161bf832505d1001600282388373001414441af800a0cea0ccc005061105f600282a282f300141904137800a09e204ec005013904be00283b2823b00144c5410d800a0662085c005058d03b600280ec820f00142c8400b800a002a078c00507cd033e00283ce813700141db4097800a0ea204ac00505910146078820d03f100de255893e800f1e040b9400586be08fc42480370732001c5788005154e06bc003837119ae332c1c98b02806f15740028b19000a001c1bc8aa7012a025c0d7849d006e17bc30d8051094e12ac55e8b09162a00b41a187930b39025e0038af0812b001c578886d154e001c1b88005035e194c652889300a100de02882b909161e3c30c4007806e025402884af000e07ac09540958906122c13d40378906124400283dd021601440868833154e0afc24a82c305620d7c2ae80cf043605a404b84eb0ec225b40e08d290a620d341b98095006e04745228a41038a291a01bcaa7020e042c01b409585860afc0b48aa7026e04bc04a809b0132219a097c12f023a291a04acaa7020e042c43b8095120d025e15f82b10436014424182c30c76070c112890b02f2025c0f381b90a1e04da04bc491057e174c15884830c762a9c04b888d134227644ae850f096e2ca204bc491057e174c15884830c76041c04b8911125624a428785951679025e24882bf0ba62a9c0858097048605f443a84b7165905e65538107021605e4441888e844b1254161854c826f2a9c083810b026e0cba0dccaa703722b720f3caa7020e042c446809b013221ca0dcc20b167905e655381070216223c04d809910e104de5538107021604da067c483091609ec002848309220f74182810b00a2043441982c312fe06e434582bf02e604fc1af855d0572122c0f380cf0f1e186459740cf8482014415f8483092200141ee897f0ba612742f58589057e124400285d1021601440868833092a0b0c26f849d09d615344368cc9037206a411f80ce81ff13940bc40cf830a1b644dd80ce800b2af4581835f0906122c20f886d000a014415c848b01d208942558618800b001412082cf1622327c2738ad7042e03fc0a043438cba0bbc1668af480a31254245834300a10ce60d58cbd02050cbe48b809510fd01460288ae284ff085c1ee4109828625a2028cabd00a2001c0848a91161a033419c8191117d01460868109000e014453140c781be031a11fc007047d) (ReplayFast.packedGroup 6 0x8425584af0052010c010800f095612bc00ec01f185a01bc00e402980520e9461640298042003c25584af185a003c01084af00520b5412780af185d00a601482cf0581010e0078021095e05da020c4e50039009609f8141028606a4098401f801e00842578c2a803b00841e0800f803e003c62f801d0056003c01084ab003e13940128041180e2f846358c3d059e0aec104821705520282020c041004a13940c6801d0056014c0078021094e007c24f849d00862e5c5cf8ba9176a037c16782a702c62d1c5dd804701ea01140f980490412085c0fe8bbe809304fc11181f102b60934083826d178217f44874045803a014c01084a7004a007c0078043175212740158bb5059e01040c681631776011c07a8045028204fc0d4814303ea03ba022c01f001e2e7c00e8b9701be008425584a7041e085c0f485cf177e16d44904043831a0074015800f003e07dc02183671801010e0fb802509ca063400e802b00a6003c00f80bb18762f7c15d80df03aa32ca020c00f004212ac253801f18da2edc60180bb18cd0096272818d003a003c01084ab094e007c0d581030db61b6464889bb193231b445e8bb6803b007401240398496028c36f85e2804b003c01084ab094e12bc00f8c6d176e0124601804118cd0076012800f004212ac257801f0092062c0d0801d007212641678c6b176a30ec0fb87a503d2201201cc01f001e00842578049031612ac01c8c6918d601145da4039803e003c01084af009200740c58025095600e40268bb90086139464e404d8d7a22f402c8c6e8073007c0078021095e012400e818b004a12ac64a804300723014603804589ca0d5a021c00f003e062c5dc8ba916c213941ad88d3035226ec084813c8073325433e801f001e00842578049003a062c255804118de2e2c5b88c3d09ca0d6c06687a5035200e410a807101ed01060fb80bb074a253c5b74025801e0084257801f0092062c00e8111001e007c1678c5a803b00b40138b66801f00745d0801d004212ac608800f031a139401282cf06ad0096604801d803a00842538c73003a0084012834d06020c1c18f8be3001e063401084ab18f22f0c5ab88bd029a00fe14586ba804b007401084ab18f200745e1803f004a003c272818d005a007401081f7117a1af43618c9506b6028c0d48c7d03ba0d945c6837501be144461f81d5028100fe00e8be2804b009401084ab003a2f0c63c800f0a7213940c6802d003a127c24e88bd0d761af42b88c950ebe145416d80a30a06186c12085fb0be231f2012cc77003b003c01280bb004212ac5f5800f004a02ec01682cf004212ac253803f003a25cc5ae82a7190100fe00780250176063401682cf004212ac2538111190100761df800f004a02ec272802d059e008425584a7003a0a9c4808c4304120aea00ec03f001e009405d84e5005a008405484ab094e007416f831f06360b8417e8b5f16a205bc1068493057500760078025017600b401084ab18822d7400784e5031a008405482bb042e07a40ce80c7003a12141ff82e7008201140218088807f003c01280bb09ca063401682cf004202a425584a7011a01d45c98c8118820a9c15d8b5d042e0c7c4b980c707fe0482012c1d9004200fc5a48973063e0c041a683bf001e13940c682cf02da00940268b991792053c5be8061035606a45d5813d0282050c10b8279179905b601084ab1796003c0c684e5004200fc5a4831f12e60efc16780210236144446983990d861dbc17383330a0a141c25c856702250136167802111221e8c08d403f805a0b3c007818d0042129c153865d0d821b844d1811506b61e645d6400f978e0084255800f18ea32140ed8b5a801f31d40c180210956129c24f82cf007e322c5f8814d014a00b413b865d036619c436081f3080e003c42a8969060e01c40c38b7b060601341df81f10412240201fc16d0306053401f41838042129c0c18c1917a6067c60b41db92e60efc0ed41ff83c603da090c48507fa048402041fd87961e22030c0ef0d0601820eeca31094e0c14180831b02dd076e1d281f7137e064439281430d1e08c447e41d9877a00820c8cb3b0f7226fa098c1310f5603e20c1c0210956306a0b6c021094e31fa0b4c50d02cf1abc180412383ba152a03fc2ad0c9100961da802180fe00940c1802b059e0084177849b09ca313a03fc021189501be1d2812280d30efc0b6402580422fec012802118a2312c167822a804b00840ec806f186e2fec0a7876107f20d94012816918960b3c03f8069076212a40b38c4f0177139405d407f871e01c401684b3066201fc5b680cd05e232ec360867d069600e40c883d283b3008400f8c44830700845c341678042307a091c2cf09c2257c08d874d077e0c0c1828307069a048c4e540bb874a07dc016818d117a059c36086bd0d26325404980bd030500fe0fb8b3b0d821a4c39683a5007e024c05d82ee83ab07a43f4829501e905a60108bb080cf01fc0b4828f00cd01a60108c4c804b0c14012806882a3054426941c58b96129400d84d9071a0cb20dfc973063e02a41238300815302a44d6404b893a012a0a5c4e50295023601581628113022404641af895e06ba068c1bf01a103be27280ee82cf0e940b341c3859a07f20bcc4af02f1068e11a81a2837f129c0e2414f86ca0c0209ac18d029d03fe2e58553094a)))) (q (q (ReplayFast.packedGroup 6 0xc6409788c5018501d625580a9037101360f180a9010901261678be31786020c0474047803a0b341678c5b07aa075c0248c7518fa31e42fe8c73008e31dc0b485391082210c3098615090e09c40268818808f007416682cf18b60f540eb80490596014c5188047018229bc0af4047859a0b3c62d82cb00a628c406183d503ae31d400e8c7d18f217f40238841108e110c30a882f04ea13f44054047859a0b3c62d82cb00a628c4061801d07ae0f540eb804918ea31f463c85fd17c631cc5828b010b7e013405d82fd063e02c45ab80750732011a03ac427019a110c30a878100e9033616582cf108620ec41b881d0fba14ec0d180a5101a0ebc27e875110621bec08e844b107d02ee16682cf18b60b2c0298a3118ea007463e8c790bfa31cc0a1830101da309408b86bf0ec615bc1cc80ad108612d441540ad88860b9a03ac2b702e5013616682cf18b6030c63a801d18fa17f42b2804d00ea12d44218441107101d641584411049013616682cf18b62f8c1eb82cb00a60c7c0588b57008f011c3eb81990fb901261678c7518fa31e42fe8be318e60b2c02982cd18b60af415a823b0c2a1f744238551108612d4415831f16ae011e0528bc2803b0074056824f00ea0b3c63c80b5003a01ec1658053015a28c40608bc3009a050c1df804901da309459d86bf0ec61aec3aa81f709d6011c6398c7518f617342da856b151a02ec40d404989d631cc33f80e10602186c63d83070b3a16d4024404d859e02d400e807b0596014c5e18c7318ea01d463c8001027e04f4002819d0352309447e81f716ae053402640c19a52199c0f2813c817713ec067880a815b003c05a82cb00a606fc1678b5717c601ec6398c7518ee14e405a81691786073c05287d880f702d416580f300a50076165805300f613ac4c282cf003a31ec05a807b0596014c63a807518f2173405684af049102b61678c730b6a30fc1658053093230940a3880101c60c7c0a78b8d031a0ce200ec0b500f613ac00e82cf187e0b2c0298c750ab218bc074896d0cfe12bc6398365184a2e340d581fa80f7007403d82cb00a602d403a80ad094e030418e8975057a08f42a684d6815b0b3c63d8c7718ea01d463c8c730b9a152408f407b859e31dc16782cb00a602d403d80f318e501ee16780b500f60f5c00e8c3f0596014c63a8539001e06e4183831f05662d5a03dc2cf035a30fa00ec2cf187e0b2c02980b500ea121c24683190176007463b807b03622e3404e8042803b15641658053063218bc27580e912da0d740a7852d0a6a151c00e407b859e31dc05a82cb00a60c642468487059e31d403a8043069a0dfc05f8c2500f602b463940bb891a121c1658053016a01d451880cd017602b625383bb015902ee1678c7718f631d403a8c7918e6173429c85b50175033616780b50596014c51881ad18ed031e0638841105212e440040c7818e1fdc25a87fe818f12ec25b882681870f5c0db40c1863a129c0a840bb902a048c42040b5859e0b3462d40af85da042c17540a3801e0baa03ac07501460b3c63b82cb00a612ac1668c5b08c6155425185e9016a04bc05d80ae816b118c12183fb0b420f72056c9ad063228e203ac07501470b2c4e9805280eb0b3c1668c5b059601d454c805280eb0b2c1678c4b00ea157c2eb80b50482028c199846108b6111c23f82cf18ea31dc05685f518e502b600082cf093212cc29c8549108a20d441e8513030a052c36c818f0ede08fc28040a388c212ac47d82cf18ea31dc5f18b57014602b41808bc30bea14340528c73017314e43ec40b580ea1194230845b07ae175c1678c7516022c1463b8c7b17c60c042fa831f0a1a31cc5ab8539010e208c41a87ef107a210406185bb03ce20b41678be318ee31d4079830118e6021c18382dd017201e46124075859e01d40508c77015e02ec04b819b016902ee1bf89ac815f0b3c63a84ab014604bc18c82e8814723ec1678b5705ca1e04183831d184a02e463940a18596014a03ac0a1066609041658001059e126463a805318ee01d461f80a3184a06b40c6865902962cd40a18537121631ca051c2410596014c2558499035a080415240758596014c167822701463094002815500ea08140bc40a3859e31d4000827f0269028616582cf18ea014c63b84ab01420bf417440a1859e0b2c02984ab11f62d5c18085f5135a0c1c639812f01721e046124087859e31cc18385b30ee62a8411e813f187e082c2444035814a101c3ea87d10ce2021c35d87c5022a2cec01a8b78811f02943e24073859e2dcc5ab80731719023608d896b032d022613e875b137d0206267812880ff334442a40778cfe023c31b8531055e29b2026c4e5031a25bc026407582a6055404a406f82a605542568137040a0252030c12d063a053a02cc0c104660a241814053859e312a026c18d022501262d484c2808b07945364043860204e2020c38b010100a61fc83da80430abc0ff401f805606ac099401d893e036403f81c0801f00740078021095e2f5200ec00f0082007401084af1749007601084af003a003c5f9401d803a0084257800f184900760078021094e12bc613800f004212ac2578c2d003a0b3c021800f004212bc1d28c1d023614441df8677060625cc1838077169d00760218021001e12ac25384af003e04b400e401f801e00842578b83001e) (q (ReplayFast.packedGroup 6 0x316a01aca49017d00ce27e8812803b00c400e803309f613fc4164033806220c427e88428033006405a401d806220340428806803302840198019121600c4167801d006a31ca00ec0a100660064485801d059e00ec6398b5700921ffa01dc2cf007631ca00cc007060602844bf8973006600741678c7316ae00645e18be3014a1f6401dc53918e900ce050801d0a1200c4019803d000e022c05f803b12e625fc071403d8066028400e8509006200f405f82e90956129c2a582b7057a00fc1668c3918ba308c63081471766081c0fb87f4807f0284018803d05d2007428484a702cd00f6050801d0a1200ec18e850c8077007401982cd035a30e2019c1a90066001c09e40338f22007428482cf059a022c036401d85960b3c62580b50062007418d83ff05cd0076007801d035200cc1818307059e31dc3b08b8d007a00e6167897316ae0c1409e825f06c2050c6818bc3028208241678249042e1a045f18c7b1542029402387db0b2a1f7a00ec033008a00ec0188007003a00d647d831f11fa12ac06280c6803b06a4003813d003a00cc022803b00620b3c24c8035007e0bf463b8c7518fa30fc5ab85330292186c3ff87f90ffa1fec0d584f909fa10ac0f5844b00721c8c39f8418807f001c09e801d0066011401882cf18ea30fc5ab81490ffe1fe427c84fd10061fc4059827505ca12ac30a4035800e0074019804500620b3c22d8055006a031c2d08c77083a14bc21d849d05c900d602a845b000e04f4019804500620c64021817d012e1e0446281cf060e00c41678c3f16ae30945e18be3029200fc01a40558066011402a8319008605f4057405588b6001c00e8031018e173425582e508761072022c2cf18e5010e24e82cf05fa14c463b4041800e0c0a01dc033059e31dc51882cf00762e34060803d835630fa01dc2cf18e6053c1b28761135a0c7c0038b57062631d45248049184a06343f8403393f200c616782cd18b600c4050803312fd00c601982cf059a316c050897301420b3c639803b007a01041a08c75028600cc1678031171a0b3462d80a106060c14183809b002e0d341b0846918ee272c29c87670f9e1fbc35180550231010616780a118ea0d045ab8033059a316c01880490ffe14e463b8303060a0d8404d403d81420b3c5ab8c7300ae00c45c68d290cce03040f28c3f009206ac3f9403b859e2d5c6398031008201cc01e8045007500f61678043014100ee0188041006601cc3e580a100ea0b743e483e505be0c1c3e782cf16e62d5c6398b8d160a2c041668c5b06660b2c0008143002200f4339867503a219f41e2876b0076130c2198261060a0d34078805d00be1f342278285016e10643a287410dfe1ccc2e083ac80eb0b3c01982cd00db0c0c62d405780660b3c1668c5b06fe015a019c2cf059a316c0508031000e00cc19f83890716242c4ab8c7316ae01cc021c0490f8d00ce0508033063a020a018c04306fe0b2c16782cd18b6014c0188083060500c61678043059a316c1b28c770596014c1bf833306360c7c18e809d16ae31cc1a0844518ea15245b985390fce00c40a18048806314e4183816b043607e401887ce80870b2c16782cd18b6014c2fa8043070e00cc18240438596014c16782cd18b617d417f80430065015e1c382fe809b099421680bd00ae01b406b4033816a020c16e82df13660c1c003801d059e00cc061844316ae31cc63e8c7517c60124401804d0bfa31e2024c14d029230940028c3e806700cc04182fd05ba0b7c003801d059e0d1c07d8c7318fa31d463d8443010e012403b84a100ea08442e64075859e090c03a8c78810f0304524808e8067020c17e82dd05be26cc1fc801d059e0d045ab8c7318f6029c04b846317c6021c019854914da19fc15b8617048500ce02480330a59029e1678c7b18ea007463e8c730c2631e42e680748107028c17182470105023e1678c2518ea31cc61f8b73028e06540d087f0810b13e4404408183be14f203ac5fd0b6a211a023c27d014e101a003c2cf0596014c1668c5b000e0c740688082800f0b2c02982cd059e316c639804718f601d41fc82fd06320c7c0408b57000e0124042812f178600642318be30a66021c052872b0fb61f7c2cb87d2810b0b3c6398047059a316c03a80810092001c1658053063e2d5c18c82fd07f20c1c63d801d010a025c5f181bb010e00ce087803304850216165805309560b3c63a847b118a02143c0844300ee090c4b2832a80930b3c63d8c75003a012463e4085859e2dcc5ab8c730596014c1668c5b0286309407189030d7619c43aa8011139601cc0308c76800f0b341678c5b0596014c03a831f008e31ec6398c75003a31f463c85cd0bfa16d442386130882185422182b7056a001a03ac2cf008e31ec63982cb00a631d400e8c7d00ea31e42e685fd0b6a211c3098441015901d603a8083859e0b341808c5a80eb0b3c1658053059a316c2308074809331dc14c85390c3a2112023c2cb00a60b341678c5b07ae011c024831f00e9012616682cf18b6011c5f18c7318ea050c5ab8049007e053c5e1808318ee05a405280b8807f0b2c02984ab059e0b3462d8be307ae31d41838319025e030c4628b73009a1e046128bc3007e240a026c5530886161c2d984c30ed619d42038bc280930b3c5ab82cd18b60f5c165805309560134024807300ea) (ReplayFast.packedGroup 6 0x56609801517fe30241e380030956023200ac001000612ac5f981bf169a03cc60585110d86225460640138bea04f4169890a802305ec04a8229028100361bb81c28013001c3268b81005604d2003c01d18122e840018013095e0034003802317fe002460883a500290026000800917ee000c0068013000e00f46758209035200bc0d58b81002223b42a981f100ce0202008c201002500260008003002612bc0a1869d05ea07cc0c38011182a006c6088cc30ec6002460640118002000c00981430d3a07cc17a8c09001a12bc003802317fe2e842eb80e9181e0044605801b18220e9403e8cc30936046c01884490ec61c441f484bb0ade0bdc216834f0209006e00180130286009a008c1c7065229a426b4007800230245d0800d17ee2d3400d8c0d0072302c01f8c15024e330c01e8ceb0cde1a3c3a78ccb0412001c607801118220e942fe89bf0ad20efc2d98cee8023000400681a904122fdc0018013095e007c5c0802f0aa608040f88021002205c2003cc0d1742004c0018007030e02445e8403f800200340018013095e03a46078b4d0036303401c8c0b17ee001c67581750cbd00e65a6801b007e010c6088001003600fc60a8c0d0bfa2e8460483a5001a12cc5fb801300062aec01c803d19d6046c1048041077e13446774043801a000c00984af0aa60804122403f800230345fb8003002612bc00680e9181e00fc576401b8286006c60a803980023034009800305ea061c34e81f3095e00bc60880cb001100be0018013004f080434e401b800200345fb81491816004c001814305ea061c34e81f31742302425780e90072303c606801b18220e944b886c70556046c4868ca30d261d8c0138449192a024c2b7804d02fd006e074801b005e0e340f0828c803b000c00984af001a139c60780e9003901060008ca30ebe330c3b180bf132e0ccc1cc8507023615bc2b4825b0392087a01cc003002612bc0068bf701d200e2004c001001217f419989770add004e0098c1117ee2fcc0208c0b028e30245e88ba1032201940fb80990541004e00080030956004c0068c0917a2008c5ff8043008a0c1c140404580862f446048003001a004c255802317fe0f240da82ea8087000c255800d09be24fa011c31f004501060068003094e33c426f801303962ffc51f8399181200560e68bd080272fcc6048b4d17a2005460580131822067c5d04013969a2fdc6048ba100822ffc1e4801280832e8400184ab17ee05140068c090086049c337825700470c0c05483d7037100565e88bf717e62d340a2800d000630245d080a500ca304400a8307063a101c1398bfe802b172c2538cf10ab604ac19b82b5045e0a4406e400d802a0034609800317ee30245e883cb04162e840118c0b008204046084041895e080442b816502860cac35380790d9a0e64129402380b6071c51f8023040210fc1a8848d068d00565f980031812304c5fb80151816051c5e883cb0416074c01e8c110956010a00ac00d1812304c5fb8003065228fc0e5839917fe0f1c064872719221e345e8820b0d4e167c0a185b3066d00366098045008230445a68bf7181200346058149034e2f42006cbf71812000c0238bff078e00345e8820b013e00543938307034a0e4a006c04717fe30241e3800302861a745d081f3074a260c48d8725001a064a023c0f3000501065a68bf71812215c5d08bd102860102022cbf7169a304c6048bf3028a2e840208bd08087155c07540418796082c13e8ce70d4d00fe6488188807b00042bf400397f6000c604403b89ca303201cc1ad181d00d60ac813b0b96071419b80fd003500ce59d8ba08027029400940318002095200ec4e9182900661498557095a0804604800317f60cac2c481af042a089c06a40178002197a008c2b5055a03a412840078002224403580f8800300c416582cf059a316c029801d00f600cc61280bf0002001c00b87610081000616782cb00a60b3462d803100f600cc61280bf063e2d5c1838c73003a01c400c800109320bd402481870022060464a867280670b3c1658053059a316c00c8c7300660c7c4b9803d18ea23f40fd819d027e30fa019c2cf18e62d5c019818d18e900ce00c8001093201fc0c0401d803a0b3c1658053059a316c00c80310002126463a807b18e600cc05f8307063e2d5c01a8c3f00c60b5c3648c77192a1d840c08007030e0bd201ac0310596014c03d8035059e0b3462d800504420102019c2cf003a01ec6398c750596014c1668c5b0032000424c8c25031a07ec0c08c3f0db201844dd8c7710aa00ec4ab8b56803b0b3c1658053059a316c0188b8d003a255c5ab8c75006627e46394033859e0b2c02980190932012401c8c2505ea00140c38339187d007616782cb00a60b3462d8007007a25fc18c885d059e0b3462d82cb00a6001c4bf8c7312e62d5c01e830702862e3400c804318ea00cc182834d007e00e4039801d184900e60778cd1112900ce01882cf059a316c1658053000e25fc4b98143171a006424c8c3f04f60ce40198810803b0b2c02984af00621e041678c75059a316c003897f007a0c6c1838305007205541b081bd01360434220801c80870b3c020cc7700770b3c1668c5b0596014c003897f18e600f418381430032126463a803b13961d9c18286a303dd00fe00c86230f5100f616782cd0082))) (q (ReplayFast.packedGroup 4 0x130c0348962801b00040028bff000e000c004801102ae2d340058c0b0622080c2578c0904de2f440278263043a2e02005c55302ae05642e580e7006900160038011042e001c0048003000a05640068155002205042ad800b03d900360038011042e00040038009000600140ac8c0b181a05040d48511004a198c60781bd00190046609801117fe30240048003078e12bc04640118002304c0018009000e00140a18159181600446088279060e099c05f4011800e0024001800502b20062006c06f01b62da2004c01517e630340068009181d0036001801500223024003801317fe2f4460683c9023600341cc83070145004e10b855b001e04fc18a81bf19e205cc15a822d047a0a440f84009800e085c004401180022fcc00180111822004c5ff8cc319962f44604830d1741004e0038051169a30244bf83bf17a22e840fb89bf074a0c9c3924011800e005400184a7006e00442e58553042e0a7407281390052012c0a840118b96154c253897f00260a1c0b083d702ba004409780fe802b000c00a800f17fe304c00d8c08802b00045f980151822007460585110d86000c00781bf169a0534019401d97e600546088c091826000c00e8bff024a1cb44c18ba0803b129c0038c11181225fc18e83bf174206440a1813f00b2136200dc3c70119) (q (ReplayFast.packedGroup 2 0xe0698001802e00b401d8007000600240ab8b4d181200145ff80011822002c1048bd1079202245d0400b98120004608800517fe001c001800902ae2d345d083a5027e0564605831106462f42000c011000e085c00080110aa600145ff8007000600240ab8b4d0016302c188800d0286234c24d874d0e22) (ReplayFast.packedGroup 0 0x3c00180ab0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23897 : (runProg 6 (evenMask 217) (s23897,get4 s23897 0) p23897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h73 h74 h85 h89 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s23897 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4303,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u89 Z1342 89),Z5792,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2280 112),(R (R Z7454 u77 77) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3166⟩,⟨⟨Z401,Z4996,Z401,Z401⟩,⟨(R u32 Z1578 32),Z6162,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2475 112),(R (R Z7805 u37 37) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3385⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5192,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z6601 u37 37) u101 101) u105 105),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z2755 u50 50),Z3632⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5459,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u112 Z2061 112),(R (R (R Z7074 u37 37) u77 77) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2990,Z3830⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4535,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1424 32),Z5859,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7526 u118 118),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3228⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5062,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1629 32),(R Z6224 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2515 113),Z3436⟩,⟨⟨Z927,Z5244,Z927,Z927⟩,⟨Z1850,(R (R Z6636 u105 105) u118 118),Z1850,Z1850⟩,Z2822,Z3680⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5526,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2144,(R (R (R (R Z7194 u37 37) u74 74) u77 77) u101 101),Z2144,Z2144⟩,Z3031,Z3864⟩⟩,⟨⟨⟨Z287,Z4711,Z287,Z287⟩,⟨Z1466,Z5958,Z1466,Z1466⟩,⟨(R u112 Z2386 112),(R (R Z7609 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z633,Z5095,Z633,Z633⟩,⟨(R u96 Z1654 96),(R (R (R Z6320 u37 37) u77 77) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2651 u50 50) u51 51),Z3495⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5272,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1968,Z6706,Z1968,Z1968⟩,Z2864,Z3737⟩,⟨⟨(R Z1195 u85 85),Z5603,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2193,(R Z7264 u74 74),Z2193,Z2193⟩,Z3067,Z3885⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4906,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1533 32),Z6048,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2432 112),(R (R Z7773 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3327⟩,⟨⟨Z736,Z5144,Z736,Z736⟩,⟨Z1752,Z6536,Z1752,Z1752⟩,(R u49 Z2682 49),Z3524⟩,⟨⟨Z1024,Z5368,Z1024,Z1024⟩,⟨Z2020,(R Z6908 u74 74),Z2020,Z2020⟩,Z2958,Z3774⟩,⟨⟨(R u96 Z1242 96),Z5707,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2240 u75 75),(R Z7367 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3121,Z4123⟩⟩⟩,⟨⟨⟨⟨Z159,Z4355,Z159,Z159⟩,⟨Z1360,Z5811,Z1360,Z1360⟩,⟨(R u112 Z2287 112),(R (R (R (R Z7461 u37 37) u77 77) u101 101) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3180⟩,⟨⟨Z471,Z5007,Z471,Z471⟩,⟨(R u32 Z1582 32),(R Z6196 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2479 112),(R (R Z7814 u37 37) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5203,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1821,(R (R Z6606 u37 37) u101 101),Z1821,Z1821⟩,Z2787,Z3639⟩,⟨⟨(R u21 Z1099 21),Z5480,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u112 Z2070 112),(R (R Z7137 u37 37) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2994,Z3847⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4579,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1431 32),Z5867,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7541 u37 37) u101 101) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3234⟩,⟨⟨Z590,Z5066,Z590,Z590⟩,⟨(R u32 Z1642 32),(R (R (R Z6264 u37 37) u75 75) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2552 113),Z3447⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5255,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1860,Z6658,Z1860,Z1860⟩,Z2829,Z3701⟩,⟨⟨Z1148,Z5540,Z1148,Z1148⟩,⟨Z2155,(R Z7218 u74 74),Z2155,Z2155⟩,Z3044,Z3870⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4745,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1482,Z5992,Z1482,Z1482⟩,⟨(R u48 Z2402 48),Z7740,(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z643 u9 9),Z5110,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1658 96),(R (R Z6370 u37 37) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2670,Z3501⟩,⟨⟨Z999,Z5293,Z999,Z999⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R (R Z6756 u37 37) u74 74) u101 101),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,(R Z2887 u118 118),Z3758⟩,⟨⟨(R u32 Z1203 32),Z5649,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2204,(R (R (R Z7268 u37 37) u74 74) u101 101),Z2204,Z2204⟩,Z3078,Z4023⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4923,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),(R Z6084 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2436 112),(R (R Z7777 u105 105) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3335⟩,⟨⟨Z740,Z5152,Z740,Z740⟩,⟨(R (R Z1761 u66 66) u97 97),Z6548,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u49 (R u21 Z2699 21) 49),Z3542⟩,⟨⟨Z1036,Z5389,Z1036,Z1036⟩,⟨(R Z2025 u101 101),(R (R (R Z6938 u37 37) u77 77) u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R (R Z2967 u50 50) u57 57),Z3797⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),Z5733,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u48 Z2248 48),(R (R (R Z7373 u37 37) u75 75) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3133,Z4203⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4387,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u89 Z1390 89),Z5815,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2308,(R (R (R Z7465 u37 37) u77 77) u101 101),Z2308,Z2308⟩,Z3190⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5046,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1602 96),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2483 112),Z3417⟩,⟨⟨Z894,Z5223,Z894,Z894⟩,⟨Z1828,(R (R Z6614 u37 37) u101 101),Z1828,Z1828⟩,Z2797,Z3649⟩,⟨⟨(R u21 Z1105 21),Z5501,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2105 u9 9),(R (R (R Z7147 u37 37) u101 101) u118 118),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z2998,Z3855⟩⟩,⟨⟨⟨Z261,Z4615,Z261,Z261⟩,⟨(R u96 Z1445 96),Z5872,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2360 48),(R (R Z7545 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3251⟩,⟨⟨(R Z616 u75 75),Z5070,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1646 96),(R (R Z6276 u75 75) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2574 u118 118),Z3456⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5260,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1870,Z6670,Z1870,Z1870⟩,(R Z2836 u115 115),Z3708⟩,⟨⟨Z1167,Z5564,Z1167,Z1167⟩,⟨Z2162,(R (R (R Z7249 u37 37) u74 74) u101 101),Z2162,Z2162⟩,(R Z3051 u115 115),Z3877⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4773,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z6000 u37 37) u101 101),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2407 48),(R (R Z7744 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3318⟩,⟨⟨Z678,Z5133,Z678,Z678⟩,⟨Z1712,(R Z6384 u118 118),Z1712,Z1712⟩,Z2674,Z3510⟩,⟨⟨Z1015,Z5303,Z1015,Z1015⟩,⟨Z1984,Z6815,Z1984,Z1984⟩,(R Z2892 u118 118),Z3762⟩,⟨⟨(R u32 Z1216 32),Z5679,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2209,(R (R (R (R Z7299 u37 37) u75 75) u77 77) u101 101),Z2209,Z2209⟩,Z3101,Z4059⟩⟩,⟨⟨⟨Z353,Z4933,Z353,Z353⟩,⟨(R u96 Z1558 96),Z6134,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2462 48),Z7794,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3352⟩,⟨⟨Z748,Z5173,Z748,Z748⟩,⟨Z1770,(R (R Z6570 u37 37) u101 101),Z1770,Z1770⟩,Z2738,Z3613⟩,⟨⟨Z1040,Z5412,Z1040,Z1040⟩,⟨(R u48 Z2035 48),Z7006,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2978,Z3813⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),Z5745,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2259 48),(R (R Z7389 u75 75) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3153,Z4255⟩⟩⟩,⟨⟨⟨⟨Z187,Z4455,Z187,Z187⟩,⟨Z1404,Z5837,Z1404,Z1404⟩,⟨(R Z2317 u37 37),(R (R Z7474 u77 77) u118 118),(R Z2317 u37 37),(R Z2317 u37 37)⟩,(R Z3210 u118 118)⟩,⟨⟨Z522,Z5058,Z522,Z522⟩,⟨(R u96 Z1606 96),(R Z6212 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u49 Z2500 49),Z3424⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5230,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1845,(R (R Z6622 u37 37) u101 101),Z1845,Z1845⟩,(R Z2813 u51 51),Z3658⟩,⟨⟨Z1133,Z5506,Z1133,Z1133⟩,⟨Z2136,(R (R (R (R Z7180 u37 37) u74 74) u75 75) u101 101),Z2136,Z2136⟩,Z3009,Z3860⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4659,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1452 96),Z5930,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),(R (R Z7597 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3261⟩,⟨⟨Z626,Z5083,Z626,Z626⟩,⟨(R u96 Z1650 96),(R Z6290 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2647,Z3488⟩,⟨⟨Z967,Z5264,Z967,Z967⟩,⟨Z1943,(R Z6688 u118 118),Z1943,Z1943⟩,Z2841,Z3719⟩,⟨⟨Z1184,Z5582,Z1184,Z1184⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7260 u74 74) u118 118),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3056,Z3881⟩⟩,⟨⟨⟨Z310,Z4854,Z310,Z310⟩,⟨(R u32 Z1523 32),Z6024,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),Z7767,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3322⟩,⟨⟨Z697,Z5140,Z697,Z697⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z6420 u37 37) u101 101),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R Z2678 u115 115),Z3517⟩,⟨⟨Z1019,Z5309,Z1019,Z1019⟩,⟨(R Z2001 u37 37),(R (R Z6857 u37 37) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,(R u113 Z2930 113),Z3767⟩,⟨⟨(R u96 Z1229 96),Z5695,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2236 u105 105),(R Z7353 u75 75),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3107,Z4107⟩⟩,⟨⟨⟨Z377,Z4953,Z377,Z377⟩,⟨(R u32 Z1574 32),(R Z6150 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7800 u37 37) u101 101) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3372⟩,⟨⟨(R Z774 u77 77),Z5185,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6582 u118 118),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2748,Z3617⟩,⟨⟨(R u21 Z1052 21),Z5427,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u48 Z2047 48),(R (R Z7013 u37 37) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2985,Z3825⟩,⟨⟨(R Z1330 u25 25),Z5765,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2273 112),(R Z7444 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3157,Z4279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4307,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1348,Z5794,Z1348,Z1348⟩,⟨(R u112 Z2281 112),(R Z7455 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3167⟩,⟨⟨Z403,Z4998,Z403,Z403⟩,⟨(R u32 Z1579 32),Z6166,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2476 112),(R (R (R Z7808 u37 37) u101 101) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5196,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z6602 u37 37) u101 101) u105 105),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z2756 u50 50),Z3633⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5469,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u112 Z2064 112),(R (R Z7087 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2991,Z3831⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4539,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1425 32),Z5862,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R Z2346 u77 77) u101 101) u105 105),(R (R Z7531 u37 37) u101 101),(R (R (R Z2346 u77 77) u101 101) u105 105),(R (R (R Z2346 u77 77) u101 101) u105 105)⟩,Z3229⟩,⟨⟨Z565,Z5063,Z565,Z565⟩,⟨(R u32 Z1631 32),(R Z6228 u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3437⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5247,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1854,(R Z6646 u105 105),Z1854,Z1854⟩,Z2823,Z3682⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5529,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2145,(R Z7206 u74 74),Z2145,Z2145⟩,Z3032,Z3866⟩⟩,⟨⟨⟨Z288,Z4715,Z288,Z288⟩,⟨(R u21 Z1474 21),(R Z5964 u74 74),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2388 112),Z7620,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z634,Z5097,Z634,Z634⟩,⟨(R u96 Z1655 96),(R Z6336 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2652 u50 50) u51 51),Z3496⟩,⟨⟨Z989,Z5280,Z989,Z989⟩,⟨(R (R Z1971 u101 101) u118 118),Z6710,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z2865,Z3739⟩,⟨⟨(R Z1196 u85 85),Z5621,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2198,(R (R (R (R Z7265 u37 37) u74 74) u101 101) u105 105),Z2198,Z2198⟩,Z3074,Z3886⟩⟩,⟨⟨⟨Z334,Z4910,Z334,Z334⟩,⟨(R u32 Z1534 32),(R (R Z6070 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2433 112),(R (R Z7774 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3328⟩,⟨⟨Z737,Z5145,Z737,Z737⟩,⟨Z1755,(R (R Z6538 u37 37) u101 101),Z1755,Z1755⟩,(R u49 Z2686 49),Z3525⟩,⟨⟨Z1025,Z5374,Z1025,Z1025⟩,⟨Z2021,(R (R (R Z6909 u37 37) u74 74) u101 101),Z2021,Z2021⟩,Z2959,Z3793⟩,⟨⟨(R u96 Z1244 96),Z5712,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R (R (R Z7370 u37 37) u75 75) u101 101) u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,(R Z3127 u57 57),Z4147⟩⟩⟩,⟨⟨⟨⟨Z160,Z4359,Z160,Z160⟩,⟨Z1380,Z5812,Z1380,Z1380⟩,⟨Z2295,(R (R (R Z7462 u37 37) u77 77) u101 101),Z2295,Z2295⟩,Z3181⟩,⟨⟨Z472,Z5028,Z472,Z472⟩,⟨(R u96 Z1599 96),(R Z6198 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),(R Z7834 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5211,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1822,(R (R Z6608 u37 37) u101 101),Z1822,Z1822⟩,Z2789,Z3641⟩,⟨⟨(R u21 Z1101 21),Z5484,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2071 112),Z7142,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2995,Z3848⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4583,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1432 32),Z5869,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2350 48),(R (R Z7542 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3235⟩,⟨⟨Z591,Z5067,Z591,Z591⟩,⟨(R u96 Z1643 96),(R Z6270 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2556 113),Z3451⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5257,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1865,Z6664,Z1865,Z1865⟩,Z2833,Z3703⟩,⟨⟨(R u21 Z1160 21),Z5541,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2156,(R (R (R Z7219 u37 37) u74 74) u101 101),Z2156,Z2156⟩,(R Z3046 u115 115),Z3872⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4751,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u21 Z1486 21),Z5994,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2403 48),(R (R (R Z7741 u37 37) u101 101) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z671,Z5116,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6372 u37 37) u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2671,Z3503⟩,⟨⟨Z1002,Z5298,Z1002,Z1002⟩,⟨(R Z1976 u118 118),(R (R (R Z6771 u37 37) u75 75) u101 101),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2888 u118 118),Z3759⟩,⟨⟨(R u32 Z1209 32),Z5652,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2205,(R (R (R Z7269 u37 37) u74 74) u101 101),Z2205,Z2205⟩,Z3080,Z4027⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4926,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),Z6092,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2457 48),(R Z7779 u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3337⟩,⟨⟨Z741,Z5160,Z741,Z741⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6552 u118 118),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u113 Z2718 113),Z3564⟩,⟨⟨Z1037,Z5393,Z1037,Z1037⟩,⟨(R Z2027 u101 101),Z6992,(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R (R Z2968 u50 50) u57 57),Z3799⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),Z5738,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u48 Z2249 48),(R (R (R Z7374 u37 37) u75 75) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3140,Z4211⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4407,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1395,Z5816,Z1395,Z1395⟩,⟨Z2311,(R (R (R Z7466 u37 37) u77 77) u101 101),Z2311,Z2311⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5053,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1603 96),(R (R (R Z6203 u37 37) u74 74) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2484 112),Z3418⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5224,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1834,(R (R Z6616 u37 37) u101 101),Z1834,Z1834⟩,Z2807,Z3651⟩,⟨⟨Z1113,Z5503,Z1113,Z1113⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7149 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z2999,Z3856⟩⟩,⟨⟨⟨Z262,Z4619,Z262,Z262⟩,⟨(R u96 Z1446 96),Z5883,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2361 48),(R (R Z7547 u105 105) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3258⟩,⟨⟨(R Z617 u74 74),Z5071,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1647 96),(R Z6278 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2628,Z3460⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5261,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1924,Z6672,Z1924,Z1924⟩,(R Z2838 u115 115),Z3710⟩,⟨⟨Z1173,Z5574,Z1173,Z1173⟩,⟨Z2176,(R (R (R Z7257 u37 37) u74 74) u101 101),Z2176,Z2176⟩,Z3052,Z3878⟩⟩,⟨⟨⟨Z300,Z4779,Z300,Z300⟩,⟨(R u32 Z1520 32),Z6008,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2408 48),(R (R Z7745 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3319⟩,⟨⟨Z679,Z5137,Z679,Z679⟩,⟨Z1723,Z6392,Z1723,Z1723⟩,(R Z2675 u115 115),Z3512⟩,⟨⟨Z1016,Z5304,Z1016,Z1016⟩,⟨Z1995,(R (R Z6840 u37 37) u101 101),Z1995,Z1995⟩,(R u113 Z2921 113),Z3763⟩,⟨⟨(R u32 Z1218 32),Z5686,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2212,(R (R (R Z7302 u75 75) u77 77) u118 118),Z2212,Z2212⟩,Z3103,Z4075⟩⟩,⟨⟨⟨Z354,Z4936,Z354,Z354⟩,⟨(R u96 Z1559 96),(R (R Z6138 u37 37) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2465 48),(R (R (R Z7797 u37 37) u101 101) u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3353⟩,⟨⟨Z749,Z5178,Z749,Z749⟩,⟨(R Z1786 u51 51),(R (R Z6572 u37 37) u101 101),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2742,Z3614⟩,⟨⟨Z1041,Z5413,Z1041,Z1041⟩,⟨(R u48 Z2038 48),(R (R (R Z7009 u37 37) u101 101) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2979,Z3820⟩,⟨⟨Z1307,Z5746,Z1307,Z1307⟩,⟨(R u48 Z2260 48),(R (R (R Z7403 u37 37) u77 77) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3154,Z4259⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4459,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1411 u75 75),Z5848,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2319 u37 37),(R (R Z7480 u77 77) u118 118),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3211⟩,⟨⟨Z531,Z5059,Z531,Z531⟩,⟨(R u96 Z1607 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3427⟩,⟨⟨Z920,Z5231,Z920,Z920⟩,⟨Z1846,(R (R Z6624 u37 37) u101 101),Z1846,Z1846⟩,Z2815,Z3660⟩,⟨⟨Z1138,Z5507,Z1138,Z1138⟩,⟨Z2138,(R (R Z7185 u74 74) u75 75),Z2138,Z2138⟩,Z3018,Z3861⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4667,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1456 96),(R Z5934 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2375 112),(R Z7598 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3262⟩,⟨⟨Z627,Z5089,Z627,Z627⟩,⟨(R u96 Z1651 96),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2648,Z3489⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5265,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1948 u37 37),Z6692,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2852,Z3724⟩,⟨⟨Z1191,Z5585,Z1191,Z1191⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z7261 u74 74),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3060,Z3882⟩⟩,⟨⟨⟨Z315,Z4875,Z315,Z315⟩,⟨(R u32 Z1530 32),Z6026,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7769 u37 37) u101 101) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3323⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5141,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R Z1737 u2 2) u50 50),Z6426,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R Z2679 u115 115),Z3519⟩,⟨⟨Z1021,Z5312,Z1021,Z1021⟩,⟨Z2002,(R (R (R Z6858 u37 37) u101 101) u118 118),Z2002,Z2002⟩,(R u113 (R u89 Z2934 89) 113),Z3769⟩,⟨⟨(R u96 Z1232 96),Z5697,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R (R Z7354 u37 37) u75 75) u101 101),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3108,Z4111⟩⟩,⟨⟨⟨Z378,Z4959,Z378,Z378⟩,⟨(R u32 Z1575 32),Z6156,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2472 112),(R (R (R Z7801 u37 37) u101 101) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3373⟩,⟨⟨(R Z775 u75 75),Z5186,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6584 u118 118),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2749,Z3618⟩,⟨⟨(R u21 Z1058 21),Z5430,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u48 Z2048 48),(R Z7028 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2987,Z3827⟩,⟨⟨Z1333,Z5783,Z1333,Z1333⟩,⟨(R u112 Z2274 112),(R (R (R Z7445 u37 37) u77 77) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3158,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4319,Z141,Z141⟩,⟨Z1351,Z5808,Z1351,Z1351⟩,⟨(R u112 Z2285 112),(R (R Z7456 u77 77) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3175⟩,⟨⟨Z404,Z4999,Z404,Z404⟩,⟨(R u32 Z1580 32),(R (R Z6171 u74 74) u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7809 u37 37) u101 101) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5197,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z6603 u37 37) u101 101) u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z2757 u50 50),Z3635⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5473,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u112 Z2065 112),Z7128,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2992,Z3832⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4563,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1426 32),Z5863,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u105 105),(R (R (R Z7539 u37 37) u101 101) u105 105),(R (R (R Z2347 u77 77) u101 101) u105 105),(R (R (R Z2347 u77 77) u101 101) u105 105)⟩,Z3232⟩,⟨⟨Z567,Z5064,Z567,Z567⟩,⟨(R u32 Z1633 32),(R Z6240 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u113 Z2550 113),Z3439⟩,⟨⟨(R Z931 u81 81),Z5253,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1856,(R Z6652 u105 105),Z1856,Z1856⟩,Z2827,Z3697⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5531,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2146,(R (R (R Z7207 u37 37) u74 74) u101 101),Z2146,Z2146⟩,Z3035,Z3868⟩⟩,⟨⟨⟨Z289,Z4719,Z289,Z289⟩,⟨Z1476,(R Z5970 u77 77),Z1476,Z1476⟩,⟨(R u112 Z2389 112),(R (R Z7733 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z638,Z5100,Z638,Z638⟩,⟨(R u96 Z1656 96),(R Z6340 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2666,Z3498⟩,⟨⟨Z992,Z5284,Z992,Z992⟩,⟨(R (R Z1973 u101 101) u118 118),Z6712,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,Z2866,Z3741⟩,⟨⟨(R Z1198 u85 85),Z5624,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2202,(R (R (R Z7266 u37 37) u74 74) u101 101),Z2202,Z2202⟩,Z3075,Z3975⟩⟩,⟨⟨⟨Z336,Z4916,Z336,Z336⟩,⟨(R u32 Z1535 32),(R (R Z6072 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2434 112),(R (R Z7775 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3331⟩,⟨⟨Z738,Z5146,Z738,Z738⟩,⟨(R Z1759 u97 97),(R (R Z6540 u37 37) u101 101),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 (R u21 Z2688 21) 49),Z3528⟩,⟨⟨Z1029,Z5386,Z1029,Z1029⟩,⟨Z2022,(R (R (R Z6924 u37 37) u75 75) u101 101),Z2022,Z2022⟩,Z2962,Z3794⟩,⟨⟨(R u96 Z1245 96),Z5720,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z7371 u37 37) u75 75) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3130 u57 57),Z4171⟩⟩⟩,⟨⟨⟨⟨Z161,Z4363,Z161,Z161⟩,⟨(R Z1383 u25 25),Z5813,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2305,(R (R (R (R Z7463 u37 37) u77 77) u101 101) u118 118),Z2305,Z2305⟩,Z3182⟩,⟨⟨Z475,Z5030,Z475,Z475⟩,⟨(R u96 Z1600 96),(R Z6200 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2481 112),Z3399⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5217,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1824,(R (R (R Z6610 u37 37) u101 101) u118 118),Z1824,Z1824⟩,Z2795,Z3642⟩,⟨⟨(R u21 Z1102 21),Z5486,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2073 112),(R (R (R Z7145 u37 37) u101 101) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2996,Z3852⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4607,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1440 96),Z5870,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),(R (R Z7543 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3236⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5068,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1644 96),(R Z6272 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2557 113),Z3452⟩,⟨⟨Z936,Z5258,Z936,Z936⟩,⟨Z1866,Z6666,Z1866,Z1866⟩,(R Z2834 u115 115),Z3704⟩,⟨⟨(R u21 Z1161 21),Z5548,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2157,(R Z7221 u74 74),Z2157,Z2157⟩,(R Z3047 u115 115),Z3874⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4757,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u89 Z1499 89),Z5996,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2404 48),(R (R Z7742 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z676,Z5122,Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6378,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2672,Z3505⟩,⟨⟨Z1005,Z5299,Z1005,Z1005⟩,⟨Z1977,(R (R (R Z6785 u37 37) u77 77) u101 101),Z1977,Z1977⟩,(R Z2890 u118 118),Z3760⟩,⟨⟨(R u32 Z1210 32),Z5658,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2207,(R (R (R Z7270 u37 37) u74 74) u101 101),Z2207,Z2207⟩,Z3099,Z4031⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4931,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1549 96),(R Z6104 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2458 48),Z7784,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3339⟩,⟨⟨Z742,Z5164,Z742,Z742⟩,⟨(R (R Z1763 u66 66) u97 97),Z6560,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R (R (R Z2731 u85 85) u101 101) u118 118),Z3566⟩,⟨⟨Z1038,Z5394,Z1038,Z1038⟩,⟨Z2028,(R (R Z6993 u37 37) u101 101),Z2028,Z2028⟩,(R (R Z2970 u50 50) u57 57),Z3800⟩,⟨⟨(R u89 (R u73 Z1290 73) 89),Z5743,(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,⟨(R u48 Z2254 48),(R (R (R Z7375 u37 37) u75 75) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3146,Z4235⟩⟩⟩,⟨⟨⟨⟨Z185,Z4411,Z185,Z185⟩,⟨(R u89 Z1397 89),Z5832,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2314,(R (R (R Z7467 u37 37) u77 77) u101 101),Z2314,Z2314⟩,(R Z3206 u118 118)⟩,⟨⟨Z518,Z5056,Z518,Z518⟩,⟨(R u96 Z1604 96),(R (R (R Z6204 u37 37) u74 74) u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2485 112),Z3420⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5227,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1843,(R (R Z6618 u37 37) u101 101),Z1843,Z1843⟩,(R Z2808 u51 51),Z3654⟩,⟨⟨Z1114,Z5504,Z1114,Z1114⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7174 u74 74) u75 75),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3005,Z3858⟩⟩,⟨⟨⟨Z263,Z4635,Z263,Z263⟩,⟨(R u96 Z1450 96),(R Z5887 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2362 48),(R Z7558 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3259⟩,⟨⟨Z621,Z5072,Z621,Z621⟩,⟨(R u96 Z1648 96),(R Z6282 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2645,Z3465⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5262,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1936,(R Z6680 u118 118),Z1936,Z1936⟩,(R Z2839 u115 115),Z3715⟩,⟨⟨Z1180,Z5576,Z1180,Z1180⟩,⟨Z2179,(R (R Z7258 u74 74) u105 105),Z2179,Z2179⟩,Z3054,Z3879⟩⟩,⟨⟨⟨Z308,Z4822,Z308,Z308⟩,⟨(R u32 Z1521 32),(R Z6012 u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2409 48),(R (R Z7747 u37 37) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3320⟩,⟨⟨Z680,Z5138,Z680,Z680⟩,⟨(R Z1734 u2 2),Z6396,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R Z2676 u115 115),Z3514⟩,⟨⟨Z1017,Z5305,Z1017,Z1017⟩,⟨Z1996,(R (R Z6848 u37 37) u101 101),Z1996,Z1996⟩,(R u113 Z2924 113),Z3764⟩,⟨⟨(R u32 Z1219 32),Z5692,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2223,(R (R (R Z7312 u37 37) u75 75) u101 101),Z2223,Z2223⟩,Z3104,Z4087⟩⟩,⟨⟨⟨Z372,Z4940,Z372,Z372⟩,⟨(R u96 Z1560 96),(R (R Z6140 u37 37) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2466 48),(R (R (R (R Z7798 u37 37) u101 101) u105 105) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3357⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5183,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R Z1787 u3 3),(R Z6574 u105 105),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2743,Z3615⟩,⟨⟨(R u21 Z1045 21),Z5417,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u48 Z2039 48),(R (R Z7010 u37 37) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2983,Z3821⟩,⟨⟨Z1324,Z5760,Z1324,Z1324⟩,⟨(R u48 Z2261 48),(R (R Z7406 u77 77) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3155,Z4263⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4463,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),Z5852,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2342 u101 101) u105 105),(R (R Z7493 u37 37) u101 101),(R (R Z2342 u101 101) u105 105),(R (R Z2342 u101 101) u105 105)⟩,Z3222⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5060,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1627 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2507 113),Z3433⟩,⟨⟨Z922,Z5236,Z922,Z922⟩,⟨Z1847,(R (R Z6628 u37 37) u101 101),Z1847,Z1847⟩,Z2817,Z3672⟩,⟨⟨(R Z1142 u85 85),Z5508,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2141,(R (R Z7187 u74 74) u75 75),Z2141,Z2141⟩,(R (R Z3020 u51 51) u57 57),Z3862⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4695,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1457 96),Z5951,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2376 112),Z7602,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3264⟩,⟨⟨Z628,Z5091,Z628,Z628⟩,⟨(R u96 Z1652 96),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2649 u50 50) u51 51),Z3491⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5266,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1950,Z6694,Z1950,Z1950⟩,Z2853,Z3733⟩,⟨⟨Z1192,Z5586,Z1192,Z1192⟩,⟨(R Z2188 u74 74),(R Z7262 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3061,Z3883⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4903,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1531 32),(R Z6036 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2429 112),(R (R Z7770 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3325⟩,⟨⟨(R Z723 u74 74),Z5142,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1749,Z6434,Z1749,Z1749⟩,Z2680,Z3521⟩,⟨⟨Z1022,Z5357,Z1022,Z1022⟩,⟨Z2009,(R (R Z6860 u37 37) u101 101),Z2009,Z2009⟩,(R u113 (R u89 Z2937 89) 113),Z3771⟩,⟨⟨(R u96 Z1236 96),Z5704,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R (R Z7362 u37 37) u75 75) u101 101),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3109,Z4115⟩⟩,⟨⟨⟨Z379,Z4971,Z379,Z379⟩,⟨(R u32 Z1576 32),Z6158,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7802 u37 37) u101 101) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3375⟩,⟨⟨Z777,Z5189,Z777,Z777⟩,⟨Z1796,Z6594,Z1796,Z1796⟩,Z2750,Z3619⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5436,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2050 48),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2988,Z3828⟩,⟨⟨(R u89 Z1337 89),Z5784,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2275 112),(R (R Z7448 u77 77) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3163,Z4295⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4335,Z158,Z158⟩,⟨(R Z1359 u74 74),Z5809,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2286 112),(R Z7458 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3176⟩,⟨⟨Z405,Z5001,Z405,Z405⟩,⟨(R u32 Z1581 32),(R (R Z6172 u74 74) u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2478 112),(R (R (R Z7811 u37 37) u101 101) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5202,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,(R (R (R Z6604 u37 37) u101 101) u105 105),Z1818,Z1818⟩,(R Z2759 u50 50),Z3637⟩,⟨⟨Z1095,Z5477,Z1095,Z1095⟩,⟨(R u112 Z2067 112),(R (R Z7129 u37 37) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2993,Z3842⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4575,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1430 32),Z5864,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2348,(R (R Z7540 u37 37) u101 101),Z2348,Z2348⟩,Z3233⟩,⟨⟨Z588,Z5065,Z588,Z588⟩,⟨(R u32 Z1636 32),(R (R (R Z6262 u37 37) u75 75) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2551 113),Z3446⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5254,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1858,(R Z6656 u118 118),Z1858,Z1858⟩,Z2828,Z3699⟩,⟨⟨(R Z1147 u118 118),Z5537,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2154,(R (R Z7210 u74 74) u118 118),Z2154,Z2154⟩,Z3038,Z3869⟩⟩,⟨⟨⟨Z293,Z4723,Z293,Z293⟩,⟨(R u21 Z1480 21),Z5978,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2401,(R Z7734 u105 105),Z2401,Z2401⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z640 u9 9),Z5104,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1657 96),Z6350,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2669,Z3500⟩,⟨⟨Z993,Z5287,Z993,Z993⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6755 u74 74),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z2876,Z3756⟩,⟨⟨Z1199,Z5648,Z1199,Z1199⟩,⟨Z2203,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z2203,Z2203⟩,Z3077,Z3987⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4921,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1546 96),Z6080,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2435 112),(R Z7776 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3333⟩,⟨⟨Z739,Z5147,Z739,Z739⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6544 u105 105),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u49 (R u21 Z2694 21) 49),Z3536⟩,⟨⟨Z1031,Z5388,Z1031,Z1031⟩,⟨(R Z2024 u101 101),(R Z6937 u77 77),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z2965,Z3795⟩,⟨⟨(R u89 Z1281 89),Z5727,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2247 48),(R (R (R (R Z7372 u37 37) u75 75) u101 101) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3131 u57 57),Z4175⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4375,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u89 Z1388 89),Z5814,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2307,(R (R (R Z7464 u37 37) u77 77) u101 101),Z2307,Z2307⟩,Z3184⟩,⟨⟨Z478,Z5043,Z478,Z478⟩,⟨(R u96 Z1601 96),(R (R (R Z6201 u37 37) u74 74) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2482 112),Z3412⟩,⟨⟨Z883,Z5220,Z883,Z883⟩,⟨Z1826,(R (R (R Z6612 u37 37) u101 101) u118 118),Z1826,Z1826⟩,Z2796,Z3644⟩,⟨⟨(R u21 Z1104 21),Z5487,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u112 Z2074 112),(R (R Z7146 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2997,Z3854⟩⟩,⟨⟨⟨Z247,Z4611,Z247,Z247⟩,⟨(R u96 Z1444 96),Z5871,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2352 48),(R (R Z7544 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3248⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5069,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1645 96),(R (R Z6274 u75 75) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2558 113),Z3454⟩,⟨⟨Z941,Z5259,Z941,Z941⟩,⟨Z1869,Z6668,Z1869,Z1869⟩,(R Z2835 u115 115),Z3706⟩,⟨⟨(R u21 Z1164 21),Z5555,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2158,(R Z7248 u74 74),Z2158,Z2158⟩,(R Z3049 u115 115),Z3875⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4763,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u89 Z1505 89),(R (R Z5998 u37 37) u101 101),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2405 48),(R (R (R Z7743 u37 37) u101 101) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3317⟩,⟨⟨Z677,Z5127,Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6380,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2673,Z3506⟩,⟨⟨Z1014,Z5302,Z1014,Z1014⟩,⟨Z1983,(R (R Z6798 u37 37) u101 101),Z1983,Z1983⟩,Z2891,Z3761⟩,⟨⟨(R u32 Z1215 32),Z5671,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2208,(R Z7291 u74 74),Z2208,Z2208⟩,Z3100,Z4035⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4932,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),Z6116,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2461 48),(R Z7788 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3351⟩,⟨⟨Z743,Z5167,Z743,Z743⟩,⟨Z1765,Z6568,Z1765,Z1765⟩,Z2736,Z3572⟩,⟨⟨Z1039,Z5399,Z1039,Z1039⟩,⟨(R u48 Z2032 48),(R Z7004 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z2971 u50 50) u57 57),Z3810⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),Z5744,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u48 Z2255 48),(R (R (R Z7376 u37 37) u75 75) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3152,Z4239⟩⟩⟩,⟨⟨⟨⟨Z186,Z4419,Z186,Z186⟩,⟨(R u89 Z1401 89),Z5833,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2316 u37 37),(R (R (R Z7469 u77 77) u105 105) u118 118),(R Z2316 u37 37),(R Z2316 u37 37)⟩,(R Z3208 u118 118)⟩,⟨⟨Z519,Z5057,Z519,Z519⟩,⟨(R u96 Z1605 96),(R (R Z6208 u74 74) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2487 112),Z3422⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5229,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1844,(R (R Z6620 u37 37) u101 101),Z1844,Z1844⟩,(R Z2810 u51 51),Z3656⟩,⟨⟨Z1121,Z5505,Z1121,Z1121⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7179 u74 74) u75 75),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3006,Z3859⟩⟩,⟨⟨⟨Z267,Z4643,Z267,Z267⟩,⟨(R u96 Z1451 96),(R (R Z5922 u37 37) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2363 48),(R (R Z7589 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3260⟩,⟨⟨Z622,Z5077,Z622,Z622⟩,⟨(R u96 Z1649 96),(R Z6288 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2646,Z3467⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5263,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1941,(R Z6686 u118 118),Z1941,Z1941⟩,Z2840,Z3716⟩,⟨⟨Z1181,Z5577,Z1181,Z1181⟩,⟨(R Z2183 u105 105),(R Z7259 u74 74),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3055,Z3880⟩⟩,⟨⟨⟨Z309,Z4848,Z309,Z309⟩,⟨(R u32 Z1522 32),Z6020,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2410 48),(R Z7751 u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3321⟩,⟨⟨Z695,Z5139,Z695,Z695⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z6418 u37 37) u101 101),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R Z2677 u115 115),Z3515⟩,⟨⟨Z1018,Z5306,Z1018,Z1018⟩,⟨(R Z1998 u37 37),(R (R (R Z6856 u37 37) u101 101) u105 105),(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R u113 (R u89 Z2928 89) 113),Z3765⟩,⟨⟨(R u32 Z1221 32),Z5694,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2232,(R (R Z7315 u75 75) u118 118),Z2232,Z2232⟩,Z3105,Z4095⟩⟩,⟨⟨⟨Z375,Z4946,Z375,Z375⟩,⟨(R u32 Z1573 32),Z6148,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z7799 u37 37) u101 101) u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3359⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5184,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6580,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2744,Z3616⟩,⟨⟨(R u21 Z1046 21),Z5423,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u48 Z2044 48),(R (R (R Z7011 u37 37) u101 101) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2984,Z3823⟩,⟨⟨Z1327,Z5764,Z1327,Z1327⟩,⟨(R u112 Z2269 112),(R (R (R Z7415 u37 37) u77 77) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3156,Z4275⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4511,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),Z5858,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R (R Z2343 u77 77) u101 101) u105 105),(R (R Z7523 u37 37) u101 101),(R (R (R Z2343 u77 77) u101 101) u105 105),(R (R (R Z2343 u77 77) u101 101) u105 105)⟩,Z3226⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5061,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6218 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2508 113),Z3434⟩,⟨⟨Z924,Z5242,Z924,Z924⟩,⟨Z1848,(R Z6632 u105 105),Z1848,Z1848⟩,Z2821,Z3675⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5524,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2142,(R (R Z7193 u74 74) u77 77),Z2142,Z2142⟩,(R (R Z3023 u51 51) u57 57),Z3863⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4703,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1458 96),Z5956,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7605 u37 37) u101 101) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z632,Z5093,Z632,Z632⟩,⟨(R u96 Z1653 96),(R (R (R Z6319 u37 37) u77 77) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2650 u50 50) u51 51),Z3493⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5267,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1963,Z6698,Z1963,Z1963⟩,Z2862,Z3735⟩,⟨⟨Z1193,Z5597,Z1193,Z1193⟩,⟨Z2189,(R Z7263 u74 74),Z2189,Z2189⟩,Z3066,Z3884⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4904,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1532 32),Z6046,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7771 u37 37) u101 101) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3326⟩,⟨⟨Z735,Z5143,Z735,Z735⟩,⟨Z1750,Z6446,Z1750,Z1750⟩,Z2681,Z3522⟩,⟨⟨Z1023,Z5362,Z1023,Z1023⟩,⟨Z2010,Z6878,Z2010,Z2010⟩,Z2946,Z3773⟩,⟨⟨(R u96 Z1238 96),Z5706,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z7363 u75 75) u105 105),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3115,Z4119⟩⟩,⟨⟨⟨Z380,Z4973,Z380,Z380⟩,⟨(R u32 Z1577 32),Z6160,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7803 u37 37) u101 101) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3382⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5191,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6600,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2754,Z3620⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5453,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u112 Z2058 112),(R (R (R Z7060 u37 37) u75 75) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2989,Z3829⟩,⟨⟨(R u89 Z1338 89),Z5788,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2279 112),(R (R (R Z7453 u37 37) u77 77) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3165,Z4299⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23897 ok23897)
