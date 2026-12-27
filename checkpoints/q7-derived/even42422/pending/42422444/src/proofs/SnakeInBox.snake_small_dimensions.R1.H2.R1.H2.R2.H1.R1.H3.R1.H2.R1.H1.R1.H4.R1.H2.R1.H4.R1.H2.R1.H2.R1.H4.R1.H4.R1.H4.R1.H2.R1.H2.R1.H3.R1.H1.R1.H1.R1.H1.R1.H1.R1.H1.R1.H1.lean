import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s44042 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3318163) (lf 945866977925742634) (lf 1335435)) (node (lf 3288670225) (lf 981894680869027912) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 882780298318872584) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731804336) (lf 294932) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1187857) (lf 878294295977984016) (lf 7748542345840383574084) (lf 1187857)) (node (lf 16711622839) (lf 8043618164838932889616) (lf 16711622839) (lf 16711622839)) (node (lf 134154915848388) (lf 9003056017858387312648) (lf 134154915848388) (lf 134154915848388)) (node (lf 9445854497302812360920) (lf 15972810772) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107160603) (lf 981874339434151964) (lf 6107160603) (lf 6107160603)) (node (lf 12819292335) (lf 7600869293167915466782) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 111060070252556) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 137449289236506) (lf 1056881) (lf 1056881))) (node (node (lf 161631833538599) (lf 1144008874291871788) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485861384) (lf 127550328414228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 9529802766) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 1126030756914511908) (lf 3457327) (lf 3457327)))) (node (node (node (lf 109962438246537) (lf 3309929) (lf 1126035154961088554) (lf 109962438246537)) (node (lf 3959857203) (lf 954876381639639118) (lf 3959857203) (lf 3959857203)) (node (lf 5436465229) (lf 909801896485879816) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 3355787284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114910844559497) (lf 1116982327450206224) (lf 9002920943954426413126) (lf 114910844559497)) (node (lf 67623924949035) (lf 7379409281792660979736) (lf 67623924949035) (lf 67623924949035)) (node (lf 122609976631495) (lf 9076437672385918910476) (lf 122609976631495) (lf 122609976631495)) (node (lf 67627683373115) (lf 909811792090546202) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 981886983952621706) (lf 918823944785068062) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 401441) (lf 8043735271623384268840) (lf 401441) (lf 401441)) (node (lf 8389369947) (lf 78068681179150) (lf 8389369947) (lf 8389369947)) (node (lf 3326221) (lf 115454224187428) (lf 3326221) (lf 3326221))) (node (node (lf 101166882300040) (lf 819754099167117364) (lf 101166882300040) (lf 101166882300040)) (node (lf 8560226109437932765320) (lf 311329) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598065704) (lf 8560172033800502018062) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408193) (lf 1044942872669356070) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95117487743115) (lf 3375481) (lf 1107994367903711282) (lf 95117487743115)) (node (lf 93089501971846011145191444) (lf 1135024764781297750) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 1098953083654029320) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 409620) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 837759151089598488) (lf 9076843030437243453514) (lf 29139004497941)) (node (lf 4094074925) (lf 9297870667660967264284) (lf 4094074925) (lf 4094074925)) (node (lf 5973385289) (lf 7231817308207136849932) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619420) (lf 1125984577425588250) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882915343) (lf 837761900606865448) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 8855419042361449857082) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 7748326143371455447054) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 891820483057057828) (lf 3375389) (lf 3375389))) (node (node (lf 103365905588364) (lf 1144021519816441908) (lf 103365905588364) (lf 103365905588364)) (node (lf 1679437) (lf 13288128545) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 8781596013080202592270) (lf 16846282987) (lf 16846282987)) (node (lf 3424585) (lf 1071984262045827110) (lf 3424585) (lf 3424585)))) (node (node (node (lf 43433863553039) (lf 3473789) (lf 1071984262045827122) (lf 43433863553039)) (node (lf 16577454263) (lf 6862873421732043227152) (lf 16577454263) (lf 16577454263)) (node (lf 1744981) (lf 1098953083654127624) (lf 1744981) (lf 1744981)) (node (lf 139654554370230) (lf 1098987168514752532) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10330573015638421438472) (lf 1144003925751349272) (lf 9224480053213180903534) (lf 10330573015638421438472)) (node (lf 9298010295745849426076) (lf 9298113862040845713436) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9150562459341049888920) (lf 9395585036) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186097745982) (lf 9224254827052323602458) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1318945) (lf 783720904101576748) (lf 1318945) (lf 1318945)) (node (lf 963883583378350274) (lf 9395511308) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056863) (lf 78068681326606) (lf 1056863) (lf 1056863)) (node (lf 3309861) (lf 1126010965704917028) (lf 3309861) (lf 3309861))) (node (node (lf 91277957943850287122137102) (lf 927843788759089210) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523139655) (lf 639585916695986184) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507191861423) (lf 84665214124052) (lf 132507191861423) (lf 132507191861423)) (node (lf 3277139) (lf 409642) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 22541666230281) (lf 3473761) (lf 1126010965704917034) (lf 22541666230281)) (node (lf 11879702697) (lf 1144024267454660680) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717199) (lf 1071931485487005704) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986913395) (lf 2818883604) (lf 7986913395) (lf 7986913395))) (node (node (lf 82209907429036952849072140) (lf 819744752043212816) (lf 9076743947946906239044) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 6420169582758764707864) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907527) (lf 9003083039456151584776) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854496202495295672) (lf 1099009158747635732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008792731) (lf 1144003926019784732) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325167) (lf 8855274911780210950174) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356763) (lf 127552744914956) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105585) (lf 9224480007033692536858) (lf 2105585) (lf 2105585))) (node (node (lf 22542605918217) (lf 837765199141748782) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 84665751052314) (lf 114912455614601) (lf 114912455614601)) (node (lf 1597603) (lf 1125977980355821582) (lf 1597603) (lf 1597603)) (node (lf 3391797) (lf 344102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624254603) (lf 3375473) (lf 1044942872669356082) (lf 13624254603)) (node (lf 7717969971) (lf 1117005968225271886) (lf 7717969971) (lf 7717969971)) (node (lf 5436448841) (lf 1071931485487136776) (lf 5436448841) (lf 5436448841)) (node (lf 13724918087124272185396) (lf 115454224187412) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7674638256168252850312) (lf 878287699444989976) (lf 8781596043866528170054) (lf 7674638256168252850312)) (node (lf 94905178124558541550600218) (lf 8043618169236979400728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14430134471) (lf 76968632680460) (lf 14430134471) (lf 14430134471)) (node (lf 140204713140459) (lf 1107970178647638042) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 85835946946058649289785356) (lf 981874339568369694) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564849) (lf 7822230229749414133804) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 1044913185855012878) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 134148203560996) (lf 3375377) (lf 3375377))) (node (node (lf 1044936280432255112) (lf 918833290969448500) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1663051) (lf 108856349179937) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 7748524301755060109326) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522881) (lf 1044943972181000230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293082253) (lf 3473785) (lf 13556596786) (lf 95118293082253)) (node (lf 134153036562613) (lf 1135026963804553306) (lf 134153036562613) (lf 134153036562613)) (node (lf 8855378520966094717072) (lf 882780298319052808) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 65428660084791) (lf 137447141163028) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12282224793) (lf 918823944382414872) (lf 9224480033421971603530) (lf 12282224793)) (node (lf 8389107757) (lf 6862972507520915324956) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 9224065668171392303116) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498824769596) (lf 945840589646479386) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10551960982613844549658) (lf 918826693899681832) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 178126521434181) (lf 8043735291414593568844) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 9002704740385986658318) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 1071964470836232228) (lf 3490077) (lf 3490077))) (node (node (lf 12617883788) (lf 927841589735833654) (lf 12617883788) (lf 12617883788)) (node (lf 100344237589254090412032012) (lf 1108013059601661985) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574827) (lf 127552879132686) (lf 69826572574827) (lf 69826572574827)) (node (lf 3162443) (lf 16509747238) (lf 3162443) (lf 3162443)))) (node (node (node (lf 87420906365067) (lf 3383707) (lf 16375513138) (lf 87420906365067)) (node (lf 3825655849) (lf 8855121781696298680336) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158293) (lf 7453367386077380771848) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 13556596756) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416393353) (lf 878294296783290396) (lf 12416393353) (lf 12416393353)) (node (lf 4228341791) (lf 9371927859933582409756) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978123) (lf 891789696731332620) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204578824415) (lf 9076689881661633511450) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 270353) (lf 900814494413422636) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 78073983025166) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 1044913185855160334) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227943) (lf 1108000964973576228) (lf 3227943) (lf 3227943))) (node (node (lf 130854635831471) (lf 981891933633462330) (lf 130854635831471) (lf 130854635831471)) (node (lf 52232104534031) (lf 7453124191697502322696) (lf 52232104534031) (lf 52232104534031)) (node (lf 1080995317913600174) (lf 10334978068) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3539285) (lf 137447141163050) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1188989886728896521) (lf 3162467) (lf 1108013059601661994) (lf 1188989886728896521)) (node (lf 11879686289) (lf 954875284275494988) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491791) (lf 693629112761401352) (lf 131406606491791) (lf 131406606491791)) (node (lf 8255365235) (lf 111055640772628) (lf 8255365235) (lf 8255365235))) (node (node (lf 97316511015053) (lf 918823943845543952) (lf 9076843027138708570180) (lf 97316511015053)) (node (lf 1531963) (lf 7600761203478323494936) (lf 1531963) (lf 1531963)) (node (lf 12618104419557713788998) (lf 5682236762817187397644) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 69827377979483) (lf 84665214205978) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073885339) (lf 783715955963707422) (lf 120409073885339) (lf 120409073885339)) (node (lf 516153) (lf 8855419026968287068190) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 134149814779916) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 127550328455204) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 927837191689322542) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 10805788698) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1044913185855258638) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 115454224252966) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3482023) (lf 1107993268392067122) (lf 1155085)) (node (lf 31339638579237) (lf 981901277938794580) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 74770146443272) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 134148203560980) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 679957) (lf 878294296514854936) (lf 8781695123058330501190) (lf 679957)) (node (lf 137451705696443) (lf 6420178592157042720796) (lf 137451705696443) (lf 137451705696443)) (node (lf 16577716439) (lf 945832893064839180) (lf 16577716439) (lf 16577716439)) (node (lf 140204578791643) (lf 891797393312661530) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 85837127663781805736230924) (lf 1144003926154002462) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 8043618181331607306286) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 1125977980355641358) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 108856349179940) (lf 3490065) (lf 3490065))) (node (node (lf 1342130966965370923) (lf 954870335466537012) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1486246157188972619) (lf 1318962) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1080992018976014504) (lf 9076689875064563744782) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3293509) (lf 945866977925742630) (lf 3293509) (lf 3293509)))) (node (node (node (lf 774704907479523466) (lf 3219847) (lf 1126010965704917042) (lf 774704907479523466)) (node (lf 31339772796967) (lf 1144046257687216240) (lf 31339772796967) (lf 31339772796967)) (node (lf 7718215763) (lf 1125974681820938248) (lf 7718215763) (lf 7718215763)) (node (lf 13798732086116386258998) (lf 13153894420) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12215107736) (lf 954852741401444376) (lf 9076870056433054236754) (lf 12215107736)) (node (lf 12685107357) (lf 9150422815860589019164) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 9395535884) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975676) (lf 1098962979258777626) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12819095707) (lf 954870334661230632) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878649893058) (lf 74769206878216) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17114587351) (lf 78068144439310) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 13288128548) (lf 3440927) (lf 3440927))) (node (node (lf 26941189349391) (lf 981891933365026870) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 630578717172793352) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 9224416950041839468558) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342667) (lf 1126030756914511910) (lf 3342667) (lf 3342667)))) (node (node (node (lf 113810124972175) (lf 3506559) (lf 1126030756914511922) (lf 113810124972175)) (node (lf 3825639449) (lf 8043483056850111528976) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 8560181037701221892104) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554777) (lf 1071972167417741332) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269787) (lf 819744752848519196) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 7600815249972386922526) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694859) (lf 9395650572) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204310257855) (lf 9224281848650087874586) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319057) (lf 927836092177694764) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 1071934785297694734) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 1107963581577871374) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 1099005860212703268) (lf 3424553) (lf 3424553))) (node (node (lf 1450033) (lf 1144016570873266234) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 8781289765007005958152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 2550431764) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3473751) (lf 13153894442) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 110512261177481) (lf 3309923) (lf 1108016358136594474) (lf 110512261177481)) (node (lf 16174686353) (lf 1080976071694614604) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 74769609555976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255332403) (lf 130849265991700) (lf 8255332403) (lf 8255332403))) (node (node (lf 114910844559503) (lf 954870333050617872) (lf 9224480030123436720196) (lf 114910844559503)) (node (lf 34638576115755) (lf 6346391613663047041048) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384979) (lf 7305550241306580729868) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 10335059994) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 837756402579759242) (lf 819744752982736926) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 499761) (lf 8043618178033072422952) (lf 499761) (lf 499761)) (node (lf 1126021967331803290) (lf 9076897039547911536652) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3547567) (lf 135247849373732) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678582280) (lf 1080959579020197934) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 108856349065249) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 1107963581577969678) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506491) (lf 134148203626534) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42334217805837) (lf 3277173) (lf 1044943972181000242) (lf 42334217805837)) (node (lf 29140480991253) (lf 1144030864524427348) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948559) (lf 945830694041731080) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982748852) (lf 108856349179924) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3556974613) (lf 878297595049787416) (lf 9224480031222948347974) (lf 3556974613)) (node (lf 4094124085) (lf 7895918118056491204636) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 693631310845132812) (lf 5973401685) (lf 5973401685)) (node (lf 1135045110511911098) (lf 10335109146) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 846764701413228684) (lf 810740302842593320) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445588753034933305504) (lf 8043618185729653817398) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 693632411296284686) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 409636) (lf 3424537) (lf 3424537))) (node (node (lf 33538124898341) (lf 1080962877555081268) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043708269824413548682) (lf 945863679390810145) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960491) (lf 8781559984283183562766) (lf 7449960491) (lf 7449960491)) (node (lf 3227975) (lf 14093533222) (lf 3227975) (lf 3227975)))) (node (node (node (lf 918828892453732493) (lf 3375485) (lf 1098993765584617522) (lf 918828892453732493)) (node (lf 65425170161703) (lf 5756068777307456864272) (lf 65425170161703) (lf 65425170161703)) (node (lf 981902380739748034) (lf 945830694041829384) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204310192311) (lf 945864778902454292) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14362787998) (lf 981891931351760920) (lf 135255500439656) (lf 14362787998)) (node (lf 16980091061) (lf 7822338307344378200092) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 9395552268) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 7453367395972985421850) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12819095695) (lf 1116985077504344104) (lf 12819095695) (lf 12819095695)) (node (lf 47834058006599) (lf 76974471151628) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 1044913185855143950) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 945866977925742628) (lf 3178789) (lf 3178789))) (node (node (lf 61026049810471) (lf 1144014371850010678) (lf 61026049810471) (lf 61026049810471)) (node (lf 114362968260748) (lf 9076428662987640897544) (lf 114362968260748) (lf 114362968260748)) (node (lf 13503584176538449985582) (lf 9076870019049658892302) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3359055) (lf 108856349179946) (lf 3359055) (lf 3359055)))) (node (node (node (lf 783713206245908618) (lf 734172510832263184) (lf 7748524331441874059332) (lf 783713206245908618)) (node (lf 8120639513) (lf 6641539514444890226704) (lf 8120639513) (lf 8120639513)) (node (lf 1098997070630109380) (lf 8560235080896750436360) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775325369) (lf 15570108436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959660571) (lf 927831143905607708) (lf 3959660571) (lf 3959660571)) (node (lf 12819325111) (lf 7895981169550786134046) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961290) (lf 107761535320076) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881518900173848766) (lf 9224317877447106904090) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 160532187676709) (lf 981879287706239020) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259970569) (lf 8657453076) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153043564894748832) (lf 891790796242894862) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3244331) (lf 16509747236) (lf 3244331) (lf 3244331))) (node (node (lf 7583703087) (lf 954873083104755784) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 74769206771720) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074417) (lf 108856349065236) (lf 132507192074417) (lf 132507192074417)) (node (lf 3391835) (lf 1126007667169984554) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1597579) (lf 3375457) (lf 13556596778) (lf 1597579)) (node (lf 7583703081) (lf 1080973872671359048) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 891787497707831304) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731607728) (lf 130849265975316) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 9224281871739832057924) (lf 9346855575561)) (node (lf 12416622761) (lf 7822320286348798918672) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9076842994153359736840) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 16375513108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738740763) (lf 1080953531236483100) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 7896017198347805163550) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 115458116829196) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 9076870025646728658970) (lf 2105599) (lf 2105599))) (node (node (lf 1384489) (lf 1144021519279570988) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 2105364) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876131) (lf 1071934784022069262) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 3355787302) (lf 3522863) (lf 3522863)))) (node (node (node (lf 109962438312073) (lf 3211631) (lf 891820483057057842) (lf 109962438312073)) (node (lf 7717953587) (lf 963883580894396494) (lf 7717953587) (lf 7717953587)) (node (lf 5436465225) (lf 945830694041714696) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 107756703268884) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6493974569610265067656) (lf 1134996725959720976) (lf 9076707920249398837318) (lf 6493974569610265067656)) (node (lf 67623924949019) (lf 8043492068447412797464) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804653068499) (lf 693631310173995020) (lf 135804653068499) (lf 135804653068499)) (node (lf 67627146502203) (lf 945840589646381082) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1286173) (lf 927831144039825438) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 9372062974519473537064) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 891790796242714638) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 127550328487972) (lf 3211535) (lf 3211535))) (node (node (lf 127555698294953) (lf 837768497676632116) (lf 127555698294953) (lf 127555698294953)) (node (lf 8560262138234951729288) (lf 130849265991713) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 107761669537806) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440961) (lf 1071964470836232230) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112709673787531) (lf 3408249) (lf 1126008766681628722) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 1144031964036055126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948553) (lf 1107960283042988040) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 130849266090004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46731190542357) (lf 878304192119652376) (lf 130855440597066) (lf 46731190542357)) (node (lf 4094074909) (lf 9371657643955939688476) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 7305604284502109274124) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227619388) (lf 882790193923768346) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 52231030431771) (lf 878304193193394216) (lf 52231030431771) (lf 52231030431771)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 8559982882616152113166) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 945863679390810148) (lf 3391773) (lf 3391773))) (node (node (lf 12617908397) (lf 837769597188259894) (lf 12617908397) (lf 12617908397)) (node (lf 44535388921925) (lf 13556596769) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 9002956941965119864846) (lf 16040943819) (lf 16040943819)) (node (lf 3457353) (lf 1099005860212703270) (lf 3457353) (lf 3457353)))) (node (node (node (lf 43433863667727) (lf 3506557) (lf 1099005860212703282) (lf 43433863667727)) (node (lf 135252682408119) (lf 7526956208386795044880) (lf 135252682408119) (lf 135252682408119)) (node (lf 51132995625029) (lf 1107960283043086344) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 1107994367903711252) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028833030774804) (lf 734173611149213724) (lf 9224480056511715786868) (lf 10330573028833030774804)) (node (lf 1564735) (lf 8855419025868775440412) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1071933684510441484) (lf 1794139) (lf 1794139)) (node (lf 115457138711701987074490430) (lf 7453376403172240179226) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270367) (lf 810742501865848876) (lf 270367) (lf 270367)) (node (lf 113263121064130) (lf 693632416597884942) (lf 113263121064130) (lf 113263121064130)) (node (lf 778273) (lf 882783596853903374) (lf 778273) (lf 778273)) (node (lf 3326245) (lf 1044950569250865188) (lf 3326245) (lf 3326245))) (node (node (lf 131403519221903) (lf 954865386523361338) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104534087) (lf 639585917232857096) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203773255855) (lf 84665750994964) (lf 140203773255855) (lf 140203773255855)) (node (lf 3391829) (lf 130849266090026) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 40133852274697) (lf 3490145) (lf 1098993765584617514) (lf 40133852274697)) (node (lf 11879702673) (lf 1144024269602144328) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 1098953083653881864) (lf 131406606491847) (lf 131406606491847)) (node (lf 8255348851) (lf 3355754516) (lf 8255348851) (lf 8255348851))) (node (node (lf 82209907429036952849072136) (lf 837759150552727568) (lf 9224317900536851087428) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 6862891440528599253016) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151174) (lf 9076870015751124008968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056315) (lf 1108016358136594452) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 756694358199435294) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325151) (lf 9150422816960100646942) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 8781695091172493295628) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 2818883620) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 900815593925050414) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 84671052791834) (lf 128107668906183) (lf 128107668906183)) (node (lf 128658162860194) (lf 891790796242960398) (lf 128658162860194) (lf 128658162860194)) (node (lf 3424565) (lf 107756703334438) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10403045515) (lf 3408241) (lf 13153894450) (lf 10403045515)) (node (lf 7718002739) (lf 1135020366734786638) (lf 7718002739) (lf 7718002739)) (node (lf 7583965261) (lf 1098953083654012936) (lf 7583965261) (lf 7583965261)) (node (lf 13724936101522781667380) (lf 127550328487956) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7674638256168252833928) (lf 734173610880778264) (lf 9076743949046417866822) (lf 7674638256168252833928)) (node (lf 138001394393243) (lf 7822320290746845429784) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577650899) (lf 76969169551372) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140443) (lf 1125984577425555482) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 85837127537679366701088780) (lf 1080953531370700830) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564833) (lf 9297969755648862617644) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 1071934784021889038) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 135247849406500) (lf 3408145) (lf 3408145))) (node (node (lf 32438747504683) (lf 918841538447507508) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 108860308766770) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 8560181040999756775438) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 13288128550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479126669) (lf 3506553) (lf 1071967769371164722) (lf 112710479126669)) (node (lf 16376070325) (lf 1144034163059310682) (lf 16376070325) (lf 16376070325)) (node (lf 1728595) (lf 891787497708011528) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 891820483057057812) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429708441) (lf 918841536568459288) (lf 8781695129655400267858) (lf 14429708441)) (node (lf 8389107741) (lf 7600896313666168111132) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 76968364376076) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 1044919782925025306) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614550798350) (lf 918841537642201128) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178126521466949) (lf 9298113888429124780108) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 9076491716680959082510) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 1098986069003108388) (lf 3522845) (lf 3522845))) (node (node (lf 103365905588364) (lf 954863187500105782) (lf 103365905588364) (lf 103365905588364)) (node (lf 12249052440094493409292) (lf 5239505895649074839560) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 62129856929871) (lf 8781695092272004923406) (lf 62129856929871) (lf 62129856929871)) (node (lf 3195211) (lf 16778215462) (lf 3195211) (lf 3195211)))) (node (node (node (lf 96216999387275) (lf 3408255) (lf 16778215474) (lf 96216999387275)) (node (lf 3825655833) (lf 5829873768000938803216) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 7748515291257270468616) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 1107996566926999572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563877001) (lf 774708756574732316) (lf 14563877001) (lf 14563877001)) (node (lf 8523341883) (lf 6420223629252828135454) (lf 8523341883) (lf 8523341883)) (node (lf 51133398212635) (lf 909804095509250060) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578824383) (lf 9224263834251578359834) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319071) (lf 900827139401121836) (lf 1319071) (lf 1319071)) (node (lf 44535120453701) (lf 909805195020738574) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 9529769998) (lf 1827033) (lf 1827033)) (node (lf 3260711) (lf 1126015363751493668) (lf 3260711) (lf 3260711))) (node (node (lf 130853696299150) (lf 1080966176089964602) (lf 130853696299150) (lf 130853696299150)) (node (lf 61028197556239) (lf 7748272096877392019464) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788145326) (lf 1071941381091704852) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3359063) (lf 891820483057057834) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1188989886728962057) (lf 3195235) (lf 15972810794) (lf 1188989886728962057)) (node (lf 16174686381) (lf 963882481382768716) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297862) (lf 7305604282303086018568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896979) (lf 115454224154644) (lf 7986896979) (lf 7986896979))) (node (node (lf 114908697059469) (lf 918841536031588368) (lf 130855037943876) (lf 114908697059469)) (node (lf 33539064487979) (lf 7895909108658213191704) (lf 33539064487979) (lf 33539064487979)) (node (lf 12618104422856315822150) (lf 639588115450806284) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827377979451) (lf 84665751076890) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102815008776331) (lf 878297595452440606) (lf 102815008776331) (lf 102815008776331)) (node (lf 516145) (lf 9150566932148176764958) (lf 516145) (lf 516145)) (node (lf 1126021967331868874) (lf 135249326424076) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3449251) (lf 311332) (lf 3449251) (lf 3449251))) (node (node (lf 57727112224777) (lf 954858789453594670) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 2550431777) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 9529868302) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 127550328553510) (lf 3522871) (lf 3522871)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 1126007667169984562) (lf 24740957921293)) (node (lf 33538661834789) (lf 1080980469741125716) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 882780298319020040) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 135247849406484) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 417819) (lf 774708756306296856) (lf 9076843028238220197958) (lf 417819)) (node (lf 137451571470490) (lf 6862900449926877265948) (lf 137451571470490) (lf 137451571470490)) (node (lf 16577650887) (lf 9395404812) (lf 16577650887) (lf 16577650887)) (node (lf 140204578660539) (lf 909811792090578970) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 103914386186381) (lf 774711505823563816) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 8043618184630142189620) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 693632410356760590) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 111055640870948) (lf 3522833) (lf 3522833))) (node (node (lf 1417261) (lf 963869287243235380) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 2105394) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020815994978472) (lf 7748542316153569624078) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342661) (lf 13556596774) (lf 3342661) (lf 3342661)))) (node (node (node (lf 918820095555379338) (lf 3244411) (lf 1044950569250865202) (lf 918820095555379338)) (node (lf 34638307680295) (lf 1135043456478969976) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107619411) (lf 882780298319118344) (lf 6107619411) (lf 6107619411)) (node (lf 140204444672215) (lf 1071964470836232212) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14362591384) (lf 954870333587488792) (lf 9224471030620763357266) (lf 14362591384)) (node (lf 16980091067) (lf 9297996768450533867548) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 1098955282677268492) (lf 14564384921) (lf 14564384921)) (node (lf 140754468946108) (lf 1107970178647736346) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14966579355) (lf 963862690173468712) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696404162) (lf 74769341095944) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967038111) (lf 78068681310222) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 1071965570347876388) (lf 3473695) (lf 3473695))) (node (node (lf 26941189316623) (lf 1080963977066709046) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 630578717978099720) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 130851414065166) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375437) (lf 1126034055449444390) (lf 3375437) (lf 3375437)))) (node (node (node (lf 113811198713999) (lf 3539327) (lf 1108019656671526962) (lf 113811198713999)) (node (lf 8120639541) (lf 6198817656675055681552) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771155) (lf 8781541966586139164680) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554745) (lf 1098993765584617492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 2080612379) (lf 837759151358033948) (lf 2080612379) (lf 2080612379)) (node (lf 4228243487) (lf 7895963155152276619294) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 1098955282677383180) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099734106334) (lf 115459056353306) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29140078370853) (lf 954857689941966892) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745223) (lf 1098956383061966862) (lf 57730333745223) (lf 57730333745223)) (node (lf 1777873) (lf 1125977980355788814) (lf 1777873) (lf 1777873)) (node (lf 3522857) (lf 1108013059601661988) (lf 3522857) (lf 3522857))) (node (node (lf 3288719405) (lf 918844286085726280) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 9002650693891923230728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 2818867220) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490135) (lf 1071964470836232234) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 110512261243017) (lf 3342691) (lf 1126030756914511914) (lf 110512261243017)) (node (lf 8855234388183685070992) (lf 1117004868713644108) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781650092566125265038) (lf 74770146426888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7718199347) (lf 134148203528212) (lf 7718199347) (lf 7718199347))) (node (node (lf 97316510998665) (lf 963859940119330832) (lf 7748542346939895201862) (lf 97316510998665)) (node (lf 34638576115739) (lf 6420178589958019465240) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804250415303) (lf 7748272099076415275020) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243696219) (lf 1098962979258662938) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 981871590655615114) (lf 837759151492251678) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 499745) (lf 7600959370658021179432) (lf 499745) (lf 499745)) (node (lf 1126020317460381850) (lf 693632409685622798) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 3355787300) (lf 3383707) (lf 3383707))) (node (node (lf 89464347826477860678565896) (lf 1116988376039227438) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035209) (lf 127550328438817) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 1125977980355887118) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522875) (lf 135247849472038) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1207006484530069517) (lf 3211639) (lf 13288128562) (lf 1207006484530069517)) (node (lf 64324987412517) (lf 981902377450422358) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 1044909887320277000) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 111055640870932) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 5704458261) (lf 810737553325326360) (lf 8781596046065551425610) (lf 5704458261)) (node (lf 4094124077) (lf 8043492070646436053020) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 693631310979350540) (lf 5973401673) (lf 5973401673)) (node (lf 1144052309766652090) (lf 1071941381091835930) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 103364831715468) (lf 878300894658461736) (lf 103364831715468) (lf 103364831715468)) (node (lf 1614019) (lf 8043681238323460374586) (lf 1614019) (lf 1614019)) (node (lf 6376054863) (lf 7231817309306648477710) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 134148203626532) (lf 3473689) (lf 3473689))) (node (node (lf 24741897609229) (lf 1116991674574110772) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 13153894433) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255266891) (lf 9002920913168100835342) (lf 8255266891) (lf 8255266891)) (node (lf 3260743) (lf 1098993765584617510) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171471) (lf 3391869) (lf 1108000964973576242) (lf 1171471)) (node (lf 11437512784544570728498) (lf 5829855753602429288464) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 117661972979906) (lf 1044909887320375304) (lf 117661972979906) (lf 117661972979906)) (node (lf 139654621749462) (lf 1044943972181000212) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 1253401) (lf 1080953530968047640) (lf 9003083092232709718120) (lf 1253401)) (node (lf 12684992669) (lf 8043699236229295472668) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1107962482066243596) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634747998) (lf 7748515301152875118618) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14966579343) (lf 1134999476013858856) (lf 14966579343) (lf 14966579343)) (node (lf 179225630408775) (lf 76969169657868) (lf 179225630408775) (lf 179225630408775)) (node (lf 9371950412022486253726) (lf 9529753614) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195173) (lf 13556596772) (lf 3195173) (lf 3195173))) (node (node (lf 61026049810447) (lf 900822190994817082) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713499443340) (lf 639585915219591176) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735787) (lf 9224443971639603740686) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408207) (lf 111055640870954) (lf 3408207) (lf 3408207)))) (node (node (node (lf 927828394321764490) (lf 734173610343907344) (lf 8560181070686570725444) (lf 927828394321764490)) (node (lf 12416639157) (lf 6862900443329807499280) (lf 12416639157) (lf 12416639157)) (node (lf 118761551708356) (lf 9076743914961557405704) (lf 118761551708356) (lf 118761551708356)) (node (lf 136905641238745) (lf 1071984262045827092) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107144219) (lf 954852741669879836) (lf 6107144219) (lf 6107144219)) (node (lf 12819325103) (lf 6641611579735509680158) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961242) (lf 9076680866765797359628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056895) (lf 8781695098869074690074) (lf 1056895) (lf 1056895))) (node (node (lf 30239724216359) (lf 1080958479508570156) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 107756703195156) (lf 57729796874249) (lf 57729796874249)) (node (lf 942187) (lf 909805195020812302) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 16778215460) (lf 3309867) (lf 3309867))) (node (node (lf 3288703017) (lf 954873085252239432) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967751) (lf 74769340989448) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 111055640756244) (lf 132507191877809) (lf 132507191877809)) (node (lf 3440987) (lf 909835981346619434) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 13020446858) (lf 3408225) (lf 1071967769371164714) (lf 13020446858)) (node (lf 7583703057) (lf 1117002669690388552) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 1044909887320129544) (lf 131406606491851) (lf 131406606491851)) (node (lf 9445818464106941382832) (lf 134148203511828) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 82208726765350394861289480) (lf 783715955024183312) (lf 8560235113882099269700) (lf 82208726765350394861289480)) (node (lf 12416622745) (lf 5829873772398985314328) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 9224416946743304585224) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 16509747220) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 1116982328255512604) (lf 6107389979) (lf 6107389979)) (node (lf 17114325175) (lf 7600896314765679738910) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 8781596011980690964492) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 9224443978236673507354) (lf 2105597) (lf 2105597))) (node (node (lf 26940786663461) (lf 810743601377476654) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 134148203487252) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 1098956382188945422) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 107756703268902) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597722763) (lf 3244399) (lf 909834881834975282) (lf 9597722763)) (node (lf 3959873587) (lf 981897979403911246) (lf 3959873587) (lf 3959873587)) (node (lf 7583965263) (lf 1044909887320260616) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 108856349114388) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674566190327676371080) (lf 1144003925214478352) (lf 9224281872839343685702) (lf 7674566190327676371080)) (node (lf 67623924883483) (lf 6346436649659320827928) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967038163) (lf 76968230027276) (lf 14967038163) (lf 14967038163)) (node (lf 114248139091603013227069498) (lf 10335076378) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 15944730714125) (lf 954852741804097566) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 7600842279266732589100) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 909805195020632078) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 344100) (lf 3244303) (lf 3244303))) (node (node (lf 127555161366664) (lf 900818892459933748) (lf 127555161366664) (lf 127555161366664)) (node (lf 8560262142083443769480) (lf 3355787297) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 8781532962685419290638) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 1098986069003108390) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95118293049483) (lf 3424633) (lf 945866977925742642) (lf 95118293049483)) (node (lf 93091568025198314593222676) (lf 1080983768276009050) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027399313) (lf 1125974681820905480) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 134148203626516) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801155093) (lf 900809545872900120) (lf 137452510462026) (lf 46732801155093)) (node (lf 8389107765) (lf 6862963500321660567580) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 8559982881516640485388) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 891797393312727066) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551816850933027127310) (lf 900812295390167080) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 46734412161093) (lf 9298140900131284402234) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 84671925010446) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 1044942872669356068) (lf 3440925) (lf 3440925))) (node (node (lf 11812577420) (lf 900819991971561526) (lf 11812577420) (lf 11812577420)) (node (lf 51132458688581) (lf 1071967769371164705) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 9076743918260092289038) (lf 16846250187) (lf 16846250187)) (node (lf 3490121) (lf 1108013059601661990) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1216014783430656015) (lf 3539325) (lf 1108013059601662002) (lf 1216014783430656015)) (node (lf 1515577) (lf 7600743184681767469072) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 1125974681821003784) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 1126008766681628692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330573028833030774792) (lf 878288799225069596) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341815) (lf 9150566931048665137180) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978131) (lf 1125976880844193804) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578889967) (lf 7748524308352129875994) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 270365) (lf 819749701120606252) (lf 270365) (lf 270365)) (node (lf 117661167575234) (lf 78073982910478) (lf 117661167575234) (lf 117661167575234)) (node (lf 729121) (lf 891790796242862094) (lf 729121) (lf 729121)) (node (lf 3162407) (lf 1071972167417741348) (lf 3162407) (lf 3162407))) (node (node (lf 131404458745999) (lf 963872585778118714) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556295) (lf 7231763262812585050120) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374734) (lf 909811792090447892) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3424597) (lf 134148203626538) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 40134926016521) (lf 3514795) (lf 1126015363751493674) (lf 40134926016521)) (node (lf 16174686383) (lf 927853684363739212) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 1107960283042840584) (lf 122609439662223) (lf 122609439662223)) (node (lf 7852679251) (lf 107756703236116) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849055752) (lf 900809545336029200) (lf 127556503011396) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 7379400274593406222360) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897094) (lf 9224443968341068857352) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69827377979507) (lf 1108019656671526932) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 102814874558603) (lf 774708756708950046) (lf 102814874558603) (lf 102814874558603)) (node (lf 9371806279240076607646) (lf 9297996769550045495326) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 120410684874907) (lf 9076842996352382992396) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 3355754532) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663433) (lf 900827139535339566) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125705) (lf 891797397272313882) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 909805195020877838) (lf 16443580645) (lf 16443580645)) (node (lf 3473717) (lf 108856349179942) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13624270987) (lf 3441009) (lf 1071964470836232242) (lf 13624270987)) (node (lf 11289920815357227335731) (lf 1144027565989544014) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5436448785) (lf 1107960283042971656) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028069) (lf 344084) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 221205) (lf 878288798956634136) (lf 9224317901636362715206) (lf 221205)) (node (lf 138001528610971) (lf 6198817663272125448220) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068487) (lf 882782497342128140) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140411) (lf 84665751126042) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127663781805736280084) (lf 1116982328389730334) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 8043618180232095678508) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 1098956382188765198) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 137447141097508) (lf 3440913) (lf 3440913))) (node (node (lf 1342130966160048171) (lf 927840490224205876) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1486246156383649867) (lf 111055640870945) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117024664621449416) (lf 108861181181966) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178821) (lf 1071965570347876390) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112711552868493) (lf 3539321) (lf 1098989367538040882) (lf 112711552868493)) (node (lf 16376103093) (lf 1117024659922944112) (lf 16376103093) (lf 16376103093)) (node (lf 50033618231379) (lf 1044909887320309768) (lf 50033618231379) (lf 50033618231379)) (node (lf 13798732086666477846614) (lf 945863679390810132) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14429905049) (lf 927831143637172248) (lf 9003056058540317540434) (lf 14429905049)) (node (lf 12685107381) (lf 8043618171436002656284) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 76969169682444) (lf 14564384981) (lf 14564384981)) (node (lf 140754468946164) (lf 10335174682) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10551960982613844549646) (lf 927833893154439208) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747322053) (lf 137449759055994) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 9224065669270903930894) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 1107993268392067108) (lf 3359007) (lf 3359007))) (node (node (lf 1433647) (lf 963870386754863158) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 630578715964833800) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 9003056021156922195982) (lf 62129856929839) (lf 62129856929839)) (node (lf 3244363) (lf 1099009158747635750) (lf 3244363) (lf 3244363)))) (node (node (node (lf 113809185431691) (lf 3441023) (lf 1099009158747635762) (lf 113809185431691)) (node (lf 8120639543) (lf 6862891436130552741904) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400632852) (lf 8560172030501967134728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955257345633878072) (lf 1044950569250865172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14564139161) (lf 783715955829489692) (lf 14564139161) (lf 14564139161)) (node (lf 4228309039) (lf 6862945487022662680606) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978075) (lf 945832893065084940) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204310388959) (lf 8781559990880253329434) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319069) (lf 918828892922937388) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 909805198712061966) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 1071934784022036494) (lf 1827025) (lf 1827025)) (node (lf 3309863) (lf 15570108452) (lf 3309863) (lf 3309863))) (node (node (lf 1071961176731410574) (lf 1116994973108994106) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61028197523471) (lf 8559928836122088685576) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696787118) (lf 1098962979258581012) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3408215) (lf 909834881834975274) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 92919001391241) (lf 3228003) (lf 16509747242) (lf 92919001391241)) (node (lf 11879653521) (lf 981896879892283468) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 8559982879317617229832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896947) (lf 127550328455188) (lf 7986896947) (lf 7986896947))) (node (node (lf 97316511015049) (lf 927831143100301328) (lf 135253084520516) (lf 97316511015049)) (node (lf 67624059232307) (lf 8043483061248158040088) (lf 67624059232307) (lf 67624059232307)) (node (lf 119311441748167) (lf 639588115719241740) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732068443) (lf 909811792090529818) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 120407194820747) (lf 810737553727979550) (lf 120407194820747) (lf 120407194820747)) (node (lf 516129) (lf 9298140884738121613342) (lf 516129) (lf 516129)) (node (lf 999919527894007962) (lf 137448349712396) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3482023) (lf 130849265991716) (lf 3482023) (lf 3482023))) (node (node (lf 89462576903014139050622984) (lf 963865988708352046) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906181) (lf 3355738145) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 1071934784022134798) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 409638) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 909835981346619442) (lf 42333143965709)) (node (lf 33538661834773) (lf 1117009266760155220) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448525) (lf 891787497707978760) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 137447141097492) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 679963) (lf 878296495538143256) (lf 130855172161606) (lf 679963)) (node (lf 137451705688218) (lf 7379409283991684235292) (lf 137451705688218) (lf 137451705688218)) (node (lf 9076798002144061571270) (lf 1071933684510261260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663447770) (lf 945840589646413850) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 87971467575436) (lf 783718705078321192) (lf 87971467575436) (lf 87971467575436)) (node (lf 1515681) (lf 9297996781644673400884) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 693632410490978318) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 115454224252964) (lf 3375385) (lf 3375385))) (node (node (lf 26941055131685) (lf 981883685752750132) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 891820483057057825) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255299691) (lf 8560199055398266290190) (lf 8255299691) (lf 8255299691)) (node (lf 3162439) (lf 1071967769371164710) (lf 3162439) (lf 3162439)))) (node (node (node (lf 918828891648401546) (lf 3277179) (lf 14093533234) (lf 918828891648401546)) (node (lf 65425170161715) (lf 1144050655733727352) (lf 65425170161715) (lf 65425170161715)) (node (lf 12470512453668972429395) (lf 891787497708077064) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 140204444672183) (lf 1098986069003108372) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117659959279768) (lf 963859940656201752) (lf 9224480037820018114642) (lf 117659959279768)) (node (lf 12685058221) (lf 9371783744745506291740) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 1107962482066227212) (lf 14564368585) (lf 14564368585)) (node (lf 140754468896956) (lf 1125984577425653786) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 105014032031887) (lf 981877088682983464) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026937276964839618) (lf 1044909887320236040) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587343) (lf 891790796242845710) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 1098987168514752548) (lf 3490079) (lf 3490079))) (node (node (lf 34637770743847) (lf 1116992774085738550) (lf 34637770743847) (lf 34637770743847)) (node (lf 114362968260804) (lf 8559919828922833928200) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438094895) (lf 137448483930126) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391821) (lf 1126035154961088550) (lf 3391821) (lf 3391821)))) (node (node (node (lf 96217938911371) (lf 734170311808974864) (lf 1126034055449444402) (lf 96217938911371)) (node (lf 3825541145) (lf 6346391609265000529936) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 8560199052099731406856) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456473) (lf 1108000964973576212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 32437673631771) (lf 900809546141335580) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 7379472335485979164702) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694811) (lf 1107962482066341900) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099733975230) (lf 8781596019677272358938) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 160531650773029) (lf 954870334929666092) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933166964745) (lf 2818842644) (lf 48933166964745) (lf 48933166964745)) (node (lf 1777825) (lf 78068681359374) (lf 1777825) (lf 1777825)) (node (lf 3162411) (lf 15972810788) (lf 3162411) (lf 3162411))) (node (node (lf 3288719401) (lf 918844288233209928) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 9224011622776840503304) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161131920359472) (lf 3355738132) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539287) (lf 1098986069003108394) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 92369178460297) (lf 3178857) (lf 1108019656671526954) (lf 92369178460297)) (node (lf 32439284441139) (lf 1135019267223158860) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 882780298319003656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 135247849373716) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 981874338628845584) (lf 8560199086184591867974) (lf 114908697043081)) (node (lf 67624193450011) (lf 6641539518842936737816) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384967) (lf 78074720927756) (lf 14564384967) (lf 14564384967)) (node (lf 69827243696187) (lf 1125984577425539098) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 981886983952629915) (lf 878304192522305566) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466977) (lf 7822338313941447966760) (lf 466977) (lf 466977)) (node (lf 6241869909) (lf 78067875872782) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 107756703268900) (lf 3178761) (lf 3178761))) (node (node (lf 128104984289417) (lf 1135002774548742190) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 294945) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621361844068098088) (lf 7305793436785970806798) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3350935) (lf 137447141163046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1207006484530167821) (lf 3252619) (lf 1071965570347876402) (lf 1207006484530167821)) (node (lf 64324987412501) (lf 1080981569252753494) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 9127116808) (lf 14027432137) (lf 14027432137)) (node (lf 1117027413064843444) (lf 115454224252948) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 3557007381) (lf 819744752580083736) (lf 9076743951245441122378) (lf 3557007381)) (node (lf 4094124061) (lf 8855148809891132719132) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 693631311247785996) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 1098962979258712090) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1302559) (lf 819747502097350696) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 8043708259921224646714) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 7305604285601620901902) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 135247849472036) (lf 3490073) (lf 3490073))) (node (node (lf 33538124849165) (lf 1135006073083625524) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058123378647646346) (lf 1098986069003108385) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266859) (lf 9076707889463073259534) (lf 8255266859) (lf 8255266859)) (node (lf 3293511) (lf 1126015363751493670) (lf 3293511) (lf 3293511)))) (node (node (node (lf 25840603766799) (lf 3416479) (lf 1126015363751493682) (lf 25840603766799)) (node (lf 11437512784544570728486) (lf 6346364587667236257808) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 119860996235458) (lf 9127215112) (lf 119860996235458) (lf 119860996235458)) (node (lf 139654621749430) (lf 13288128532) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 31337759285257) (lf 1116982327987077144) (lf 9076870068527682142312) (lf 31337759285257)) (node (lf 16980091053) (lf 9298077833243826683932) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 76969169731596) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634747966) (lf 8781532969282489057306) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966841503) (lf 1144006675268616232) (lf 14966841503) (lf 14966841503)) (node (lf 179226167279687) (lf 76974471397388) (lf 179226167279687) (lf 179226167279687)) (node (lf 778333) (lf 1071934784022020110) (lf 778333) (lf 778333)) (node (lf 3227941) (lf 1071967769371164708) (lf 3227941) (lf 3227941))) (node (node (lf 61026049777679) (lf 900827140340645946) (lf 61026049777679) (lf 61026049777679)) (node (lf 114362968211596) (lf 639585916293333000) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203907735759) (lf 9224470993237368012814) (lf 140203907735759) (lf 140203907735759)) (node (lf 3440975) (lf 115454224252970) (lf 3440975) (lf 3440975)))) (node (node (node (lf 927837190414786698) (lf 878288798419763216) (lf 108864805060676) (lf 927837190414786698)) (node (lf 12416639145) (lf 8043492064049366286352) (lf 12416639145) (lf 12416639145)) (node (lf 134154915848402) (lf 127552476479496) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905641238713) (lf 1099005860212703252) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50031738724379) (lf 954870333855924252) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 6862999530218191224862) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357895706) (lf 108861046964236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056893) (lf 9224416956638909235226) (lf 1056893) (lf 1056893))) (node (node (lf 161631296618535) (lf 1116987276527599660) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135164195684672269221896) (lf 115454224113684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 23757471850) (lf 945833992576647182) (lf 23757471850) (lf 23757471850)) (node (lf 3326251) (lf 1099009158747635748) (lf 3326251) (lf 3326251))) (node (node (lf 3288702993) (lf 963880282359513160) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 74769609424904) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789224625) (lf 115454224138260) (lf 132506789224625) (lf 132506789224625)) (node (lf 3490139) (lf 13288128554) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 1122313) (lf 3440993) (lf 1107996566926999594) (lf 1122313)) (node (lf 11879702701) (lf 1135017068199903304) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 9126969352) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011328954544) (lf 137447141048340) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 82209907356971112272592904) (lf 810737552788455440) (lf 8781596042767016542276) (lf 82209907356971112272592904)) (node (lf 16711622837) (lf 6346382606463792283672) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 130851011411976) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 16778215444) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 87421711769739) (lf 1134996726765027356) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819226783) (lf 8043618172535514284062) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 9002956940865608237068) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105593) (lf 9224470999834437779482) (lf 2105593) (lf 2105593))) (node (node (lf 31338833174565) (lf 819750800632234030) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 84664811528218) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 1107963581577904142) (lf 1925283) (lf 1925283)) (node (lf 3326259) (lf 111055640805414) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10403029131) (lf 3285391) (lf 945863679390810162) (lf 10403029131)) (node (lf 63225878470707) (lf 1080977171206242382) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436465169) (lf 9127100424) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681396) (lf 111055640805396) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7674638256168252850316) (lf 734172511369134104) (lf 115462009143366) (lf 7674638256168252850316)) (node (lf 94905178124558541550665754) (lf 7822176175558769311768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804116164807) (lf 76968364245004) (lf 135804116164807) (lf 135804116164807)) (node (lf 114248139087094465260372026) (lf 1071941381091803162) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 51129237069845) (lf 963859941058854942) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 6862999537914772619308) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 945833992576466958) (lf 8389369941) (lf 8389369941)) (node (lf 3293455) (lf 130849266024484) (lf 3293455) (lf 3293455))) (node (node (lf 127555698237576) (lf 900827139937992756) (lf 127555698237576) (lf 127555698237576)) (node (lf 8560262142083443753096) (lf 1318954) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 9076680867865308987406) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 1107993268392067110) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112710479093899) (lf 3449251) (lf 1044946171204288562) (lf 112710479093899)) (node (lf 12617973941) (lf 1117012565295038554) (lf 12617973941) (lf 12617973941)) (node (lf 16174948497) (lf 74770146476040) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 135247849472020) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46732801187861) (lf 900827138058944536) (lf 9076870052035007725642) (lf 46732801187861)) (node (lf 4094009373) (lf 9297933718055750565916) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 84671790792716) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 909811792090644506) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10551960966121102983182) (lf 900827139132686376) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 178125984563269) (lf 9371927876426256826426) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 8781343811501069385742) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 13153894436) (lf 3473693) (lf 3473693))) (node (node (lf 103365905588364) (lf 918834390481076278) (lf 103365905588364) (lf 103365905588364)) (node (lf 42336231399437) (lf 1098993765584617505) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 9224317870850037137422) (lf 1957999) (lf 1957999)) (node (lf 3539273) (lf 15972810790) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1216014783430770703) (lf 3359103) (lf 1126027458379579442) (lf 1216014783430770703)) (node (lf 3825655861) (lf 8043465042451602014224) (lf 3825655861) (lf 3825655861)) (node (lf 46734814781461) (lf 7305793433487435923464) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943320) (lf 945866977925742612) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107194376) (lf 756694358065217564) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 9298140883638609985564) (lf 4228341807) (lf 4228341807)) (node (lf 51133398278171) (lf 882782497342373900) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578889951) (lf 8560181047596826542106) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270361) (lf 837764099630121004) (lf 270361) (lf 270361)) (node (lf 117661570228418) (lf 78073982959630) (lf 117661570228418) (lf 117661570228418)) (node (lf 663585) (lf 909805195020779534) (lf 663585) (lf 663585)) (node (lf 3211559) (lf 1098993765584617508) (lf 3211559) (lf 3211559))) (node (node (lf 104465417232526) (lf 981886984287633466) (lf 104465417232526) (lf 104465417232526)) (node (lf 43435743043599) (lf 7305550239107557474312) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788374702) (lf 945840589646282772) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3490133) (lf 135247849472042) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 40134926082057) (lf 3539297) (lf 1071984262045827114) (lf 40134926082057)) (node (lf 11879686313) (lf 954875282128011340) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 693629112224530440) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 108856349081620) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 900827137522073616) (lf 8781695121958818873412) (lf 79724190736521)) (node (lf 9150418326558640242840) (lf 7526974227183351070744) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12618104422856315822162) (lf 639588114242846732) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827377979499) (lf 1126034055449444372) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120407060603019) (lf 878296495940796446) (lf 120407060603019) (lf 120407060603019)) (node (lf 516157) (lf 9371783745845017919518) (lf 516157) (lf 516157)) (node (lf 138003407855771) (lf 130851279847436) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 107756703236132) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 918829992434565166) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 909811792090505242) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 945833992576712718) (lf 15638241477) (lf 15638241477)) (node (lf 3506485) (lf 111055640870950) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13624369291) (lf 3457393) (lf 1098986069003108402) (lf 13624369291)) (node (lf 1482805) (lf 963886879429279828) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 1125974681820889096) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 130849266024468) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 417813) (lf 756694357796782104) (lf 127556637229126) (lf 417813)) (node (lf 104466222637210) (lf 6346391615862070296604) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038151) (lf 891789696731086860) (lf 14967038151) (lf 14967038151)) (node (lf 139105067032763) (lf 882790193923702810) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280076) (lf 1134996726899245086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 9298113870836938735660) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 1107963581577723918) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 107756703334436) (lf 3457297) (lf 3457297))) (node (node (lf 1342130966965354539) (lf 954862087988478004) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246157188956235) (lf 127550328553505) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1117024664621449384) (lf 8781541969884674048014) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195205) (lf 1107994367903711270) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 1107996566926999602) (lf 112711552966797)) (node (lf 1499191) (lf 1135039058432458864) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1071931485487185928) (lf 5839167571) (lf 5839167571)) (node (lf 13798705064518622036022) (lf 1044942872669356052) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14429905055) (lf 927848735823216664) (lf 9224416987425234813010) (lf 14429905055)) (node (lf 12685107373) (lf 8855274910680699322396) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 1044912086343516172) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975676) (lf 1071941381091901466) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10671579279) (lf 954855490918711336) (lf 10671579279) (lf 10671579279)) (node (lf 954875284611965122) (lf 630578723279699976) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038159) (lf 78067876003854) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 1044943972181000228) (lf 3408159) (lf 3408159))) (node (node (lf 26941189349415) (lf 981884785264377910) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 630578717038575624) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 9076842997451894620174) (lf 69826572574799) (lf 69826572574799)) (node (lf 3293515) (lf 1108016358136594470) (lf 3293515) (lf 3293515)))) (node (node (node (lf 96217938927759) (lf 3473791) (lf 1108016358136594482) (lf 96217938927759)) (node (lf 3825639465) (lf 7822122127965194256400) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400518164) (lf 8781532959386884407304) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775554793) (lf 14093533204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972878685320454280) (lf 810737553593761820) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 7379454321087469649950) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195803) (lf 1044912086343630860) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204310388927) (lf 9076707896060143026202) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319065) (lf 918841537910636588) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 9529729038) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 1098956382188912654) (lf 2105567) (lf 2105567)) (node (lf 3326247) (lf 1071984262045827108) (lf 3326247) (lf 3326247))) (node (node (lf 130854635823246) (lf 1135009371618508858) (lf 130854635823246) (lf 130854635823246)) (node (lf 100949364644900102929465414) (lf 78074452492296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 1107970178647539732) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 945863679390810154) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 110511187435657) (lf 3260771) (lf 16778215466) (lf 110511187435657)) (node (lf 16174686377) (lf 981896882039767116) (lf 16174686377) (lf 16174686377)) (node (lf 8781587041621250719886) (lf 74769341120520) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8255332435) (lf 311316) (lf 8255332435) (lf 8255332435))) (node (node (lf 114908697059465) (lf 954852740864573456) (lf 9076870048736472842308) (lf 114908697059465)) (node (lf 67624059232283) (lf 6198817661073102192664) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804250415315) (lf 639588116256112652) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732068411) (lf 945840589646364698) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 120409073901723) (lf 878300893987373086) (lf 120409073901723) (lf 120409073901723)) (node (lf 1056831) (lf 9371927861033094037534) (lf 1056831) (lf 1056831)) (node (lf 1126021967331868826) (lf 9076870017950147264524) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3514795) (lf 134148203528228) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678582308) (lf 981880387217866798) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 119310502109321) (lf 8657453092) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 1098956382189010958) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 130849266090022) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 945864778902454322) (lf 42334217707533)) (node (lf 64325524299827) (lf 1135023665269669972) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448521) (lf 909801896485896200) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982748884) (lf 107756703334420) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 679987) (lf 783715955561054232) (lf 9076870049835984470086) (lf 679987)) (node (lf 1548349) (lf 7600770212876601507868) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 1098955282677137420) (lf 1777753) (lf 1777753)) (node (lf 1144052860663447738) (lf 1044919782924959770) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 103364831715482) (lf 878297596123529256) (lf 103364831715482) (lf 103364831715482)) (node (lf 1450145) (lf 9298113875234985246772) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 693632410759413774) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 127550328553508) (lf 3408153) (lf 3408153))) (node (node (lf 26941055131661) (lf 981891933230809140) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456770) (lf 891820487016497220) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960523) (lf 111060204470286) (lf 7449960523) (lf 7449960523)) (node (lf 3211591) (lf 1126010965704917030) (lf 3211591) (lf 3211591)))) (node (node (node (lf 918828892453707914) (lf 3342715) (lf 1071972167417741362) (lf 918828892453707914)) (node (lf 65424633258023) (lf 1144052854756982908) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953392339) (lf 909801896485994504) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 909835981346619412) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14362787992) (lf 981874339165716504) (lf 130857453863016) (lf 14362787992)) (node (lf 12685058205) (lf 7822320292945868685340) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 1044912086343532556) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 7305793443383040573466) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076303) (lf 1080956280485314600) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 639588115115261964) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 909805195020763150) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 1107994367903711268) (lf 3522847) (lf 3522847))) (node (node (lf 25841409253391) (lf 1135007172595253302) (lf 25841409253391) (lf 25841409253391)) (node (lf 936861435992506508) (lf 76974940848136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503521126143666798638) (lf 9003083042754686468110) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3457357) (lf 107756703334442) (lf 3457357) (lf 3457357)))) (node (node (node (lf 113811198828687) (lf 878285499884830736) (lf 1126035154961088562) (lf 113811198828687)) (node (lf 8120639529) (lf 6420178585559972954128) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771141) (lf 8781559980984648679432) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775456441) (lf 1126015363751493652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50029859676187) (lf 918823944650850332) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 7600833264370896437278) (lf 8523341855) (lf 8523341855)) (node (lf 67626072629275) (lf 1125976880844259340) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099197104318) (lf 9076743924857162055706) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 160532187643941) (lf 963864889196724268) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259986953) (lf 3355713556) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 882783596853936142) (lf 1712289) (lf 1712289)) (node (lf 3195179) (lf 16375513124) (lf 3195179) (lf 3195179))) (node (node (lf 3288719377) (lf 927851485340483656) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967755) (lf 693629111150739464) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074449) (lf 107756703219732) (lf 132507192074449) (lf 132507192074449)) (node (lf 3359067) (lf 1107993268392067114) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 109961364504713) (lf 3211625) (lf 1126034055449444394) (lf 109961364504713)) (node (lf 3691421747) (lf 1144026466477916236) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 891787497707962376) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 137447141064724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114910844559501) (lf 1080953530431176720) (lf 111063962566726) (lf 114910844559501)) (node (lf 32439015923739) (lf 6862900447727854010392) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577667287) (lf 8781289767206029213708) (lf 16577667287) (lf 16577667287)) (node (lf 69827243499579) (lf 84665751093274) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983818403978) (lf 900809546275553310) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1056825) (lf 8043699242826365239336) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 78068144308238) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 108856349114404) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160329) (lf 1144009973803499566) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 127550328455201) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621357445551554600) (lf 7748515294555805351950) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375425) (lf 945863679390810150) (lf 3375425) (lf 3375425)))) (node (node (node (lf 86321394720907) (lf 3277175) (lf 1098987168514752562) (lf 86321394720907)) (node (lf 64324987297813) (lf 1117010366271782998) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 1071931485487153160) (lf 16174948557) (lf 16174948557)) (node (lf 1135041811574325428) (lf 127550328553492) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704687637) (lf 878301993096364056) (lf 8781695125257353756746) (lf 5704687637)) (node (lf 8389107771) (lf 9150296715071022415900) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 693631311784656908) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 1107970178647670810) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 34636696870927) (lf 878301994170105896) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663171) (lf 8043735281518988918842) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 7453178238191565750286) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 137447141163044) (lf 3522841) (lf 3522841))) (node (node (lf 11068316686594672459788) (lf 1144013272338382900) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8634058124478159274122) (lf 909835981346619425) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 115458251046926) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 15570108454) (lf 3342663) (lf 3342663)))) (node (node (node (lf 43432789811215) (lf 3441021) (lf 15570108466) (lf 43432789811215)) (node (lf 16577405111) (lf 6420151563962208682000) (lf 16577405111) (lf 16577405111)) (node (lf 119861130453186) (lf 1071931485487251464) (lf 119861130453186) (lf 119861130453186)) (node (lf 136356019486902) (lf 1071965570347876372) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 48929945329673) (lf 1134996726496591896) (lf 9224471046013926146158) (lf 48929945329673)) (node (lf 16980091037) (lf 8043735265026314502172) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 909804095509184524) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 9076680874462378754074) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140627843104910) (lf 1144021519011135528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167328839) (lf 891789696731193356) (lf 179226167328839) (lf 179226167328839)) (node (lf 778321) (lf 1098956382188896270) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 1107996566926999588) (lf 3260709) (lf 3260709))) (node (node (lf 91277957943850287122169870) (lf 918836589504331834) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 639585916427550728) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 9224480000436622770190) (lf 140203907735727) (lf 140203907735727)) (node (lf 3457359) (lf 127550328553514) (lf 3457359) (lf 3457359)))) (node (node (node (lf 927837191354310794) (lf 756694357259911184) (lf 9076689904751377694788) (lf 927837191354310794)) (node (lf 12416639129) (lf 7527046280379342618640) (lf 12416639129) (lf 12416639129)) (node (lf 134154714497220) (lf 8781695088973470040072) (lf 134154714497220) (lf 134154714497220)) (node (lf 136905641107641) (lf 1108013059601661972) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959676955) (lf 963859940924637212) (lf 3959676955) (lf 3959676955)) (node (lf 17114325179) (lf 7379508364282998194206) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 9076689873965052117004) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 130852219371546) (lf 1056889) (lf 1056889))) (node (node (lf 161631833489447) (lf 1135001675037114412) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527527676485877768) (lf 115459526115348) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925349) (lf 1044913185855193102) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 1108016358136594468) (lf 3391789) (lf 3391789))) (node (node (lf 7583703085) (lf 963880284506996808) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 74770146295816) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731804368) (lf 127550328438804) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3539291) (lf 1126008766681628714) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p44042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee227cc4f90dbe1ff440688708f7b1ef40c0483d907a2092918c7ad069548be2dd84f7076148b62da90fca45711ec31b52298b7243e2913c77906bd215e0a780d88efb1df4353879d10ad205e40b857ca44b44740bf5223829e01fa411c851104548868948180a43f44740c0481b903615f2409c8130af94876241835ea4370594061827501cd486600581fd0066476290bc701040616642fa52158422029a909c54b0df148462a884b48747111c10c80a887430e842b983a2a41f0b7c3695173886a45ca906c43d0af117ce38085f2a4171114053520983f217c2368c6350da104ee0b6813aa40f08440e3520585961b1a8ccc58f2331480e2b683d8a403133c2a784370af147fe2d285a7004147f61a284290795471e2b491c7029947ee0818699043a3b521bec4c1068a0df23ffc165057a03f40964757829213ec3ff8756a3f312fc07151f782ca0b1c0198130a3eb0cc41978441009602aa364c6fd0a4e189436451f3847608fc71c51f184f2132c397c5690e5e038a8f7c02907711dbe3b7817ea36746cc1a451ed84ee066a399c7330f561f1a8f5c0c30a5247028e9c8330e63203439851cd840a10cc044473d9096203439e80e582ce03921e4c51f07912d1e2c6858a962f14bc8e68ae90d912c3e0b382790996038c8e9866c95d3218c3a4c80d0e912b565878ae915aa040c5614b0f962e2c3c07b8b46a1eb0cf487a47198e321d5a8f4c59704ee479e89e85f4962f03f407a8b16a3cb0a940d751e182ca47828f1c4c302ca09e406191e181ce1d0c09651df859614bc362919f0cd1477613981650996030407151c182ce47023d1c32301ca1e8c39cc8470e71476e3d18322a30f461c19151d982ce039c04691b98e72211c396471782ce212c38b91b88fcf1c5c3f347938e321e4a3c8c8690f21475e8b6812ea3ab09e433480e723a7212c8e8c80d0e79473e0168004a39b0b2c09851a38c42468a8e5c56901121c5440451c98ad2052c8e3c74d10051cbe39c8847100d1c5638a872e8fff1c643ff51c590521d36434874ca38701b4002471b8ad2200c38d874d029147060738743026120ee428883aa37f16b40d151bd808200128ddc029000946e639e80e2a3330e641a8513ba33205da87dc7190e651dfe87d857c837f07fc16481bf0bea44ec3bf4789848a1e2439b51b784a644fa88ac57d222a0eb28dac347236746640ba47438e86217439b482f8e2a20ba8d8c8490f8720c43e147738e321dca8d7c34d090146b60178004a3570d748d4c349234f44143da51a5840a10cc2fa51a3858a1b228d0c2cb0a5e19b4364919f9086216e42e885aa1e743cc0d7519d86961ecc3b18178a33744cc0bf51998ec21ec640087b08e7f1c6439f47ad8afa1eb48cbc84f102146560158120a24f009c0024a7f878e06ec0418a7e802305f400887650e3b213c38e476f8ede449c1ae519389520d9a8c8c02b0009463e11f8178a31b1c0c2aa8578a3170bf4089815e958f169c3444ac5958a0afc15d8ac6958b2b141648ad2a3130c8c33591878e261e8a1b3c33d06cd04360868004a30b009c02a516b8ad245ac23751818ad2460436f51838ad2450c8c0d161100545de0b6917690cf219c4348858a2ff05b416882f9067145f622d8514a2f70ccc8bcc32703cd45de2a48578a2eb135423e516f867610dc2a4916f0af20ecc26a83548adf15bc2b883388c0f1c243035173876610523d0c7a1064543c62be90f1035945be21b916f0af145c61d983d886a70cec1a95165a2ca0c8a8b7c38508292c8e38c880e908b1bec37f8b228e271c4c422516d8ad21d0c42e8804a2a7454c094424185ca09028b5c8050fc721743f1480b8e2e202c2b451698ad610528b3c323228645963cf916190d2219a7b5c3b30a293d867b584f31ec1090615c8267043a0c8c8b082408f1321743c45163864645863c4885d0f41457e1518fd6a2bb163c1a9515b8b561a228acc20f05aa07023c5c8470f15455e16a8248a2ab0b541078338a2a71d2419187170f4d454617c82aea29f16fc716510da21a06ba3b3c57d0ece05f28a6c0670e4a1ee28a5c0670ed21c9641e87248dc71bec29e86e2a2931b94330479590d21e528a3c5c10b150f261d583c8a28b1bec2a086e2a2871bec371514190ba1d0a89fc7010be644f6191882f10621e9289dc85d1055214e41e88528fd721a43f5512590521f6643487d88f7b44941ad477990021ef2386c70d0ef144e60eb81b0a26f05f489ac177226744643b247118e221df2898c5bf076244be88681b0a25b0604895c7110edd44a63b7835f224f1c443df472390a21c8a892c7bd10021db2887d10f0af91f3641e87cc8ec71c443b15123867e0f441aa5121a2321dd23f0c8270fc1447e0ec81aca23b15f43b3c76710a2204a88dc1dd030144664278758a22f1c3c1d75115a1de1f323c2c8270f09444e0479111804a01f2887c8190f9e0ec2886c77b0f9f20043e7470f8f9e15f43878818a2170d7c884c7b70f95441e1d7834b0f92441642787aca207093c0c0470b8eee1c2c3b3817ca203049401e50ff804a001287ec57d06be43ee40987b790a21eda3bcc779035d43e62be90f1036143de41e8778902b20542be50f58952117a879c57d21e31de4877c83d102943b60c090eb8eee43a64288766a1cf07642dc81b0a1cb10bc10185990be5) (q (ReplayFast.packedGroup 6 0x4c161d98512a60712cc1b345c98b9215f2980c5bf22294bfe874817ea5fb076487852f9902a0a9497c52fb905e21ba1e5c7d507954be687b81b0a5ef1f7c43750fd837643f291dc36f24754bd68d3835aa47748ec1ad52f38bc61be2978c2810d0d4bbe1068602a5db0c1c0af52eb80360a24077459d8cca1672974c3690b614b9e18092e584fe098a971c20b01554b86030808aa5bf02b469552dd85fa0aba96dc48325b3118422d52d79df602cc83052d581663bea969c48308c21162968c50f08bd4b3e2f684390c0d4b3615786baa5970b3415752c98c0e0cbc36a52c78682449a683c341232132c6658846b1a0d44961f991250be54b1631a86b88c4f199431352c3887e181a960c4651c354afe1098602a57b0f9c1d652bb86e2305295cc43906c545968b286e0a56f02d476e52b58bd2086403e52b38882482a93ed27d0fa14ac6254919306ca10dc1b2845f07164a52381c6b90d6e0c1438152af8d761ad4956c2d30da94aae16c86d4a5530a0434252a5a54a014a953c3fb070e0d8a386c70d0eb94a9616d81c2a547032c22f52a1902a15f43e687b1075e4a7e271845d253b11841a5529b88ea0d4a3abc5390ead4a66287845ca47b120c91e52978b6216b41458684a52b14042bc5293899e116a948c59106a14a3e88c9278a51b11d422d528b81220142944c57d07ce489a943c4390c054a160588e36a5071c9c3bd528187321c223d9c7210f6549fe10581e8a4fb1c440d6527b87060d8a93cc18902e91dfe3bf9274a4ef076c0d6527587ca0d7a939c0b70162382a938c755064549be27183b0a4db1c4c436526b829249a63aa8798a4cf075c0c05265816232aa931c7df100d49863bf835ca4bf1344342525d8676163c2c5525b84c6496613f80d2a4af20540eb90f7035949560eb81aca4a7478c37052518162390a927c379182549363328628a4970ab490c510b87ce442c1d65249805648d60a78078a43720bc2f942ad85560ab290cc5c10d761ae437586cb0671485e22080a8855b0ab419c521585be04ea904c84310b61b12902c0b11c0547f61b8835ca3f3085c30351f1832605d28f5c2dd0da947a68908174a3c7202c43851df845e05e28eac3e706bd468e2f8882f100d468600b80a88eaf058c3ab515b840647a28a9c16522a545562189218962f1bf48ef4b0f82ce47c2563c165162d21a637e91a090bb1bfc8ea4851898a47aa427c52923c506fe37e81be908f00bc91a4839898a486a41bc701241120c637f8b0e86fb10a41be482782ce47e240fc52523f9203637e920490031bfc8d147078e0e2b1a3fec28322a91eae383915a8cdb1bfc336466b8dfe19aa333c6ff0ccd04be0b2812e825b0594096412982ca04a2095c165025504c60b281308dbf1bec36f46e18df61b8236dc6fb0db51b7637d86dc810b05a4042408782d2021a334c6ff0cd11b0e37e86c2811b05a4046408982d202222fac7010be9039e0b380e681c3059c07040e382ce038a362c6fd0d891b0637e86c08d8f1bf436345f18e0217c23cdc7ab0f351e0e3d587828e971eac3a547f3901a1ff23e2c80d0fe51e7640687c48eab20343aa47878f3a1e1a390c79d0e411c7e400871e8fbf20c43ef47d790621f5a3c0c8310f011fbe42387ee8fcb211c3f247c1908e1f023fcc85d0ff11f5642e87d48f2f21743cb47f790d21fda40ec82710712066428881e901f213c41b4809909e20722bec8190af915a64078568900f20242b44805900e15a2401c8050ad11e9e401856886471e9c19147a58f4a0c8a27cc6fd0a6e1a4429084f8a4270cec87f414782c6051a0a4c1630291052e0b1814a828b058c0a2408b82d2022a0a6c163029945ce21792168e0b15248b947038e06484a368c7050da1483e382920ea41705c490a51ef82e2482a8e6c33f23dd1b2616286c8a34b05a48e647ff8a461ffa8c5c701234945760b5918a8e130cec8ae40ab82e202aa052c1710149028e0b880a2815305c4054413782da04da1a8c33b06a1029e0b880a6826b05b409a413982da04e21ddc33f0775181638486048c071c2430146018e1218022ffc7090bfd0d3e19d834e86ab0cec1aa445b8682116a22cc34108b146662df83aea1cb1c048724365867a0d921b0c33d06c10d8e19e836288bb0d0422e43b7867e0eda1dfc33f077d03be0b780ee87730cfc1dc43bd867e0ef236ac7050da91a2638386888df31c0c37c46878e0e1a1a342c7070d091a0e38386828d031c1c340415f82d6057a37bc7030ded1bd638186f48de71c0c37946d38e0a1b4a367c7050d9d1b3638286cc874705c41d14b23867646623b8c8470ee11ea6191856916461ea23cfc79f0645491e19187ab0f5149160a7807aa447103c1b350ef804a023c02a505b831605fa412c5bb0b7a400a309c02b2445107620e861320ee186c86a46138c2e186482d441d8c261854308905c882f15f4877882483df10742b6841683d707ac19481eea4870d6c920c7b70eb543f63ac8174902320442be470f8e1e0ec427190fd08bd48fe2db910ea1fb120c87e523d89c6117e1a0845ea21344241d851a9a3520d6a91dd1a7068d48e622b8636a46f053c8ca514ba2960602393c8010e4d193e332864e8fe31f7c41887f0a46b14341df483f904e20fa42ac82710a9465e1af87b70eed1d662be91970eb148ce1af85d7107a) (ReplayFast.packedGroup 6 0x29ec1028b0894e31a2c53e857106561bdc2e386f50c822b245384ad182d605b458580f715a117660b5816d0bb12b260b8816d154603dc1798a6d159210cc2ef8ace954705c40b58a7b0866109c58485dd160929f60b5816d02de2a2c07b8a9e94e30c4c18b84ef09da05ac0b0816d0aee0cdc26593331016164c41986070be22c2407b8ace852f1a2c2b8832b01e61bdc2e383310da605c40b581610aee0cdc0b78ba70c0e29c414b8b0715022d145548b4316821bf4165827909960814219942d21f61cfc923813f053b469409280e2852f05c40b58161052e0a7455180f516262c5453e942f162129c60b8816102da05bc5668ae715ca29c454a8ae3052e0a74a17c6fd04f208142199247285b20d42f84ba78d1615c419580f30dea190437b83310da6164ca1682a5174d2a8e0b5816d02de2a8c07a8a94a6671bfc13c84cb266619aaa16c5c702e205ac0b0816d02de2c1c5408b45159a2aa45a186fd0a5e09e4265866b1092212c41793e91682177459e8543084e202a586c577066e169c30340f382d605b40798ad495a71c543d240f386621a2c3698ad3161a05ac583816d01e62b32a15c26b285349c40a64ad382d605b434f869315a52c360b5816d0d2217662ec8b0c9e97509c70284671e95509e23284691bed50960dd8174956b05940b4816314d6005c55a526186de49825cfc28516ab13640774b53973e2d540c58b52973f06240c98b9ea847130c30f8668a843042c09c541f8dea4dfc37c541d897614ec2b4541b804602a2a0cc04f0275505e10880aaa82b11dc19c541386ce4e741b1541186ca10dc1b3535d8af64d72a07c2d5048d503616e82070381502e1de8435077d502621c8604a80f07144b654058ab21bd2a01c50d08bd4abe2e292aea72310d422f939108b950062e183bea7ff15241de526985d20aa4934814aa7fb1b942f253fb82e205ac201807aa26706248999278a36b0dc40c491b4a7f319bc31c510da33216fc886532ba65604b29fbc0e30e72476a9fac54505ee052a9f9c2cb0d894fc62c6866f0b654fbe8829119069203140bb53c188764f029a7c547269d4fb6015814f027604620e4c38f06c507160e2832f03914fae011801d099e111419c53e9840a10cc2f953e7860e15642ef86f8a7cb09e426591b981ca46e404553e386820cf49f0c4cf09694f7e02e82f302994f76216852510094f6e1e183c5100906a613e820903514f6613c8668a7af0bf40af84a50a9a117a9eac4d5099a0d929e9c3050aa2196437c46d185b21b429e8c02d08060eea9e7d3b1257218129e6d3b10c0a4f2e2238020a793170c20483baa09711140544d8b9b16412c1f583ed2069412e82583e720794f1e185855902bd4f1621d80aaa7871b4c31f4d8b9b2a362c1f28d8ca783082c03980a6a77f152c35986f4a5e70c2497953bd860a1bd29ddc5e5277317b49dbc20d0c0d4e762a3939ca76b154c97653b3a6121b129d8c4430c0940a681c837120514ebe25980d6a75b10d420c53ab802a03ba9d4c65d0cc2134434453a78aaa1bda9d2c371068d4bce2aa92f2a7470a2406853a18a92153c22f539f8a16117a9cec4cf24014e6e1688111026d4e662ab85590bd94e5e10782cf05694e562358348a51f4a3c3b248218872178410686048b3f0dbc2cf835b0ef220829c9c4430bfd4e46266938f8a9e0ce29c6c6e50cb54e2e28583bca713009404790ef00a64e1e16d8136a70b179403985e6a707195c954538189a21a1a9bfc5c1168d4df6255845a8f570a2c3d541978ee6491c1298196a6f70304413537985ca099c3d053778a5e00e40978ae90d8d4dd613986210cd14dce0ff85f0a6e3154418286590de94dbe16e86d2a6db137c14680eea6d708640555369899e137406b5367968e1b529b2c0ef164612029b1c74301c54d8626f8688a6bf0e542d952b18b0616ba94ac05700a608440544b8397064ac2925cb83249548665c19218a41b2e0c94a42ad97060ab2900cb83241945fe5c19200a2df2e0c8b75177970645da3fecb830ff915e65c1917e86732e0c2bc42b597060ce2159c2a1054a378a126c2b3064a0ad2125c24d065a092a569d3351629176607b8ad2882f105c2ec535d8e1a05e29add2fb0be544ee89d8348a6b30f7c1ad51818a8a0bdc8c0535785ee1b829aac54505ee1ea29a9d1610dc14d46287811aa69f115c28a534d8b0e1ad408b86b6a697023c00f5349825e46949a3c7150e8d4d162789116a68709e4265866b268317cc99fc82f10914cf615281b0a67717cc8e9808aa6730a8487c52458056491299bc6110af94cd65a280f515cd1cce399837e8eb31d640bb5115878e4452999c7131009446e88e911aa66306243b7532f805e14341de528383624a0c0334bb3801647625c1cb83015e2eca996c84122c21b7a995d32b0e81475e0b282c70072475a995c74d02914ca64078810a64f095c910512fa25e0eb2992c7150ea54c8e0c5817ca643068c010531f847e05da8c7c1bb231d43c62df90f0a63b115c289527d8b7e49f298dc18b02ea44ce899817ca63316fc87c527da4fa0eb2326c6650c994c5e2dc81ac8efb1df40d8464f8c12193a98ac45708f14c4e0ee817ca62318342328454a61f255c4ae85d112694c364cf85cf13314c2e0ec817ca3d347a40d7530990b6200a983d18b23a646923d6c7ad0691))) (q (ReplayFast.packedGroup 6 0x133423d542f826e0142a16c5490a3150ae21a83d4a83f084c10c8054a83b0efc2a38516a42f014490b805685ab0b540e15419899a1202a09c2cd0491501605b8dc0a66b4cd46db50fb82c643ea9fec5bb24c144ee1b8913aa7f716e440d53f3873600829eec3d500ad4f6617c82b4a77f0f3c19c53b385a204da9aac49527aa116a8c0d18126aa36e28c0c5b723014e3e1df940b271d4e46059937ea71715cc24053838dca1ad29bfcd3f1a8e0f9469e537b80a60b6c02a53798902116a9bbc3e51b6d4dae0578d24a6cf365411d8dd6a6cb082c05452eba5d634b411c8d9680b30b3c02c536186121bda9afc6d522a21ada9abc6e50cb9100620083bf28260eea9aac5b91af546062df8d82a1cf0a948735155871612741b24dc3a30245546e143b18b7e0ec299ac5bf1b0146062329180a667152c2f252fd8932116a975c23b047e3482589c50b16264e441df52a989ae116a1c7c38f06c949ae2598364889f15f43d8844f069149362dd836f0f5937566ea85bb1b6d486615081aea3cf02cc69a51d7816234828d1c371031244ea8c4d39d077d46062358d26a2b708340f3515588ca119c696419784d2065a87dc6fb26a92e9e0b3942a88df131423747a382ce1e8a53ec16914f90cde0b48336824f059c0934b9189b24d925a6c16323012d1629691d68efb16f43be4b438dfe456a566c2e515991f8e0b487e29683108ca0e4b3f82d24f7259ec2b926f1189e30486269677182492640d581aa486259cc4c922a92b1e1658ac690bb059c42e4ae3886a2b8a56ac20515a92b2e0fc8aca966709c49bd4b3185924dda596c58f26bd0f2621083c89503132c5404571886615c20d3c52f27e506960d3833303492c662e093fc962b132c9ec4b138b8a4e2a1d6c5bf0759211e1a088468e0f0a2c3834b1185b65062587c02d27f52c3618594048f57136c3d54b0b851a4d82584c4d127052c1e223936a960b0bfc9df4ae789ba4baa572c43b014d2b8e2b9843706a20d3c2c8847c95ab10cc04491d30ae105b6308816c95a3131c2ca866a959f081c0f34acd8572099c3d24acb8ba617ca564cdab1b960f946da4ac184122aee18081e695670ccc3c8c32f048d0976072825d0f221cd2554c54b0ded2a0613c866a8fc70aec0fe924688df030c073846f0fc61cda3d1c4cb04f21e8a53ec2050866479a538c029077920e62dc92fc8f3749ac15446a98f362192318d0e9044a06022f8c4ab08bd1766253845e8aef1024a0045758c8a48822b8c2050be10cde1028433234505b636c8650823b11d422e40d582d605b408e80d517210cc63fb8740853b4d1c04642978a421a6427e41a98b1a19bc2d641718b1a19bc2d7413f84e22142093c2790996462207dc85b0d8d035607d810501a903ee06a816b02da049c07d8ab2824f040406ac16b02da0a5c58381271682035417b82f315aa29f459840d582da0a5c566816b160e27a44f38577066e049c5a086030c0e04fc99a82cb0a5e171c0b78aa90ae22d0c26582790d5205c454080d502c206a456a85450dc221c4439880b248e109c0fb8b3d0bc22cc20d4c577066e180c0b88a8102d62c1c0b08a7d0bba2cc459e81f70a86109c3d441438a8a4d5a0a0d2090cd904fe19886d326fe1b52093c16f052e2aa42b88b43099609e4354816d159a05c4540816b160e05841988337040a10cc0a193350da61b5409f8127058e070c596413f93ce27a40b78aa902e22a040b58b0702da0bdc09f82f305de2b549f28b3116721764003800903522c62093c141086608143d48323024e47440714141840a05020a1c205099609e416585750283050c0a083230e62474414e4575859614bc2198205099609e43d48569027e43ec8d28125161d15c6354829713ce27a40b78aa902da2b340b88a8102d62c1c06a8575066a05841988ac9107209d4135827116322ce45998b0d0ae22d0456a84330a8a18c436a86850f564cd43208b3b0a5e13248c0463182de2aa40b68acd02d62c1c0b0861d0c6618c459f93350a5213149d946a9852e279c4f4816b160e03540b683310aee0cdc38086fb0dfa2d345a08ad5266a1aa49b3860690730a5c5658ac9157605bc554816d159a05c4540816b160e03540b0833106461e848e8885b14e22c640048839167e2b0436a9335101b14bc40641cb8062072a538c29715962b2455d80d514e12b2e4f389e902d62c1c0b682f705de2b542b88b38959305b414b8acd02d62c1c19882c305962ccc551933494e305bc554816d159a05c4540816b160e15d40b083230f42474442d8a7116761eac5608b3f098a030c0714a71a3a21cc42648a709583187431793350a5e1b1255dc171150208041028b19161a2d02551c6310da915c62ba8571066a0cac32a8687283e4aa253ec577066e177c3014a71801610c4073812501190a5e07c829694db00c404645d98d522d1a14bc16b02da03fc55d40f38f3e1e4412d40d58ae205ac195816f0d1603cc37a82970caa194c06a44ef900a13b63f7848e852f03cc198868b0da605ac0b6829709da040c07e8699158113b6345857106561bd432086f702e205b45688a7109da2a8c07b8a6d0866109c56785dd159513b653e84cb04f20cc434586d30bb21bf427784ed02e205840b68577066e4ccc40585931096181c33486bf0f522b2407b8a6d040a2b3a564c17102d6) (q (ReplayFast.packedGroup 6 0x244a5dec1630f1a009c8938ba1035624425c3c027170d1e2e022816902c6012443d887d224d01163c58045026a023c53cc16902c621ec43e80048fcf22b445580048f1701140128134848b217c3c58244808b2ef43f380450f1a04d401f809b14f209fc2bc8163170e06ac5d0c91b123a00125c3c163121f2434487800494f31f9c09a8bbd007e026c5c3827f02c2058c15a830114f12e1e3f38135013600fc0b1832503ce29e6489891100091f9e0b4816314f21f9c53d4a79808a1e340b1816914ea06ac53b8ac114e604dc16b8b8714f101160b4816305b62f1c43d887d027201140024b6f9742075c5b74bbd82ce05a40b18a5b177a2f1e16d804902712ef60b4816302ce296c3c68a990fce2a7c0d58a9b06022ee610581e6970f05cc5c3829f17292ebe16882ae974b01249054b9b809604e25c2c01d04fa1e3a5c0cb9b170208e45d74b7da33e19b25bdc44100960f6238ec4470e392dd65ba8bb916fa11ac5e34b7596ea2dec2348bbc96eb11942338b84906f0b5c123478f85b60ad4107878e901304243f3c2d122a11e3e108801c8f1b2e940578b748b9b12ac968459f85ae04ea228c18b06de48ec2cf835b235210ac3da87bf0f6e149488c8809225605dc2d0817f02fa0b0413684c30c46087c05f82430f1a1e3c41787e7106e11b42e6845110253ede179814a9ec309ec9ec4f59890e5112770c58f072216c276dc54b06713b660c491369b8f35046d984f71b8d3a5e74b8ed909e613d48414ed9a11613dc8404e979dc23b6c2788ed89d2b3d6474e8e9709e23a527accf6109ee13d47ac4fb19fa23a9c27b8fb49d433a847de8ea309ee3ec2750cfb709ea13c47504fb79f6e3aaa7d2c3b30a313e7e7dd8f9f1f4a11a47064fbb9f764b047094fbb88d6119c7dd48698c4221a2a82c2b927dd540e2238604a7df09bc3cf47838f0621ca38ec219014d004e38e818927de004aa80c301041a0ad2a7fc0ef01a145269c6914722920a042c78688a9fb13349c753838b824e0aa7dc4cd0a8e0ce2a7cc63705b2091aa73d4e706a553de268867129e10ebe1e383aea9eb16cca79c5ad042e0682a78c67f09be035c06994ef8606098aa76d40b231a0efa97ac6390cbe0b5c97a54eb849a0ac417e811aa9d3154435d54e786aa4e7422e54e58b060a0c14385b2a9c726944d6835913653e0ea4c8f82a9c30b6412454df86a653762668338a52f160c94b5499815e3822a41c1190a9a047a9fdc3d106a13e167f981dd1f091fa623287e89fc7075c0ee8fe2a25b076489693faa6630dc49984ba785de2e9a237c52908dd0cde380833694fb1c0453e4b4d8df62d32a3ed47d2905523e19f948ea90f5264a434b138b8a2c4a326c6090c992b1e37e8ac6a7f316349fc51e58b7a4792869c61b21a54cf62de933c95971094565547b805e51eaa24c02f2891536e0478020a9b30a1412454d78a0e0efaa6ac20f05ba071aa69c2cf055d2c3e27990c8880700b42018b0ea39f0cfc8e754b7a96e4ba2a68c36f20c94ba63db90e906b64ba40be547b8b8a51eaa24c5c528911e263ca82a881cf1e2407354cf86de062c3b754cd86d2198c2d954cb899a197aa64c43f298d1a9637d86fd0d49531e10b8602a98b1d340a654c389e64022852c4f5214946ce0c591b2a983085405454bf8aa21bca3bec6d90ef94ba60c192e8a97b09f413154bb86161be2a5cc023003e08540d1416d8b6a05b2a5bc5ef0bad520ea419002a18b11ec31f4825a18a209480b50c58b7a16fc86254b58546405aa59c1db036152c61e381bb221952be27882a1226152b63f584929f6f13cc7db54ab84220b528c3d1870cd152a62a886f6a94f11ec8c454a58f8a124a587c363161e0d9aa39d4730cb5528e33781a90b66085c943416d902e20fc0b64c2f854230baa50d143293f05349e8c71910e54626337863c961f2c3c201918927a15276337865aa93711ec31e54998c2a1864870549785423aaa6cdcd9b0c16365aa4ac2ff0df1524e31f863729230a1c9c044018b861002796c29f05463cb2a47c5c50b15391e72486111c8d52366cc86111b35522e76994898c223b52a43d06f0c2241c27aac23d1ea91e4e3c9884ca90b0c242f193a6a90716e486154818cd646c68d8837e8fd311ac714474b8e961fa2206c40d07fa0ce2a3fc329038551f62db85bf202551ee28883bca8f3145435c547783ce17a2a3ac2a31ffd51ce32f8305274d51c62c78e78a8df086410b8020a8db0a04344510987ce44248ea546b8fb20fc2a34c6d50d6d519e29d84eea8cb1cf454047e58fca11b2a31ce830b1a39e29acd359222548761ef921ca88f1d9488c9446a8c31b9435d545f83165092a2ec23f20d1516e10a8ae4a8b300748f78022a5ff119c97f545788ce1194741545588ce119473e47f38fe6218aa29c2130c0d51462338465196d513e11c8cb6a89b43940cc87731069512e11d82391c614bfe2328e30a29b45341ad47afa5fe1eba869c60f0c32434aa24c511077d511e11c8176a5eb09ec123523386e24bd2867d0530c32433a819c3ed24653fe67fc8ee1053e40ca849cff10b72424aa22c2570edd510e24f938ca5eb4bd49d2544186de3092a1fcf37031e3c32a1ec37106b550ee6c786191b8d50e630b861b1b3550de0e1942ea86b082c15a53b98afe1b949dc8b18a86711942338e60a863) (ReplayFast.packedGroup 6 0x117a52cc24b1345247625392d091cb16fc89748d9805a4f22386c1bb0e1a509245cc6930c55219e1e39198866b0304555432b831205da0b5c16b176105be433913882d722e419a816b065605bc06980d10956098a467c4652275232e0c4817c917302dc0578b7e8efb18443be48b58b7e06b2456c3c1221922a692a8867a1d6499a404c5b924ed1f9e0d085b08fbb075c98d47c782360aba3cec1d702f91dce1b791aa8e67134c26c845a8acf085405545659ace35b41f28d6487e70a941508e9286ff057c192813686c30c9c190c325048d0c7618180d6862b150437d82050b9e459a0f6c65f0de9066e35686f483331ab458641618a7a1a4c36f88670d8901d623d929108f901b6263800d0b361ccc045406b80d63b8c852909a80d701ac85684f71dc901ae27984f11dd5010e19f91ac80830eac28f8803007f1fe427e4027807e0324020802702ca05a40b18a6b11ca238c021806b000901a61ac837e808705940138163007e05a45358015155a010404b809511c62ad4472878d0ace1594190831d0ac6001c558806d157a010c3ee8161033201a403a419991c6239402d837f0f8e1dcc0cc81d907e601d208ac35907e5010e0b18165004e001c01f8041156a05a45358015155a159c2b2831d0e261f040cd8ab70086045456186410caa2afc2cd866a833705940b188e311ca05a48e18a6a82c3164c30340438f821c4c013816502c62ac401f816914d600545568041156a016c13f85670aca0c7418a8563000e175408a8641228621bc3ef83f306b22ae402186570cd62afa08ac06906fe164c2cd8abf09be4bc2036c16502c62ac447188e502d229ac2b3856506420c742cc8161033207642f9800500da045455b41618b32238c4728771105a2b2c03ad1c3156d010601f80270f1a159c190816502d2058c0038075008229ac55a80150e3a2ab455e859902c22adc57293c104222ac4557819b0ee220b42fa419b86420c740cc819b03ae06ec5ab41618b3205a40b1816514d6159c2b2816115860c1408a8acb21ca2ac42e3820b03d905862cc816302ca159c2b283210b9e17cc08ac8330f3a0dfc034c35900d1044e2b38321062a158c2e785f3020f4bec3704075807e03240b2802702c605a4535809b0f1a2aec5b78ab080d3033455c40438b26166c55f865727010106064803f804e00fc0b2816702c62a140678a930606229c0b48a59115200140218a87042201040538ae523de15b42208a9106c22a340af8a8f06b200bc08a8bbf07562a52021c16702ca009c45388a902c62a143c6803f000a05a452c8069088a010c053832f04162a240d58a8b02264542021c16502ce05a40138a59114e22a40b18a85007e00141819127008600a40af8a8f0a9a155c54a8a9107562e3c0598bac80d3059c0b28027114e22a40b18a850f1a00fc0678a93000a05a452c8a8d004608545608a8903562a2c8ae856d0a9a155c0538a9515220d84021802906b22a3c1d58bbe807f05940b38027114e05a452c8163150a22a40348004804f00fc01381071172041c40487e7004e1e340b3816905a2058443b8875115a01d4002416190121f9c013878d02ce01bc03485ea820f20243f3803f004e0c0c3c6816702d2058419782d1157622b4053856d02be041c2f54161804e232c40487e7007e0c0c3c6816702c222d409c82b5020e011c086820b04120072465c7e7007e009c199832d04fa516445cc14f027122d608481388bd7011c086c10d0bd60012456ca5f14ba06ac53048098fce00fc013830302c20b6c3c7833303811f9e06480268f170664087c773109901165ce81bb16c100fe01380c902ce05a401f808f004a21dc43a8004807f009c181878d02ce05840228049007e026c02588090f160ad4099815f0a9a155c02391cd0fce00144598abb021d1f9e0b388cb11b2233c1d58bc28f171e3401380450136202401f80490606059c023878b000a079c086478ba2f617ae459810f835622da086c8b5035622e2023c8c111860012022c02706061e340b3816102d221dc5c2801d10ea297413e8ac114be06ac53081090af24f1c0af8005042e15342ab8047005229a42f58a6714ca298c2e983ab1789009e0b3878b02c6043402280270fcd04360b181670f1622b445580450f1a29d453b8a99021a0b4416b8a9f153a06ac54d810f123a2a5a087c10f15810436022878b02c6059c45688ab021a1e34022878b02c6059c53a8a77153205a452d88ad1156058454f81ab1536244c13e8a79154247bc087c10f232929e61b4802294ef0b6c0e04a7582d2058c0b3878b14b61e34108820b15322a6c0d58a9f008a058c0b3878b115a22ac0864913860250d2487c44107ad1e2e48980170f16011453a80cd02c604ec19782db121e2be457a802b15ca2bdc1b08359178129d613f88371226005c00a878b019a1e340b18a7905a229dc57f8b0315fa06ac57d93c116020d8453a4a798f1604ea53bc2d102c629dc48e8aec94ef06ac48e816315de2bac57993c106c22bc453ac35916be06ec5cc49138f1601140b48163122629dc09d832f02c605a4180887d10f646440f347f38fe61b12087c10f000924760b98b9c92271e2c022878d02c605a443e887b021a29ec0d58a7505b604ea3c5c045004e29e4022827f0f162e1c099878d02c2058c04d8579056a0c045de891d0356)))) (q (q (ReplayFast.packedGroup 6 0x232c2b7c0d901a60be4972415d82ba056c2b7815d00024b9c03f48cb8002161c35d812129f115be000815d0aa601fc0e6807b041615442a394172846161c6cc86bb0d6a0a4417d82d3036215bc3bb90e92206154c25280d101d231ec05b8f3d1196318a63dcf69119631ea6ccc5530a8e505c00094f302423664a7c8f09094a0a7c86a84f313cd53ce000824d05f62bd26ccc5530a8e505c000812122fe53e415084a513ce13c477b415da82e00042c38d9902ba151c2a9855129e607ac2f2820d03ce0bec35d812129f645fc2578ee8a9f712bc85c54f9a82e41dc8bf8ed2a9e705746cc94f3095e36c2a79c58702ba15442f68d99282e075c4c883eb095e42da0aecd99282e161c1b38db103ae05744c883eb216e17b4374854b2172117c4cb84f1215536666cc815d03d6508c00085870906151c2a985510bca08340f382fb0d760484a7683e72212248c51689e10d3e040c78454eda82e377c8bf8d4a82bb07ac2c394c30ab205746e2d15b0bc93666a0b858729da075c0ec8d991bb217b42a8854b08be02dc6e254ed8b0e26441f383e51bb217b437485510a96377c22f899709e23712a75c3870671539e989876521d24464a70c1770446204aa23d44702fd537e1b2849d08195376559836103d1530e2c394ab81a64b9c06c85ed28c309fca2ec30504c551664e683591389515e10481e6a5271354949544586ca0d8c2a7943587f60ce2a11c5bf282f3f9c0578e32a5cf034c97380d8a82b116c2a3845ca7d712841b3854908bd4f66003800b0012269449c93c98b5606929dfc42d0a560224363885b0e554e760eb81d915a94e5e0d28001002a0a2407581a30672083c21a8054a71f069449c5355818e031445352ff8002161c1e783bb25f710ec029518da31a258a960ca53146e188c4de52918b06092c14294f8a4ef00044f380f71741492e2c1843d087e16b291dc1a50b06137414494f2a41b37c46fb8bf91bfe0de40c78944a4170e848e6920b183a307c1b79200a41747340c78f0f06f248065028597140547364ab89590b2a25128e1c01f11ba2314457859b184a003443a51ad841e06827bbca2906b2281218ec31d02bd3d2e16982b09e873ce47bb823d1c013cfe4f885d513113a762558b0c87e70fcc74e4f2d9e963d0c7b3846b1bf93a7679f8f2d1d39467e2ee93a6a33308fc655517f89ee45fa8cac0b120b146364b980c711d545fe15289e69fdf3f9411f8e208fd31fa47f784691c4545be01c8ce09feb4bfc7fa5167815e39ca8aecded04723b4289dc0b71c8934462c1800106aa015c67c8d1108d632ca89bc2890002015c029820f225f00540d04c8199e206ec6409406a0c7001c0d24e7d9cfa08e411f90629cfb39f411d8e3e96fb131c400c273100218845be512b85ba446e10981c2a21b10ac2fa50ad9ca2515c73750a5a14a08e4a2e50a59c8208ec741509b9c9208ec747508b80020b3c0e280530422070a841c00129d54206000805719e1405e0e28932a01b10841d583f09fe308fc15289a29f7b26f40638a369f77081c0f44f7b8b0618fc70d4f61803606927a3c1d7031224d277cd4c320193b9675984f11d692ba657481a69973000465c4edb859a091a65cc2cd29d5320681583c7209131866158cf7053e3322615c2a5054232fa5cccb9919712f1e678829f19c12d4e4ef8a1f0d262efc5a98f7a9787160c1aa89df17622f065af8d10977f345467882a119c12ef65cc8e98956f2adc75a4bb193de27b430f89e2973b23ec1a288f69733331c0dd8eb89727006c0d04b8f92e600e45074b87806600d44b647e58a66113425c87e510092e1610981c09707001c0724b7f8562011a5b7c535084201025b0c00100a652ac02b4b5f96be06ec80183c71fe12d7e7a383c71eb52d5e34582b096a706ec80b4b5185fa4b2a3c8c49d27aa0d9426d838d09ba06944998b1326d20d9426e88b309b625f413c838d06ce4f544b984b70ae609ec069830304c619043c88883001203948e8884b28462c544bf861d29c11e46038879101512c4e0d28933116625f44b9858312c618f431180c515e238140c98e7c960730ec641825718b52c062c9802716a62e4c0c78b5095ff09dc2cb866a95fb08140454afb815e39a257cc3672822152419c4a5d81a6036426c8a5c95ef053c0694af582360b4415845b58b6a446a579c2df026d2bc65778c1b185608f45fc4aef95de318411f8bfe95df08ec11c8c0a95db3204612823b18b52bae2e09460958710d41c88350957f153c1a8843515552af6a16845e957311d40b54ab79df20a847644ab583ae4a0a086c10d008e20c44f6410d956204340d5883112f92ac645b8831133505ae0b5845a955f44a40be4aad886e110c58c49f593e627d42c5416b82d6539a489c16b12252aae0b594de954305aca6e4a9f82d6540254ec16b29f92a6e0b594ec953305ac9c74a9782d63b6a54ac16b29f52a4e0b58f608f1f05ac3c7440d82d61032548c16b16252a3e0b593be880305ac2004a8b82d65052544c16b27d52a1e0b5939c950b05ac9cb4a7b82d62e0a53cc16b249529d60b5920c855b05ac1564a6b82d64802534c16b22fd299e0b5916e94cb05ac8c647fd82d61ff219cc16b06710ad60b582b494c705ac1b3854928224d5419c4577805a15da530c04d282d297e0698a5d84fe03ba52dc4a50a06) (q (ReplayFast.packedGroup 6 0x53ec0c8950906c643ec2c189cf13b2273437a84b50d5654ce22b863eaa13003c0048f131f26150429a943f088a54645048a01043a2c144ed543f9112229444e821d160a222a7c9c9f7088a2252789d43f0312064c7c941918ac615842ae8531000222f445d88af119a150429a88e111ae1bd458286ab0d16011c46f821d05ca0ae4a8986c5287e21940c8924697ef003446243a785160a341d388af050e22ec5fb8875187a232414088bd29f619cc33e867f1e2643ee60695129e270034462843d29f137fe6f8818f1bfd30f6146828b115e0a1c45d8875065a0ccc3f981c311651fce1e08001036605cc01b805519a10e9e5fb94fb0ce619f433f828b050e0a04132832d06661fcc61e893d1272253443f84271e26070449982c103fa0e9c4a4803719b233c412b8d12874f10f419c83a7074a0d341b3894f150e154c2a884c512aa242c4ae851d21f53c4e1458c3d17ee0a043f994fb0cfa19fc1468f132a122522789c001065a0ccc1e0952e987b30f43f98bf729f619f433f8001050e0a04146832d0666002478995092a5f070c02a5509887a0e94a1183669e27221c0e0888302e63db40c78f12987b1fcc5fb8a6c96a725b45a98a1c985f273c4da821d13cd30860c58c2094db53ec339867d0cfe0a2c143828104ca0cb41998c2f0c5e29b449e8939129e30340628bfe94db544c5368c0d2a66272c0628c0503162fe2536d513110e26b4a9289af084e08045fd84c501860394477873b02761c545364c2f8c3a160c00085870c7e54bc23a9509087a0eec0e18055027654dca898c2f2a4a30f2617cc0d1112275c4788b87185d54de49c895b129224cc4738b5f185d54bea97893d1272303405c8bfe981b54cc12b8c0d185954ce60b823917f554be23d95132a660e94a97856d188630d460b8bfb187212d411c8487136554ce1b3927b18ab12bc19c47f397ee53ec339867d05160a1c14087f3253654cc4e2894520be3154581952f0316306aa99d533001e54d6005887eaa673154a97953197fe02c462c552faa4a54bc6068239127a062c602552f97f254a60588c22aa4b268449c8b0304ae062c6164c55986202bc5fd47f386c62fdca7d86730cfa0a2c14382810fe65494a94893d10fe002ca208b0318a608e46068bfa98a7314c1b78c54981b08e412b8c0caa4b268449c905f2a425104a969525187554b60c58c3306de30d2a94d05f2a42510411c8c052a3b062c5fd5441983e510460e47f3a9f619f41458287050227144a289a520be1fcc4ed821d2a2753b460d47f3850e2694145894529f619f433f832d06660c9c15782b10fe618bc4fc81c32a251fce34580f1134a18742c1863f140e11ec162844b0a1e280429087f309f53146151829f18a154364a6894506b2254a82fc009001e22325fbd4fb0ce619f433f80010b0e0a2c1438281051a0cb4193950d2a3a0d8c94d8bf7118a22f445d88af2a5218bc82f83392a42087402382af05624b44281952b8aa21ad2a90d521205253b282fc44711b6166486c905f04ae3efaa94d51d118a50544688339088e110446d88c90b320d147d08c6d03123d125fbc32d0666070c5fb5527858604a2a8fc4c5099227e2617c0c1158d2fdea86867f0cfa53eca8e929b06c619cc2c3828b050e0a04146832d064e30bc5fb82af25a2143c94c862f0d6a154419c86f9088e03440a7917b0bd12fde193832d05020a1c145867d0ce653ec33f950d2a3a0d8c94d8c2f0b0e2fdc28792990c5e1ae2617c2b12a3e268449c89a3134a003c61794ed188a062ca92c257190531167c182a11889547ea8f893d128a250410e9523a052314c62a836f18b540a6814837706f2408aa90cc1b1e620ddc79b551faa3e259c4e189db02e6003c60d8c2d04ae305aa8fd51f2a32003c10e896902e650faa8fcc2f02e6259410e94ed9862062c62d4c2f983230bc60d4bf78cfe19f4a7d950d2a3a0a2c1438281065a04dc5fb88f511de239c47888f311d6003c10e817318352fde0b3867f0cfa53eca86951d05160a1c140828d04ca53b45fb80c10186268449c89ad134626944b189af03f60b9426484230c5e26f437e852f0f51547622283a527d60ce25fbd29b241a547449c89a3134a003c5fb8bfd053e2ffa94dc58325355476a8e951b22f601bc068551daa3a05cc4b2896712d205ec10e800f1861547649e8933128208740d58e20aa3724d40b98960aa3324f400789c4a847508c19c550d8ce619fc140828d2a1a0d8c06880d72a2f154c25a551592e20d644bb551392d203140b9920caa2323d447f835911f1543e06280c111f55436a7d867d0cfe00042c38333064e111419c80a9074a0d9c2a9855100fe4eec0f4550b80e645eaa84c339073e4fac23d5507915e05ec45b550192c2012447654fb851a0a2c33f828129f553f605b8df4a9f7008c00e844529f3517419c54ed857a0b1c1618b26a8bb035ca11c55301a14f4613e945ca207085c2698289067217dc0d14f6982924f4436f4d998e02080c3cf4c7b8a7e151452148cb8c4609cc334415d82ba155c2a780d902ba366420885490ada15ac53285570a9e232c22f941718f6076405b90d09b3305742a4856d0ad629942ab854f1196505c000858701b2034c63d827f03ae098c17c81210d7653b263dc0010b0e034c973827f04c60be44c481210d760a7c1508f089197) (ReplayFast.packedGroup 6 0x10dc19c4191850e0a0407989a1051a0644145802315e103ce0c680f30322160c1458287051a072c19c841f087610dc21c82410b622fdc578888713724cec2cc89a4a677080461d8677262b05ec4c24bf7a0be2fdc43a4fcd9f9a062c86d823b20c13f367e6823b1f2d47ee2c386ed0bc9471610181fb12f546e64c88a270ba228b2878cd8b043a3cfa7d9c58700020efc5128c2f1b1517ae00085ea9ebf27240bd89908ac3541c45e418d831a158279dc4ad06cd2e5e15c82c513dd2e56438875527e92dfe2ef81e88d0347140a6418d81e60a1c1468681031a22ec9ec800f110e11144d24681851a0a2c120857301e606442c180010b0e0a1c9b389ad0d020d8c4d28b7f088e11044dc85b107760d444d4859918da31c463a834529c60eac4d7931513692dfe1468287051609049b388bb0d02269426482811342107c0798265110e2dfc100917b00b646e2340c28d050e0a2c1209367050226842b9841f01e606442c38333064e11142218887137208045bf81e90cee17942c986810ca6035a5bfc887135a00044c2807d02f601845ef467786660c9c8bd81e900b6171c99d4241803a1114011418d883e03cc0c880010b0e0a2c140828d04ca0cb4193942323f6171c5bf81cd22f654f41b48445087a110c03d83bb0bca55042c986771f6606240c68241172a3d7c12b8f32972b087c79e8f1b1e7616fc30490f88483087417282b9172a2e5c89f82410172236a7d9c58700020eec7c18fb3043a3e647cd8f0d1f1e18240b990f09f67161c00083bb1f6600247c9888b112250fc15781171f1e0eac44e4fb38b0e00041dd88cd008e232415781171f66235aa1fc6d70b0e00041dd8f93112250fc7d9c3ab1f655506222828d05020a2c07994230ae60644000832d064e1a047898aad043a0ac44458009008d54f68fd828d05020a2c07994230ae6064419683272a7e1a04789821d2a7954fe2c185f70b6154f6a9e800f20be276c2238b19056154f600088c5008e00341588875088e2c625bfd1fb051a0a0414580f3284615cc0c880010b0e0cb4193867d0bd217b43408f13088e110c372821d20be2dfa8fdc28d05020a2c079942323f6087c789553b801e417c4c584470ba6280aa9cc8cd001e27daa9ac8b700122212a84cfc103263c528fdc28d051603cc199832703d20a04a1191fb0002161ca848369088a10f41c3807d077654d47c9821f1b1554d600488cd29f622daa84c5830002161c2d88363088e10fc82f807d0776233445b887529f701842b25423917a54640048445111147eea83817b001e00244c58445110930f60ec89868cff274c98388888cfb161c2fb85e88cf3161c2fb85e481e70644145828705020a341998327127203cc33c81cb0d0219fc4a685610ada035c33e8a8903d21be449a895d0baa29b66148c3d18bd19fe0e58679051606442c18281051a29b42b98437087216c434046798cf20a1c1458939050224f40c88001051a0cb4193867f2846008c222833929f61b9c2a585590d9e0ac44aa890b12b6250409091faa9f719e433f828d0516508c011844506720a042588660a84703cc143828b12724d9e0c88af0987b08ec644467f851603cc143893903220a3400e8af081e70a2c14688af02ce0a1c49c8281127a0644132832d06660c9c2b08673129a19fc3208677187a111421e844310fe25244ab82050e0243ec3298953097e4d9c4a0821d05ca0ae40795367855e0ac435980f10d162dbc4aa50fb92ae21fc4a680010b0e25742f285cf03d224d403e806126ce357261ec8af0ce625340b3893d0b060d8c4a284c9001621fc223844112ae25241a88701205208744a082af056203c43458b6f12aa045c068467f85160a3445785610ce625342b681cb050e24e4140893d0322160c19983270d0219f40f486f9126a25742ea867f0b62251422395348cff24d44a680010b0e111421e838710fe01f41dd80611b1635b412b8dd88cfb164c4578167127a161c19683270b8e17dc2f48957252e45ec0688701088a053c43f82af040a4fa44a0882f15991586146828101ae072c14682812845072e146828109a2035a0c8c28b05020a3433f8191039622bc2b08a6d0ce710ec21b887f0ac7002c4a24561851a064433f82810ac60ce421d81cb05160644a7d832d066610d40e183a7929221fc0008055126600dc5eb41cb832253ec339867d0cfe0a1c140828d04ca0cb4199856114da107c21d843708720e9c82f90fb20be544c44489c513a608042648599184a05cc11c896503964762582c239184915864d088bb14da10ec21b843920be26942b089b894db0ce42b1c55701a115862cc8b02874f064421a843b051a30f446441918ce619fc2c1828b050e0c9c1d38531067206444a685410a7614d44ae895312aa1bd4355863f08ae12d493d847a832319fc1d385310672158c2b0855d0ce618742c18287050209941938191134226b42a0853b0a6a26fc4d989b50dea2c14355868b134618fc4de82e5057e115c36284b510ca0d8c92384450402221a0c8c32704ca0a3414082870516187433e867329f60e9c0c8867f0a620ce4a8495390a8229b2a9cd0fb139129b633e94fb05020a2c33983a70cfe14c419c832704ca0a34143861d03225424a9c844514d954e61d385350a760a04145867d0ce619fc2988339064e099414682870c3a))) (q (ReplayFast.packedGroup 6 0x3f0a7facc892a1230fa644c189031631fa58dcd8b20523c4c58d4c09a1b639ec23490ca8fd331bc604846b191118b63f48ff52015168e2d1832f0daa4d4c31691470bfd168e9a985a3228e1812a13ce3d1c8a119471b4e4d868a38dc72a8e4d0476509aaf7cf2d1cfa062c7cf55ed889a37f66fe8e73047638f2371c2f10dc5332e0b98af1199e063c665544f82e63cb2669ccd3289e33ca9a9c607065e1b4a590c3330c0d2c7e37d82eb26a6541258ecb1d0a3e14945904b1d963e147458e55eb8df614f43259182abd30bdc36f4ae995d25602af3c3bb0a0a0a1aaf2ca870a8e0f4c55555e3887e0ce2af0c3cd0671577e1b793949897312c1a18c191f0631340d283a1031657761b78944a337062c8cd55db8a92153403f44a189420ce214ec1fd05395766014833f000a575c2c3843b0775575e029938700a954ce3579532abab2acc54955d3815e2ff2ae8c437088a01eaae7c4b1067157361fc83baab97163cad555c9893203ac06b47b38f660d2aa9ec5032a79571e9b6865ea86b102ca1a55c586ca50449b48338a6cb10ec9b251ed8b822c642f6820d1575043e2cd84c72ac6043c8f655c38a8e1462ae0c0b718b54a2e012928aa43b184c90e8856ab7f0d048a3500189ea13dc8004dc1816a37028b4c57322d156f610381c2ab77153497655b984724164233902e967b0ae410e8b3d2b6f1e5c15355b59f3e062479655b383f60b041915325811a4c940a4504b802e412a549c2cd152512363d387eb091956c606082c316661d0c09655af8d56196a364c549086a0ce2122c6250d92031c12255ad89b61a12ad5c54f155556a60148a90a997135ca6555a7864a0cbc0f355a587ce0d6aad1c45b092e0ce2a01c50d07a20f340178471067256842a99402ab43048408d82d102754d960399364ab3f10ec19c5179841245e40d0559d837622d298bc1d9262d566e13d8263064a0922921c215014547c61bb924323e144d6ac89323044644d2acbc2290446466aac8c18b229f204c40890e92232453c0bf54e181e6097c32f4de7816602dc0578de6a8e3155c06953a58eb6538299cc619267115fe2bf92bb815e02cc6f44ee39dc600a466151a7a34e493e1b792baa34f493c773514f843e05da742d1fd234e4e92734c25726613976011801d088a0e7a70bc18b04ae466a2bfc0af28c615fc70b8e6886930d242be470f87ce1c3a70bd4632b223a1425592d11c2e397405794711d1e183c8a75471a8c6385c05786190b7651c2ac8d4631c2e02bc30a914fa29e51c62c1858125420f1c8938cb29d0b02bc74253fd8c32183c871519ba33605da96cc23b1cc10d263bc87b106ba120c96c8348a65306ec879524d865e0ccc1244e83815e02dc72c4e79893a0e341b24e179c2e518a728c0af016e399a70bc57f1c2e2bea2bfc50d0afe117a70bc0af1ca251c470080af1cba453c74190a50c1e204488c81770316385a728c0af1ca1298e2548a628c534ca43144e5d8b1a02bc73c9463249a12a405780b31bd202bc2c88e5128c602bc2c8924d0906564494c857f015e39747348e870c324ff2ac8c4611ca21dcc72e457f8afe14340179590a49b4934a31c0af016e39ba926c0af0166565c22d846108be164430e80af016618646f494631ca214345318e69249a3972accc09700f5298e531845eab2f37a49688e86ab2b0d9ca088a64ab27117cac8ca9d08b9412e105904aab1f06ac791555b8a7a556aaa5c53d2a95563610b827d05694d8e061852926c50a768fb80330539562e37285c10bcd045621181148e5f059c29480c30e5d562631195628f17165c3c58afe833715440cd55878a8a018c2ea94a08f07450c3c181e0ab0b0a240d046819596018c1798680a24b109489255838a6e0bc432286df24da19aaac0c52f059604baabfc2ef0a86053274dc00b04d613240724cc986121bd265ec239047a3a6a615ccbd18563322abec0b3015a382aa23c257288d55ee2678338aaf30be454255778c2e186c76a557586820cfc2a58512aae710c4264800b04e203048ec5571806a03045e6556fa7d2474c57e556d8aae153c069457b8af6442a18fc72d0e2a1ce4403831f01c955ae14582b4aad31bec2e8842b2305559e0b2852f26122032ab2c2170b524ec28b5c4c1068a45aa384c3950e1146c62ca91b115a1558e139866caac318bc344555f88be11f22d1c5a30c0d4d8e9b1812caabb0ba40a5555b8c861b7aaacc62f0d092d262a6815e95bf01740fb808a95b72d2456f8ad90a3a2b6a56fc51f0a4a2b7a5a4c5290a5a148c5a448cb8986232aaaac163084e017caaa5557889a14cc27755558a86471aaa9c13b065e02aa6d4c0f50a7e2d1231dc22f0cc61184311863b068a031c72a4b3f967e1f041be4d9d9a463674233845b1b5155462208a6080b30b4402c554f86a200849fd8b7aaa9b137c1468684aa97192c36f41158a760452aa4c3590925551e329925e83370bfc0cd4afd88662bf27fecf511ffa06ec67e554589a60ce28b8c43522e1550e218827117650d3e1e08345069e33e2aa0c6852a7b128c22f55198a9a034a8bbc43522ed50fe0ee81d91b114fd616682fb05694f661f281d922614d9e0c090eb11694cee21d8566832302cc0568df481e70a04146945d01e50636325899481e706341458281051a03cc45e82872a320642143c4db0397) (q (ReplayFast.packedGroup 6 0x5a40b28a6e90fb14f4aff487790ee21f4293852915b921f643b8ad90a5e2d2a43bc5250a5614b457046e9885210b45414683801655c22c2c2ab0d6d11be03793b4866b0cd410b828a866b57f42c084db09be134419f833b07aa514c0018023066a0864a0d80ab00ae2bdc57943358b02137c26d95fd004657e426b833f06760f54a29800300aa161490a8899066a1a0c469846e8d07008c1a0833b10ee2774374861d1276252c79682391c9911be14086830c3a1ba449d8881116223a4138846e90ef1ba449d8881127e22c4474826708df002c23746e986760cf460e86e92a5a31b2374c00d001e21da2c2c00300aa008419d833d242a226419a89e912de0d14a20800d11250cd601089a712d6251c44783350012231a2c0c8bf05a61b4c19c85312bfa0cec1a08f0b23f20cf41cf88bf067e0f54afc94530b0a1a2c37486af276e181c2ff93bb273207c419982190b8e153c34380210c82230c2c088fd13f5160601085810b0a254443e896b13ea251c4c6888f141627fc160826f02d210b425c900a90fb13044a1887d085210c444949518a4a147450b494386760cf44af9455130521f637d86db169a21c443e891782d2202a461c9a7136226ac4e08917098210a42928b4c917f230c19c95fd0676230c8fc833d073e284446188bf0c3a57f419f833b07aa0d04785897523f2250cafc833d13ba26dc4a889d12881254629883410676254405b8c6a92a30cec19e819306ee254449d894b176a2edc11c916a936f02dc84248bfabfa0cfc19d83d50682230c785897523f20cf41cf95f916161a2472e8281117e26dc4d8893b2b6a31b2785c62f08f125d646191f9128657f419e833b073e57e4a2989e912de181c10c8021183925be4f4896f02e626c41a289aa92df25d41a2896e93d325441a2894a93a30cec19e837706f23d024dbc8c31e160ce44a195f92bfa000c2c293b729e226dc4e881210ab2154c9cc92c893a357f44618f0b067257e44a193b729e255d42a389e9259126de1a0833f13a2146c4db54f18b0a1ba435d85490a8e17b4964c66125911ba637386e925931a1c199860493a30d0419d833d067e27424f4c9e9051a51724f4c34106760cf4001833f0cc2154c2a38aeb024226dc4e8ce9706de01aa4dbc9b713d208744e84f0babfa250c19e833b11860e7c4ee8a118042086430349dd86760cf4a914943abfa0cf419d88c3073e57e44d389dd23f2251c3038213041a08644b5898d004205cc0d5958f1e16063c60c48fd86760cf44ba945512a1230e46188d309a253c2461c8d309be1344341828101ad22fe011833b067a2bc44a1902911fa22fc10e88c292870d0419d89fb2bde251a47ec33b067a40a40078943043a24fa469c6712591226601188fd13f6234c50889b112a222640079570ac0356d457855ff8df6460aafec0852bf30b6455155f790d61d3c36d8931133e4f7c452558782c645aa970c9bf135a24547e189848b47546c0b9890d13023f0c4b840858b4603cc0ca912b0b060214970958709a2135c26f84db117622cc457836506a623140119454ab0f03cc34383390ca619542ac80d8a5c303cc06d92e10d0e0ce432a945ca8ab05cc60e52e189a203cc97080db09a2459632a80d6810b168c07981950b0657dc04280db22ca561c26b84db0ce2116c1b28353004657e4afd8af1135e2694796952d18da515463c55fb8b060d4c00795b513f157e62c1835308b624e44a780c52159561e8b280db0b0e0ce4303820d2bf14ea682f951ca2cb57dc26886570672154c3e24b578182030c4d747c581b60342042c5a32bee1f1426f8b0b067212c404247c58b4657dc0798195225622ec45988af02e6181c1068219003a1f1432b80850d122bc426d8bf68f8b007445780f3275219842b08671182e0ce45fb84ad07491dc6079945d275219c419c4195842e068a042d5f70cc2190407986710c5e0ce429882610c0e08641068085110e26cc4d789bf1176261425c80c905ea24549ef95870ea226b43f78549091e11344da40858c0e083410b821903e20ce4298912b000202144c0895d133e229447082c102e609bc0b480c900f224c417993df00ba1d345b2879e810b1bec303821704320cbc0f883390a62093c89580852a3625844ca89351326221445b82c1097209bc0b480c901de2444003802105ee0da419191db16ae1f143b8814d0926065402f87bc810b1bec3038219065e07c419c85312256000417a95fb019203bc003802700f202141378b572bfa0b040b99165248e1dc44398195228607640ee8d50abfb24349ef888296af09bc37d874d0eaa541443895b30dbe2d5c4b34085842e086419781f1126657f443f890b0ea6017438a8085006200cc09d88e6abfb086410b887f27be242aafdc3390b0e57e606993990bfd57de07993810d0e4b86a7886829e8b161c9dd85fe9e1f108c37d85410fad3076546944106f20dc47a74ad783ea00249704a8d983a3d140c78f0e866b05cc5fc833515ae03145464335818e0cd2a8ecc052a3a2fe2afac32f027557ce18e80d2abe35104a968c7ca6a72f3c5ea818b17a145ae214852522d5459637d82f523b5436e37d9164954f13042648aa6851b137c146868685170a2c0d1500b8df60bd429e87a88faf149426088070fae207a7e1c2f52b0d3c5e0c4818b1899310678b8c410326) (ReplayFast.packedGroup 6 0x28ac4ce803900c22b5219bc65b0b0e1adc33080d309be160c19b95d521890cde345865b0b0e1adc33082f901e61ad453981bf0702160c06984df0c8200043448479163a1ba419782b7059a0b4415581e926da0cdc2d895e7002e145429885490f564b84486890b0fe621ea19bc4df01e616ac9d583368f57058c9b684df08f203cc34486410b0600042c3868b0b623d04af3801705ee14542a492e121f609bc8e290da8dd3137c07986890b060abc15a85091e920ce42d886c187364db21c0c0f30b06161c4fa892112da287463d82c9154618743d594130dd106fe32d86610b0e1adc17c80d309be1ad4320868b1e6a187436081bf0702248463d8aa287031874539800107020abc078811100ae21f444789ff1ecf24344978b3111c50e061b48583059a01d431f41bf9e6a1b04a4e861d0702161c32d80f30d6e1ad433082f914e6034c26f864100021a2c287937d14ea0abc319939b083e0cbc15b80570c02068c374888f10fa27fc486892f1216238c48a892b007205cc2cc81be9e6b0da42c183510cb6034c26f84810cb6198407985870d6e0be406984df0d120e042c1836906a21ad4320868b08b62c742d88f49055a15e40d08877002a3d9c79a8a19085e10b27b3d2b7210d3d2626f80f30d1206749b64b1d8e0e0cbc2fe82af0a120ce2383c0010b0e0ab430192870ada16061dd85148703160c1b483510b0e196c07986b70d6a198417c8a7301a6137c32080010d160e042c0866f163a0ad42bc8a9317760adc02b87070bee223c3748a7508520d1443e8479124a2d3451c43818b060da41a8865b01e6161c35b86b50cc20be453980d309be1a2c3608689163a0ad454982b717761c1c2fb86e9067229d429884791cba15e426f8479085203cc344859310fa4db4003802707021f0c7a086fb100d3d064ae8a391302513c4df4e5d898212ec5174bbbab162c640f38549163f0ffc19c4b1d8b0617e42d882092b151b062c386b70cc20be4320949d0d8129cea69811121151b0630e836906ca160c1a885870d6a1adc34586c118f62a8c539907d06e64232551ca1f143a0bdc0a1886b10e2216c3aa81a7029223dc0788bae94e727fc9cd887c8d83160c1b48351125e249c4988921097614f45dd86c08b03196c33080f30b0e1adc17c80d309be1a2430e836906ca1904000868b0b020ad40d1857915260adc16780570dd221f444789ff121a238c7fe803906de34224ffc42902c631ec5a686c114ad223e1b4836506da12ec7fe897690fb14ac29689068dd3248450f8949135225b40b18c7b05ee09bc0fd90da8b03196c33085870d6e0be406984df06d21ad419782af0a120ce42fd958b04160824010936c885b283c49089ff143d0fbe32083ef0dca10b49c6867101e603641b2858306aa1a2c3658aa3163e1604ac5820900421ba4357887d1bfe3cd450789211122287c50a84c1086214745a6487d9292253c5398b1d12a62574214887c8dd34e342c0958b041207c437286410b060d54345888f0dd237fc214894f14e6254c4ae852510fb130443e4b1f8dca161c15a8301259e562a447c6e5271a190434581f10b02562c79a82090dd116062fd85808dd324845098a1f13be25244d481630a7e2c7a1f7c64101b2093c2c1835508b61a2c72e83ef0caa18f431b827b0d96091a231d27701fa03d449443ef86ca10b47a08463145e249450786e9147212ec29f95e91e6a2d3443785ff08720f143ef83ef1441118e1a284c108c624845098891143e058c4474f41a1960dbc8544f35868a28bc44b8925146628e429f95e91e1f21bc733c82f0ae139768499087205a423c7a48fa30c36447482d442d93e627e4446891f13fa28242928169085a14fc25c95fe9cb300e41a74e4d913e16544504e158e021bfc526433793f2223448f88f513fa280c294853f09720cda6ffcc1d1bfe064c0c48fa09bff2edc6364ce98002161c20d93ff03dd330ea7b833898d71b840a1853d124d2b1e0b28ac7146e281c5158a1d1e1e295a619c30905f61ada5dbd52d28812ed62a186809697153417e811702bd2cde2a89494966b174c0308d2a965f05ec2e98d6c96571ae42a586b694e7058c0b48a7296530be41314b27801e1664570d5c118f12b7663c80b518292b66185807e95730bccaaa4a8397aa049460a4a6f8a76216c44c4a178162378a47ed51d11fa37fa508c9032a2223d447688f90ba616648584a0b80ba372a4ffc4c1169927ee48488ed1f8623e24f4c2130c09200e2a2949f0db91b0637e84290a56200c42d86c0913305a425d889893bb151c19c49d189b60e7a4e0c54701b126de2a48f6a9357384c7148e711cb24f6473345f583fe10bc2fa49a7801e26365468c6d031630ca4c1ca8109961c5a4bac3ed245925be70080af1e7125ae2e2850b076d257e66180b319d12546669823d047632924a5c6552779251e2cc944c8e17075c38592549287082418081e8907b12cc32f4809a62643ac4044769a61643ac98b45d787da4c4c0ee8769107a175a49fc0ad197d24ee2c88ab891fb06240c98e1491d33d9c11e8f3491a7064c73e48c790da1fbc24947358fd61cd2371c64b0dc5230e4618b2b05762cd2461c2c9058a0afc59348bf917e2cbc1608b36917f0b241628b28916315ac98248998862200a1f7c35908460fba449c3e7295d223e218887c9103))))) (q (q (q (ReplayFast.packedGroup 6 0xabc078811b066e26fc4cf8a5104de0bcc38081490eaa56cc5888980870310e419a82bd8cde1b52089c65b01f657e407986610c8200042c3868b06ce044c35d855b077e0b4c17c82af01e2034c26f833910d617b403f86e925c2058c63d8337145a267c6c582f300c605243a68755057a25741378381225626042d18b652b650e061378a2d133e018c17985870bda223c1c082331ab90af62c385ed05f20ad40f895792b1a260444782c116e20af46ae46e9800201fc2c385ed05f20ad41df83671252249c4988923122a14cc48886e91b160bd42ea890b2af2563410a890d125621ec160816900c20c541188d5c90d700044898a9f00f62c640f546e9924624c420f81f10002161c2f6807f12220bd42ea86df10de1c5441786e910f601840458d5d031235b2374c2190dd2439449541138cc20984089450981e6068c2c985a7159624aa15ec2310f3d06fe4c2893510d6080c0fd899922562582089c0fb0d5e196cafc80f30cc2190434581bf0226058c63d82bd0a121bec17b95e910e245843aa814d00b647b40f589fb25c20b7c15a81f110d63f0c4f09505129921ae4c4950512691426320800113e228b44df890912ba0ba415c82df04de0e048958a9f1302267c03f85a300c606ac6a84381945a058c58c8a511b321d340a6805b00c607ac4cf42bd822603ec32d80f30cc20004345838113e228b448482df056a563410782091632223c4c0899f00fe018c15e438198f61984320833705ee57a407888710eaa053402d8ac115e627ea089c65b01f657e407986610c8200043458ba1124e24c44718923122a0bac29e82df0dbe0ad48b08113121656341078209042a2c64486807f111e244443d8061057b06ac6c1411383e21bec175950502d22c04089887b043224aa0dfc6610cb6034c07d86af0c82000434581bf057a142429e886b0702190434582f72bd203d443889e10eaa3f0c0a6898900b647b40f5486b8d161904284853d037e034c32d866100020cdc1c0cba105d61b7c4378715124600049b68ae7000e005c485887b00f6109c10091ed03d6022c0308910857b190407d86af0cb603cc34581bf01a6137c5218931057a12e451c862f2ac24db41cc8480857b1abc4f880f505d21a2c15e8a430a7e05243a78797054e1d443f78641048b02dc24741bf837e290c49889f1145a282429f82e901ea0d6425d814909261fbc3a841bf870214240df89db048a247a284c92713ca091607a8336837f000425d81bf1742248c1758359118e1b7a0dfc4bb066e57a407a886d13c21fbcaa440fb8cb6198432085870d161adc35a82f901a6137c0df86c906ce09142af8509070221ac07d8a07148224bc51584bb06b2231caf4486b91c623fc1c0951111ea57a425d88c68abf04445d743818aba0e0207dc2450b0e1ad432d86610d6e0be406984df037e1b241b386410d16048c297850901f60e062af853d0a820e044fe40fb8cb6161c35b86b50cc20be406984df037e1b241b381230a1214bc1658165048a1bec320868b155a57a407d886a955b249c49187f3123d142636480f30b0610f453585090a0a0abca69832f059a2ab434489d1069a18fa556c43d0002169458c81e907b20f5403f834d2502485a122c5870d6a196c33080f30d6e0be406984df037e1b241b38641148624c452b8a2d0a7e058c37e8aad055e534c19782b7059a0b444c089bf121214bc3f98a09087a2e4c53a895d04de05cc1228a39069a11e4a4e89d08fe712ec1ac84230fe52ab637e86c9145a14240888a6b06722424504841f0a5e12ec1ac87f3a95a1e9a0dfc6610b0e1adc17c86b50c821a2c53981bf065e0abc0788111085a3d9c19b898112122cc452b442d9242287c19bcc7b05ee3da20dfc1bf0b8e160c2c3865b01e61adc35a866105f229cc06984df0c8200043458579152607a402b87f30e0e223c2a48339050e107ca08843b06a20cdc337847910ee2ab421689f4955b2a8c4d788ef134a39644b14aa3a14a3d0a19bc58306a2068c01089ff0a02174450f8337137d1406280898e93ff255c501897b28aa26e23f9c6610b0e1adc17c81bf0b8e07a432d80f30d6a034c26f8a750fe6068c300936d111e10dc21d8020911f46e498685d50ba629421c0ca2312460e0451647f3a6fa034c079866f17210e0625d8b4c866f25744c087f3114906fe32d80f301a6137c0df833726fa0e045c886888f5717dc5dd4501926a26144b087f311090e062c386b70cc20be435a850f055e0cbc280865b01e6034c26f8a750c820004a4e81a326da0e040f486e9004201e41438dd30f562444442805f13211eae3d5805d00c2248a3d5c87b114a3f0c7c946e9810210ec2228f93123e28247e1898a87032ab49e58bba866f1a2c32d85870d6e198417c86b514e606fc1c080d309be000419b86e9293a1eac44782af065e2eec3038439088e01ec8f6488f8a120ce455680748f57160caea863e8dd303cc2c386b70d6a29cc26f868908fa504c374832f177617dc2d2833913f225a450389a50a920b4447a80c70072189456346e989be03cc34482b50bf21ba219bc5830cb6034c26f833706aa11f42c183510d16196c2c386b70cc20be435a8a73037e0e0406984df0c82000430e949d27264db49cd8393002e21f419c85310a92142403d82af03d60adcafb885b0d8a241c4bf8a4f1146) (q (ReplayFast.packedGroup 6 0x7cc16085f50286436c438826f0eaa25049ef81a1002a222a2fac9890b8e3cfc2e889e1250e27aa0dfc6fb0b26058c14f81490ea61d343aa882f10e21b8457381bf12c22e4c2d3898b0bea2662573c5c7035617542e88971250e25ea563c9f1133e06ac4c04917922e29d432189f10356267a53ac9ed0356266a2d1c0fb01a6168c06c4a39947208e496c4a399eaa37e24fdcdfd11d208e46fe47fb937e190c4dd45a384fe098c1928587165251a2276c0fb066e13b42d180d301b209fc5948263064a0ca43fd85870d76121c0e189171fc2034c0008f3920aa06ec968845b0e6629d4678942f013a297248bc9810c8625f23fdc5870d6e121c26f955908b64152374c6430c8e2762357ca550c9627522d1c0fb0b0e0364069827f16521aec216903a89db03ec2c384ed25ce0364069899504fe2ca435b86bb13ca10b47ec8f8d035607644bb82bd207914261b284db15f113b607d858709da4e7c97380d901a6265413f8b2904c61aec4f283250652144428481c312ed14260d58fdd016a3ab227dc58309f6034a276c58309da034c39984fb89b2137407584df252228bc1a9923b136618f4b00895289db03ec973811309da26541ab8a4305ee31ec34584fb00c60174511889b03de10ec2e38339028615244388a3b0eaa04040a444fb94860bdc63d868b1aea35840ec949f028513b607d80010b0e4b9c06c80d300fe01e413f843b16522c0419c4337866e03621f7c4470bc90cde07d83ef1fce3e6c089868b25ce034c13f8b2904c60b8c19b80ff09d90cde069827f04c60c941718b2918f60cdc0a489f10e9e091c3cb89bf05720a9a1f7c3ef08b603ec05780b71ce910b61b284dd15f10fbe06c858707de1adc08980fb0d16034c13f84d904c6556417180b3085913b64f8898903b2075c401442d98f60cdc0a48a4314aa1d4425e87ef04890fbe07d856e871f08c411990da8227044c4928931124e14f407d80010b0e1a2c97380d901a6244413f84d905ea2ca435b8ba12ab224b432184bd2ab621b43f7848f016e3e6c7f381d9035641bc48682bda256179a089c0fb0b0e0af4089856f0d750af607d85870ade1ada089c9271262000434586af17420bac089892d0c86556c43687131196245406984612521044e49880010d5e2e84230845b124e03ec07995f9122a044c325891904c64b9c06983250652244414681c3121a06ac9b682bd1fba3c8411c8e28857b121c230838f25023fac2338e24822703643458931124e14f400086af17420bac36f886f105e21c4afc891501e612e437d80fb04c64b9c06983250652244426f84ed0386530c491890d0a1217540d5890b0b463c9a07dc0010d161904330865b01f6044c15e8927126214f437d83ef124a12e421686af17420bac36f8871158e13b62a486c90672248420f843b0a4a245c43d442d897224c429e85870d161aec49482d305f20abc28e844d01e213ec27687fa87df044c07d865b0c5e135caaf84d70c5e160c2a486c9050e0ce41a8938a857b044c07d865b01e6198432085890d160af406984df085a0fbc37485490d920ce419a89fb147245f4078833693f7034c26f80f30c5e2e44ab046e98c82198432d80f301f6044c15e830101a6137c21683ef0b0e1a2c35d845f05a60abc07883370dd110b618085870d16107c19c85490d760b4c1578913153e03c419b8a51086622921f7c6610cb603cc15e830102c603ec32085870d160fbc35d82d3055e2a7c07883371486292c52884b90a3a1c04aab43ef88c2116c32d82bd01a6137c63d8163022603ec320868b0d5e1524364833908720cd428a80f1066e10b452189f114a2149425c82e90e021c6a19ac3f707f207aa15ecc7b0226196c07d95f90c8200042c3868b057a0c9419782b70d960b7c16986bb01a6152426f8b0b050e0ce43648365083e10ec3d5807903de4e7c03a89fb13e226fc4848a3905d203d429480c726550af663d80fb0cb603cc330864100021a2c19a82bd0d5e0be415782b501e2046c0f88337133e2574179958d042a052452888a50ea601742198715011200c490a42bd866a196c07d8113070219042c180010b0e1aec2a4828706ca2b1c19c86c9087210ec1a8807903de4e7c2888f0b07de0af408985870d76152419c8439083e1b2432d828701e61984320868b01a6098415a820f272e04e44fd8a4313e229444c08a1f1472242425c87011b5127ee19b89fb13c603d447d49fb918e2d3425c8e5d13f9231e294852511ed0fbe63d8163128225744a98935128a253c4ab894905d212ec2929568866b196c07d8113070257e407986610c8200042c3868b118e0fbc02d807908762b9ca4e8671066a0ce44fd8b018a921aea573c6d501f52b1e26f80d293f731ec0b182f9055e0ad40788211066e051c4df899f14a226043aa826f05e61c04ad943818702562a463cc7b022603ec32d86610c82161c345835706ca136c14393eb0a921aec17c82af01e20cdc521899f05e605243a887ef092612e4374ca390c5e11f21f7c65b01f6044c1c0818318f6058cafc80f30c82160c00085870d1607bc37483bd19d21abcaf38573087616c401086892ac2231c37d82f72bd20fbc43891610eaa06fc9ef85d1113d231e2c18351143e282451c886b868a37fa374cc7b02c6044c32d80fb2bf2198432080010b0e1a2c1d986bb05f2) (ReplayFast.packedGroup 6 0x107c187892f146e241c5298a1d02c614fc29288370dfe20144de871311950c3e38c80d901a609fc507830f0a7e15a449688e3087210dc41b892b123e24542ca8800861f160c31b80d901a609fc2b6841f061e03c428a831b16022be258ec6fd137626bc48a89a50c3e561a580d5d902692be655188ee86374a44069430f8b0618dc000830f106e455c08c8057177a23aa187ca0f061e058c18d892d124a24549ba861f24111c6625e84b9146915a629f853b12450c3e37e8a0f0ad2201440587190e26218c187892d26ea2452187c149061e0ba45d886c4941f149c2958a0e95bf15cc2b685830002219428a811925ea11f2432c5730002161c23d8ae3079a0eea3cdc0fb0d661aac06c830501a609fc13186550dca1dbc14981130d16112c968939f26fa1e6c4328adf11c6241c0b1853f120a1bfc2b9856d083e123c3f5884126ea1e9c477852b173e2acc47b8a6b0882492c9904adf8b06000497a8a5d026a4e2c04e83d32bad219600084bd097624145028445087a575c09a479ba822107c3cd88650a7e03d417481490e9e1d4442d87ef091e12f425d8a53140a069c52e861d07264e2a432c165083e24b449786ff097a14bc277853b124610d421c8437087607bc490892b123e21ec02d8595006a4c1a3cdc165123627b44f7853f0dfe12f429784ee8edf03ec32080d928c2034a149c29301b11b9e1b889448d53187c0a045f5800207a40f5820b00f5168e1c695948527496414944fb83b23c5a149c0fb060a160c13180d30dce195419c84dd0e661364075836525220d4c91d863d0b66074c4ac8939129e25145788f2d0c4639f4adc83791ca9074e2c1863d06a6074c7968c1d13f1074e47e85830c7a0d4c0e989a511a62bc20e9c5830c7a54846ff8239135e26ec23584670b3643320a2c58306a618b44fc89af129e3074a259520822703ec06c80d3060a09fc13186e702260ce439984fa822703ec06c830501a609fc1318655147e1b943208113028a074c276838f05260682276cf83034a254c118cf171832063c79141d3924e0c1413186410caa28fc0a2899505e6107c37f8163000208c415a81a1056e254c13b81d10f4a491c38a884d071e168c51e81d315a213b4ae889fc8b47540c9d8889b13fa003456f438f8b0616cc22192b084632654118829312a60e3c27685fd256113b619081d703b65422190c321031e064c6a7438f8002026403c433783ae076c7e043219ab206246b44293932a249c0008215041e069444d807912ee492c02e8a1300aa00dc64e4231865e2654a08824f124e160c00082310306563410a81a5113601e42d6805d06d22f7c3b78be684632654a0889270b0600044a981d30bfa4e4c21c843f13fa288c03f8351176e018c5f641d392a628fc2c18a3d0b5e165c63f81d91875051620f824f000207340f5894303d2082c106805b2ba201ec4a981f1113628f44fe83df04ee01b4263800d24421e2a089c0fb01b20c14069827f04c61b941108995022605140dfc1bf03a608c46b041d383ae076c7cb41bf86423e0a0a2c001066d044e07d80d9060a034c13f82630dca08844ca8655147e249c2c1868b02260a4c4f2814501e203d447f8af3148220dc97a81be828b3e0c17981451366091c16b824b056e0b6447f861d0552290435481a6828b0bcc37f816304e60ae415487990f2a1d543cf81d302890a4e51f85830d5a57545208639037f26cc310944b1e51044e49380fb01b20c14069827f04c61b94110899505e6195451f868b0526279435686b32baa290451d89b30a420b143108539037e09cc0894293800e107c51f86ff124e058c14882e9053e0a4c0d58977281e26cc139838f056a07c405087a511361c5456f438f936628fc2c1800105ba0b6c52086390232188465e8dec844308840f44337812e01e2190cfe31ae908c60ec8d948443028400081eb0412574401041d183ea080c4ca8b7f1479044e37e81630d8a2164432874d248e052c0f8805b03a2044a0dfc0f101ee0abc16888fe82270ad4ad3899481f7088408981bf14860bdc2768c7b01f6161c34592e701b2034c4ca827f16521adc4f2829f035605244bb8755225621c451e85d10dc108860df833709da03ec7c18257139a034c13f8b2913ca08c411089b2846309fc1908262837f0cdc276811318f603ec2c3868b037e036497380d304fe2ca413186b70d760b8c1928329085a168c2fa95f903862be458082311312261415c879b01e203d409b88ec846308c44d18963057602cc3cd42319f0608c41108966846308c437d8163058207cc1c7879f03ba5312580cf1f090e3c8257ccc7b13e226044df82c10f3603c407a8137121117d6069842d18f6245c2fa82470ff60ae43cd80f1026d2b9e4cf8643133517d648b8001023217d407a89090c86241248bc9f10c8627b22faceb1090e3ad22d1c0fb01b2034c13f826306520c94171858716521adc97381bf066e044c0b1868b25a2116c39995590bea1bfc32189f1133e168c31a87fb038604dc15c8273130224240f980f50f131e243cf45f581f6116c06c80d304fe161c59486b70e6655641318325037e044c4f692d1026e241407a8eb8837f13b419b811318f603ec2c3868b25ce0364069827f1652098c35b82e3064a0ca40e18917051a2b1c2fa95f9037e268a2facac702c608bc0df898912ce))) (q (ReplayFast.packedGroup 6 0x4614324c0371ffa149668984871a0513be2c3843b177217a2244c5730d0e098c2c185870912165c2ca84ef0c8e14948e681a304122acc2f489a515c6526c55145258b0e10dc21e85e903ce2b3c1048933230a21fc4a480371a2513be49e8f61138912262b986871c2a098c2e3841f0b06161c277888902d24fa4416882f0e2619242f48435086e0d444e389c5091209cc13b89a1127a2acc0d14489897a19b4335861d08f2272c2928345100e122483d4649897a079cad38acf0412259449e827715fe19b430e8249134205cc7b184871e9d13be25e826d0c8e373c7e290110cd6075c424882f27d217cc44281f103cd095670a80d70b8e273451f8a3d04da09544a981a50346083c00d801503e208244bb8ab313fa226c4ca89b30b2a05a49f482ed058244f212ac26d147a171c20f85870b2e080c2f982550bd2265421b843b02f627f444d8259801a251a12ac82b10b620d407d93c70616079c567820b12ee226c12a89e505ca1f8a12ac0fb0d161ab40848a41101a23fa0e8c5730d0e03ec18582630ada52ec2e39411083e016c1ff8aad03460ad415b8ab9039a4f9c0378af904b2273451f8953147a226c13681d10b2e2e340b4825484b3385420f8b0109de275452688a104d2080c0b48b7f0c92096412ad13f2ade0954789425982d2080c13480010b0e1664502843d0776399c3d282e504aa09647c193191f1d2dfe5bf8b911f3602cc7544b9182d2080c134818b031e3cf457e87c584a62b4a277c41f0f8a13bc4e48b91144d1f1613b8889113e191c2cb820317923f148db906489df107c277843d0f8a27145c88a028f8b08041ac806c89df00042c383bb09de271c5c88a1889df05a429d84bd0ada107c3458b4d17261aac28a844b09de191c4e987c513ad13be25e84ef091e14ac3f58a4f10822bfa5c9c9cf148a2e463238b8d8b2e2dfe7e28f7316e30624ab74b019c2a107c345893d12b225344ab887f097a191c29d8169160210f44a487c512b62d343558954969b403428f9262960325148e6835921652be60a780fa95bf001cab74ab987fe00042c3807d088e17a2556c3ff0002078c04c807c941f28f444d8a4127d223fc415885b034d21ee2fb85830b5e16b41cd81a0900b000410481a12b32079a400c20903d11f16295870126121b1a340c6811222018443d476f887a0eea340c06300be22122b4c7c5115d0c6e079831a89cf111c079829323fe065218dc5a703290c460c58d5c861f00042c38919122205ec1878445086e10f443d8923077653ea187c92b1f06160c48f85b10b320cdc6b44293888e110c010422186b25202091c5870dd60ad42fd80a10bd210dc0104113800201e421d807e81f71dbc14994110ae6107c08980fb0b06161c34580d901a60c1413f82630dca1954091845f04421ae41878edb0dfa18e41888929148e26d40b1853f097a4dd4425880b0a4e11f451843118ae6107c290831109ce12f425c831a89cf058c29085330dfa2014aab871306364dd423e89ae863711f451a4311925a245425e82c526ea188490442218b0e0004a058305083e160c34586ad02421a0418d8439086e10ec0f78e150b5a1c6402d807912863eec0f4822100aa0cbc36a81390c3a139c29985690622248448f887b121a242c3cdc037001a4d4a2b4c5230a3e23da188c163100a471c389831105d219a44f644e79252279c50a89791b52240218dc681000204842c3940b083e17d403f831b088e110c895805509ce24a45128a01113a28544bc835900be00dc64c44e7800201fc2b484e7125a248448f892310f61bfc28f81690fe5139e38c84e70dfe27b47bb810317190c6e2b480010242161ca05841f063611143cd84bd148e24b44f6899b1452286c52681030756174c776479b9c2a000403f81210f3624a45128a45113a265c6c585d300be50123cdc00100fe139c4908923125621ec48883ab0e37174c0308db886373854000807f0ad2048438c879b0636139c490891f124624ac488851f0756174c5e287f289cf058c27389e1141a040c174851f0e35139e0b184e71312263c08180408f37000403f8a47125a266c2738a288d03161c000940b083e10d421e843f0882492c2fa86810e3312f425d8a048d033854000807f0ad2048438c8a47125a1a045144719800201fc2b4812106361c6448f8923125621ec488859506b201846d547198d02278444a8991144e27dc081805d0b2a350a340c4e713122214081805f26fd139e0b182f300c6471c9bf84eb09ce36ca18dc929144a2804522831b132d0d3e50888e6861f15cc20f85830b0e1ae45248a531db614cc37f84bd0c720c3c21a843d087e17d4400430f925e058c50e851f2aae11f451b412381f6036418280d304fe098c32a86e50ede0a4c2b6841f022600042c3868b0d561acc3cd8adf0e321a041878123023214541dd92ff087210dc21d81c51c2a0d3c49789ef143a36a44bf434faace14fc4928921123e21ec01a834e8d031c642b9856d083e29ac21a843f088217d42b48e1510022ab40b18ab90d0228d45078a28955b249443d852702d22ab2340c16315721a045198a0f144d2ae64fc898b13ee22342938ab88d03058c2ca868113262644507c5270fe51a060b182f30d02288444a852700ba471a400c92f14a6281c5158a4f133a0c6e2ca8680861f1c6406c80d304fe) (q (ReplayFast.packedGroup 6 0x17a421b85ad06a22f2423c80210496309c0e984bd12a5309e2c185ad0496074c49c91cd2b12253a415c06d172206dc07d830b0ada52ec507832d06661b1c41581c312d920ae419873110521f6407985c7083e161c21a843d249617a48bd805b10562f24613895290570cb419982010112022c018800d038225a2363c82b10b620cc3988b9101f60c2c2b694bb141e039c0db80f3065a107c2c3868b03fa1b1c21a843d249617a48bd805b0112022c0188033000e06940a7813911ce003447a4c7b93fa00344a94c27929a04544a24baf82121ae2363c1b30002015436a8a1d0592203436388f70a42508450a406d972203ec2b694bb0b8e01b42b88a3c80db2e4407d830b0ada52ec50781b7065a0ccc2e38baf00da070c4bd896d27d210f42ca896880db171c20f81fd26e603cc20f8587143210d421e924b0bd2289c501917b06b2016c036895717930a245e2c01f03492ebe5c881b701f60c2c2b694bb141e039c19683330b8e107c000868b07822f140d981fd006e2ebc02a88610e2a02242b88ce119b2016c0eb81e713312f162b88bbb865a0ccc0e1897a975f0f0400081b3006e015436a857119c2334452781b90a561b1a5c8c1b701f60c2c2b694bb141e039c19683330d162e440e18882972303cc450889f065a171c20f8b910daa228a5c8c2c926e620ac42d86c30c42092c4434a0f888e2e42073c1b7065a03eca08800101ce10e421f844327ce446c02a807d278e4b44142852512ee284c51189950d8300dc0308c9c8a4b14944b4897112c254540308dac8a4b160c2c38ffd0a4a27d41ac8a0c850b226c4418895111a07461ac8ffc81cf18740db80f304ca0cb4199856d01f652ec2e3841f0386039c44d889f1142220c25e81ff0332165c43f827d177506669a0866c81cf06dc14286ab08be03ec0cc80f30c3a15cc2c180e70b5e16b414183912935039e0db856d01f652ec18581d10b8e0cb419981c30d8205a422f80f31c2a09940738a0f097a2ebc5e289d313d625ec4dc864705720b940fe9186978b1b0413280f3141e12f45e286470cd2399c4244bc5927a2eee14480d6941f38544ea8a4d13da283c4dd4baf9726274c4f5897b1372087432381731e79039e1968333038609f413f824101ce255c4bd89b911b605cc0048c2681cf09fc13e832d0666070c07982650b8e08145d78b93137627b44be82b902e6039a5c9c4bd0b2e2e4c3364baf848203cc199841f0b0e25644aa88af097a14cc5d783a727ca10d402d9476975f05a40798e150b8e107c2c38bae81cf09f413f824102d2161c0798e1504ca171c20f80e712b2255445784bd0a66309c5d7c673001617a44a6894522f610f402d8b4d1291039e5d788dd097e0024a9480e6975f12f42cb956317274cfc9f446c182d203cc70a841f147e28f44f28977040a0aec36089b3141e273413e827f12a6090446a859702e600246124a0f840a05a47338acc8d8303cc51f826504f60a0c4e6895305ca165c89f4285836e03cc2c1863903a309ec14280d6836f15b407d94bb0b8e0c2c345826303a217dc5c886490c3a06dc9e380d700b60ffc55682b510f61b2c36085932822107c2c1843d0b6206840038a0f026a0b5c168803114de55bc0438a3d144e280c39487d9022929be44d8889112a222c446888706b2087481d4a0f941e29bc44f887911462254446870102ca14bc0d3853b09764c22537d56f1206293c5138a030a5e069c37e8a6e968b21e457488a2836f15b407d94bb03a20c2c2fb85830b0e06dc21a843d0bd216c4104814f03cd06de2b680fb2976074418585f7172200040db8947056a29e616d80530389251e103820f0cfa10dca9f41b78ada03eca5d81d10c920c2c2fb8b91230a06dc08595f514f11b06360844890b3271c50c89df128e26a23f2c97b12f225b44b987010a3e1f920dbc56d01f652ec0e886490c3a0c2c5c681b68f2b17dc2c185af0b5a082421b867c8c9317dc2b985830b0e1a1494b85af10f610dc10485e8836f000402b85f725a203c407d8b910b26171ca08841f0d16283c5bf81b7063223dc43c864911d50c6657481a7170e218490d889e836f03c42fb85930b8e15cc34581f106260c6415a82ad10f60b845a286850c6621dc362885910c2218c3ca882f0e920aa45c99581170e06dc4414b9392064fa443c4b918b0e10ec277806f0bd12e3600081990d56047a5bfc8a3143a19244bf4525806e14925a2c9ef13be23cc5988966960326f44d48963166223ba522c9c9144e27844d689478e0223fe1728b3c83a303ec18582630ae6035c0e8844708860654244c02101dd09564fe871913ee27cc47a89690a762d120e8c0fb0616098c0e880d7278e4b4407885730d0e15b4a5d9411083e1a2c70a825509de12244e98a4d113e09b432384bd02d223fc97981e7159e289c104897b0a76255c4a38a03087a28645b78b45148a042c4814947897a0d64006859b290123fe2b98687149a161c2f48999086e280c47f895702f6166c7e248ff886a286421b858306a229342b9856d03464e5c1078ab300ea526c4bd89b9146600dc3118cd2891313bc2b9868704c6171c2c3848913aa228447f85e9133610d421b87e3140a09644ac820f03450966102817b04d2096247fc8a125e6079c567820912b21f8c21e8a051eee00842cc800d18e11f8e4be88a11436) (ReplayFast.packedGroup 6 0x69e857837118f904a6036865f01e606dc372864101f60c2ca0885730b06000434581290306069c1be8fbb038a00c40298445087616c4508868902ca18742428a41149e28745158a070e0221f4431437d8d1603ec03686e5036e197c09481a70306160c000805706fa10dc21d85b10f3621845c388998f822242430c1830042217e66c8cd103122f5a3cdc1830042000402b887911d623dc3cd88f486fb1a2c07d806d0dca06dc32f8129034e000402b94110b0e0eec1be84451cb2217c43c88eb11f2241c7fe8037059234041f38dec90bf161c00083bb1cb2015c3e08d430b0e00041dd8e590f82015c345885f166202cc678485f8b0e00041dd8e5900ae1a2c441897119d21acc68083ab12f11f065c3803911050df634580fb00da1b940db865f0252069c0008057030603cca0885730b0611242d8880d184e1a24165852f0c3a1b1442f88610f8220bc2428b91000e025c9e380f125a220b403a8b8f06fa286444c896c86fb2cc4a8a837c913300e48b989f2890b15cc57480f1278e035c12cc09701dd069e0c180f3282215cc20f8583000210d421e84410b620084344861d04b247140288285184e203437e852f034e218442d8715090a00cc04680ef17ed12164bb889912e109660c185830b620c2c0008fbb038a01f45088031278e03c45748b45149e28ac50389d7133a174c12c4129800204a4359806d0cbe03cc0db86e50c8203ec18594110ae61a2c2428435087a11045dd807d278e035c07882ad0e920144451c20f09111d26a0881c5184e0a140b2880d0dfa14bc3a4897712e225a4431c53b0fe520360e28b7f14551d2601995810e92218c406448588be03cca08841f0002422c02b8eb51146224450c8a13143a23dc50a94070e022e1c2998ffd1a061214ab348a381e6000402b8eb50b0e502c22f941111463b6c0f7805b00ee3bb4475890703fa00dc16493be9ddb2e1c776897b12fe081416593be9ddb07f41638d0f19c233649df81d913393b6e079800100ae3ad42c3940b0892006c4a688e712aa0eac5c38d0080374f2400d80d69d6b5044222843b0e8e1b1c06b80152485228e4518879113a220c01c8d01166239762798d02825301b432f81b70dca03ec18594110002161c34586b90252111421b843d2bce014c72c8ce910fe20046d44ce9838a33a447588f91ffa00dc63d4ce9838a2e1c6748d4392fe350c5154ce9838a33a402d81eb278e03c4598897100c2258272cc00100a607144488a0d11ee501c5c38d439ffa31ee68083e51a1d04a62c386b9036e01b4372941101f600043458129086a10ec02981c518f6016c03b8d43158a22444ef88f7131e501c5c381ab19c12b160008053038a36a472c88eb158a241c01b8dec9cb307145c38ce912fe27bc5e38bbc99d307145c3887d059637b44b38bc719d137b60fe93be9b530714442888b10f2220c0d5916e9a8703ec094941100da1b942c386b9029e31ea674c97b11d62e1c9a44cbd9106002c4594c7ba78e14440f7412980da197c07981b70c8204a422080d714de255c4a98949129a251447387010a7621f40b287f294df08548974747a822026404b8093034207143634129a82203ec185806d0dca2eec000807d278e03c407d800128220c2c03686e5036e2eec03e93c725a2197c0798573083e1a2c5c88007004229bc15a81a3056e164c337824b08fa0b8463d81c5006204a43a287470f821c5464c889b112a223425d80689933023410281f7133104a609495811f7931ee43c88f9120623b403085d32add29be01080f3282215cc00081f1033a083c559868900a229bc30e8169148a2dfc37e8c2715d214bc0d3803310b625dc44cc9690a762262613c8eb2a223ff25ddc1e903d63eec104928b0d8d2e46036865f01e615cc07780d696ff29044bf81d1140d06de03686e501f60c2c2b980e70d8253840db865f01ae139c07741b78dca195406481b6905b160c2c3896913ea23d45988a068d830004223843900fa10fc2c1844306a2161ca08941f0426085c2fe828505261b1c415896913ea27dc360898a90570034af848078b3631f2363c953126625340e88944836f111c221801f03420e3c30040e7841a07a2036c0fb061650442b68001297606dc19680f3141e01b421c843f088617dc9f3911b179201f402a8293278e0a149688525147e284c4fe895312ee31ec2cd803717a901b607d830b0ada52ec50780e7036e03cc19994110ae6160c2c3806d0d8e016c9e381e725a217a421a84370b5a0d445e484790042256412581d28d8f06dc079806d065a0ccc36381c312f91b1e0db80f300da29345c880fb061615b4a5d8a0f0b8e130c50d86c7087a492c9f48a05179243948e644c3806e2b52036cb9102d206dc0798e1501f60c2c2b694bb141e0cb4199841f000201b4419882f0e6220ac1e0882d00b60ffc61384c3097a4b4422f86ab0386015409c887d100d130e0db8b9100da20cc398882b105a016c613856d01f652ec1ff83c1105e03cc70a830b141e039c1968333282215cc20f800109862dfc0188055234a06cc5dd4b7f878205a40e086d516fe14ac403c8070a7625c451380372349309e1968333147a46940188037038225da261c4bd098611f4517482d90560f04036882d0e2603ec185856d2976283c07381b701e60ccca0885730b06161c9e381e725a2)))) (q (q (ReplayFast.packedGroup 6 0x22bc8e18bf704ee3fd427d878a808303ec0a78040998f10d45c3c673074d2e06958808108763e4c514894d100f003c403478f801e54ec50282558b2e4d0a0e8c8d5118a07444594041824a03ec24282df0b0e0004085940b02124b4407881b700da006c32a86e50c820c2ca088573083e160c0f580c903de538415a825504222c443c7820f08924ac41d0835508fa160c1aa85870d16187496281c5006201044668895170e2532020d2b11c2a2cd466388a11122226c44f889d110e21d4265853b0b2e2e040204cc7970e235446e88db116e09dc2e98b92970f09d40048c990e5a1c4c39c8b1501ca12fc51f4b3592b221fc457894912aa132c5c3425983d623f443f8957126a2cd44a64255824a03ec24282df061601b4a7082b525a2006c32a85730b06095404f918507a61b54123949a84ab049407d8129a42a1212086c00102190496036801b0caa093c0db86e5282203ec2c180010b0e1a2c092812904aa492c1c785ad073609f44a18437072246b41dd807d28fa4f1c3a48e5904b21f04148880d19b205bc67047498002337a12ac129038a09540948125003606dc03680fb2822331c21a843d0192007c0d286c717ee544c3a48c1381662ef4609951512d11d26036812502521904000868b01e21d2466fc6ab0d5a047a663c6550dca0c2c20f858300021a2c1a884370726097c66381e900fa4f1c156811f0d560962663c0c9034a07c4197821b03d6016c0a79151175e286c448894911922f1e00493e4975f06943e08b7e972323ac4b180c111652dfe663885f178e2502451c58700020eec72c87c119d2217c43f4255824a01b400d86550dca03eca08857300021a2c12a8437087a0e8412f80c90482250c0d1807d065e083c9e380f125a2228c92686d5158b2a8c58048a38b062acca4d47c191321f04475480d9b6e368c1e38c9c84b3161c00083bb1cb233a46d4425582520494036801b0caa06dc372864101f6160c345825525a24e7c22f93c701921aac359805b003e069412c861d0c7253741ed8ac51436252447b89f3143a09dc2638b1684b315cc9bc4255824a01b400d865501f650442b9825508f2092c064801f034a074c43f8945127222bc0058af084ab01b400d86550ae6160ca4d806d003619542b9827b048e160c365922a82530494036801b0caa06dc37280fb061650442b980010d1601440298fbb086a10f492583d32222097c9e380c925a2007c0d2834f0252503c2c1949a82530694078803122ae47ac23c81d312b2256c49c862115d10496036801b0caa06dc372864101f60c2ca0885730b060004222844108760d442d681290d56095431c812500ae024c04e8fbb278e06941a792d108f2074c4ac89451272253c31d8948824b160c036801b0caa04a435580fb0c8206dc12a8639088211142d68351087615cc0e29379024909562c38001088210ec1dd8583282211141a885ad1c2a15b420f827b16c220340e280c9184e52e40b2852f034a1b1c12c85150896095445189fd140a27dc25e9466914702cca9042558b060d44a08841f04aa469c6ff4259829e2acc0514129836e160c036801b0caa11142d6844106a210ec07d80010b0e117c09486b92116015caea8125a82215cc2c1863908f20324092824104fa52e2092c1a5024904a622f81b70b0601b400d8655088a16b42208351087603ec18594110ae60004356811f278e53840498099012e0ad40d186cb05ba0b6423c812583a61b1a00dc06d01f615cc000865f01e604a435586ad0036047c9e380d704b203ec185800102521aac356801b023e035c9e3845f00da197cafc80f3036e1b942b9868b024a2dfc7dd82dd00fa0ad421b88a296ff161c000940b167a2cc421a88f9112a289c4f089c9144a26b40b281fd0e0203f447f4b3d92f6259447589671106258c4bc8701040a0b940b280fd16792cc60008051023e2ef444c8d011cba1c6e5e389e6824b03ec185800102521aac356801b023e035c9e385872816117c036865f2bf203cc0db86e5282215cc20f83df00fa07a47dd8209065e4a2c59880ef00420e6c21e83930d12187438d8ffd024a2dfc44ccb91006622625c8c879006e23da5bfccdf07ca338a092cbbd0fca2dfc0928b5f11ed2dfe68083e5016234123f2ce01037632ca022c0450f191c6e4bb88eb231a05943f2401b8b0e000409486ab281601b432f95f90d5a03cc0db86e501f60c2ca08868b05be0ad40f88b7f03d64f1c0f780f11f662e44380801b04222cc45228d8b16222ebc5dd816910b22dbc1d5871b132a12e44c94bbb911208744454baf9366221c4d489af09722e1e0b48b6e80371a2c0db81290d5a01b432f95f901e603ec18582df056a07c42c380010d56502ca0886e516fe07bc9e380f108be07ac7d98b87042a2914598801b175e26cca7189af089a429a522c89502d229125d7c58306a607ac6c58bbb043a273444489c5130e2ebc4e54bbb8b060d4c44589e51312276c4f18baf80c20d646ce4b9183de289c4e989eb137208746c54b8781e60c2c16f82b50436027c09d4b7f81f604a40a78af2966318bc36a486b8b060d54448888d10d6225a3cdc37103123ea2094c06d0dca03ec1858129090a4f1c3cd8b31012604d2598c0011422015409a4a11800210d4483c07d10c707a419781368f3703ec9c384858b0e042c5d7437d8b32) (q (ReplayFast.packedGroup 6 0xc940af4c3d911e26044bb897b12e225a44b0853d040a54540309124913322640db8bc5911e343a44cc1c50b0616c401086c7199e2f540c48cd6824b03ec00d806d0fc603cc2b981250cc21a1c3428bc5038a30dc3e08d0f282207143e088991ffa198453b8d1319b233846788257187929de000858703d6308402d83bb1a020f9444a9307144d2266330898112ee25ec4b2864b1a2e29dc2e78c2112e11f0644c87c112d932263f28ca8986f161c44081390d960b4435b4bc58ada160c000805500a60b6c44081c30652083c103815f0b6210dc03e4125803603ec0008125038a014c16d8a7f826e22062c3810b02121aea092c06d01f60c0c00d87e30ada1624000858714fe0eec092807d029e07a419791510d6e1aec36a862f22f9049653f844901f6006c03687e303d6223c092839b21ad049607d83030ada057c968801b00da1f8c0f5888f01e6032413186410ae6107c2c3868b2792086c15a82ad056e1adcafc82df0d961a2423e8ee11e822f148e2812515e209bca9a95b505ea220444b8a33062a2882092c9b3137214f40924bc5a1f624e253fc0fb0606006c03687e3282215b453f81ef28f6057a53fc0fb00da03cc18180c9086e007c2c1858704c6006c0a78a11293a16c40d0832f26bd284621b801f034a20045fb8c7c8fc703cca088573027a160c2c385c70bce17941ff81cd060e0f7c21a84370876079c56782090b6200843438661019220045fb8c7d17ee160c1a887e3176e280a400c4370876008466388ae8fc7000402a85830b0e166444689f512d23ff48a684c280db006ca08856d01f6160c2c3865b00da1dbc33b88010bce17941ff83f7060e10d421b843b03ce2b3c97683510b5a08249688021139a473427d87e3147d2736000805520223dcc6418d0d2182373c53f90909003006c07d865b00da1dbc33b868b100227345e2888f060e3eec0db92b1142210f486c800100aa3de47e48d13202a062c61b4c359452165c5134a1181f6006c32d806d0ede19dc40089cd0d162f1444781b725620c1c7dd81eb0002112401088571422014461a8c43239a13ec52a85cf1499310e7e290111ee6320c6868189186f06ec3b44c358002014447c889513ee28a45138971006616546864bc58cb61dbc33b8801139a50441ef8435086e2f14610c07703d52f162c185ad06a219dc32d8bc51f8a3e9c7d7836f183f28245018c138ba2262a5e2c58306a219dc32d8c13178a3d347ab8f2b06de07644c54c138b0616b433b865b20ca40440ec899f132a266c4cc8987131614f41368253265a2b425e2c5830b5a0d44000818b239a0a240d1820f00aa29dc7fe8451212929de4c0897b0ba225824e6d4110b063dfc85b8fcf139a1abc1ef8435086e0d442d6909721ba0dbc228818b06b649040ba49cd9f9e3dfc18381eb1f7606dc02d92b121ba062c43f8957239a24cc21e84c312911abe000807d0d5d1dbe18192e48d5f504400085871bb2406485b8fcf03ae26544c8835907ce262c3b790c68cef19dc3578a3e920f08e4a71489b947e28a44dd8f771472362a400c43b0e32223c400828914dd20062c38001088210ec1dd84450b060d442d6865b28221b6c3748097013a19cc396d0dd217e4184807908f2162372c68585bf07ce185488a46db8b0616b432d872c80db006c32d941101f6160c2c3806d088a110421d85ad06a2179436d82410e32223c374872d92ba25644a991cd0c86437238cc30724fd1ba67fa920b1edd01b600d865b01f601b436dc20301ad19de3748a430c8a2732101c303297906de1838800824b4d6c36d406d80361a2c1208125086e19dc036895d10fe255c4a9894d0a7a190c2e78f0f0db501b600d8241024a10dc33b92b10cb606dc5288a3d113e236c3218201001201b4616818b188506de00d8241024a10dc33b85870bca0da4958865b0406165c396806d11c206dc38c88cc80db0024036472d914a226c7c986430e33173c86e46778b0e17949588a55149a228446e8959145200242e7878a824b090400d8041024a19ce27d8a4d0b32281227dc5970b36280a092c01b048201045fb92b10cb6320c09281b791aa238432188dc824b309461d8185189a006c32d8c831606107c07d806d149a28fc45089d50606098c38c867703ae2b9a036cc83003601b44528643113501b66268c3b19062c0c20f80fb00da28f44e6830304c619dc9f281d7132901b6a088c71003615b420f80fb0dd2121c18193e518f2016c968815e80834ac432d895d12b221fc4a988af239a2514321800b1905006e07d8001061601b432086e5036e006c32a812500824f1c06494e10ce613ec1ef872d120d260e13c89828f1f2fdc3c5878f07ca30d4638818b183d1e3e63a8c21186d1e2e6148c89187d1cb61ef82412562504420f8583088a1104049809900de0d4409c8a7705ae27fc3a381d104061e3c1ef8c132a2519ce2c189430ce6111410a91be8ce7160c000807d086e16b45e244fb8f16016c20f8001256209045c0886300fa13ec4ac887f12ae19cc10293e489f7016ca08841f0b06000403e8435086e0d4482f87191142227c4468e4d040630749a1805b083e000403e843720be1c6444688851c9a13ec61d471984ea080404593e50e5a28fc39c871901c91e2e2c188d511ba236c46684bd086e10ec03b85ad003e21d445b81a5040a) (ReplayFast.packedGroup 6 0x6c07d868b03a21aa42ee92868d53155c19c886909aa0cb436a84b70666070c07982651546258c4dd88ef127226f44d789b9058e165c3544869865a1b542ab8339096e0ccc0e180f30b06008c2d986070db61c0c3578bf715e11c0e038941a8db703cc13289591272239c4ad91cd10d1074600d80fb0a4a155c19c80d704f60f641968333038603cc1938583000218e431e87490d5a13540af802329c201c402881d10d8f1f045bf452581ae09ec1ec832d0666070c0798265064e006c07d85830002161c1b3852525ba1c0c30e86390c7a214419c815f15161354a7080230b66181c4ff86db0d561be41df85c70bd20f540378055175e0a143638a1b1726284a36dc33301e6160c2d9860706ce0c9c2c393bb03d2223c37486da90a3161c2a685590d751c0e07d832d0a4a4b7406b827b07b20ccc0e180f304ca006c2c185870d161b544318b2b278e0ce4a7084b70e06214430385930b66135455188c3937623bc4de88c3135e1aa629486a8828303cc13288fb146e28d42978621028121462c385e900de007455186ae8d834d54a8788d08d5f0004028896311de24e4443803310bd149606b825f0a49169e4d68985127226e42e98ff48a4b006c07d80f301ae054c19c944901e209ec1ec832d0666070c19385830002161c345814f03ce149437c8b8d0bd218e430385b3073a0e54054921707aa1f040368b008a4b006c07d80f301ae054c19c92d104f60f6419683330b06161c43185ed0daa180c31e92b1111e135467180231fea1b6a23ccc4321b90f6613e80d683a303cc193858322e20f741ec85770df24abc545863c80db254466991991999006e07d8001003601b421c843f088e110c23c81d1064e0cb4079886322361b5402a8c370f821494ac680d68a4b007ca08838f0d8e2fdc9a941d180da111c2218479003e180421f80010872006ca0880fb034207442d3912b00aa30dc29245a780da1804223844308f2007c0d0843f0b0e000421c801b282203ec35b86b505fa157c53980530a4b1f0442f86c683a301b43008447088611e400f81a1087e160c1a88587000210e41dd801b0ae615b42c481d10d6e1ad4156848122f907462238443003e10fc2c1835108725044000912b0daa4aac02a82b705be074436387c1184e09d482f885127162bc44d7447980da180421f858308860d442238439003650442b9856d01f600045c385a70d5e44ac36a8055064a0b7c14287c10d8217dc0f4807d0192057c33092d10d0a11e4292867713fa284c517834519f51b0621f8001088e015422184392822065458582930d8e196c3b786771a1a2f640c98cd48d5f169c5c3806d0c02110c223843f0872006ca0880fb0002161c35b86b5024a0bf415694130abe29cc33c80530f820324585895f0cc219dca718cf519aa08ec68c45a7970e01b43008587000210fc21c83bb088e006c2b680fb0b12169c35b86b5024a0ab433c917d032a0a4c5aa45a7970e01b43008447087e006c07d800122561b2c2d38055186d180610686c08b4f10fc223911b0f82000402a858708720eec2f79411056a0c0c18386610bda01f4a3e860119d2060c2d386770d5e336c67f85d7194133a62b9829301dd2e1e0368443088e10fc21c801b282203ec0008333065a03cc13f82890386196c33b838f00aa1b1c43186d5186e1f0466a8cdb03163432431c32d064e161c35b86b5022e0aba3a3c27b01ad04962c386b705fa218a036c01b282215cc2b680fb0b0601b407987e3024a1114220843b0e320d4444787472bf22e1c2d88a6f042a068404b809d063a4b444408f0b29aa309c0e88b571d0107460e888cc99c748147b24b878e8e006c07d806d0fc6049438c843b111e111407994110ae61a1c34486610d960c0c06482b52972084404f821504361b1a3a3c01b01f601b43f181250e3210ec447844501e6160c2c386b70d6a2d2c3a38097030609662d8821b9fea1e2c78a818f1edd049607d801b00da1f8c07985730002161c09285930d0e198418180c90436096435b86b510c6157c539843700a61f04a5c8861034a2e1c4574259843603ec00d857300da03cc09285930d121a1c330830301921f8ca0895610d960ad4671814f28f607ac0f7825899c7006c2b680fb0b1200042c3815f25ba1aecae6917c9133220457942598b060d542b680010892223c03e83a102be0904440820f00a21f04687421b81f6006c2b9806d01e604942c986890d0e198418180c90fc650442c18001086a10f4a5c81a510c657e4ab086cb06a60ad410d8207162201f41a7825916ae231443a88af001a2eda10dc58306a6164c0d2800113fe086c0f5814f285e2bcc3638c2711fa16645ab88c490c700042c386b70d6a045c5a592dd00fa0cbc0f44125824a10f421a83c101f6006c03687e301e650442c1800111320f3c4318051036630f466f8fbb0b62223c03e8cc699bf161c542820f0d6e0b7415a4cc79b9642fc80790b107ce0cdc93e4c3d864a51fa431c435003615b407d80011102218c03e837e90c703ec00d888100da1f8c18388629133049421e843501f6006c03687e301e650442b98583038a0a1444c8c3d036e16c401086c70d0e1a243308c37184e03240198bf7130225ec4b885cf18fd30f607d9411003601b43f18125086a10f444c81c5050a15b4000807d187a00cc61388810272))) (q (q (ReplayFast.packedGroup 6 0x136c26a8af915d6035c1ab91550b460e143c88263034a19043728c2108320ea43c4878d06460aec0d582e7054e0aa42768a470f3214cca52432393ca278c19189e6854f0aec17382a68f1b26544cb8993064714cc28e849309fa1fe43f642a784f21bfc0b381f1096e0c8c3d0924723a21e5c42680e3054e19a430e823d15661fa23c4c8dd116e230445785eb0dfe0b9c15d82770f1a1e22682c1691a09342e07d81090216043c1b2814f15d534160b3887495d72144020801b01f6106c5758b75a9de035a087c0fb029e043a595c2df09091d1e0008211040e01f22c2c5870d9616121a7c0010b0e078c95a410f86ce4b44078801b10a20ce402080fb0b061a2c3a3830b021e137c26e84d901d603241a9923b2522338c2d9863d021212140e982df127a256449c894f12820ad437f8b7503e223fa087c0fb0e8e0c2c00d804101ae098c372810f069e2acc3014b1b94a62ba448248a380362acc30245a783ba076c7c1434f821e092c07d874701ae010418582630caa043c372944906ce006c42885830d160d3c31b874905be091a1a7c30b04c6195419c85830002135431a8a8b0b5a20dc55995d5281e52e40d180a9242e0f5c451410f8e8e010407d830b01ae098c37281eb0caa51241b392d10036214419c85830002043c30e863d151618e436584d507aa1d2490a82b5283e16b4a5c81a5069e2cac58d82390b4d2c6e0d28d8b163653b44a64b2b834a482c0588f62869f160c2d681a511fa22bc4ac91cd1061043e3a3804101f60c2c06b82630dca07ac32a864128920d9c968801b10a20ce425b810f09aa0d3c5958cfb1442264c5198d8b0ba6271c11d823d1c0533ee0f58cfb145223344c88623018a271c71881db1a5933ee6c589fb147233ec4e384690476380a67dc3ed07ca4bac6ab4b2b9c2a26cc4dd88bb135e26b44dc827902ce14ec212872f11de042c4da889b8a3a555a27dc4d503d6218c3f4434faaca0d3c00e839d0432540a1a7d56509aa07ac1d19393072a2caa087c0fb0e8e035c020830b04c61954372944906ce160c44d8cfb0b5a52e40d2834f00d22fdc27d810e869f03ec3a380d700820c2c13186550b0633ec2d694b9034a4b4400d88510672138423f835106ce5124372889b03d6190407884b7014a012c0188749069e340c13b84fb0cd6043c42188492a7245044179581149e2b2c4ce4d03954624e267dc0fb0e8e035c020830b04c6006c37294c70b0603ec3a380d700820c2c131865500361b942d985fe8e8f0d9c968801b10a20ce402080fb0b12220467d86610cb619c48f684df0cea136c26b94b9034a092c0a28747010a0e8c0924747834a07ac1b3888f069e33fc47e8e190e8e34aa67fc6c116ae22ea67dc0fb11024b4400d885106720104a778ce299d30d4423f4ce386ce160c06b936909be1364075835324764a442d9863d03a6254c49c8945129a239c4a78359018e28e4a134cdb8c82137c3b7867690a303ec2c3854d0ab2214435a82fd05a6054c1574cd58b0e17940f5947d111e38647178d2b1c86309e12b816e8083309c020801b01f603b4621c1530671309e020832d003603ec96e885101da0ce260acb930ac72fdc43f8563115d2f660078c1d11a622ea5c9c5830b662bc44dd8939134a268ca89859b189a0a7c60a4b8fa0523c4c4a24b87816e31e2595c7e912be29cc5784b0b935e234447d86c105862e3c8e04aed9f063e7c4f189730356264a539c8d1129e002444b4a3d92a232aa517d2d109aa1b046fe80f10a2228bc4a9894f089a2552517c4d5113228bc46888fb1462148cad8484f937622ec49c8963135e23bcada82c7109d27f636088fd12b2253c43f88e70c4600cc65b49c79d1241b411c8f7c92bf18b47cf8899115e256449a80c50c46076474448999f3e3cb4ada818b15e20e7473e47e989aa24e44c289af2b6a3cb43168f9f03160764604839d0fd121a60eb8dc31b41218e95887c3129e28d44c98a330b2e39f47888f2303ae35623e1cf2d0c5a3e7c73e92eb03161d1e0eb89348d5322bc4a989392b62239a087c36518e22bb4a7140698b0616cc01188af127225148e6887f00162bb2020c041021e0f6403441d193aa273c4e386ff16de2722087c0fb1132218a034c01b01e6160c19980690c0e16cc020832d01f6156419c84d5021e121436a87470c79043e196813680d3010419680fb00d21b54242813680d30f643a380f325621874020832d0666070c2c186390c7a074435480230a4a19cc8e280f304ca21a44af810f0cda28f45018a2711b6212400784230f8601a24afc4bd098e27f2434c367147e281446e8f77001e31c2087c86913ee26b44b8953902e6043a434c2650cda212441787c306660c9c2128acb0332171c0f4898b132a22dc00780688a4b03cc13288af129a24cc4ac8957239a10940ff84cb0a4a0662354c01b01f6135419c85591131149619983270b8e174c0f4893483a3160c079863d2562010419683330386006c07d855706722a2c25b93d509aa04ec0118703006227fc0e888af126624e48e6894510fe07fc0059543288208e462d41d180464ac45fb8c7d2562482ca96920080830cb419981c301e6006c07d858300020f6406b827b0a4a155c19c81d110c61b5431e8a8b09aa008c2d987030c0e01440208bf707ba1f049a941d18a4a035c13d83d90666) (ReplayFast.packedGroup 6 0xce4139c4d901ad043e042801b10a20ce402080fb08b61ccc26b810e810b006c4288339096e010407d868b09f61904042844b273e117c22d8733252611cc23884d727aa092c32d95af08261acc0b28273147e26ec7bb838594720e1481f4273849609cc52089b313ca4dd415f86211086216c362852b07aa284a139c279049609cc1c689a50d86538c072873509210e363108a0714560d6451c8385a3e63cc2139cb151082210c3f5885b0922123ca71855d0a762e5c3628a2a82cb092c46a88dd1176231446f88cd0c420d6451c903e810b1a2c07d804110a2006c19c84fb02ca0d9426d865b010a137418e838d071606941b38c212b8a0e149ea86410b0613b431e87e907421602110c2790e2e2c520b2c0fb0f120214345804110a2006c19c84fb0f1a197c06493c70c8212dc2c181650742235446e82730b02138446282210f2216cc45788fd0b361e647898239047a30745458f708f332c14a894221918a001c00f94b900e2164c46684230441160646e822f00b6160c26a88d10c7a232c3118849138e1c542c089432aca22dc46d85d3119a01c443a8afd234a001c01891ad026a0c8a2c0c8dd09aa2344311822f0b0618f44578899165a0e5c5788c4111a6063c7b843a1845e03ec042868b0082214400d833909f61e3432f80c9278e016c32084b70b0609c41d084e10c7a1e642c08007073a0e5c00e80e5012a1c648e893cd12be212c5198a3515fe253a2c0c0410036214419c80850d1603ec27d8641278e016c3c6865f01920e842708799045e160c31e80010b0e2bc43d086c1018a04dc09a8af305a229cc02586b900e216023d0c271096e038c8e8884b0f42232c335894f0b2623f23d0c22f0b0618f451a895911322cb447e479984e212dcab28799034206948d6832f042a164c09b86c101c6260c39b91410f2d1e6613884b7000e00641ce80e503461cdc39d91d1065e083c8a08715109604dc3608797119628cc57e88968f2f28d448288a112fa14a48fb43a1867213ec3c6865f01924f1c25b858309aa0e843c894b9033a1cf23c8c5830342069410b85ac874319042c180230b661e445028945074223f45fb80c111ea04dc57991f525ea33a23c8c22f0b061e4400788fd15e20e84060863915e624123c8c95912a60e84005887f00e225341ac853b09261fd43f5873f10822ccc9ba88e715e6256a1d0c27115e2039430e91d110962c520b2c0fb0f121a2c020885100360ce427d878d0cbe032432084b707421e4426a8165137622ec4d282790d8603948e8884b0cd6164c2cd94b9271d1b0e003800f001624e444382150341059600d88510672135407d868b008213ec3c6865f019219042c182472baa092c55994dd056e0b5c16c861d0f2e008c2d988a302ca1b0c5028959164e2932361cb151086216c3618a07149e2c9c4ad416591ba22dc46288a7115e236c4608165085e0b9c5a147978b06068c39ec6030b59199e33382790e791e4627689ae874303ec3c480850d160104428801b067213ec3c6865f019219042c1846109da18f44dd84e111760e844a189850f22068c0d2832f041e0e5c96e89630c5a06ac4d147918b260e744c181a116ae0cbc09b88ee8743010407d885100360ce434584fb0f121e34276830b0cbe032445d84e10b0618f449c879107422cb495880e70fd11e461cb801d0e321fa21d0c08510a2160c2c383a111fa0d545ab88ef026e04d457982d107a251e23c6c4df22c91e2634580fb0082214400d833909f6160c330865b0192136c26b86750ce20d4c354d4b9049606942d189a5135e24e445d8f9f1e5a23f44d3818b08ce11ac86645a3834a092c2c1835315e22e3c51c85a313f22f644a745a39e5a56d473e8377128913ee2c194ef2976035c9b495c509be1ccc26c80eb2522336c91d85b303a6253c4ac893d12a624e44ae88cb05e249b4aa543819392261c2ea89d8854f1b9413140858036214419c804101f60a9c1c084db010a043e9c68b74810b2be400d885106720e0426a858309b60104042940f0c7a043c968841b07160e141c681a5257e13ea1c0c2a70036214419c83650702135c08788510082006c07d8151029e035c20d938d04c50e061b282a7021e006c4288339008203ec2708151029e035c20d841504c614443728671255d0a9e0428041281e006c428833909ba0d9404292d101f613642c184df0c7a13741a98151029e03ac567923b0b66074c4a787c31271021608792d10036214419c80fb0b060a9c0a785a3082a144404284df09ba1364075923b252216cc31e81d3129e254c473893912aa031caf6408580020a9c42880fb029e006c08785a3082a144408f82ab083605440788339096e01042c4858301ae098c320938d27060e0426d84d70cea19c4afc80851582244c00f835313fe341438086a9136626944d789b5110e10c444d46a98d822bc447e8a7311ce14a435445a381f6053c0a882a7021e4b44078801b10a20ce4020858306ca4f548aa95c5070a0e3426e84db034a098c276938d0c7a213c517841889db160c12582470d9618da14ec8f112ca27144e588890862030c294800b05390c8e45388b3006621d2153c01b10a20ce402080fb0b06121459582a709be136412382a98c7a1b52153c0fb11020c2c0208b2b056a07c4084810b021e4b44078801b10a20ce425b868b1a16)) (q (ReplayFast.packedGroup 6 0xb04138801f07921fa41e5800f001621fc43c81a1018207c419143cb8f862f3c11c8bcc87930b0413889c511ea223406081fd06472d643fb8ca704a6454a0e3c125003e09cc1e483cb0e6a1e440d28217065a0a0c2c981c70f120c8c50288c5138a23d444689a5006603043fb87ed194d0c8e139812507920f2c39a801f0f220a0c0d28593042e0cb40e38789064623744508905092226ec0fe9572864709cc092801f0d1603c41e483cb0e6a1e441328283034a164c10b832d038e1e243f48d050dfe131c3e987f910ea0c8c45d81fd11fe230408b88d72b0623843a483fd0c42237a3fcc00b10f2221c06087f70fda3e0c65381bb1be11fde6558df5037638823f6c25713051fa645e888911e226840608b388fa71f143e184c70dfe34143c58875114e10c436047c59f06305c0dd8bd08f87306c62381bb17a51e2e12b94648f13007c4be89691722258c4598cbd17f22ffc11d88308e6b007c6828959127a2514457887f11ce1bfc13c800b0862405c360c2c703fa00cc0468bd10f8a2f4a1e5c125003e160c0c18bf70b664d4c1e584910b3623d44468033038a25a2248c8a1120a00cc0e2897c8797049400f8583030616cc5fb9353079217bc1398c4d184a06ec1e581c512c90f2e092801f0b06060c2d98bf7189a30ec139801b09062c0c0bd865d0dca1e2c41e814f0b7231c48198bec879304940cd4383803e160c2d681a5127a2514457887f239a255c8c5883323a23a6a0cdc01f0b0616b40d281c503362514457893310fe4734473800b00662f520cdc5830b5a007c5fb867318f904961e5814f02a203c40cd801b01960e0c1e486c10b0e00045348553099e0ce421e83bb0886160c34581c50f8204942f48d0f111e1d2437c8639160212ac2598cfb12a211f46c58a20824b0e0c00d8553099e0ce421e83c9038a1f041e5814f02a203c40cd80cb024a110c3608e1514d2160c2c3868b03d6079c58c85e50f2a08245c68a890b02124431c86af19962e421e5c383024a0f2400d8553099e0ce422186c10336032c2c3800114d210f41dd82730d160f2c96e86b90d764f1c02d807d281a1f0459e8bbd1a022cc438d84ab2976171c3c443cb8aa6133c19c843d0b060cbc19683cb03420e3c0e287c10b022e4439a82d30c721abc6658d028e6b2ef40e287c1175e1c6c47b80fd13bd0e0e1e48129825204d2092c3c90d82066c00d80cb0aa6133c19c843d0b06049435586390706042c09a4383838a1f041c186a919650e0e22b9174824b0f24360819b0036154c2678339088629a413985830b0e19742f281250e6a0cbc36a863d08ae526c1c195168f131e2456a8895075622423c4ca270756286227ec1f9040a22121e4c0010036154c2678339087a015402982db00621b040cd80cb1a0a110c53482730b06161c3458c3d038607c43a3820702be17a407888810216042424286f910b229148f584ab0966526c7d983430a6a0eac28f83c909fa1fdc3e946c18b0e000400d8a690aa6133c19c843d08861b04029805505b630f40e18747040e057c2f4855d11011b06079801b0b0e00045348553099e0ce421e83bb088607143c4832f0d82179409286d5186e1f04687888f03d6053c96e86bb0a2a12ac8c986870b261e8453b8ffc8f4325c44bd85cf13011b063c4832f06520714079819b0036032c2c3800114d2154c2678339087a0eec221868b0ca6551c2ae86870c3a17a4556839b07224a9c2d592ed0d824f8407892992ab204ec3e0953717ae00245a24789838a03cc0cd801b0196161c0008a690aa6133c19c843d0776110c1e581a10e6a194c18595470aba1a1c15a861d0bd20e4436595a70d82053c09a87c110be54da39ac1c50036154c2678339087a110c53485870bca0e84092888f1a1e1f0444082df0271066e00d80cb0b0e00045348553099e0ce421e8443033603ccafc940f00aa2acc2cf82470f820c9416686b70aba0f2c2f481a12b4e053c5bf43cb899e0ce4544839b0345066e1e5801b0aa6133c19c843d14d200040cd8055187a0b543a3815e83370f2c00d8587000229a42a984cf067210f41dd84430b061cd42f2830b0496066c31b934f25964b120cdc1c50036154c2678339087a0f2c2c38a6908861cd42f281350f82092c58c863503361aac22e84ed2a2e0a0c1c48b7e8e6b006c0008a690e6a537403e47358036154c1b0815e8e2f0c9c12346c5993a343c6688cd91a12338467c8cfd07da114440443cb829e0544078801b0196161c0008a690aa6133c19c843d0776110c20f85830d16092c559861d03ce0b542f480550b3e1f04362934d0c6e2c6c1fe86f904f2132c32084ab096619a4a188e5910860d0c43e83ca8d8b161c2f4874917891b060e288b3115e232427d88748d531b0467f88ee8b0323f464489328abb194c37c44fb806e217a248cb3512990ff646f8ae9114d0e8618381e884e7033c00d410f8002110402883da81f70ff41b140858c7a01060e985a31271006e2c180fb003601044288339021e021426f84db09ae035c1b283530606098c33a86710d51021607d8041010a4e34a77801b10a20ce41399369074109ce07d8041010a4e34a77801b10a20ce42c184910d96091c139863c8923160c13986368743092c1b280fb008202149c694ef021e006c42883390b06035c07584d9247616cc0e98d02871b) (ReplayFast.packedGroup 6 0xce409c815f00624df402d86f91572177c16a43838b0604941a9801f053a19fc0d285630036154c000858707060ce42488735096a1b94360843f08721b1c1dd878f13ed1b0619c86c10ce62e1a39ac553288a12cca5d46c78036154c19c8125003e06942b182730002161c21f843907760d8c25a8bb70dca30ec3c780e71ebd12462c183530036154c19c86c1034a09cc0008587128a253c5538491087e10e41dd894906c625341a284b518d2319c37283e518dd1b060d2951318b625148e692b918a50e0e092801f053a19fc0d285630706317233fc58329ca53d21c1c19b053a0b5c09282730706091a248c1a5115e24f44ac91cd04f212421c1c01f034a12dc2b9833304ca181c1c188af127a25648e684918f1630ea1c1c8fd0ce602c463c43199926325c12b8ca085ab007c1c18bf70ce62c0c33f429d8336049400d8583053a0b7c16a888106324a6415483db8616154c268855d0ca65114a8b431983360a7416f86d5003600042c3819b05aa042c54e8553053a2a84440830b02120b7c09282730c5e0c6409d43cb803e160c2d68449034a20043398a10863303c416f801f1a0a000434583cb00aa10fc21a924b1c2a0d8c0d2828f056a07c4522831917ee23f4a89878f0ce61b943cc952518750f2e00f8d050b0644ac0e182071c2a16b40f8820f06322fdc47e86730f3230ec98a89a0863324f449c88ff12810b560cd8af3053b066c092801f0036154c2c18587090a0a74266833905aa18e407993b30d6e0c2c9e3855d0ca62ab434381a12a7d0b56242801b099a160c2c381352766120435c95e506a10a7600f801b0b06161c31f813727660cbc19686b70342551c60a419b824a007c139801b0aa6160c000819b0062014c028829d06320f2c31f82d5042610fc0e192c306720cb426891ad0b650b5635483db03e2083c16a43cb8036160c2c384cd06720f4c21f938b286218e422b80f30d6a46b432985b10d0d0c6614e8001033601440d98053078200c4092801f04e6006c2a985830b0e44ac16e8c3d23d6070c0f8820f040e16c416a84cd154218bc54783d3086a0d8c3a385e902be1d2444786e9239a331a16ac5830b62007c35488fd115e24f44ab894510fe2a9c135842f17650a76000819b00a22acc16a41c78b0618dc125419b853a092c0e3829d16a2049400f83cb063206cc2c184912bf2066c2d98ab325861b1a248c01b0aa6071c14e8b51024a007c1e585830002161c35b86b906164f1c24886c10c6e2a549a786c3887210fc1dd46c189a2157419c85df157112462c185b10336194ca48429d86320a7435487e51c590f6e00f8583062a16b419181a5051d0c562c180f309a2124214ec29d07b6049400f801b0b06133418a819b01e612463f38688862b006c2a984cd06720a741ed81c7024a007c2c18587033603cc31781a10b624e0432986b70d6a54cc432934e853b071c092801b0aa6160c0008587053a133419c8439087e0eec1a88075269e120418a86390d964b7435d93c709564f9c03e43158036161c0008553099a0ce421f843907764d3c31786b90d6a0bf49eb855d0bbe01f214ec3190366006c2a985830d520a7431e8c8909a2578c3e0429d8d520c640d9801b0aa60a7419c843f0f82322214ec01b063206cc18a8273024a0a74354801f0b06134424c849d0922060c2d993a889231aa4135951f01c61cdc8a081b30f2e1fdc2c18353003e12440d285930fda20c45fd8df11c1e3834709823b119d124600f85830b660ff64fe893887b7071c092801f0036154c2c180010652057c1ed8217041a01f421c94df067213342688499010b16cc04243db838e0cbc96e801b0aa60ca40af8319024a161c5de819b09a20ce4556855d0d6e1b5431786a901661fda191c01f0b061e442d988fd00d10c660e28315038e049400f896911d632f418c83cb126625a42c1824b180e030c4b986330b6625f42cd8a8286332e446034315838e0494139801b0aa622f418c88c510ea10c4453801f1a0a00cc18a83cb115e2fdc134832287970a0c55981a0862b21d4453803303fa06cc4628431003e341445d83cb17ee22bc18a81a1064e0cb4079815f25ba237402d88c10dfe022438a8acc862b0cbc10492dd0bd6230410e8cdc838f049400f8273038e03cc1e48315117a21d445388bb04ce0b0c1ed803307962fdc457831b0342069410488db0b2622dc1768a7c87b70c5418cc1c511650c5609281c70792006c268801f04e60c5418c934d07b6124431786a907f91246079801f0b061a24248912b235a16c2248c01f12d2258c65e8af087fb19bc0e281a5275224ca1edc01b09a203cc07882732ab2547c0e2896512c623ac4b9826b05864d8a18cc01b0aa6134419c841f01e603c4092858300021a2c329830b2a8e15743a486870c3a171ca22863f0b2654fc2fb9517235a0684548847511d625fc0f883db06310f2600d84d101e6154c12595f9048e18cc9a683252532194c2ae944509690c562a984d10672107c079801f1a0a0c544d289a111de221c361826b00660c8e5a786c0862b03cc078801f06460c5447a803311190c562a984d1067206cc3e08435087e0b04138841f1a0a1fa426483c9001600cc3e187c5181a23e4481825304ae194c18a890887930b040788879113e225406087010fee2eec08b889d0a4614d48b6812c8647)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc24f86f90bd20e8c10c8a8909220ab2094c58700020efc04c81250036154c2c181d10e9204a4220804b06722a8448784cf06a504a604881d1024a0c2c00d80cb0132154c094844707460864544819b0923067c30342e1a84e11a42359026825302640e8874916560244092830b1772006c2c385530b0617a4a5d849f067211141a8813b0036154c0e8830b024a02445dc85870bd215742c194bb093e0ce422285ad095612cc04c87491656032c3568273013e0274024819b034a1b54094861d17021494360953b0dd107462c38001077e0264048812504e6006c2a985830d760bf45dc81d106721114220844706a20b8404f809d055a03cc1c142e1824a024417e8bb9088e223c222858308820d441b185870bda006c06582d305222204139855309061cac36a947d1a1e0b8415680a301e62a2432e85ad03060a0c396863d08c211e45c88ffd092215847c1870d1e2915863b98da5205a309c7f944918ee6425a23cccd51d150b862c184470882161c447844506a217b405083832bf218bc16ac6a91d01074609280910b0e1aec17e8bb90036032c2a9857303a20a3e05380a5042a2a220e8c0991102024400d85870d760bf406584cd099e154c2c185731556127c26884b700020efc07882730d1617b4055929500ae0744544912b0ffa223c3548e431d16095c70c40ab8ae60f5204cc0910036154c2c3815f278e0bf435d4091824a006c2a985830002161c03880990ae6133c555847901221aac1df83d50036026405584d3099e4d2c048858309a2000416a85ad0b6644ac3c88057065a0a3a16ac12500e2161c000847901221aac1df86ad0036026426984cf01564d2c2a985830ae62aac26884cd096e1a2c0d282d512b225144a688af129e25044a489550dfe059c1a283ab16de409414f8fec85ab006c04c84d3099e02ac9a5812500e2024424c836309a213340e982d916c20a3e0a781368253158416a40918036026426684d10b0618dc26984cf01564d2c24c812500e20d8c12580910f2216cc02040918036026426684d10b0618dc125809109a6133c055934b0aa611e418584990ae62aac25b812500de09cc345832d04ca0a3c0d28593029e04dc15786a911862e5c0a08f2d0c5a509c11d810c8123049405580910386006c04c84d3015604942c3800100e2133c9a5857314c20eec2a98499059e1ae40a785148157071400d8099099a13442c180ab0c6e154c23c8499099e15cc55584d3024a01c400085870c6a092c09486a905c2124438b86b3077e243c3f2940712d225cc4be88eb0c76258a31ac01b013213342688583015618dc2a98499099e15cc55584d3096e09cc3458635038e124439a88b312ca25fc4b9897d11d6258c13586211f3e095c58b47358036026426684cf0aa6160c2b98aab09321344055863709a618d40e384910d521f9438bcdf30c5a512c4d74635890a04e2248c5830c6e071c24840ab8036154c04c8479061612640928071099e0d8c2c185731556134c26884cd0002161c35583bf015618d438b872b0e6a0ad410a8095069e16cc5c78c4718be1f0ca8987688e6b0b7c16c86cb09231aa4248472b85ba481a38bc90f1f06320478646358156006c04c84d1099a13b431a41d1917a059c0e84635815604940388587000211e435583bf0d5a006c2a980990616126426785830ae62aac26984d1099a01bc139863d025230bc3548749093e1be42f48b07225652e457685930e2e095c4ea88bd1342272c31188308157049400d8099099e154c2c18573155601c42c3800108f21aac1df890f0d5a126426984d1099a12dc037827306660cb413280ab240e001c54482830c7a04a457686a90e922b6c2488b0b185e127c31685eb01c21cdc8a0863504ae1c5e6f78e6b09e639d231ac8f10ffe270a23cc12500e2006c04c84cf06c6154c2c185731556134c26884cd00de09cc24185870bda197423c8a89011e18d42d6888f29720cb4141813b0d5239ec7458e431c32380c72f8e530d8f095ca674635824a11e404a809900e2161c03785ed0ae6180a2c2c0b709231fdca13897288f30494038858700de17b400d8099099e154c2c185731556134413983830793086430143838cba161c2f683630b0616b444781a50dd224f44ac91cd12ba191486e4099824a01bc03882730036154c2c180010b0e0ce42228441088e0264049809701f62ae41a883bb0706223c1e480f3062a11e40ac82b488f3006c2c185870d96161435b86b5059a54cc28a43c98b0616b432e81a50dd2257449e8959239a191423c43838b0e000409280710036154c19c8441077611142c1835100de2ae407d809701260264223827306161574a5d85ad034a032c255814f0a2a0a745a886b905b20ad490386d50c3a149436086e92a72508ca9d950705ab17ac7c1429d834a160c1a8949b00ea010201cc583088e110422285ad034a0d4414e81a711ce252401c8932834f160c2d68673034e37fa14ec5830b5a069442f91cd1a11066e00082b5055a2cac08f41258036032c0924087810e4c1c3958a03146628643ea881e824b049400d85530b0e066c14e82d707060b5407984d1079257e419c8b510d6e0c2c2ae93c7155a0ad21c1c2d7026e092c31a848485ab0a740cd82d70e2e0a740cd82d714fe049400f829d0cfe066c16b82730036154c1c184992532) (q (ReplayFast.packedGroup 6 0x1214187804f150e046c966430f89363eec055912b03660b541ab81c505ba00e40708021003a121444780010062006c2c383bb061e0ce429885470d76534c07880cd095e038400385610a4a1ca43a683111322248c02e8fb68623000403c86810aca0c446e54561800201e444285611129149664c84270866289a187c58700020eec0e28fbb015644ac16e8021003a12144478369000e00e403c803100361a2c20f8389019a0c3c2928729193222147c98561911205ec34085648a4b45843a6814313b228b4340957e890b006c000855101220ce421e848486af00e40008079003629a42a780210672086c21a852506ae0c842d38885001a262a1abc58306a2000403c852b0ce603ccab0855f1256227c50c8a0314a228cc2a28bb70df613041ab8b3e8abf16646098a088a57544c04f8c4d187616e445482291071149600d854f0672107c10d8a690072000403c85870d561be42ae8a990c8209cc0f785a706ae2664442898b1336003413b84c72361126e05582dd2256071401c80010b0e30f423c8acf0bd2179c0488a65086a121609b805288f301ec2088b1e87b7050c36e892d0c8a246216ac0ab05ba44ac0e2803110fe56f44ab8433040a00e4485868b126a0174044872922c21d3416a86ad0d5625044aa853902063eda16ad30f02862572162cd691b9607646bf412397de37241bc8da28157071400081d1067202ac21f941f25490386000807b03d6086c0708321013e2f740c58bde8157074419c81c5006200e400d85830002161c3458c3d0156013c0a0843500f62b3c2f4812301e6157435b8cdf111e534c01085b101e2086c344895b11ce18745744123886a161c2f4924b0552083c5e481a2815707140e88c3d0672107c018803900360004345805305b6070c0f88333041e081c09182bd0aba20dc05542bd8b0e1ad42af86b681570b5400080790b064ac431c80ab07b60b1415e8a1b1352165c23742c59c2a24ac526889f1372293c0b182f304ee02241628ad2857b160c31c82bd1376165c6e442bd88de165c45082bd14a511be6c88d59047637321edc985133a221415e898e8157160c31c8681015603842d38a69130a26744c7899b131619cc2958b7c81574ac404c8a690155048e01c8001038a074402982db0386081c1078333187a0ce42c385e72b16048c1bfc26329fd0b56485887f126a256c4a4893900ba0af616293be8283006c267814085530a3c04c429d89360ce2147c0212562000403c80e104e624d44ab85d3129909ce339809e83a3006c2c385472a55066e19980ee8283006c2c3843d150e54ac19c40698b0616b40d280690ac604ae47e80af2a2504a63408923112a01744c841259236222c02e898881c31a042d38990815726b461a8fcd1edd027e1908bec8133160c2d88021013219cc7fa8f6e8133160c2d8800100f2242c43f8935239a282a048c03900021ab435581208073027c0e28129024a006c2a98091013e066c220844506c61c7404c85830d1602ac078850f0216032c070874907b620b42d6803881c30494048801b013204a404f80ab0aa6066c2b9844506c6143c0a88bb90e3a12d458c80cb021611042c1835104e64d34447865d2bf23c2c16a40ab8b0e00042a9819b08820eec38e846f02be4f1c28a934f019617a41928327111e12ac09a82470d5237ac7178e43053e11e204fc0910132049400d8553000202ac19c8441013e015c085837e813f006c2a98091013e30f40af409f824a0124094801b0aa602ac19c844506c6027c04c82730a1e12d40a880e10d560b7432e80f30569038600d80ab0aa604a40928339088a0d8c04c850f0196027422384410b064d341ed8b610b5a0a72055c0310252026404881250036154c2c180010b0e15cc25b84cd09a2134c267835306c60504078810b02a2127c5dc80ab00ae4a54108800715121ff435481d10e921be443b85e90c0e164c09580e11192237445388bb11a218ec462412b8e6e47448a0884b025623bc482958911f507460c1812501222ee404c850f0252161c9a685ed19be44ac0cf888f1c323a2c73d8e531cbe390c738836f1eb102ae0a0801b099a160c26783530252512405541418036133c26984d10ae604a404881250aa6160c2c3846f02be4f1c2f68327065202a439e94b88253024404c8b4b024a006c2a980010b0e10ec19c819b025211bc0af93c70932127419286b7026e26dc20d82bd00ad04a600d8553024a024421d8339013214440e840998122049400d85530b06000404c80f1025210ec53483392b56133426884d308ba066c1478141093a02a41d192952aa2085455985ad0c7a168c427428f8036154c0928091025210ec0cd83390b0e012c53881d1893a45a20a0c01b0aa6049404881290876066c04d81410672134c54484d1099a02642c18001023e0b4c15682830551050600d8553024a0244094843b03360ce4266809908ba134c26884b714d2160cad580010b0e1a2c9a686b9090a18dc18582ad038e127c24e86a90df210542ee83bd009a42b44fc8a33117e26bc51a85950281066e19c84d3051d04a604c80f1024a006c2a985830002161c3458129090a4d3435c830b0196066c19c84450882111c50783630aba422c2d68057105a00e601c8a8929720a0c31c8ac483370494048809902524d341858bb90036154c06585870d72) (ReplayFast.packedGroup 6 0xcb40d140ab800200e403f801b0b0e050405583bf0a4a27742208129043f4b7c6a340ab828202ac1b18001007201fc00d813f05ba04c40948441043e19ce0e8852b8672149626980d0843f000403f8363027e0b7416982af064e504c10f8485930a26b4031891485bb02cc6a3414181560d8c000803900fe161c1dd813f02821b54000803900fe02ac2c383bb06c604fc0a082af064e0bfc027801b03a21ad428a93b30b060d4400080571a1e034425587c114de497c38e85b104ee1cb20a0c04f0072160c000832f065a0b3416880571a1e1f04053871d014615cc06880150b62340c344867325a902ae027803905ba0cbc16982d1028202aa16ec01b0072013c1578329099e000403f8137015610f48d78339282a0b74242812885bb37046a340ab800201fc02b91ef02521f0464f404f8072006c0008587038a013c1088049015629a426784450672151c2a881d10d76046c16e82af22a20bec03f84858152063e00b80d0826324644e48063130d02ae01c818f0156008c09880bb2971063e0e2804f00920134055809d0262063c0478039003600042c384d3226e0ce42a785470aa20744242811b225617a4447827725ad063e00d80f309a2573c9c04131838a013c055809d009a160c024801b0b0e04c42d684d10672151c2a8908b0d7504c60e2804f0156027410881310c0504fe6c581bf132104c60e2804f0156023c0c785830036027489581d1067213442d9819f09a6012426681c70d5218f40268877096e164c0038031007230f488d908b19be0adc2ee8131135a24544d489bd0a862c72098c58306a204fc0988df71c6e08ec72a413f918a23d409f89f882632e7409887410e8a1d343898525124a264c51089e300c6150c07a955c8a4b0d1436e418f83d6178424240ab831e46b40558680831f0714027818f26ca1214049801b0b0614942d885b3225613440e883388a4b063c2cd81c5009e063c9b28485012601342c183510092006c2c3852511ce25144a4852b270a154419c84cd09a2134c4a78277115e030c1a28e4e8a570714027818f26ca121404982110c0d14960279365090a071404982110c0e071402780930092013400d8587270a154419c84cd09a61be2242c52503d5063e0e2804f009a160c1a88211036600e400d84830b0e12141d180a9031e1a042d8843b06c617a4386898b133224d460e85991bfe086c3cd852a8e1b169c10d86c1929a018c4854485838a013c024804d0072006c2c18001022601fc2a78339099a1344269848502e216cc36086f991fa2d8435446c18b060d44473894f115e25144a480c3068a393c60086c106ee103c72546c18d82383236ed58914351b0672981d91c451216026858306a206cca80898f1316264c4cd88b7068a030c6fb8e0d180238dc0078935263646b43f6827d130d063e026858306a2012410881b30b0e0e8c054843b25fe0d8c2f484850c76262c4c885650d0224d42d8809f031e2eda340c583034a46b407985ac8c770d8c04384fd0ac20dc46b1863583b235da2b0cd6503b235e227eca030ba627da242cbf11aba35b46d28daf031205d492091fc817709f4068408797c207645ef404f8072000404381cd00f2006c02784cf09a6007c2c1857309a205c42d985630176084ca298276842731340eb8bec8177006c02784d3099e007c0b885630b0613442d98c3b04ee006c02784cf0b061344269801f02e216cc2b99452810f006c02784cf09a6007c26885730072160c0008087017605c42b085b30ac6084c61d40bb803e160c05d85b30ac6121461d40bb803e160c27e40878036013c26784d3003e160c2b984d1099a12dc0e28031010e13f405d859b987a3eea242c5830b66126c103860504ef19cc8e640878036013c26784d3003e134401c800102e215840438213890a126c33985e100f61492043c5610036013c26984cf003e05c42b1858309a216cc109856b0ae62aac26684b7038a00c40d980390906000463680bb04ee016c03d8409081e178463a8c7124fa2abc1e083c3010e21aa13bc2070036013c26980391576034205dc563110a262c4c9899b116e24d4100843104ee02ec8ec45618036013c267858309a2134c00f81710b6600e400083df00f6149449a86810936027a292c587159e30cc375912b0bc9126e4c5899b0b3624d2109c4cf09a6007c2b585830ae62aac268821302e2126c2d9856307be31241b18c4a8427007c2c1821309fb083c39e81a48427007c2c185b30ac6313460c8c490316312c8e68213279d126e26784d3003e13442c181710b66158c62684851e2e3062242c94d126a17848e64171899e13442c181a5235a16b4055c32d2235013e055912b05ba013c0b895bd0b0e17a42f38a65128e070a1abcd5103b2353a188c999110a263c27e910d23a63262187cd8503b235ba0b8c01b015644ac2c1804f02e229a416e85b1041e070a16acecf016a415a0b8c04f0b2602ac16e912b0072000403d81eb02520b544478d5d1ada365461e81c323d60ccc107817104c6376412b888913a62dc449e42d5809e02ac895801b0b06154416a830f0b590b5600d80ab0aa20ce402782dd22560e6c16a801b0aa246b4958830f987a157216ac3330385013e01c804f041e068c13e93a2809f30f424d82d501560b7489581c5036600e400d80010b0e3eec1ab80e10042))) (q (ReplayFast.packedGroup 6 0x7c14495f5034507264c5899b0b2a26620c7c54f14d20ce426884d3003e085439e81a3065a04ea04cc01b0066153c534809900422a2421d95448133006c019854f14d2160c0e4809909a21a2419c84390b61026600d803303be03d4534804f0072160c00085b32bea07f403c818f05ae140494382770132169c237418f81ea006c019854f14d2013c01c813928f6063a0fec587015702ac0f441df8876554a0e4c0f5003600cc2a78a69009e00e41938333065a03cc0f4813928f64f140c7c5830b66000403c841908720f2c13b809903fe11bc2d3850081eb00e400d80330a9e10d429540338072161c01985f501570c9436a8c328067013c01c800100fe02ac07880f5031e07244b089111322261c442816305de150c21381fd02961d4c3a68715011200cc47680d103fe261416082670f3e2dcc5b4823b16c907260c780f5015603c4000803900fe013c34581bf05ba077c0e482ab01a253644d689151342258c443816305de150c0f984271f6e1d4c3a68715011206ec0de8f8316ce09443cf41c9800201fc16e81df01e204640e481ff01a107264d189ad122a07244b141ff85ae53620c7c0f5015651240788001007201fc027801b0d16063c090833709c61b741b1813f043e07fc16e421f930e1be44c441ff8dba0d8c8c0821f03be183c0ff830f0aca443c6b3430fa30205ec3ac430d8c6a36920ffc91912ca27244e181c98a860aec0d59268831f00e405580f501e20aac0c7826501e607fc2ae81c883ff0a44000803900fe02aca2480f5230207fc6a88d5f1aa60b7430790f883ff063c07980f50156000401c807f009e077c4b089111322261c0ff899b2a360b042a186ff05122e9c45b41df837e08ec10f41c9800200e403f804f130a26b448a89a112c626ec16e816305de150c0f986ff1f6e1d4c3a687810f3e0b240dc89bd03be1ab42ea89be831f03d405580f1000200e403f804f28260ab410a8219031e072410f82dd047626e44d689a1165e24e216ec3571ab9087e1878dd6839325844888991130e261449a899902c60bbc2a18267058236643a6814a831f354c0df951b130903d60559449000200e403f801b025203d409f83630dba05060e892ad066d03d601c813101ea08740c740f5807204c409480ab000201fc02780f5122226444c482ef039207fc10f814104ca099ca09848483ff013c4b081f103f607fc156893513320e8c0cf9502839300e44c889890252512400d83ed07d607240e886dd06c642847fd860f2451072601c8129000201fc356888f07460864a8181c9049628e4242421f92c20b040c7c24b0909050601c89110a86058c00d868b21b6267c2a88b370d5a1acc32986dd133a265c4cd898b0dfa148421184c70f5103d601c8131025202aca24804f00361a2c2d382ed01ea0504491890d03e6063c485817b04d23e0c5d18fb51e2a0f9c1f481b91f5a436c1b189310aa21b720c7c04f00722434094801b0d160854156826501e60a24141892d1156121437f816709960b043cf91db22c21c4c1ed8931166e1ab43209375125d05062d38039026204a4055800100fe013c2c1806312e205040c782ad01e6087c38e80a9034a11142d6421f8b0625342d7817b186a3f020c7c5a702520854926894d090a05ec0b98f14828300e42c184470746086430282ad01e6067c0c785b281eb03d448d40ab807205040558129088e0f2207ac06313c102ae000803900fe364c0558001007201fc02782dd061a087c4b089111322261c2a1821d130a174c69b80f511da0b5c09b45d385de058c15d829f1a6a34cc5b1814b04a206d4938421f843e0a7c0ec8d34861b26248f381d9043f02cc69b41418156000401c807f009e050410f872d0e560b7418685d312e226444e481ab043a3e0c4d6817b05062532396c001007201fc6c9472b8156050410f8001007201fc02782dd061a174c4b88991124627240d5821d1a6e26b407a824905ae23e22e9ce150ba624ac526897b13a626640b1854305de09b415d81f32851174e2e989870df3087418ac24b13090c364f589890ba6278210fc001007201fc00d80f32a8e223c10f414181560cdc01c801b0b0604a436e8315028203cc26895470d120c342d882150569050601c801b009e02ac19b81290dba0c540a085830b5a1c740d241418b0616b40988277028212142aed4d901a10c5600d80ab066e00e409486dd06c6000403f804f0b06161c192832f065a0c5416c82d70d721adc2ae85ad034609dc37c844113ba134ca0d46f98002161c1dd8057027e4b542d3896113220fb47fe4315865a0cbc00d80ab066e00e409486dd0262013c2c184850df2134418a86890b621c7600a80d08df30cb419785830b5a068c13b81408dbb133c2228338866f006c2c3854729d105060a0828f8b4e0cdc80741419312546c10e8f368157000401c807f009e006c2c180ab02820a3c36e888f05fe1574157832f065a0b3416880570d0a47bc2d681a304ee11bc24285a72a363db2237c46f058a2612342c00100ae01fc34246dd800201fc9d980570e3a1a1609487c1192e02cc648428f828202ac01c804f003615ac2a881d105a60abc193828f09621a12147c88f070219749d9800100fe015c38e81290f820c620a0c141255a07420a0c0ab0072006c2958441087a10fc44782ff0aba0abc925828f065e) (q (ReplayFast.packedGroup 6 0x1a437280ba87b7010401980390036134c20c83da8903258c45980c512e511be0b1816711550f6e00d84d30072034423780410b0e09f459484810d6d02ae05583db00d212ca261c31505361b540e84069864a01a2259c6d507b602ac2c386b527361ada1edc041006600e437293d12746006c01986e500824f442a880ab009e00e429280ba8147028c960861f137502ee000858706720f6c2fd832f041208542f4843500aa04ea055c041006600e405580bb08331b949e880d0817700e402080ab017600cc00d80390082106405582a705361344068944316510a6e000858706720fbc187829a87df0ffc1f784788157106402080330072006c000858709a60a2405593ab08f20a9c88185e7061f0beca2b42a78036161c2a78099054e0c3a055c0410066013c01c801b0aa21bac37280ab0671106600d8419062a134c2c386b70072010423780d1090352f419286d488df006c268944300650c562c386bb066e0104019803906720c54192832f065a0fa43d581a2883300e419b80410066013c00d86eb0dca52f4055852a87fb092c38b8e20815700042c3841f07d20ccc2fd8aad04120854aa386490bd201440d28a69086a001c3e080ab191e32240fe43e9a97a4e8c1edc64903450106125804087971bf437f8a5286f71ab44a04317807e05064908a1f172a050a020c141008100fe01f831702961d4c3aa87df10e21b84516900d149500fe49189290a3e40341d5803f0fb50c5e0b1831705ee0bbc5168a55149627642108b4d04fe132c4704041803601042678a690066171c027803906721b7421e844315460c4648a8963110e26e44d689a900be130a051c6252581010601c801b0082028c19783110daa19ca1abc54f0aa21792188c0a306660ca40208033007215cc087c2bd29fd028e019801b0146134c0878325065a026419c80ef057b0084149809709dd043e00d80a309a600cc2c3810f056a1bac18883390a9e0af2188c0330dd6161c18a82fb0537179c21c85ec821f010405180330036134ca2280390b0600042c3868b064e099407980e926ae0c4419c84b5021e120436a845706a21ae41e995a1055d043e0008a910066171c027803908ba4a6409b82af062a1aac1ab810f088e10fc2ef8684821f160c1a985b317262e3c20f80011c2a09dc4ff810f1a06015c47e91c5231a17cc0228bc3177a20d415d829b248d0d5e2c185b3000210e421a843b04ee1abc3e080571cfa333a188c5830b6651142e385870a9e154425285ed08fa074c0f3893d121625644ae805b05e21914401430f8072006c000854706210af619b82a785f617b2051c041061d02660e882d3066d01a616f82bc808300cc2e380390036160c2c3868b161216cc0518069064a1bac18082f90bce17b435d8439152a033404c8023026e4a6402040f5887610d421c83ca80d3006c5848583019a008c07a84cd090211f41a884a50672110421f806881eb006c06680230066028c2c18b090b66093c241835301ea24e44ac88af129e2bc40628623241a386c73093311ca903d600d80cd014623f40e986a925322bcc09b82bd065a0a9a051c49d288902662c18353004616cc35488fd241a24e44a2890b12ba21144a788e715de39f41bd8aa702c615140a1852923c500ce00d85830b0e00cc584809927a603d4193833304fa09fc051835703a20af435a8a8906722a5425b84cf0d5216cc47e86050db50d5e07a832d0da90c8e4d685d513090c463e38336814703d419686d5007203d4199832703d2044c00d8033161209f41c7827f048215cc19693d30132013c0008587057a1adc90b82af01464d4423e86a9162623f41fe40f5803600cc9e980991612013c2c180010b0e03d4194832f04c612c4066849f095612cc19c832305220abc36a82bd0d6a138c288847d0d520c444d5805706aa1612191c03300364f4c07a832f062b161ca3440f581ea161c01982b505f251a2155c545029903d6019809900362c2401c80010b0e0c9413184b1019a127c255833901ea0b4c16f86bb0232145423e86a906220eec534843b08720c8a07ac033064a098c00d84b1093e0ce425580cd01322c242c382bd0d6a1adc155847d0a2a1aa407a8311888210f421f832281eb00cc131801b0962127c19c84ab019a026458480010b0e0eec3838a6908760c8a04cc01b0b0e493413d959b1526092432c82d90d6d00ce04c801b0066153c027800101ea015421d833909a60c3e01c80d0858f003c5704267847e56e20efc07303d50266345801b009e00cc07a809903be07ac02d93c10f8229a42c183510496099c160d419058234444d742c192a2334c11f8ccc84cf092c3e0858306a232a46558cb7196a329465685b912a2183c40b8963110e269447789a9103a0b1c0da8345277e18aa0efc099003600cc07a854f009e00e4295843b02261f0468781c915460c520e4c5a71926076464a40ab83920c4204cc0f5003600cc534803900020264055933b034a063c03c81df0f220684aa38329065e1b5415e41df8036153c5348583065a03cc09c85ad28f610e420c418f8412068419381e8815702642c381df033a02ac00d8099006629a42c180f5031e10ec21c81df0ae64a5c01c800100f2006c25981ef28f604d210fcf2703ae3c520ffc1bb202507f6486805d1105077e04c801b006629a42c1818f0876) (ReplayFast.packedGroup 6 0xcc01c801b0906160c000858706ae2c642f283390dd610f42208363057a16c423c84b5062e4a6c13b8bed1b563a146d040458b8e00fc02780390036160c0008587077604e41a78479061e0d5c58c85e506721b7420f80fb012e024c1a885b1096a011418b83190d56024406a896d124228544ef810317790c66019801b0b06161c91c86b8862f03cc9c040d58b0616c42e38033009e00e406a845d01e6118470a8317121a25c44b4897912fa058c2a184c7169901162c185b106a2013c2c38001077600e435686b308ba11840228317126625a44bd837d1bfd0c5e0278ffd16be2f5c678858119a233e466c8239234501162c185b106a2161c4b68949141a286449089f5142a28747fe80450e0243942a18dff0a4220cc1b6880a861f000401c813900fe079423c834f0b8e006c34584470bbe0ce42988547066e026415782b501e203cc18b4139807e006c2c3813906720cdc1ab813105830bec8ad4139809e161c00085c700720b0458c85e50bd21bac8bd95a71772098c02a82ad121a25c4441897b12ca150c733831905de1d4c3e0814b01e204e2156c2ad1ab50b0600085830526110c22385f706c60d4402a819f9ab6067c156c2ad1939067e4998969013e0c845db412380020154034c93512c2263c27d8884808300fc02780390036160c0008587039a0104034807f033e04c42f483390526110c223843f0bee0d4402a83bb024507f64478dd2833f000401c81cd00d201fc020819e80d301040e6803f009e00e400d8583000229a42a78339022610ec21c843500aa16c41a881fd037e0b1405d8277152201a41fa84b50ca650142af930e83fb006c5348583086a0d4421c85b108760084027800100aa00e4089858707ee048e406812313e901060e6803f009e00e400d84830b0600042c3805b008204c419c81a907be29a41fd843b087210d41fb80212a7e01540fe85e72b160d447fe86d705823e0c1af87bb107e0c3c18acc4b18910c3e2c183510042158c5c7828d04ee273412b86150ca10b0601c804f03fa00840e680330b06075c0d587c5024a158c356828d0c6e2e7c31c41a98b0e17a422381288263153c2a885ec808301040eb85a71f8d01060e485a7007e013c01c800100820ce4098843b086a01540fe81ff1a1d04c67c181c90b4e07342c181290d821114223818b0b62403a020cf830392169c0e6804f0072006c2a783370d8205ec0c48131189e0104486806312e1010609481ff1a1e05cc242809b152500fe01c801b000200fc02081cd035215b42a7855100fe531c447821f8536374a0e4c5a7043d02ee16e8dd3039202ec156c1bb1b0106a601f80410352169c14dd01303ae3f1a0d4c039007e010419c81cd0226067e6b58d8103b2374a0a0c37106de55ba05dc80d12d901a60e681130002161c1dd843b08720154495897b113e286402e80370392374a020c03f0066013c01c801b0002161c020806915222a64282833901761b0c4cc40bb8672044c0008587153225840c185830bde02ec4c88a690d9210ec1fa8351131e221402a84b5006e06a436240bb8bde0ce448880010b0e0f7c1dd843d08820d8c4428129096a06a40d28007003e2bf40668729130e1d34abf406980720104488804f12c200fc00d868b00d215b4298854f0aa226444cf82f7298e266444784250dc221bc417937280d3013c020803f00720ce40898069088a10ec4c88363015702ac05d90b507d6427a05dc3ed07ce430a034c11300d24eb421e899102520d8c055cdad26ee374a034c88528fa25840c1800100aa263c01b8d0f006e32746688cf129ce3362020c03f030600cc02780390036120c2c180010b0e07ac104818f03d20c94193830905f630cc0d183370d760ce4ae880fb012e01ec1ef928729461b242d680552ab257e409d87c100d22abc66c403f830600e400d80010b0e010401f83df0a9e0a6c19c86b707de10ec21c84350bce0734104917b034629a4027800100aa00cc365801b0906160ca2285ad03525564afc84b5253204ec3e08069155e329c0568cba80d33ff48c68cae807f01042e38039003600042c3868b0bda1794104831b00d20ce42988547066e0264153830f05f60abc15a93bb00b611e4078819f007e159c025814080d3161c2f285ed00020fbc33c917b0329010601c801b0aa21bac37293d10672010497993a31009010600d85510672161c02085e90cfa110c2238bc90329010601c801b0aa20ce4089804f0dca4f4437580010bba10ec21a83fb00aa4844068828900820ad403487c126a202ac64480ad173102ae4b2896103fa0c62034c03305a204d428780d48083013c0008055065e04ec197803927a203440278001003600cc3459351055e1f041978289000201542c1824701de06749c0863d08ae2cf45cc84630e36238c08188f28067013c00d85830002161c01980410156092c1ed8069062a154437282ad06720ccc10a8217017601442f48a69086a1f041a882c0862b01a41ed8041006600e400d8587062a17b42a7829a80d30f6c02080330072082403482ad062a0a9c14d42ad87b6010401980390036154437586e507d101a6020820907b600cc01c801b00d204dc15684190aa21bac1f4c3e906711066020806907b600cc01c84c2855b0f6c02080330dca0c5415680f304fa4d5a034c3db008200cc027832d0132)))) (q (q (ReplayFast.packedGroup 6 0x50ba1bbcae324f50d8617a878286af1314397431f82ce0c7a19bc4b911350976135825c857f0cec8a44161857e058218cc58d294d0c4623f83fc81eb10dc07a413f83de04fa170c61d05c10c3e17b8802858f09bcad942af898a4d8a155c5bd2671028e23080a2854f1e5443d42318272572a106c42715ad074617b82aa835322c436441a78b7252ca0ccc61527f905b626b95588287135cab041398b1e2b0a098c5491f49043e2c6918881f7135453540d58c2205b2055c6090c9e2cec332859d0c4e19342d0842f0a4e0bc4260835f1022172c2a0868f24a502260e2820f254900662228019298101062688338807308e46ae403388820d4c1ea401b860e0c04068400d8b06006c2418033001a15ac26684d109a6133c31e804107be00e40e694dd15660d8427685e30bc2079c141950b29ca09ec32e8277081e2a242b18c831876316c9938c7080d3160c00f94b903be17842d640398066006c00684d10b06133431b86cb0c7a15ac26784d30072091c4c588b70506539454489350936003c63e40398066006c00684d10b06133431b86cb0c7a00e41418246809f09ac13c89d48073006c006849d003600342688583099e16cc26985730072013c034860701a20ccc194801b001a1344a21826280d3006c00684d10b0600cc266863d09a600e42c385e72b161bac068827b04c5013e00d800d09a2160c26785b30072134c2378033099a18dc02784b70ae618742ff8e1504ee01a44858933128a2564457895705e607cc13c866d085e21340cc9247261e0aec1bd4069800200342b9856b0082104c548801b09a2133c2c185b3009e17fc13b84d315122aac374806912d20b1c459406983ea006c00684d1099e09dc269856b1512160c2b98aab034e006c00684d11c2a00e4269846f0066160c2668637099e12dc30e891f1406281446282f30ba209e43368a09109a1ab492382bb13b501166ff879b18390106019801b001a13442c184cd0c6e1b2c31e856b099e134c01c85870082011402d8069011216cc54483a3015617a438640ab8b0616cc4cd88b71316201c49a408980d2006c01c800d006613442c184cd0c7a18dc3658041099e15cc2c38283042a068c15a85ad298e1bac2f640698036003401c803309a2160c266863d0c6e1b2c020804500b645ec4898524808b006c01c800d006615ac2688583099a18f431b86cb0082133c2b984d30b0e01142d685b329ca085ca6382b50dd617b454f8524808b08bc0228a89050652e2022c001034a011403f81cd276e09dc63e8fbf1db23db2022c1a5074609dc6e44041899e134c268800100f6007c33f81a50ac600fc0948bee807f45ec123400d809e00e42c180010b0e00fc022800d008201a41dd8089088e0a4c221805506c60d440488ffd01322d7c680885f07ce253204cca0d1242017c4484091921a25c402f888281130104006804500b600e400d858706720cdc1608131079204a2034c041001a011402d803f006600e400d85830002161c21f89dd06722a642a881d1066e0f547a2806907460b040944069a5020e6431785b280830034022805b008200fc02780390036161c3458069067215441ab81eb126a24444c889990252223c4cf91c5084a050c437882f21ca17cc4c585930b2e086c4cd801701e64e0432b877080d30034022805b007e00cc02780390036160c00085870d1615b404885c703522c642f2917b2b4e1bac0f384ef04c601a421e8055011209041c4839b051a4f8409d87c126a22acc157863d0622115c59e8c8919a208e46784089801a15b4048804500b6161c2f286eb163200e40d4917b06fd01a6006856d01222c64022805b007206a48bd85870bca1bac131803f021d0036022805b008200fc027801b09060004534854f067210ec21a8055004200340f58068801b160c21a84390b6210ec01083df07f602244998969110625ec006859918f902262c185b10042000402a8ffd0132022404fc2311f0502662c185b10042000402a894510fe0e9c557808306ee335a044cffd0b060d4404489f309f62232044cdff183a0dc41b781bb17a90116020803f009e006c2c18001008a29a42a78339087610e421a8055004216c41a8808907f60ffc0cf40898b0610e42d8843b004202240f589351332262c2cc809e8113160c21a8351087216c421d802107f21034044893312d220ac44140898b0616c4010800100aa3ff40448957128a21fc4a483a706ee00dc98340898b060d4442f8b5f0b060d442c389f510562242022c0390036000402280890122154419b809900fe0bec2fa409983d607f2048c041007e013c01c801b0b06000419c8091087a110401085b100f603840f589348123160c000809100fe01ecae880fb0bea025c04985b10612026449987a1043502662c183510b0e00041dd8099129a28345af885e8133160c2d883510132252450c8a1f0b9e086a04ccffd16be31ea048c58700020eec0f5899101560d8c1c486dd024502260228041007e013c01c800101120ce42238293087e01ec0f5812281130114020804f0072006c000856d0a62154419b809925de180c4b0891100fe26444cf832903e2086417b82af110a03c4213814b0ea61c5404480310559011601c801b0002161c0228091087e0ce44ee8551066e0a9c0988a9905f62dec106847903cd024602283c1007e) (q (ReplayFast.packedGroup 6 0x96c06386db001a093427185190a9615342a3856d0ad64faca0a846102863b1c7ed90350b7a0a944f089e506b21eb44ed860b0c220e7c826949d209d050e230853104b61b6c006824d0b76050c52189e51446249c37d869d05d60a5c349816307ce0f8452082810c5e28fc91887ad078a131c8e3415d8db63f7c1528eca82871b6c2dd84610a6215b412d80c7001a0934000815d0c82196c0798377028627441c884710dfa0f0c5d089db02c60d6425d848b0fde4f6c8834471801a09344f78a0706b20a5a1bbc6db0b76096c006824d293a0a041c8847113de295c14b869d06ed11c6006824d0db60e4412d85bb078627c4346837720750f0e36d800d052e1a5c1bb439193c228b43498a2a85030034366415d88c21b6c006824d02ba0e444f08a2d0d26192c3218a2b139228a4140816c87231b6c30885bb04b60ddc5d48bab222e1eb41e183c509190dde1ac87ac82bb05747cd425b818e1b6c006824d0b0e199476190251fae3e2c4f0917f0a3614642a585470ada15ac9f589e520460f941ac902d13b617941cf85a5122e196c0ae40c7801a1c340638f330e5e14642b58734818f1c3438d86db001a0934238851b0e8e1c2c4f38a25018e28ec1b3829707ce0d6450080df07220e5419c825b1252056c6ba917f1a71096e09e86ae81bf0694789895481bb160c1a98355099e29aa063c6db0e8e1cdc38380dd136a031c06f8901026e0cbc19682db034225e40b9895481bf003412680c111ae032c5aa846305123a7c0c48954818f26d42c18a310c7a18fc06280c726da2bcc45340dd801a09344f386db0b0603741a983551462133c21e83390aa2292c3498a4915e657e448092910186235a06ec61d001a11dc5cf86330da2235c5238a4901be03743498a4b26e215444e7833905ca0ddc90886410cd21e4c12d44718e1a1b6c006858302d611c423a824b0e6a1c2c3a287068e6b003428c854d0a8e1aba159c73d0db63fbc152873505651cf600683f31e351c6e36d800d049a30446238c5722fe0a9428d85190a8e4a345788a588e1b1c3438d872f0e7a1c1a3a4d17f016a3f723a3c4f109ee3b2239ec70d0e361cbc056874701623b2239bc7070db60034125873d0e6e26d427884f7156d1d1e36d800d023a1c1c12587458e6e1cf44da86990d9a26f239ec7070db60034126823f1fca45fc8ae47378db6003412689e7134613dc39ac23f1da11cbe36d800d049a3b1c7ed82a513ce12cc08e8e3b04961cbc826471b8e1a1b6c006824d0b06146c28c854b0a9a151c0b593eb251a1184125872d0e363b1c7ed8e3b1fe24132397c23f13451cb6125800d049a0a5c1c289a28e371c6c395cead0e3b02b4710471b8db616ec125800d049a1c6c15282b31da2182c11f8811137e203c45c471b849600044f089e513460f9c1ac92eb13b601ec00b80d28e1b0644749470b8db600341268e931e3645fc79947078db600341268de322fe388237cc5870bda04fa375c733093257ca374d1011c911b6e0068ed5015a392236ac6d50db652d475c46db85420a7c78046d59fc241ac1528ecc8d9706ec38546c98cb651b433046c5987231e40c58c228d87110c19c46c1ab4613fc22e40298052575a261c2ff0ded0ede2e183b707ee130a203c3f9080d1aee35d81dd03b63e1a35dcd6703b235ea35cc4a502b6297235bc56b08f91aae33983390d56117a35ac5c307760ef41fb86728d670034adf46af94be0362290ca79038512b619c84d125510cc603792ec859711c43394297852e3f64a3a8eb0852f0a5c25682a520850a5e76282a11dd504be038801e81fb0b2c29080fd052e0cc409744ad85460a7c7ff44a1895a12541fa84a0895b49ec24a84a0853b12b414e46ad86aa2a1c1a941cbabc225ac0e583508d57151c2a783b68d1f00b4ae64685a6e22c34068462b893a0ce21c9c39306a105262df81d726ce499c0b7914b05761db417487cf07620eb429c851f02921d5c3a780b72b6d0e2ea08838b06c9064e4c68a8d0c56064c7d0446f8c3611ba33cc6f503ce17b2339c4ff067119b67fc86658cca0a941508ec28ccb457c7574659801a523a324c6490ca33bcc327c0ad1cdd193611f88e88c9302c405b80b51bc518d60588e408c5706245464627988e2f8c0eb8c308c3f0d8c1b384af14d50e2e1c583388c1b44ec73945ff84f203922fcc209034517ce107956a8b6f00b42bb84090c2601fc0ad8516882f16dc20b45db89aa0ce2228c45123e1174e23091aa8b9715fc67845c988b6117c1a0858d168e52741f4866f08e6176c54b839b0b59069e1f69197034d16862de82570b3b0a840b745858a3e1d5a2c0c02f152115c6946811d0906138c8844567801a451a2afc4d313b9157622089dc8a5712ecaf54529926e24d400245158992038a026c04d256514462a181488a0b22bc8de8aa4891b14ec1ac84bb09191406015807e89f7447493344f3867e46ea277c05100a606cc45644ed8b22163c2c193b90ae60afa203c4070671130e202833889731c9c2e444b38966417427b9044896713cc27a905088df183430b90748833022401043fd8b6653242d6430d87fa0c346b143fd9f0a075c0ed8fa287d319bca4e865f060a2aa21edc55706390f262fc85ae874f135454b437fa40614621becc61185633741518ce486f7115c03a4107820e15c2105c2070416) (ReplayFast.packedGroup 6 0x3aea159c00d2b8505f6014800d1d760a8c80d415d801a05747728ec082bb40040068ef8826b02dc55b412f801a146c014824d1d423e0c4f3829f292d031e00680010b0e0efc0638517283a546207dc88f02522fc2063c58700020efc1dd858309fe031c19c95e114d62a3c21f844106c6007c09a95f308ae03ec2d88563025e02bc014412f91fa301460195dd180103ee00f800d0b0606948bc85ad0cfa03cc0d0832915662d2437b86a90252223c69540c78b0e00041df84ff0dd5030ea2c89c8806b030c4794029801a00042c380c702ba05f40e68029037e00d41dd85e90bda10fc2a583390dd6145a01ac17d005206fc0ae80c7001a00042a481310a2e1bac35a402982fa07340ae80c7001a0ecc28b80fb080e1ccc16a815d001a05f40e683b30a2e031c07d840708b611cc12583910262093400083e3025e01c40148135006a277c4ed80471116268c34188f2806b0b540ae800d02fa07341d98517018e03ec2038131005204d422d847304960acc1be89a911de00d444343e385aa034a07dc2d502ba00340be81cd0766145c22d80c70b0e100c1268001077601f41e180fb0882276c4f089e506720d64239872c87670004aed42d582fa07340ae80c7001a00042a3851705aa0ecc1f1807d093215721f1c0c702ba0b541d9817d001a151c28b8457039a161c0df85e90bda10fc2af86c10dea0c94193824702fa04dc35483e288e312040e681ab0bd611564f180c513450f8e7108e0b03ae348216ac0c702ba00342a3851702fa0b541f1444f8b0616b400f81a504ee158c62d42d58002161c1dd868f07ee06fa0bec15d018e003412680010b0e0f0c0be854705aa0eec22784d1151e11da227c3c3001a09340ae817d0002031c2c382d507762a1c4ed854713da113c4ee8a8f087e492c0e289eb12ce16542388f36889f05740be800d0a8e126428b42d5801a09341e1815d02fa151c28b845713c6160c0b584831312031c1ef8131290a29a419a89df13e2276c19c86c1068a12542688f8b204640c42ba89ec82fb003412683c313120574063817d05aa152419a851707a34aa419c42d5801a09341e1844f13e205740be8509018e00042c383bb13c2115426d843d0ce60f444e885a513d617942e782d487a30f4423bc1c512ce3ce4238cfe108c706ec67844558786003412689e10002031c2c383bb13ca05740be85090db6276c1ac8ec51fb24cf43bd87b108aa116c05a903688ab0f0423084d7016a0d2c81b9023079a19ca227c15d02fa1424006824d078627944c480c70002161c2a594850a2e0eec4f0845b01f6135c4ed8a8f06b23ff4165c1c512cd05f6006824d078627944c4815d018e160c000858713da05f42a5948526c2177c28b83bb06ce27844f5845b01f6276c2d683590b2a40e20bec00d049a0f0c4f2898902ba031c36d865b122e3b4c7f3933d0eee1dec87487b102fa152419a85170672116c16592930e664f5481889db03be5344820417d9f363cf44f280010b0e0eec1b389e1078241041ac817d2646276c1a3818920ca40c4631834d2501108632d92e687fb290c1ac8a0887c7126419c41df8b0616b42d985e1031e077c00f43c58b060ff21d6c98f13260d144c54391886e176a1bbc991132a0d644c5417382e648920aec00d049a05741e189e682bb003412686db018e037c2c38001077e05741e18377039a52144f8869b1d9a16f497c43778786031c06f815d0b0e00041df86db001a09344c4837709ea3e440ec81d720ae10246c74377878600341268989018e037c0ae8e9f03ae076469c85b71d9d057636d8ead09ea3f720a1c4df01a1037e00085872b25031e36d800d049a031c0ae814305d6037c55e83771d8a45fc7ec437788ba133400685d9081a50d4a5f81bf03d60d764cf89970d3e2622175c00d2859050e0ae800d206a050c9f58519078905760ae8ec704b702b471d415d818e003406f8abd14d2160c2a7851908ba133419c843506a210e421d846109060f7c36d8377049a10841af87b921ee1f349178ead1d860ec41d6877305d60f1c44589eb22724c1a06fc6db001a093428d81430e92003436d81430e8e031c1ef83771d9255dc88740c78db60ddc006824d04b6031c28d81430e8e037c51283e107c61d245c58b891d9255dc40b857d222e1f843bc83c702ba113c1ae415d86b21f5c22a4143801a146c1268ec7072212cc4f340df8db60034126874713ce0a5c1b18367099e31541c48387034a037ca898954818f096c36d8377001a0934063870b08ba050c1e2842102ba27844f384f707563b144ef93eb01f60d8a0aec45f08ba1334006829702ba4faca75836288431b6c006824d1d3e45fc7c1415d88be117426684610db6003414b815d27d60d8c0c5833906d20e243d681a50d4225521e2d0f52069050e0a183c3801a1b521c8c6db1d8e0a947ed42eb8db60ddc350857d24621de41af83ab020a3b1a0a1c0c708ba118412d86db06ee003412689e113ce0bac0a143778b7a16ec7ed4143828614d436d8817102a48c43d6885521ee10841d5851f06da1a945d68ec71fb61e9c89c90e728d50bae006824d13ce1174230845f09061b6c000869b0d2a27c44f78e9d26e215445508ba11386107c17791ab06da0bac763846315e623ca175c1630a6a0f9c27484f7171647220a1c6db1f1e13dc74f40c78896))) (q (ReplayFast.packedGroup 6 0x34dc7608619052e10ec1fb81251d7608942da4297801a3b047c183df049a00042c38285052e2a6c19c84051d7607741ae42978b0e00041de83c10b06134c26c84dd06ca0d4c7588eaf01d648cc6074135820e017c00681eb290a0cd4202833909a6137c2104131820e0df402f83df005200342c182e9026a0fec15083f30546040c39993a101be0ce40988439086e0fdc1fa8351131605f414b866d0b720dbc77e85b125d2060c9d24135801a09344c4812503ae169c21d8ea7050a101406f89e706723a8c26984d902690ba61be805f005200341268d4d1a6a0a844c481d91a8e10141fb82850672037c4f384d309b2350409ac9e5089a278a083c37d00be0034126800105d6041c09a8ba113ce26240b1853905e60ba41d58d3f1a9a052c69a8b6309e213a43a681d91b8e351c9d08abd07920e445348d3d083e10ec21c89db0f4e222c4f5837506e655ba1d5c2e9020e003412681351312017c09281d7087604bc9d0839085d30034126805f05d604d44f3810706fa34dc0ae8125274210ec1c8413580be0bac1be83df001a040c55e8483026a3acc76085bb21ea12ac14b8ebf244e4cda09ac05f001a0df40838135072210d4081844b07f60bac01482a105320a8c4cb89110b0a263a02ec05f05d634dc0ae8929132e017444e41358052003402f93a102690a8e15081d71a99041e1be805f07be00340e681eb2b4e45ec1d583c922d20a5c1fd81070722153c06c824f1582244c3de836900421aba083c3fb001a07ac2e3805f0bc25214175843b086a0f3c4488a151242287c50c82a305d2041a1fdc029001a525c7c143cf801a0f042c1805f086e0d44336843b083e0a5c0f585c70bc252140e683df00520f3c1fd822705ca0364241835f155e1edc0c1953f0042469c4098a01123e280c4468a090d46041e29c810687f724644ec89cf0f7a058c17485390df61a7c28f836d24a50f3e02f843703d607341ef824f06022b043de82bd2a7e493a1e4c40b07f60e42151c029001a0a8434f86991d22057452b845d0da20a8c4df43ab83d6171c02f85e1001a5214ad382eb049a00045d089e713e227ac0b1853905ee0f3c28f842b0792222c083869107550f3e006824d00be0bac4f381cd06fa0f7c4ef84350722153c9d0812f02ba0364472824f1de234fc2de816e87930034a4289f103d6171c8bd95a70876412c489839113b6270c2a7852b13c90eae36989ee873f222c00681eb13120494186848d078e13dc9ce8d7287230ce420a84d309ba0d92142c54905090ace00680010b0e15b428b940a807f569c01f42a384723782081c029001a04d202fc3c300bd03de1fe85d506ed031e18d91ff073e008202fc0c7001a0934000858713c203dc1dd83bf00be262415182b3050a0f3c08182ca8567003412689e101ee00042c383bf00be262401484ff0a9615342f68f3f1742018ca024285801a145c3998338820706cc1b380010b0e0eec1e78441087a040c14242a38abe0f3c22081c51116259c081c0610559017e2c3800101ee0efc1dd800d049a278406381eb2b4e56f44b3805f0bca040c21f855e80bf0004006824d2b762e842a583090a2e2ee4399888b151e017c15641038002161c07b83bf2b760e4207bc00d020603dc28c82b30a960a8c1c8c3b301b10a8e07b800d0a32152c06382b3085a00041268103174227840148587131217b4031939081ef0004006824d02062e844f080c713ce0a8c26980f70aa20ce41c8898900c60f2437986f70ca60c9c194848d0756277c925843f088210f40d182a8891b1aec6dc43c989a60ce42c185870bd2440c33e843f08862504149832106a20d8c4ed8bb717d90e462a880011742278400681eb22f6177c66483090b8e27ac3298bb9100a27b41c78495111503de006824d13ce278400081031742150c4f8839105ee07ac8bd83b30b8e270c0b688710eaa03da0b6c00d049a279c01486e122861a4432082570c8a27bc75089ed02da117207bd5a705ee0034126851101ee04dc47942a38002003412681031742036415183b307210a8e151800d049a27844f2845f13ce0d9c035835913b6031c08180d904fe00045d085830caa27b424681eb2b4e412c55d8a9f1582171c44583c913d612564a0805f0642165cab7448d8546031c006824d13c2279422f89e706ce01ac1ac89db09ba057409785871312076424585e90dda1b0a151c0c70206036413f8001001a09345d092e704c60c141c84103801a093424089e7018e4a8c0ae93c713e2278406580c906ce279433089c300d6192c1518103161e4352151cd4b07ce3bba081d17f09ea42f2063c00d049a00042c380c70206100c23b85ed054627845d089891e7e12044f38fb10916406c80284f71d75122e006824d03ae351c6dc917f1bb51206006854d0a3111de2c381eb00363712151c403018e161c15185ed02f9100e00693c707c7034c9b880d0854700a400684031f0611dc15190091b1250fc1f14103818e00a40068587027a034c06882b326e20ecc2f6839102fa100c08182a308ef3acc69b85a707c5040e7c1800d1d8250fc0818996880700a4006829f05423bc47558d4d03b20f8e1f5899082fb00a4006817d053e0a8478243b38b0e07acad3917b153e17921c8c00d049a27842c389890bda3cfc0318d471b72376c8bf8d8286fb02cc01442d58b4e) (q (ReplayFast.packedGroup 6 0x26244458169026e040c0fb8135080e057c4d14103806a003412682eb157a04bc08189e682bf136494841379e323dfc0ec8f2a826b1bfc11d8233230d036e01a80db01ad0496006824d006a279400d80290002049403b80710606262444593a7019207dc4f880470df60bd409a8263297a03cc13d8941003a27b448b89a300121e8c1198c2c826b0034126803513ca000409280c9008e12fc00d807713120c0c9d389f105ea14f4038888b03ee155c02d864128e60a1c4ed84310016022c394831f22c21fac36f848f0896139428b89e6824b093c1ef800d049a00d44f2801b00b600a40008ba10a7e04949d389f105ee07443a887550fde21c492d864128e6450c06984df080e10341758abd025e279c0ae806b03b21ef425d8244824b0034126803513ca00045d0853f0036016c2c182e3064a0c9c1948305060205344f88989022601e43a6875510e20494069828514de117c4f38941026a136426e84df01d60d942d9929103a504d600d800d080e1034097815d00d6040c0ec848718d63bd427b90ba824b27c437d89e50a7e058c006864128e6450c2e889eb28120c6ca4e894104921b3c0fa89a3172e4fba02fc00100fe0c042fa4035801a093402f855113e2154c2a78035131217d4194856d13c204942e7860313d50496006824d006a262402f854f0aa617d418089c3064e15444f8800117420bdc2a3856b0b0e2a64298801b00b605b4438875503a1017e006824d006a262400d858326c227c402f8339024a278409a8447088a025c4f5818f0b9e09644a04135801a093409289e1006a26249b089f10036016c000807b111605640db80cb01ce2a244a08047026327ac00485cf2ade164c10d412580be0ce4006824d006a26249b089f10036016c000843b087210d4610888b13d62e8407191a50e521d340e840e393be00dc2cd896680bf0034126803513124d844f8800109a6011c02f89c305e203f202fc00d049a00d44c48301019e04942fa40358036016c006824d0002161c0e6805f26e2033c4f8807f022601e45d080df14d2153c25b84d3099a134402389e313da09e4092832529be12640e884130a2e1d441de8739173600d4071412589a21334269854f14d2006c006824d0b06537c24f849904c652f413d8a89128216cc0e9405f839a006c006824d00be230426980cb01bf000403f81130a9e0ce202fc00d049a270c17681cd003600a406d816704d60344a2e8159295227c437d80fd0672017c06f851904ae05ec4f389410a6e040c255865d02ba3a540ec81cf228621cc92382b7037217cc4b34103801a040ca0b81d921c213dc7814103a00e076486340fd8052003412684b7093a127c24c84cd09a2133c28b80dd13da276c4f3864501fa04940818edf213213d484441259dd242e427a90aa820709ac1b8836f0f1503f612e8fa706e23eba06fc00d049a27c40e6801b00be14644f38fb11e7e17444f0843913d5017e00085870d1e0fe4220807c80bb0d144f1404d885e16549a1401b81be017c092805d00be153c00d83f50c55006e06f805f0a9e03f45448a69090601741ef8583003610ec21c82b30ac616c4255831704ee30ec63882131606488200dc0fd00be153c06f804d01a2057c194832714d2006c201858706721c0c20d84d10206179a07ec05f0a9e037c02680d102be0ca4193832514d2006c201805d075200a4006824d0b0606840d1801f0b2608c421d8ae50672091c09b80310dd61334268863d0d52145c2d686cf0e2e30bc88d8ac7021a14dc96080a3176203f447d404d80be29a4241805d01be0f7c0268573087610e41fa82b3003e12ac098827d03420ca4a5e4131803e093c2c185b10ac64bc413b8c3b18e2084c910404d80be153c534801b01be100c006824d0b06161c19c86eb093a127c26684d10836179c026833304f609f431e941b003a3052026c05d0b0e000402f854f001a145c1de833909a213342c18a692b56093c24180df07be093413183250652040c026941b0306091c31e872d15da041e894817e8207037c2c1801f034216cc303401b80ba037c02f81eb22f60cd400d840502be0ce406980d101eb127c131405d81be017c02e81030ada4bb4069917b0036034456782630cae03d2081c05f020e017c06f9471001a017c02e948501be040c18e92e680bb037c02f805d020e04961ed80d2820f153c31584148207105414e865b050e0d9202ec0df0806017c21c82eb0b0e179c0f790f5020e037c02f843b086e007c1758029001a0934081815d00ba279c46b8a01113a002c6284103825e041c02f84370b0610d41a8843908760bac006824d024a040c4c481d90915049602f82eb00520034126829f13d6279c1cf89de820f037c02f843b086e007c21c85730ada0bac2c18587278e057c2f3832706520c0c0f781a1275e43d42d885630d0e09dc56e40df80be161c0838557278e4bb406480cb2b8a037c1c881ef0872179a06fc107278e017c2ab80cb01921984976813d06fa00a409282e902620a1419c80df19b602dc77b413187be003400085870872502c1fb84e302623a9c75583fb1d52169c3be41318052003412681d71312452c4cc8067133e05f411384b8824b041c9e3805f0aae032c064866125da0df40148f831a6e3afc14b825707ee0b544c3410786fa017c014800d049a041c09a81311f06) (ReplayFast.packedGroup 6 0x276c07380e301a6574426e833881cf07c42c389890bd207d44a085a90345038e01a801b001a09342ef806f13d60814445404d81b6190401a85c7001a093400080e313e24dc432a89e513da039c064804704be01342f185df13c227ac21293430b26165c2fc8940809b09e40b386ff097a036c01a86ef0dda19042e3801b00b60034126898915720ce402689e1069e14ec15a82b701fa276c94984d50a2e16dc4f189e7025e11340ae848f03aa491c3fa40fd8a760d6408a87f1092501360b386ff01b6190401a85c70036003412684090bba01c417589eb1116279c219804d066e276c26a89e281cf003412680db01c627c432a89ed26e2279425e801b006a488c376800101ce034c07e8ab900fe01e419c85dd14de1ccc26c84dd01d6057c4a092b103a503f606d8641006a171c00d800d049a00042f185df13c201ec4f58a6f084a250457f85972681039e000800d049a2e8406d80e313e219544f686ff26e2279432080350b8e006c02d802904ca09fc13d827d008e268c4a080e705e626242f185df13c227ac212825481cf14fc0b1814d0ea21d3439c879f046a209a071c0db0c8200d42e3801b00b6003412680010dae01ac32d80cf17421514071406b806a006c006824d049e036c32085c700b6000432b89e50a7a01ac0ad8ba101c70bdca50406b8dae00d400d800d0002161c035845f08b6146426b8407077619cc21f85e480d7006c01a9223001a09344f280df0dae00042c3851713ce15dc0358ea103021dac3c280e306720ffc1f787e313c2110c1ac89da81c7036c014800d049a135c33889e321a611344fd822c81bf1b5c06d8641006a171c00d800d049a00042c381cd05ea2ae42f685e708121044175833913ce14dc8a1886d0e26037c2688287063612b426f84d70cea19c44f289410046011c4f195fb089a1b1206fc00d049a00d400d840905d6279c2088339081e036c3208583000227b432d8a6909a62aac24b89db008e3a5c035836f1501036e01a801b00520034126858701b62c344f880df13124e6455c85ed05ea0ce42048071096e0bac44589e702d207dc07189c3019e53bc4f28abd04ca03cc13d8e9513da245c09a89a281c7003412680db161a27c401a858701be17b400d840905d6279c29b898900e2222c0fb816927322ae419c84b705ea179c37d85c70052038c12b825102f6450c4a0886d10e60c6c10b8713248e27b433586690b2608dc0d182831345038e006824d01b62c344f880350b0e037c2f6801b08120bac4f38537131201c444581f715724e642e3805b06c204bc32284ad13d9037e006824d01b6006c03b89e100de222c213805b0002037c3b794ef0406011c079894113da08045e340df801a093406d801b00ee278458689f1006a171c02d89c301be038c19c936913b6039c4f286e325ee0452073c00d049a036c58689f105e2000406580fd008d038e006824d01b62c344f882f1003601dc4f0806f1116109c0b48541006a161c2f286fb0b8e016c0008443087e276c1dd89df0902279c28f8b4d0a5613244f280cb1181037e06d815b0035036e006824d01b627c406f8cc90aa24b9a06fc00d049a036c4f88001174200d400d898900fe01e408984090822177453282eb277a1bd44f584b713ce0c9c19481f90a72003412689c313120bcc01a85c70036016c0148001029a1d443a987390f020784128817b128229bc0d08b83008d036e000800d049a2e8401a85c70036016c2c386d70a8a0bdc06d80df03a21d443a987550e721e0443886e101c6262403f81130bce102420882eb0672279c34889ef2256259c0f981e101ce279406984df122d039e01a801b08220ce425b800d049a102417589e7081e270c2c180010906033453484d10932011c55589ed1d2a01ac13c80e526623a5a071c001001a09345d0801b00b6036c06f89c303a21d4439c875505ee1bec0b1803506024b9c0f18263297a033419680f304f6250402389ed1346132c2ff82c723ba00244b388f3111601240e040df800200341268ba105ee151436b80350b8e006c02d85870c9619140e889e513da1d5426880f310e2037c23c83ef00e60ce42a3940102d9036e000800d049a2e8417b8545006a171c00d805b294100d600d803501b6038c02f80d881c7003412680e302061bcc4f8803513ca039c48b864b01e653bc4e140e781c6003408186f301b609344f0801b0052056407380b31e05039e4f88f3f0b9e039c4f541038036056c01a80db02060362071c0db006a006c00080e3020619842ac86f10bea01fa081c01b02b6017a071c641001a093406d89e1006a006c02d800101c627c4330865b00be0c0c064804702060cc44a180e71116250400e813082070034126801b01b6038c4f8803513ca278429d805b0002262403e8f3f05ea450c43787df022a276c22284db0671038e00680010dee4d8456c40db806a006c006812501b651cc33094850aaa4e9c185811302860ce206dc125006a036c2ab80d881b70034126803513ca04944e1817d13e2192c29e86fb026e036c00d805b050e276c25d817f080e0ce41758103083e10ec21c843513ce262444589eb13be038c0b482050a3e472a0bfc03509be035a0bec5550de504de00682e305e24e9c4f840db801a093409289ed01b6230401a89e51386191c13684bd003600a406c807700e2))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc00d800d0b0e06940758e79003e52e4a85827d01a2035c0a7849f08362c342f3405980320f7c00d800d0b06016409e8151029e054c19c8439086a10ec1a8805d019603241b281ed0cbe19dc09382890b06006400d805902a60ce421c85ad07be04f40a7843b00ba10d41a880cb06ca032432f8151001a07b433b8127272e027c0d1820f0f82344a093c5830b5a09dc0108f731f8a42448598c8303121b9a02ec5830b5a003400f844f034a09dc2b18c3b190a31345f682130b7a0a8494140598036000402c8333065a01bc081811902420ce48bb843b2a5e04ea02cc0190036160c000805902060464090833922ee10e421d85ad013e0084077802104ee160c2d6835100360004090800d01a6113c2b18c85189a31b405b82a118f2276c4ef845700b9027e00c8791034652e419793970275016600c800d0b06027c2a78339087210d421d85ad00b2034424481a3024b0ca419782b080b3160c2d6800d019a0be400f82b1034a0b44167805904ee158c3e08bd4813f006400685830002036417c8b290562050c32d9473065e0b4416782d314ca18e421a843b054e014c3e081a310c201b449c4019803629a421b801914ca0ce432d81530ade040a00cca69003603c4006800109ba1354949936915ee034c0a88131013e09f4a5e80190c82196c682919f024a28fc46e8a3502b206a408b810b00a6231c0b4890522b256c44dd4125803629a426e8af7013e05748b484d501a64da413e801902a252f4320800d0cb6467c09892930b06000409381250352045c0298161073a068c1078ab302d21f0431e89af0d5228f20b0c4d509ba06940d091ad02c2164c55988d10d52260a093ce1509aa137400d80010b0e042408583bd162205a451989e3132623444b981f905ce0aec09387a30b26418a0b4d29309aa137425b800d0b060584003839d072e068c1978ab30c7a1b3c31680a301c6037a0b0d29309aa13740068583034a06842c98395065e2acc31e86cf0c5a028c071810c82bb15ac1c58e790349056670a8a3f146a293452388a108660cda04fd36909aa027c0a6c27b029700d41234143801a0b34158409f94d24da400d84dd15ee034c0a8813125261354078800d0b0618f404f806f02120ac459486a9059e196c8cf85af1a0623f41cb8863109d04c6006948522f6196c131409f8b06135431e801b14d21374069815126d22bdc006809f233e196ca77832d0d9e03160628131026f028c9608621146904c632d85830c7a04d409b812f02622b9c4ca41378cb6160c31e89e5122e230422a8e8c826b38c47f282391e5104c60988f9903ae365a098c00d054202bc747412f801a41cc87182a1203903164d989a3135e26143fd89bf137a028c173852702c1027e2c184d50c7a137400d8a6915ee4a4c25b8e150b5e031404f8863130a26bc7968f9f0c5a062c434409f89aa137400d8a6915ee160c0008a67072e0d5408f88fd013e2c4407140c59282253c4ab88af126a24e40fc816704e20b9c15c80c527ed049621b801b001a000408f9083023601bc19785570342068c1ce8338822b4e841e84103803600042a485570241039e5af8aa312c5038e23885eb132603144c2400b931622dc005888481bf17ac42e8a7512f9036e2ee86f280ef069410481df01e60682037c00d064e0cb4158406b815e3782026c49f0cb5011e10180d701da29ba01ac2d9038d00a619189be80370f0c00d800d006a036c026806b0dda1bbc0148ab90672127c3c681ec8053036c01a806b0dde1bb4006824d009a270c2e3801b00b600a400085870bc6177c0f189eb0e02011c0f680f3056a0adc03b878d01c601bc19c888b02d2037c073894104d21e9412981030b32276c21e83bb0902117c097410380520034126804d138600d400d81e301b601ac37786ed008e07b407982b5056e037c2ef89eb0e0201dc071806f111605a402d85c701ce250413487a504a63e0c9f48833106a1cc40cb91a5006206ec16540e7834606842c98ade81bf0034126801b00ee01bc445803500d6177c4f585c71ccd01de006824d006a01ac2f189e1008e279429d80db0dda013437781ed1386171c00d805b00022e84177814d0ea61f7c08a89db09b6574419c4047801a093401a806b0bc627842ef89eb084a1c0406d86ed009a270c32085c70036016c000865313da09b40238ba100f6058c2a182ef0dba276c56884c71082212c3ec874d10160fc40a583a909d614644f34047801a093402689c301b601ac32989ed04da00d42f189e10bbe27ac21281cd0dda190400d805b005200042c38e9d01c601bc0658517283a222c682804727ca279c09784cb1d2a094c09a8ed880d70034126804d1386036c32080350b8e006c000858713e2198432e86fb01be0bc4079898903c6079415a82b700d601bc06580771116011c4f085e5228a0c6c4a08d0504d621cc100924680d7003412689f101be262402680db0cba198426889c305e2190401a85c70036016c0008ba108f21514039914313c221c43aa957e809b036c32080350b8e006c02d800d049a0004026831300d627b40739371019e27c45d08545294101ae06d800d049a195403589f081cf013406d8035001a0934331865b01ce52142ee898903f227aa073c00d049a278406d80350cc6196c37689e5097a013432085c70036016c000825f01fa) (q (ReplayFast.packedGroup 6 0x23600686d28033003400c86d280e70164034c0af1a550166007848500b208e4a8d8e2f03ae386202cc00d1eba07247a98f811eca224c7934039807234aa029c00f003600042c394d6809b39a46d2404b80be034201ac00f003600040ab807a80330a0400d800105be0b4c08c811f0a9a330a007c00d00b201340078035067200643664035806a012a00cd4f70031003e007803580b2013401a8053003203cc00d8587038a30f4034833909a20d9457b80d301ae106c56794ef0caa19d4a2985e680d30164000843525f5003e0258059009a00d4029801901e6006c0788339096e134426b836501a6035c08a94ef0cea19c4a5c81a50b46092c4d288bb12c626f447789af12721aa413a800f0592149c8f0404b80b200d4029801901e60f7c00d800d086a10ec8c2801f0f82218468a8bbf19c2336440085bd0096068406980d10652195ca5e405980d200d402980590a9e006426883390876007c21c80f30b060cbc16d81a10b6200d4029843b003e06942b1812b100101a601a805300b2153c00c84d1067210ec00f84350872160c55f80f3001a000409d824700aa1a042d886870d1212ac23d93c280b300d4029801901e6006c00685830002161c1b280d301ae054c084810b29de195422f864100b20ea4a0583390cea135c338835300d252e42d182490d9e06944d989a5134626f44da89af127226fc0a295210532113427c4069806a160c00c801b00a6034c0a9810b0002161c02c940b0672135c1a980f301ae53bc338867508be042457b8365065e04cc16d82d72b4e2b9400f85a3013d016600c80f3006a014c00d80d301ae53bc32a815315ee0d9420a81ef08721f8a01ac01914d200d4143405380020164065801b00e6046400c84df0a9e0ce421a843b21161f04000854f067210d421d805300d101ce00c84df00b2153c19c843b086a032c00d8583000201cc090810302660b6c16f82d706f618fc0468aa3006d040e00c84df00b2153c19c843b086a03cc000813b00aa106407740458b0e179c1bc83712162011498740d58b0e179c2c185b1128a307c10d40738032137c02c854f067210e40658583157e03cc00d800d0002161c1688111048e0ac454c94f305fe179c08981ef24d612a492f94312785016600c84df00b20ce401ac103006a0b44026405980b2006426f80f3003600342c18001086a10ec1a8802100e6483c04491850b3e04ec192832f05a20a2c0468037154618fc9fc847b04c6117c08580d8806f221c4b18037135102360068cd119e22efc6598239134501ce00084350876014c0e280718f8201a60e28cb3015e420202cd36d0031013600d800102a6152408d404b827a053c55a8c9c806b006c00681530206036417c82b08033006402c803509a60d940264035809601cc10c80590ae600640388023092201640388e790032008c02580730432006c0068583034601a42c9808d02a2053c8cf82b522d2516c09993fb01aa035cae484cd006a1aa431e83110d9a036c051c0a3026e26ba06dcab11a5a075c70d40d5819e196c101408d80e60064038802300d2060c02c8e7907be006c2c1800101a603442418abf099a127c24c824f297a2ca41928119048e18f409d804915da027c083838480e301cc02580590032006c1d1807129be2bdc06884cd093201dc0a6808480ef09f43c8407380b20064006858300e62afc26984cd0932007c04681a500ee1e442c994e5065a01bc31e86cf02e2027c5788137001604d4238810c813f26bc4d1898512c606ac316408d80b201cc24f800d0932012c2b580db0032134c00f849d099a160c55f84b70b66158c4108085006a023436280b72a2502362b185830b66007c4a28959115e21fc49a895d108a51042ff843103ee0bd439d87a30e2a023401881bd170a24ca042c583010901ce02580590ad615cc00c801b0b060d940268af701a6035c20d85dd0cb6080ca7785b3164101762c185b315c2126c313805d17ba305c0eb8c1880bb160c2d98365001a01745db818b188a276a02ec95312b222bc49c895d015e08ec3218220809b016400c83df0b0603ac39984d902be48ec1a9863d0b66074c4ac894f12723cb47cf83850c462bc41338e7d08a23952025c0590032160c2d6809f04ee012c010804d06ca017439984d902be0d4c31e81d3129e24e473e8f2c80bb0134025801907be006c57b80d3027a0172026c019013e012c01082770b0616b402c84d30932113c2b18b8680970164006804d0096134c24f86848097013402c856b001a012c9de8b0d01b1012e00c8365001a0134a42809f00b215cc00d80010cbe51cc130807322d20354011941b01a602941978211056204c4382804b023d04c600d80010b0e0ef4085805681ab160c2d680eb0e6613640af83530c7a074c431893880e715ac00d800d000201c457b84090e66144c57a8120809b01640268019013e09dc2c185ad00b2006c0068587026201c49c2807329be05640118af701a2120c55f824f02ba4c3c60f8045190a0354641415d843631fc84786e72161056613b85830b5a03ac39984d902be074c31e894f261e3022098c0590ad615cc00c85870262134c075836526ca179c20d41318032016404f80ed0b0616b42b585730b0e52e4a0d93650652179c131841b093a035a076c573066603b4a0d409f8b0600642d680590ad6) (ReplayFast.packedGroup 6 0x3046fe846f0b0608ec84d8e211c6e16f41a9835509b60f0419c8053268a38ea042c61d001a37f4237800f0002161c1a18465062228844688a3729fa08ec84d85bd0d7a205c91887ad0fc20f041dd80851c7613c451840858dfa09c40b3861d1bfa138c28a93110e7e2d0203bc61d004e092c01f807711a202e44d74077804e187401f80c1049601dc23584690c9a009c04280c180361174281804108b5021601394f9001e160c26d84d106c60d4ca71907880ef18741258027007e1aa4079800f0036160c000858716120d9c22d80d3029e53bc08581530caa0efc19c84770df2136c33a85ed047a0d4ca7194b9034a00a44d78939032650cc854404f9342275c31289ca807f03cc26b803f0672550423e403f8036135c19c850308f9009e06880850032160c06780c504be009c31b845b0296028c3069195016e459a013c00d010a0344181801b02a6033c062865b0dee097c3208339096e003c1b3814f00320f2c000858708c21354060824b15662a4c01f8837281e187454584730bd2047c28983bb0782013c00380272972164c06e866711aa233446288df00ee229a06ec3cb001e28a44828a3f140a294c03bc53b0a5e1fca027ca93045e003400080770cfe0e8c90b856301da013c18a849b0c4e075c3e28c4512cd030606880c504be190400d808502a60ce425b800f019e0d9c0a783030032160c31c81650182569c5dc8a9f1582007c2b1827715e20372060c00f01a2021406783670032160c31c8165001a0c0c00d8153018a196c37b8339096e053c2c385e90182008c08383a304ea2fdc0728af10e7626b44c288870e2a0832060c00f01a2021406783670032160c31c8165018a097c320801b02a60ce425b814f060603c403b958d042e0654003801f0b26029c018813301ba0e14138951101ca03043a1952681bb003ca7189ad1376269413c84232901031600d808502a60ce406880cf029e0064007800d0b06161c586820329de11dc199806f04f617b431c80c509aa16cc01181070c0a223c10d40d1810a0064007801b001a160c000858702a6053c06b83390906133424f849d0c6e0374586824b08ee028c2f680d1021604241df86f901b604ac097810d02623f4ca1f90de81b700347188e1b1d1e34b42d08e8c81a3160c31b824b01461aa47bd8e611c6238147228e551d1a1b1c06d404985b60124903408580360034000808502360484046c2d10119021600c800f003600342c180010b0e034c2a38a950d5a03d419c863706c6092c05180d1026e1aa4088849f0932144c1dd8b1101c60c04a5e80230109038e125809f01c604d209bce45016e126473941318262092c12b82a1026a2682098cf8305423e62095c4551181041e125800f06ce24e4a86838481eb151cabd40ed801a2f845e58be317ba2fd45ef8bed0376062c2de80df854247a2052c00f003602949718500811b0ac417c80d080bb006c0009482809f2f546128c4d18da06ec8ce4019801a1b4c0068001001e161c083804f00ba04ac00d80ed023e006419c86f50dee023408c8115026213540a7828101ea144c1dd936f07821874a65824f0da211841a18641096e160c19795a70bd2181c1ee85930b66485c0c1800701be04da09ec0af1be504de7c187af069504c600c8107009e017419c800d0dea160c24f94e1029618f4366411589a6032432f408d801a041c095801b00020234907811e811b0454083804f00ba00340468512822b0064083804f00ba0ce400686f501ea1b32046c107022a006c0a7808d05b20cbc0068001001e161c9b78107009e017437b84010036006419c86f5022a042c32084b70256160c0f3849f0bd2197c06486cd0c0e187431e8593074e2a2c2d98077000e037c7118feb1fae241c78e40df81be17ac5c8866714e90456095801b000203b408c40f5a526125c399847309c103b6006920e80bb15642a58114809f041c0958019001e006c006858701ea017432e80ed0262120c2a980dd0672133c2698363029e11dc2f6804f026e40c46d38ff720fe426484b82a1034d04de00c805d0cba003c2c3813101ea154c19c84d30036041c07684cf029e11dc2f684990256013c09b90d1016e41ba09bc01900ba1974098848301ea154c076800f0672133c1b1801b020e134c0a7858708ee17b40068499083a04ac0278137111e04f41d681d9282d04f60078587026203d42a9833909a6006c00c84cf029e11dc2f683c51e8904de0068fd51f5e35c44ba8fce809f003c2c385ed001a04340df804f027a095c7c182a11fa2169c6b9404f801e00344e488bd13aa27644e589c50846013c37f854106ae483c478413181da116c02e80f50032003c00d800d0b06054c06b833902be338c31e82df0d9d03b602e80f5003605140a9838c80bb03d4083812b0032003c00d800d026e0cb413e827f04f604c4367814502a6053c23b8339151612dc26a8473004603b42b1805c828b154c550413784c6033c32d4131801a160c196827b0c7a1b3a07ac1070256006400d800d0b06000408c82df0d9e04dc19c8131154218f40a2827b01e905162928130827b27b432289f0826f041c08a80190a8e04c632d925b01b104ae0068f4a822b006c00680010236048416f82b082270be4a2e410d933e266c3228986820f003419286d28207006c0a9800d00020ac413189c10241))) (q (ReplayFast.packedGroup 6 0x8c00d803f09b2015a01fc0350046006c01f84dd00af0ce40a986ae807f00d422d800f06ce008c00c8583007e0ca4197833302060ce426f804782be48ec2d9863700e900fe2c18353004e008cac280a9008e4db401f4047806a009c007858729560106007801b001a161c0a981510cf100fe2c185b3001e00d41b38027004600340f586050552049c58680c90ced00d6013800f0b0e008c26983390aa2151c2a9800d0036000409094f30bda00d4094804f0c0607f201ac02309a60ce402980270a8e154c006801b00020484a79800f0b0e15442f6803506c604fc037811b05a2091c02785830152029c0248a6f2a9e12c425286032862223c02c803f1ab900d601184d30672151c2a9800d0036000409094f3009e009c0078035234204a201ac02309a60ce42a3855300360004090806f01de009c01184d3067212bc00785870aa2151c2a9800d0036000409094f30bda014c04684a5006a01bc08d82d1048e00642c1803f08fa11ec31c8399051900fe00d802309a60ce42a980010a8e0484037811b05a2091c00785870aa20034a7985ed004e00642c1863f2a9a4bac05180291bad00d601184d32b9d009e011800f00360034000802709a60ce42a985470a0200cea798120804f008c00d802709ba0ce40ab8035002e1aba013c0230032003c00d80010082009c07984df067214c402e8157006a04842808a6f0a964b9c007801b0a02012402d86410cc2017c48985c7056e0b5c01f86fd008e015c019891f1412276c349830e804f0104011800f00360004013865f0cb609fc91b814f0c2649142a5811912260ce409980eb0149009e007801b000201dc013815500fd009e03b8301004d01de011802704fe53bc92d4041808201dc04240418082008c007801b001a000403f81570672025408a8b0c812b01bc00d865b1652215a042c04f001e0bec1d085f480ef0104027806f001e0d9c0118019003600342c18857029e184c9739245152653cc32d8a6f0c72152c2ef85b106721ccc26c80eb00eb074c0834041809e01bc02d80230032003c00d80f1001a137c19c853101b6055c18d850105f617d42ef93f50562171c15b82cf004e2ca4320803f0dfa011c02b8033134a247c5048945008225a202bc00f003603c45168923135a25340208970808f006c0788927148626cc4bb89530083058c0a382f704de07ec938403f801e28ac5038a41006712ec07e402790ae006a011c01b004e011c011831b0066036c19c84d115ed00ce01380f3008e013c00d80010066134402083390aa6046c2bc945c8067008c01380f3008e013c0d185ab0066011c17e80d28067011c027802701e6008c0d0801f014e003c2c3801b001a160c00082b1150a0b4402b80d3022e0efc1ea8033007e054c545404f801a0492011c047009e009c00c809500ea0ce426884d701a6008c00d800d0212045c65c80ce80eb011c01380f3018a011c013800f0036003404280750a0202e4a794075804e021403b8053012a008c0238291009e003c00d800d000201d416083a30ac604a45f98be917ea2f845ee8bdf17d619bc2788bed01da062c277811112a901d601380f3010a01dc029856b012a008c0238019001e00342c180010b6247ec34480c10562050c19782d1059e18fc0548051240601d2060c0950046011c007832905f202a40708568812b011c0278027001e003426d8339012a03042d280db01a219bc03b808523f607ac06e82d105620ca417f80a9111e04a46eb40dd804e03cc0239413009e183401f86a881b7003c00d800d0002161c0ab807b0a020beca7985f50a964e12068c02709b60ce402380f3018b2ca4a2e40c189b60ce4079800f0d0e3cec1d24095804e136c19c804701e60064007801d01821a1c3448f3b13a20254089800d0b0600041588143065e0b44167863f23de0d3402b4095804e136c19c80c1010a011c007801b001a161c280809505f653cc0f4854b2775030601384db0672011c007801b001a161c2d283990182055c280809505f653cc99981e88183009c26d833900a6011c00680c102260ac2060c001065e0b4416793dd23dd011e062801b00020304090802701e6054c19c84db09a2007ca5c80230cea011a062c01b000203040908587001e0efc027802701e603149e4831b034206948d68363041208542f4807d027e054c19c84d109ae19ec384867508be038c06d40c58036000406081211886030401384d108be003c26d836309ae15ac00d8001024203cc0068587246e035c4a594ef076619c433a85ed0496041c2d1802904350306027802701e60064007801b00820314085854d0672136c26b80c119c653bc3388675049652e40d280cf8b0618fc35480cf020e386c0c48e04819f160c31f86a91815031601380b981a601062a38040811b003c6ae82dd1aae35541f28990809f009c027861d007d02160a9801a80ef54f400d404f80ee18740138019003603c400680c1049602144de88bb135e131429380b91cee38a471e86bf0542268c04688ef025a1d043f580c5009e09ac15740c5801e26b40798b09165226cc320853b091d023600d800d0212023205cc0b71c81021601380c101e6187403b8019001e00342c18dfd010a02e46f98df71be2381c6fa83530542136cad683390d123cec02985a5070a37ec8fd84f127b2380a05cc61d001a) (q (ReplayFast.packedGroup 6 0x42c385e50bd2569c18482b1159e04648c2813a802b00040078587077600642248097002a00fc2f285e906120af201fc5830b62003c020830d007e289c4fb894d0b320a3c162403f8082160c2d8800f06c600fc022894512160dbc0318034808b07ac0078363008a247c27e80631ada062c046404586de166401a8063125501060f585830b62003c1b189911332262c49a8599007f2b2401f90bf07ce42c201fc3ed07d6427201cc001001e161c1dd80190036160c2218293088e0d440ca807b0bee07ac0448129230a015a019c023003215cc2b6800f003600340008587007e00cc21f83bb007212ac2898050807300040078587003210fc1dd8041088e01ec2c1844306a203342b6801b001a00e42fb85fb220619e41468325187a1b4c8c2949329b2028c022809117820262022c00f06c6067a01cc001001e161c1dd807b0b060d441b18483001a07ac09f94bf025202340268001001e161c1dd836303d604fc2c18351070200e44c883ad0aca095c6d34039801e0d8c2468035010e00e41864041803215b4006931d003215cc00d800100a100ce0118019003600040298033079a0f4c02395a0806700cc02081eb0046003c00c8053088204a42b9861f087a15b400d8001008a04840238a8f038a0ab44b08969110625ec31d803502820c32022c1eb003215b4007800d0b06013c2619585111e16c406a8bf1008a3692029c023003215cc007801b0002161c1dd804700a3048403780ee808f00cc02081eb003200fc0668483004615b4007800d0b06144c8c98457095604fc0b594bf111e011c094808d009b35b45f88daf009a3762023c019001e160c222838301e60a3453785b08083008c00c800f0036184c92285f5010a024c19293ec806700fc01180190ada003c00d800d0002161c2f285e906121bd42558041248a11041dd85130065010600785870bd200642b9917b01dd00fe01180190ae61aba01cc3e506e227da01ac5611b5d009e13b800f06ce09cca868daa804700642b980230336008c06580c92b8e006c0a8814f03ce008cac2800f01960d9c0648019001a2c340208027006a35c46b68d731aca1b644478a2d088603da01ac01b029e032406580232b0a05440f3800d161a010401380351f8d009e0138035007200fc7f181d70392095c6278189127900fe4cf818d130d00e664590191e8e3dfa01ac00f06ce00640008587111e0e042d38443087e267c4c8899506ee0eec1f5864b2145009e0078367003200042c38027111e0e04221843f07761be412b8db11b0e07641bb402797e237646ae8d950312095c49e4023801e032c1b3801b02a203240a780190b0603a40118661004e079c02082b5006a19dc14684e70736223c2d881831f8e00e46d78d9504ae030a01cc00f06ce00e47a98e5f288e40f201cc00f01860ddc12b8fe2806b003c1b38019001a00042c38035111e17bc2218293088e10fc0c1819507764dec5918825007e169c01c83771f5d00fe0e28001001e161c1dd83671b6202ec1bb4039838a169c2eb8ffd12c1009e3308019001e161c30085e503d6223c013828d0cee00d674580af20dd009e00c80a1033a4fca011c00f003215b400d800d0b0e07b437b84e7141e17a4ad381e7159e082415e843d230a04ec03840198036008c01a803f003203640758c428033003c2c38047004e0ecc2f68019065200e4301888e8073000401180c90036006417c811904fe00fc1928247001e009c02383b3006a0d9c075833900a61be42ad85030b0e17b402e8129009229bc02c4019801e009c02383b3006a0d9c01f802301d60ce402986f9003603242ad85030b0e17b413f80190b060004131865b00a2046401c8055106e18fc364928100be027c03a8a3902520ddc53785a700b10176013800f006a0d9c2c38047076617b401f802301d60ce402980690df1015601c80010046032400d8051023200d4023827f04c6196c007802707660d9c01f80eb0b0e17b42c18b11174a0d5409480c703f900e600080230192006c0288119006a011c13f82630cb6003c01383b3007e03ac19c855b0a06161c2f686b70cde00e45d289e900b900e601f8023003603ac19c800f006a011c064855b0a0611ec00080510232009c1d985870bda00e4197813b01360154094834d28de07f201cc035008e008c13f82630cb6006c01f80eb0672003c064855b0a061adc319866f0002014408c802707660d9c02986f90b0e17b415a81a3279a04cc44780a71a1e480c02c8039006d014601a8047004609fc131865b001e009c1d98367007e03ac19c80530df2006c064855b0a06161c2f6800d009e15e454982b1059e014435b866f03464f34447807280a300d4023865b001e009c1d98367007e008c075833900a61be400d80c90ab6140c2c385ed04fe00642c1863f0d924a0402f805114de01d424280591472169c1bb4075807e008c075833900a6003c2c38047004e0ecc2f6803506ce023497594e3005236ba028c03f004603ac19c8053000201441eb807080bf003c0138047076600fc01180c90b0e17b42d2801700bb223c0948dd2808f008c13f803f0036000407580c90672152c090811b009e15e201fc03f006a008ca70804701dd015e15680bb12c1011e01a805708b6003c1b380230032160c26f84dd008d015e01a803f29c22d54011403f806a) (ReplayFast.packedGroup 6 0x490940378002162a01ac4ab0023004422f4033904652da014d121223d009e0c58cc4804702bc68d402180d63ab200fc1730459006e30a948880330f1c950400f9d7a3ab40078eb6802f0624912401582ee1d6c3af91190f6e206441d881d0155004600083410b922d1c358949c801f08ec70b400d9d8e02bc6f2400b800213ca004c6e5271a135c3644005800a000600c800f0036160c00a800b0886111c21f836306a2007c92280010bee06942b1800d0012004400b894510fe25340308be706de2f9200bc0110032002c22380150886007c007801b248a10fc00085f7034a158c00680090b060d441b18bb713ee22340308bee8023003400480190016111c00a8443003e00042fb81a50ac6003c00d9245042630ea006c001001e006c00c800b088e491400a85df08ed002600c800b088e0054221801f000217dc0d28563001e10fc2c1835106c624d4af8898a8003000400785870032002c21f83bb0036111c92280150886007c1b181eb001200342b18011132224d43c785fd0a42048a008c5a7010d0036004800f003600640058447248a00042c3843f0776110c1b181eb027e005c00a801f042e068413e828300de0e04014821d21e22782004c00f003600640058447248a00042c3843f0776110c1b181eb027e005400f8583001a00448c280090636085c0d0827d05060cb40378d0f0da600dc31c8dd31776020c5364009801e006c00c800b088e49140f580010b0e10fc1dd80150886007c1b1856317e231cc63b800907ce2252008c0190016111c000843f14f2446c005c015003215cc20f800f003616242c180010b0e004400b800b088a11041b18351077600840138613111e008c0d98049038a02740d2821b02ba0354020850511ce25244ab894d12ba09dc26481670a5a1c042a082f501e61a1c32091828047003c0088017004e223c00d8613001600840008587003211041dd8445004602740d2821f0081009e0058011002a003c0f587190095008e2c180190016161c00a8011002e0084000800f08820eec22283510046090410d894912662d7c68740238b06006400585870022005c0108001001e11041dd844506a2003410a81a3065a03cc03782830da618e45a980e71a1d00860078019088211142c185b10b5a060c10a80f30342025c04e81eb111e374c0068001001e161c1dd88251a1e3dd47e386cb2025002e0088017002a006420f800f0036003400085871a0a49140f5888f001606cc0108593004610f41c3839b077604fc0138033025200240a8889510fe22144528875113e2b2c0fa854105ea09d4414913f22c20adc37082b1052a222a019c1eb027e00346ed8d831baa186415090f28013003c0048991126a54d463983e718ed00260078061119a25340048c3f03ae313a013c011001e006c9228019002a07ac00b888f001600840118001087a0222011c583003e1a042d8402183d6003c0008021003e069410d856310fe2534294806117e100860d981eb0032003c00680010b0e10f41dd8021034a086c43f894d0a5201840df82dd1bb6360c6ea80de8043000400c843d01120902005c00f0022006c92281eb002e223c00a80190042002c01181a5003e10f48c28d0f1ba63dd47e390d7202607fc3ee402383d600342c18023003e16b45f88c3f18be313c64680f303ae0a840d0804f1311008e00c839b190d005e00c856d001a1bdc185801680170044007801b248a07ac4478dd3001e004400d924503d6223c00a829b03d6006400d800b110a10f404191851a1d0086008800f003649140f58015003215b400680210ac6008c21e9185055a04a40a886f7111e343c0ff808303922212010c01500320904008800f003649140f5802102a2005c07d402183d600642b6800f001a1bdc4478bf1187e30a462f8c4f191a0a840eb89892a36050c4c24011802a00642b6800f0036003400085870bca17a40e68cc906124c0c00b8021029e283c1dd95a703ce2b3c22482b1041246141b482410022035c25585130276047a011c8b3110600244994011803215b4006824f12960e3c00880ed055a0c844994011802242bc7a88fab1ffa4c6a008c00d104a00440118f831f2a4ce47e5402383021ef43b283e722323d6c680945f2005004663e8d091f7e3db4041818900210086007800d003215b42c385e50bd2005400d8583087a1104922801f22f216c42b1802101ae093c4a58277089e009c61d8c85189a16f42ce40218032110400a843d001e006c92285870bd2007c8bc85630b0616c42f2800d0ada332432984ab04ee2e1c2274017802a00341f140158032003c2c38023006603a400a843d087e110401080170bca17a41848804802f005c00780010046006400a844100f615cc30f843f087a15b40f5812900722a3c0e282ad12e224344b0896912f62ed4186836f006900e600c80150882008c007800100f607ac09485730c3e10fc022813e802f006400a843d00661104010800f0002008c03d85730c3e10fc2b6801b001a160c2c38353079a0f4c0e295a10a26115c94d80d904962b042f48129011a0ab49758962802b00cc00c85830726008c01980e90072000400785870776006400a95d1002e0e2401f81eb027e04a4022c045111e01a2022c023003215b400d800d00021bcc37b84c304c2048406c84ab0a2500fe007801b001a)))) (q (q (ReplayFast.packedGroup 6 0x4994676406f87ce01bc82a411fa5d605e208dceb90b7a3c02080c10120ad03fe23780fe8147028c829411182223f8208ccc590c2e319208bc1bb19d504560578d2c8227186474741118b7a41aa01bc5c3006d04362c884752245031e2de8619018d042e9429026814302dc05041098c2a186481040ab94c602aa083c0af1d0d03be1b892d101de4a62082c0d1209e034430c90c8804302cc01041038b7e3d6a00ec08f0039040630d861720e103fe869905d0c16416207ec3dd077503ee1a0804881ef03ac24f8af681eb14342f840f388e64bf2078c34b06be0f041ef83b881df120c2e9400586820012076c50d02390016016800481030dbc076926080fb020403e40eda5b61eb2073ca6320a903960588e4881c708ac114816e81c302bc70940df837606ba06ec1d72679036e1e3927c81ab1c4445a40d3815e38d2068c6110c2a4142067cf8f015e3842025c04b1c750336a4686150c32377a065cfe50c163fa2064c6190c1e3772061c1990185031e1509328818b35840578d1c80af015c81840198032325a061c0c30c16182483b40c3a0e6184483a40c1a0d6182c83440bb9f1602bc70640b98c2a18647ea407f868601fa05ac32f041502a60248ce6814f01840568e428137090c5bc8b7722c502260158052810b062c87e407fa84e0b84233905880d3494482b4015802a01a4022802280e3565c8a7402380e2008a03bc8130c6243e2038c0b70c6901be409910f0f6e114c1af406b8136029a034c07f00c1012e675918f20990056034800f00960184054806b010a01bc05b8077002a16fc0578d2900e2564200acb6b16da36cc6da850f25a2062c08e848325d636ec00a84ab1b7901be03580690096018405b80af00de349c96884ab1a5d01be00780a900d601a405b80af0096018404280b50c2a003c69285bf0b1e01bc0448dbe816b35ec99a858f1afa02d496886b30c1e120c3bf8d82816b35f46c28475253102ae0578e24815301a4007804b00c201ac05c936b010a02a405b8d9f25a2120c05586150956369a055c0b71b3e16fc2be857f0ef21acc93a8da48153021405c800f00960184034806b26d602a405b80471b7d02a605b80a90c2a02ac64d85cd194102ae0dd822b04464d72054c5bf016e02bc2be857f01521de464d92d10d66120c93a8c9e810b02ac05c800f00960184034806b26d602ec04280b50b7e02bcac88d28817702ac034806b015e349c53d8d22815316fc40d857d0e421d8c3d887cf015102d630a80af1a4e247469740ab816e01a2035c0b9001e01a457d85bf03ae01a402580610d1602d405b80af00d602ac05d8e6d25a2396c2538e7e817701a42df806b015e012c030946325a229ec2558e62817301a40578e2c816b062c89a40ab87ce05242df81d70452089487c40a983760f1c4338179007a0d2c1a3851d047608cc09684c10e9611b2034cd93001e012c03090490c6a415403492d1095240ea051c0b11c7d0276577817880d30f9c34590551fc24b440eb85bf09064754884910b24421ee428f872500d102668eb8d8e80d301a40334095a08a02c471d40898d6634aa042c0af1a45012e056804b012901de0578d1e80af1824817404b8166012a026c4830f92116c882929c8097003c025825b07ce009c38e404b80ee298c0568e388067170419d856700ae01348b484ec804f075c013872300ce03fc0809130804f16fc3bb87cb004e44e2000c5c1000100a61f681dd0065009e08283b0801f00a40138a91005e003c74c40298322003e025800f2b52009e04c8023a0aa02bc737400f8086027403f8099001e009c0118029013201fc04e800f004e02140578ca2810b142c0dd80750afe117c22e8483099a022405186b3011a3b72014c0990ca1009e764850b004e34ec648845f08ba047404284cd1a3635241db823f0051009e28585c50752075c0548cc108be11745488085090612842668ee312d61aac1ef8139004e2aba054c50b0b8a06ec03a80a308be117424184cd011a3b0c042896b0d560edc09c8efa8147142c87a845f1dae3b9c24c84a50b1e072a007c07f013a1cac6f3850b08be117475784990956129423a81cb1d7e163c007409d81460d0c04e40a781423f72051c07f0132028c0528bbd1de615fc05480a71a8902a62dc86b31dfd029e454822924ad029603f8ecc814701fc75c40a1815e38a204fc1bb03124a3c3ce409da8f6512421a83dc813702c405b8e20813302dc021807f142d00a60148d46812f0cfc024407d839a01f204ac0b31a41024e0568e3e812302b46554085879a0212046c3ed232e4c5a044c4a503950216285811d273e0214550408787da077459240858aa24aba041c0b3015a348203fc0b3015a390203bc0b50c9d00a62dc81bb005205e203ac1bb0fb901ce1f2923e8037522c00d86191e1101c611182292335004e1b8943d00261ed2037c1d907ca44b42be84170ef2192c93a406b8c2a095c27d406985de1d5a031c1bb107101661b8805880c33b3402fc0af1bd1017691e83b080b30d6c8d487b908c21f34937845c80af0cec02ac591006d014e19d800480a3152c36440098012116a027c051009e3c1a028c60b0c1e3b52027c6191da10006000925c809b000415f40438002010a025c001239d012600090fe808f000496340458002341a020c001232100fe00091268073) (q (ReplayFast.packedGroup 6 0x141a0833d067e394474180af016e01946934047868201aa01ec00f243d00ee0018301060601e201cc00f0af900de0078812804f009c0644029822a365a013c14b0189009600780808043051424c95e0803f3e740578e1e801f007c010800f002a040a010c8250086044200fcf89003e16fc067401f9f1216f4abe92731f963ee42c08ea48037023c012814f08f1005e00b80a100361c3c05780210112347a00dc0190271005e00b8019802a04f200bc5bb01a5004e202802f0a0e5002006c5bd001a206c12b82a10e221e1c00f9218802303847c8400d8b7a0012005c025011e025c005923500f2444c0ad8413086a4e22005c08f004a002c008800d029e43bca6d95d107a90036104800c8023081c006c08f004a07a41928307038601eca1590ee801702d40f48325286d001631a80e7207600e44b7803b0c3a0044002800d0026002c09081bb24ae0262009c61d001a0cfc024861d001a205487b8015024206ec03181ad028201a2006c00d012a01bc04c400d801a192400981b3002e023c87783c1012a050c9804017802e54c2009c8112232205487b927902ea06b40bd80512a61003609188112232205487b857d0e3e05d40bc81ad21e6061c0c281d50572025409080550135001601c896f002200ec006800500160d0440a90f7002a0d241b78013026a06ec03180df24ae365401b812e802700bc2869593009e118c2e1806324ae3652002c005001b0d0401c896f0022205487b8015002600646c9870f20a2037400640198032495c3878116803300646c64013868200e44b780110092016c0228061015a118c40a90f7002a43cc8f28c61007a4142008c96f002a04fc008800b0026006c03080ad0106009c71d401b868200fc008401381f6004601d896f002a00e40088013027606ec00d802d00ea49543bb8047067e00dc2c68029020100b6a1c943a803700441a18649002a04ec0dd841d003606b4899931b01461dd408c80f72232477c18c401b805a07340ec81010b86102446c85e9087e03f2009c03b12de00e400d80570022012c19f8015010601d404f8013012602b401b81371c8d004e0098c1080af25bc01c803b0022006c02581bb002a00bc286959308be170c24185f1290e0234066404b802a33dc655861119ea03d449f401b92de00e401d80050021004e0dd801500364df401a846101260dbc8d9401180ae02947208013009606ec00887610eba1ec43e790f7026249546c6404b99d6325c0eb805d08c60352009c0130376012c04f811b2369012e5f1862718ae0f9c06d401399d62f4c64b83e70025011e867861720cd00460dd8015284a517c0bc8183045e00441e38055017e1eca008c105208e4fc4008810f0736128c550403b92de00e40258047001600ea027cc9708c6495a01dc03b00ce06ec2e5804e80cf204488c9257023d013e40891190afa1ec46798cab00da4c7caef846b272a18a40c194cd19dd00ee002803b0242018c034404b808e25bc00a80ff0186013c724860b1c89011e824803912de01f4025824b0686011c23f807f0c9200fc85289b0808f00e403e896f00960d040238061004e0124041404b902244640258087102643a440a90f70afa1f3c393877903ae495c1f381292b4a4af489c92670f3a56740dc81b500ce147c29c836d06d60b941348b5d16b61ea2043c811223215f438f8cf100aa00f2013c3e7004d01f6048896e807700b440a90f70afa1c7c20488d9078248c404381bb007601f40d64087a8a232c2042c45f08ba120c23080f0807b204488c881521ee15f43e7871f037643f488a83c7007600f41d780df24f205e40c283e1011603e429182c3268e04b202ac1bb078e00f405e8178807340ac81d8039028e390201cc0850072412472080b10e1e415201cc085007225bc04e805712de024402a80ed021a04742e180a708c607141da81eb010d02764b78015027e02144b78015012211d42b880d126fa413a048c015018102166c9803980720214085405780ae4152042c0890c91015e00a80e4802f062440980170ece1edc0954051902648943db90e903060604a6d81cd06d24d6201cc14900a20d0401c8057205e206c3b180a91e5e463c71b403980a20d044b78015018600e4044804900c202440dd808501262c8c1e0857d21e61c7c15286e8807325bc01c80150186206c3b1814d037649e404e414d97a601b4195412b849e04aa028c00500a100de2c6803680a301440a5c01512dd014607d8051029324ec8154051a0560d049be85f1008214641bf805116461ae20a3c0ad00863b3202ec3e70f7e1f4402e91d4828b1434a018458809f02b407a804e80cb16fc40a87cd21ee204c87487230f6e075c92b9267227204a494483e7257a56943ce8253053e14cc0328067085207ec99241138c1e044a052c0450149050e1ef9244824f182c0934141839a16da09fc0e520a904ee67b861719d9039630b80e4826f12ac09b41398c32034a09bc3e908bd04d667b8c9701ba32fa028c5f100a21462099c4ab0cc101462b5854700a10026255800882630f1c94f886682370f1c6c640cb81961864307901e82230444059811a801b00fc006412f9ba20a846c8412b839a4872064c0c91b3504a61f3910e80ab0d0402a41278b761c3a092c6090e1d040e0818f248107020c69c409381263b2a091c1bb0243) (ReplayFast.packedGroup 4 0x6e00880af009a006471a80cb007a0074127822504ae214c71985f10266138c36b801a809b0044057814b02260122008c04b015e37c470480af17f602bc0018ca7037600443ba90f7223205e4111801c8097012c0578e09009602bc01b803301de3832019c581019e0224019404b809625ba01bc2ab020d00460dd80108063298c0298e4a800f00dc3db8847265e14341ef83c106be4b4c01840019276001c0628001024e007a010c03f009a15ea009c01300410036308800c80930124002404f827a3c6a004c0af194d0006000893b000e0314019804f015e00247cd4033927603141d4800714c6013c70e84ab0be2382c01984e30c1e01cc70c404b8312011a007c3e7009500160078004809f003c092404b801e0162024c00f00ed011e0078070807f003c95e403b801e4452018c00f246100b6007881a803b003c40a401b801e1a9a008c00f0359002e00781b0800f3e640578e1a800700fc001834124e60042001c00f0062001c19d833d0016001c00192bb01ee006a001c007011e0d0400e80e901d600ec001814f0c91000e1a0833d000601ec06c854f09690076047801d2696011c9f180d7005a00ee01d8262808f000c0ad956d00f500c61a0800500d500b607483d8800f011c0188007001e00140a583410092038c0164049801e))) (q (q (ReplayFast.packedGroup 3 0x6057857f0016004402280c503b6000428686590be202e470c85c3265e004c0038e0c8003002c0088045018a076c0678009018a02bc70c8bfb001e00047064009802202bc6f88045018a033c004801b018e007c01980ba80370f9c1e380212601002600180090023002c1a080110082075c4b780270052011c016823b02f61d8c3c38179035608b2008c00b039a004407986132492296cacf40118016075c057896f008e06245ed814b12de002c0eb80af1a62000c0638c8e80170044005801b0096574a00dc011015e006c49d896f002a002c71a8e230c32009401e8e2b04ae00d4719400b809208ac11490ed0015) (ReplayFast.packedGroup 2 0x75c01b400794c617c42868e5709c600ac07d8caf296200c2001c0ab000300040278001000e02bc0018e230086005c71340038002001c00c8003005e14342f8810900721de43d880848007001c02381890002006400581cd015e2ff471a8e2700061864654801d078e00ec3e6803f07be184c68f4007a932)) (q (ReplayFast.packedGroup 1 0x160008fe080070014000c0b300be02bc5318001000637e40038e631c1e00540068e64800f298c00080af1bf2000c2f8850f1cca0a840038d231c1e) (ReplayFast.packedGroup 0 0x46001400180011f29)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44042 : (runProg 6 (evenMask 217) (s44042,get4 s44042 0) p44042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h66 h67 h74 h75 h82 h83 h85 h89 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s44042 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7660 u85 85),(R u65 Z29 65)⟩,⟨(R u32 Z1218 32),Z4570,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,(R Z6754 u74 74),Z2015,Z2015⟩,⟨(R Z2888 u118 118),(R (R (R (R Z7210 u54 54) u74 74) u82 82) u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z353,Z3988,Z7741,Z353⟩,⟨(R u96 Z1446 96),Z4854,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6871,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3099,(R (R (R Z7283 u54 54) u74 74) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u9 Z631 9),Z4170,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1603 96),Z5239,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,(R (R Z7011 u54 54) u118 118),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7482 u54 54) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4366,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1844,(R Z6209 u74 74),Z1844,Z1844⟩,⟨(R u113 Z2509 113),(R (R (R Z7113 u54 54) u85 85) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R Z7563 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3799,(R Z7687 u85 85),(R (R Z190 u66 66) u67 67)⟩,⟨(R u9 Z1260 9),Z4622,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2032 48),(R Z6798 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,(R (R (R Z7227 u74 74) u85 85) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z398,Z4038,Z7773,Z398⟩,⟨Z1484,Z4927,Z1484,Z1484⟩,⟨Z2226,Z6899,Z2226,Z2226⟩,⟨Z3124,(R Z7415 u83 83),Z3124,Z3124⟩⟩,⟨⟨(R Z670 u73 73),Z4218,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1639 32),Z5398,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2351 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3380,(R (R Z7505 u82 82) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4422,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1867,(R (R (R Z6429 u54 54) u83 83) u118 118),Z1867,Z1867⟩,⟨(R (R Z2652 u50 50) u51 51),Z7131,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3615,(R Z7591 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z276,Z3858,(R Z7703 u89 89),Z276⟩,⟨Z1328,Z4686,Z1328,Z1328⟩,⟨(R u112 Z2071 112),(R Z6815 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z471,Z4078,Z7806,Z471⟩,⟨(R u32 Z1530 32),Z5071,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2253 48),Z6936,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3179 u54 54),(R Z7433 u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z739,Z4270,Z739,Z739⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5743,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),Z7075,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,(R Z7522 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4468,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1924,(R (R Z6581 u54 54) u118 118),Z1924,Z1924⟩,⟨(R u113 Z2718 113),Z7154,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3654,(R Z7619 u83 83),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z310,Z3877,(R Z7719 u89 89),Z310⟩,⟨(R u75 Z1405 75),Z4740,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2136,(R Z6836 u89 89),Z2136,Z2136⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7262 u74 74),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z587 u11 11),Z4118,Z7851,(R Z587 u11 11)⟩,⟨Z1570,Z5176,Z1570,Z1570⟩,⟨Z2292,(R (R (R Z6977 u54 54) u85 85) u118 118),Z2292,Z2292⟩,⟨Z3235,Z7452,Z3235,Z3235⟩⟩,⟨⟨Z777,Z4314,Z777,Z777⟩,⟨(R Z1813 u67 67),(R (R Z6081 u54 54) u118 118),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2459 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3495,(R Z7545 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z1173,Z4522,Z1173,Z1173⟩,⟨Z1978,(R Z6736 u85 85),Z1978,Z1978⟩,⟨Z2823,(R (R Z7190 u74 74) u85 85),Z2823,Z2823⟩,⟨Z3703,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3761,(R Z7666 u85 85),Z158⟩,⟨(R u96 Z1232 96),Z4586,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2019,(R Z6760 u74 74),Z2019,Z2019⟩,⟨(R u49 Z2895 49),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z377,Z4002,Z7752,Z377⟩,⟨(R u96 Z1456 96),Z4907,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2206,Z6878,Z2206,Z2206⟩,⟨Z3104,(R Z7287 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z647,Z4186,Z647,Z647⟩,⟨(R u96 Z1607 96),Z5264,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2337,(R (R Z7022 u54 54) u118 118),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7488,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z992,Z4378,Z992,Z992⟩,⟨Z1851,(R Z6305 u89 89),Z1851,Z1851⟩,⟨(R u113 Z2520 113),(R Z7117 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3564,(R (R (R (R Z7573 u54 54) u83 83) u85 85) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3826,(R Z7691 u89 89),(R u65 Z227 65)⟩,⟨(R u9 Z1270 9),Z4638,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u48 Z2041 48),(R Z6802 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2970 u50 50),(R (R Z7231 u74 74) u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z404,Z4052,Z7778,Z404⟩,⟨Z1490,Z5007,Z1490,Z1490⟩,⟨(R u75 Z2230 75),(R (R Z6905 u74 74) u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3133,(R Z7421 u83 83),Z3133,Z3133⟩⟩,⟨⟨Z692,Z4234,Z692,Z692⟩,⟨(R u96 Z1645 96),Z5436,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),(R Z7047 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,(R (R Z7509 u82 82) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R Z1040 u83 83),Z4434,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1871,(R Z6497 u89 89),Z1871,Z1871⟩,⟨Z2673,Z7138,Z2673,Z2673⟩,⟨Z3619,(R Z7599 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z287,Z3862,(R (R (R Z7707 u54 54) u89 89) u118 118),Z287⟩,⟨(R (R Z1355 u82 82) u89 89),Z4702,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2079,(R Z6819 u85 85),Z2079,Z2079⟩,⟨Z3015,(R (R Z7247 u74 74) u89 89),Z3015,Z3015⟩⟩,⟨⟨(R u75 Z544 75),Z4086,Z7817,(R u75 Z544 75)⟩,⟨(R u32 Z1534 32),Z5104,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z6945,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3184 u54 54),(R Z7437 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z747 u11 11),Z4278,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5797,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z7079,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R Z7527 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4482,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1946,Z6665,Z1946,Z1946⟩,⟨Z2789,(R (R Z7158 u54 54) u118 118),Z2789,Z2789⟩,⟨Z3661,(R (R (R Z7625 u54 54) u83 83) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z328,Z3881,(R (R (R Z7724 u54 54) u89 89) u118 118),Z328⟩,⟨(R u32 Z1418 32),Z4747,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2146,Z6840,Z2146,Z2146⟩,⟨Z3075,(R (R (R Z7267 u54 54) u74 74) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u75 Z599 75),Z4128,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1575 32),Z5186,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2303,(R Z6983 u89 89),Z2303,Z2303⟩,⟨Z3251,Z7459,Z3251,Z3251⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4330,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R Z6127 u89 89),Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R Z7101 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3501,(R Z7550 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4536,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1992,Z6740,Z1992,Z1992⟩,⟨(R Z2836 u115 115),(R (R (R Z7197 u54 54) u74 74) u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3715,(R (R Z7642 u85 85) u89 89),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3765,(R Z7676 u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z4596,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2023,(R Z6782 u89 89),Z2023,Z2023⟩,⟨(R u49 Z2904 49),(R (R Z7219 u74 74) u83 83),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z382,Z4014,Z7757,Z382⟩,⟨Z1466,Z4913,Z1466,Z1466⟩,⟨(R Z2213 u11 11),Z6886,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3108,(R (R Z7399 u82 82) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z654,Z4198,Z654,Z654⟩,⟨(R u32 Z1628 32),Z5303,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,(R (R Z7028 u54 54) u118 118),Z2341,Z2341⟩,⟨Z3328,(R (R Z7495 u82 82) u83 83),Z3328,Z3328⟩⟩,⟨⟨Z1001,Z4390,Z1001,Z1001⟩,⟨Z1856,(R (R Z6330 u54 54) u118 118),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z7122 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,(R (R Z7581 u83 83) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z247,Z3830,(R Z7695 u89 89),Z247⟩,⟨Z1309,Z4654,Z1309,Z1309⟩,⟨(R u48 Z2048 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,(R (R Z7235 u74 74) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4060,Z7783,(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5059,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u75 Z2234 75),(R Z6910 u74 74),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3145,(R Z7425 u85 85),Z3145,Z3145⟩⟩,⟨⟨Z697,Z4250,Z697,Z697⟩,⟨(R u96 Z1650 96),Z5537,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,(R Z7052 u74 74),Z2401,Z2401⟩,⟨Z3397,(R (R Z7513 u82 82) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4444,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z6514 u54 54) u89 89) u118 118),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2677 u115 115),Z7143,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3639,(R Z7605 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3868,(R Z7711 u89 89),(R Z294 u66 66)⟩,⟨Z1362,Z4718,Z1362,Z1362⟩,⟨(R u9 Z2093 9),(R Z6828 u85 85),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3025 u51 51),(R (R (R Z7252 u54 54) u74 74) u118 118),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4094,Z7828,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1548 96),Z5145,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6954 u54 54) u82 82) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u110 110),(R Z7441 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u75 Z762 75),Z4288,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1761 u66 66),(R Z5973 u82 82),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2433 112),(R (R Z7083 u82 82) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,(R (R (R Z7534 u54 54) u82 82) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z1151,Z4496,Z1151,Z1151⟩,⟨Z1957,(R Z6718 u83 83),Z1957,Z1957⟩,⟨Z2796,Z7162,Z2796,Z2796⟩,⟨Z3670,(R Z7629 u83 83),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z335,Z3885,(R Z7729 u89 89),Z335⟩,⟨(R u32 Z1425 32),Z4763,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,Z6850,Z2164,Z2164⟩,⟨Z3081,(R Z7274 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,⟨(R u32 Z1579 32),Z5200,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2312,(R (R (R Z6987 u54 54) u89 89) u118 118),Z2312,Z2312⟩,⟨Z3256,Z7467,Z3256,Z3256⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4338,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,Z6155,Z1822,Z1822⟩,⟨(R u112 Z2476 112),(R Z7105 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,(R Z7554 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z1201,Z4550,Z1201,Z1201⟩,⟨Z2001,Z6744,Z2001,Z2001⟩,⟨(R Z2864 u54 54),(R (R (R Z7202 u74 74) u82 82) u83 83),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3721,(R (R (R Z7647 u54 54) u85 85) u118 118),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3773,(R Z7683 u85 85),Z186⟩,⟨(R u96 Z1247 96),Z4606,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2027,(R (R Z6794 u82 82) u85 85),Z2027,Z2027⟩,⟨(R u49 Z2911 49),(R (R Z7223 u74 74) u83 83),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z389,Z4024,Z7768,Z389⟩,⟨Z1477,Z4922,Z1477,Z1477⟩,⟨(R u75 Z2219 75),Z6892,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3115,(R (R (R Z7406 u54 54) u82 82) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z665 u73 73),Z4206,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1633 32),Z5368,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2345 u110 110),Z7034,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3339,(R (R Z7499 u82 82) u83 83),Z3339,Z3339⟩⟩,⟨⟨Z1014,Z4406,Z1014,Z1014⟩,⟨Z1860,(R Z6365 u82 82),Z1860,Z1860⟩,⟨Z2647,(R Z7126 u89 89),Z2647,Z2647⟩,⟨Z3595,(R (R Z7585 u83 83) u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z267,Z3847,(R Z7699 u89 89),Z267⟩,⟨Z1315,Z4670,Z1315,Z1315⟩,⟨(R u112 Z2064 112),(R Z6811 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2994 u121 121),(R (R Z7239 u74 74) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u9 Z462 9),Z4068,Z7796,(R u9 Z462 9)⟩,⟨(R u32 Z1520 32),Z5067,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),(R Z6932 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u121 121),(R (R (R Z7429 u54 54) u85 85) u118 118),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z721 u110 110),Z4262,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1658 96),Z5658,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R Z7071 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R (R (R (R Z7517 u54 54) u82 82) u89 89) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z1100,Z4454,Z1100,Z1100⟩,⟨Z1919,Z6541,Z1919,Z1919⟩,⟨(R u49 Z2694 49),Z7148,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3645,(R (R (R Z7613 u54 54) u83 83) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3873,(R Z7715 u89 89),(R Z299 u66 66)⟩,⟨Z1378,Z4733,Z1378,Z1378⟩,⟨(R Z2130 u121 121),(R Z6832 u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3044,(R Z7258 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4104,(R (R Z7835 u54 54) u118 118),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1558 96),Z5158,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6966 u54 54) u83 83) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,Z7445,Z3222,Z3222⟩⟩,⟨⟨(R u75 Z767 75),Z4302,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1770,(R Z6035 u74 74),Z1770,Z1770⟩,⟨(R u112 Z2437 112),(R Z7089 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,(R Z7539 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z1161,Z4510,Z1161,Z1161⟩,⟨(R (R Z1974 u110 110) u118 118),Z6729,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2813 u51 51),Z7168,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3680,(R (R Z7634 u85 85) u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3978,Z7734,(R Z347 u67 67)⟩,⟨(R u32 Z1432 32),Z4771,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2183 u110 110),Z6863,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3088,(R (R (R Z7278 u54 54) u74 74) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u9 Z624 9),Z4158,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1599 96),Z5216,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2316,(R (R Z6996 u54 54) u118 118),Z2316,Z2316⟩,⟨Z3262,Z7473,Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4350,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,(R (R Z6191 u74 74) u89 89),Z1834,Z1834⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z7109 u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3521,(R (R (R Z7559 u54 54) u82 82) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u32 Z1210 32),Z4562,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,(R (R Z6750 u74 74) u82 82),Z2007,Z2007⟩,⟨Z2873,(R (R Z7206 u74 74) u82 82),Z2873,Z2873⟩,⟨Z3735,(R Z7651 u85 85),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R (R (R Z7662 u54 54) u85 85) u118 118),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),Z4574,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,(R Z6755 u74 74),Z2016,Z2016⟩,⟨(R Z2890 u118 118),(R (R Z7211 u74 74) u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z354,Z3990,Z7747,Z354⟩,⟨(R u96 Z1450 96),Z4861,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z6872,Z2189,Z2189⟩,⟨Z3100,(R (R (R Z7284 u54 54) u74 74) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z634,Z4174,Z634,Z634⟩,⟨(R u96 Z1604 96),Z5241,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2334,(R (R Z7017 u54 54) u118 118),Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7484,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z989,Z4368,Z989,Z989⟩,⟨Z1845,(R (R (R Z6216 u54 54) u74 74) u118 118),Z1845,Z1845⟩,⟨(R u113 Z2510 113),(R Z7114 u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3543,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3820,(R Z7688 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u9 Z1264 9),Z4626,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u48 Z2035 48),(R Z6799 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R (R Z7228 u74 74) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z400,Z4042,Z7774,Z400⟩,⟨Z1485,Z4932,Z1485,Z1485⟩,⟨Z2227,(R Z6902 u74 74),Z2227,Z2227⟩,⟨Z3125,(R Z7416 u83 83),Z3125,Z3125⟩⟩,⟨⟨Z671,Z4222,Z671,Z671⟩,⟨(R u32 Z1642 32),Z5416,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),(R Z7044 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3384,(R (R Z7506 u82 82) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4426,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1868,(R Z6433 u83 83),Z1868,Z1868⟩,⟨Z2665,(R (R Z7132 u54 54) u118 118),Z2665,Z2665⟩,⟨Z3616,(R Z7593 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z277,Z3859,(R Z7704 u89 89),Z277⟩,⟨Z1330,Z4690,Z1330,Z1330⟩,⟨(R u112 Z2073 112),(R Z6816 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,(R (R Z7244 u74 74) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z472,Z4080,(R (R Z7808 u54 54) u118 118),Z472⟩,⟨(R u32 Z1531 32),Z5072,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),Z6937,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3180 u54 54),(R Z7434 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z740,Z4272,Z740,Z740⟩,⟨Z1712,Z5744,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z7076,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,(R Z7524 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4470,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1925,(R (R Z6609 u54 54) u118 118),Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z7155,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3656,(R Z7620 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z320,Z3878,(R Z7720 u89 89),Z320⟩,⟨(R (R Z1408 u83 83) u89 89),Z4742,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2141,(R Z6837 u89 89),Z2141,Z2141⟩,⟨Z3052,(R Z7263 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z588 u11 11),Z4122,Z7852,(R Z588 u11 11)⟩,⟨Z1572,Z5183,Z1572,Z1572⟩,⟨Z2295,(R Z6978 u85 85),Z2295,Z2295⟩,⟨Z3236,Z7453,Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4318,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6111,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),(R Z7097 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3496,(R Z7546 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z1184,Z4526,Z1184,Z1184⟩,⟨Z1988,(R Z6737 u89 89),Z1988,Z1988⟩,⟨Z2833,(R (R Z7191 u74 74) u89 89),Z2833,Z2833⟩,⟨Z3708,(R (R Z7639 u85 85) u89 89),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3762,(R Z7670 u85 85),Z159⟩,⟨(R u96 Z1235 96),Z4588,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,(R Z6761 u74 74),Z2020,Z2020⟩,⟨(R u49 Z2898 49),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z378,Z4006,Z7753,Z378⟩,⟨(R u96 Z1457 96),Z4910,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2210,Z6879,Z2210,Z2210⟩,⟨Z3105,(R Z7288 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z648,Z4190,Z648,Z648⟩,⟨(R u96 Z1608 96),Z5265,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,Z7023,Z2338,Z2338⟩,⟨Z3320,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z993,Z4382,Z993,Z993⟩,⟨Z1852,(R Z6307 u89 89),Z1852,Z1852⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),(R Z7119 u89 89),(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3566,(R (R Z7578 u83 83) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3827,(R (R (R Z7692 u54 54) u89 89) u118 118),(R u65 Z231 65)⟩,⟨(R u9 Z1273 9),Z4642,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u48 Z2044 48),(R Z6803 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2971 u50 50),(R (R Z7232 u74 74) u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z405,Z4054,Z7780,Z405⟩,⟨Z1502,Z5014,Z1502,Z1502⟩,⟨(R u75 Z2231 75),(R (R Z6906 u74 74) u89 89),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3134,(R Z7422 u83 83),Z3134,Z3134⟩⟩,⟨⟨Z693,Z4238,Z693,Z693⟩,⟨(R u96 Z1646 96),Z5441,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),(R Z7049 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3393,(R (R Z7510 u82 82) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z1044,Z4436,Z1044,Z1044⟩,⟨Z1873,(R Z6499 u89 89),Z1873,Z1873⟩,⟨Z2674,Z7139,Z2674,Z2674⟩,⟨Z3620,(R (R (R Z7600 u54 54) u83 83) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z288,Z3863,(R Z7708 u89 89),Z288⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4706,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2083,(R Z6820 u85 85),Z2083,Z2083⟩,⟨Z3018,(R Z7248 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z545 75),Z4088,Z7819,(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),Z5140,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),(R (R Z6946 u82 82) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R Z7438 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z748,Z4280,Z748,Z748⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5800,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z7080,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3458,(R Z7528 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4486,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z1950 u54 54),Z6713,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2790,Z7159,Z2790,Z2790⟩,⟨Z3663,(R (R (R Z7626 u54 54) u83 83) u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z329,Z3882,(R (R (R Z7726 u54 54) u89 89) u118 118),Z329⟩,⟨(R u32 Z1419 32),Z4751,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2156,Z6841,Z2156,Z2156⟩,⟨Z3077,(R Z7270 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R u75 Z600 75),Z4130,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1576 32),Z5194,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2304,(R Z6984 u89 89),Z2304,Z2304⟩,⟨Z3252,Z7460,Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4332,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1819,Z6137,Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R (R (R Z7102 u54 54) u83 83) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3503,(R Z7551 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4538,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1993,Z6741,Z1993,Z1993⟩,⟨(R Z2838 u115 115),(R Z7198 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3716,(R Z7643 u85 85),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3767,(R (R (R Z7678 u54 54) u85 85) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z4598,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2024,Z6784,Z2024,Z2024⟩,⟨(R u49 Z2907 49),(R (R Z7220 u74 74) u83 83),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z383,Z4016,(R (R Z7759 u54 54) u118 118),Z383⟩,⟨Z1471,Z4915,Z1471,Z1471⟩,⟨(R Z2214 u11 11),(R Z6888 u83 83),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3109,(R (R Z7400 u82 82) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z658,Z4200,Z658,Z658⟩,⟨(R u32 Z1629 32),Z5304,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2342 u110 110),(R (R Z7029 u54 54) u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3333,(R (R (R (R Z7496 u54 54) u82 82) u83 83) u118 118),Z3333,Z3333⟩⟩,⟨⟨Z1005,Z4394,Z1005,Z1005⟩,⟨Z1857,(R (R Z6349 u82 82) u83 83),Z1857,Z1857⟩,⟨Z2628,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2628,Z2628⟩,⟨Z3579,(R (R Z7582 u83 83) u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z261,Z3831,(R Z7696 u89 89),Z261⟩,⟨Z1312,Z4658,Z1312,Z1312⟩,⟨(R u48 Z2050 48),(R Z6808 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R (R Z7236 u74 74) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4062,Z7785,(R u9 (R u1 Z423 1) 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5062,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u75 Z2235 75),(R (R (R Z6912 u54 54) u74 74) u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3147,(R Z7426 u85 85),Z3147,Z3147⟩⟩,⟨⟨Z705,Z4254,Z705,Z705⟩,⟨(R u96 Z1652 96),Z5603,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R Z7068 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,(R (R Z7514 u82 82) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z1095,Z4446,Z1095,Z1095⟩,⟨Z1899,(R (R (R Z6516 u54 54) u89 89) u118 118),Z1899,Z1899⟩,⟨(R Z2678 u115 115),Z7145,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3641,(R (R (R Z7607 u54 54) u83 83) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3869,(R Z7712 u89 89),(R Z295 u66 66)⟩,⟨Z1371,Z4722,Z1371,Z1371⟩,⟨(R u9 Z2096 9),(R Z6829 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3031,(R Z7253 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4096,Z7831,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1549 96),Z5146,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),(R Z6956 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7442 u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u75 Z763 75),Z4290,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R Z1762 u66 66),(R Z5977 u83 83),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2434 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,(R Z7535 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z1154,Z4498,Z1154,Z1154⟩,⟨Z1963,(R Z6720 u89 89),Z1963,Z1963⟩,⟨Z2797,(R (R Z7163 u54 54) u118 118),Z2797,Z2797⟩,⟨Z3671,(R Z7631 u83 83),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z336,Z3886,(R Z7730 u89 89),Z336⟩,⟨(R u32 Z1426 32),Z4768,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2165,Z6852,Z2165,Z2165⟩,⟨Z3082,(R Z7275 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R u9 Z619 9),Z4146,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1580 32),Z5202,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,(R Z6989 u89 89),Z2313,Z2313⟩,⟨Z3258,(R (R Z7469 u54 54) u118 118),Z3258,Z3258⟩⟩,⟨⟨Z894,Z4342,Z894,Z894⟩,⟨Z1826,Z6159,Z1826,Z1826⟩,⟨(R u112 Z2481 112),(R Z7106 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3515,(R Z7555 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u32 Z1203 32),Z4554,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2002,Z6745,Z2002,Z2002⟩,⟨Z2865,(R (R (R Z7203 u74 74) u82 82) u85 85),Z2865,Z2865⟩,⟨Z3722,(R Z7648 u85 85),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3774,(R Z7684 u85 85),Z187⟩,⟨Z1250,Z4610,Z1250,Z1250⟩,⟨Z2028,(R (R Z6795 u82 82) u89 89),Z2028,Z2028⟩,⟨(R u49 Z2913 49),(R (R Z7224 u74 74) u83 83),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z391,Z4026,Z7769,Z391⟩,⟨Z1478,Z4923,Z1478,Z1478⟩,⟨Z2223,Z6894,Z2223,Z2223⟩,⟨Z3117,(R Z7408 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R Z666 u73 73),Z4210,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1634 32),Z5374,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2346 u110 110),(R Z7038 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3341,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z1015,Z4410,Z1015,Z1015⟩,⟨Z1863,(R Z6377 u82 82),Z1863,Z1863⟩,⟨Z2648,(R Z7127 u89 89),Z2648,Z2648⟩,⟨Z3596,(R (R Z7586 u83 83) u89 89),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3852,(R (R (R Z7700 u54 54) u89 89) u118 118),(R (R Z270 u2 2) u5 5)⟩,⟨Z1316,Z4674,Z1316,Z1316⟩,⟨(R u112 Z2065 112),(R Z6812 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2995 u121 121),(R (R Z7240 u74 74) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u9 Z463 9),Z4070,Z7799,(R u9 Z463 9)⟩,⟨(R u32 Z1521 32),Z5068,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2247 48),(R Z6933 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3157 u121 121),(R Z7430 u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4264,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5712,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2406 48),Z7072,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,(R (R Z7519 u82 82) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z1101,Z4458,Z1101,Z1101⟩,⟨Z1920,(R (R Z6549 u54 54) u118 118),Z1920,Z1920⟩,⟨(R u49 Z2698 49),Z7149,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3647,(R Z7615 u83 83),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z300,Z3874,(R Z7716 u89 89),Z300⟩,⟨(R Z1383 u11 11),Z4734,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6833 u89 89),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7259 u74 74),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z565,Z4106,Z7837,Z565⟩,⟨(R u96 Z1559 96),Z5160,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),(R Z6969 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3232,Z7446,Z3232,Z3232⟩⟩,⟨⟨(R u75 Z768 75),Z4306,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6057 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2453,(R (R (R Z7090 u54 54) u82 82) u118 118),Z2453,Z2453⟩,⟨Z3489,(R (R (R Z7541 u54 54) u82 82) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z1164,Z4514,Z1164,Z1164⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6731 u74 74),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2815,Z7169,Z2815,Z2815⟩,⟨Z3682,(R (R Z7635 u85 85) u89 89),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3982,Z7735,(R Z348 u67 67)⟩,⟨(R u96 Z1440 96),Z4773,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6867,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3092,(R Z7279 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R u9 Z625 9),Z4162,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1600 96),Z5222,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2318,Z6999,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7475,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z941,Z4354,Z941,Z941⟩,⟨Z1837,(R Z6193 u74 74),Z1837,Z1837⟩,⟨(R u49 Z2499 49),(R Z7110 u85 85),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3524,(R (R (R Z7560 u54 54) u82 82) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u32 Z1212 32),Z4564,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2009,(R (R Z6751 u74 74) u83 83),Z2009,Z2009⟩,⟨Z2876,(R (R Z7207 u74 74) u82 82),Z2876,Z2876⟩,⟨Z3737,(R Z7652 u85 85),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3759,(R Z7663 u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1221 32),Z4578,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,(R Z6758 u74 74),Z2017,Z2017⟩,⟨Z2891,(R (R Z7212 u74 74) u82 82),Z2891,Z2891⟩⟩,⟨⟨Z374,Z3994,Z7748,Z374⟩,⟨(R u96 Z1451 96),Z4904,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2191,Z6873,Z2191,Z2191⟩,⟨Z3101,(R (R (R Z7285 u54 54) u74 74) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u9 Z637 9),Z4178,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1605 96),Z5260,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,Z7018,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7485,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z990,Z4370,Z990,Z990⟩,⟨Z1846,(R Z6221 u74 74),Z1846,Z1846⟩,⟨(R u113 Z2516 113),(R Z7115 u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3559,(R (R Z7568 u83 83) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3821,(R Z7689 u89 89),(R u65 Z221 65)⟩,⟨(R u9 Z1266 9),Z4630,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2038 48),(R Z6800 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,(R (R Z7229 u74 74) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z401,Z4046,Z7775,Z401⟩,⟨Z1486,Z4937,Z1486,Z1486⟩,⟨(R u75 Z2228 75),(R (R Z6903 u74 74) u82 82),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3127,(R (R (R Z7418 u54 54) u83 83) u118 118),Z3127,Z3127⟩⟩,⟨⟨Z676,Z4226,Z676,Z676⟩,⟨(R u96 Z1643 96),Z5423,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),(R Z7045 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3385,(R (R (R (R Z7507 u54 54) u82 82) u85 85) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4430,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1869,(R (R Z6449 u85 85) u89 89),Z1869,Z1869⟩,⟨Z2671,Z7133,Z2671,Z2671⟩,⟨Z3617,(R Z7594 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z281,Z3860,(R Z7705 u89 89),Z281⟩,⟨Z1333,Z4694,Z1333,Z1333⟩,⟨(R u112 Z2074 112),(R Z6817 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,(R (R Z7245 u74 74) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z475,Z4082,(R (R Z7811 u54 54) u118 118),Z475⟩,⟨(R u32 Z1532 32),Z5091,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z6940,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R Z7435 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R Z745 u11 11),Z4274,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1723,Z5745,Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R (R Z7077 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,(R Z7525 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4474,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1929,Z6613,Z1929,Z1929⟩,⟨(R u113 Z2724 113),Z7156,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3658,(R Z7621 u83 83),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3879,(R Z7721 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨Z1413,Z4743,Z1413,Z1413⟩,⟨Z2144,(R Z6838 u89 89),Z2144,Z2144⟩,⟨Z3054,(R Z7264 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R Z590 u11 11),Z4124,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1573 32),Z5184,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2301,(R Z6981 u85 85),Z2301,Z2301⟩,⟨Z3248,Z7454,Z3248,Z3248⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4322,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6115 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),(R Z7098 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3498,(R Z7548 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z1194,Z4530,Z1194,Z1194⟩,⟨Z1989,Z6738,Z1989,Z1989⟩,⟨(R Z2834 u115 115),(R Z7194 u74 74),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3710,(R (R Z7640 u85 85) u89 89),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3763,(R Z7672 u85 85),Z160⟩,⟨(R u96 Z1236 96),Z4590,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,(R Z6762 u74 74),Z2021,Z2021⟩,⟨(R u49 Z2901 49),(R (R Z7217 u74 74) u83 83),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z379,Z4010,(R (R Z7754 u54 54) u118 118),Z379⟩,⟨(R u96 Z1458 96),Z4911,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2211 u11 11),Z6880,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3106,(R Z7290 u74 74),Z3106,Z3106⟩⟩,⟨⟨Z652,Z4194,Z652,Z652⟩,⟨Z1624,Z5266,Z1624,Z1624⟩,⟨Z2339,Z7025,Z2339,Z2339⟩,⟨Z3322,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z995,Z4384,Z995,Z995⟩,⟨Z1853,Z6315,Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R Z7120 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3568,(R (R Z7579 u83 83) u89 89),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3828,(R Z7693 u89 89),(R u65 Z233 65)⟩,⟨(R Z1276 u17 17),Z4646,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u48 Z2045 48),(R Z6804 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2983,(R (R (R (R Z7233 u54 54) u74 74) u85 85) u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4056,Z7781,(R u9 (R u1 Z411 1) 9)⟩,⟨Z1508,Z5057,Z1508,Z1508⟩,⟨Z2232,(R Z6907 u74 74),Z2232,Z2232⟩,⟨Z3135,(R (R Z7423 u85 85) u89 89),Z3135,Z3135⟩⟩,⟨⟨Z694,Z4242,Z694,Z694⟩,⟨(R u96 Z1648 96),Z5459,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),(R Z7050 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,(R (R Z7511 u82 82) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4438,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6501 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2675 u115 115),(R (R Z7140 u54 54) u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3632,(R Z7601 u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z289,Z3864,(R Z7709 u89 89),Z289⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4710,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2084,(R Z6823 u85 85),Z2084,Z2084⟩,⟨(R Z3020 u51 51),(R Z7250 u74 74),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 Z548 75),Z4090,Z7820,(R u75 Z548 75)⟩,⟨(R u96 Z1546 96),Z5143,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R (R Z7439 u54 54) u89 89) u118 118),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R Z749 u11 11),Z4282,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1749,Z5951,Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z7081,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,(R Z7529 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z1148,Z4490,Z1148,Z1148⟩,⟨Z1951,(R Z6714 u74 74),Z1951,Z1951⟩,⟨Z2791,Z7160,Z2791,Z2791⟩,⟨Z3665,(R Z7627 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z330,Z3883,(R Z7727 u89 89),Z330⟩,⟨(R u32 Z1420 32),Z4757,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2159,Z6842,Z2159,Z2159⟩,⟨Z3078,(R Z7272 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R u75 Z601 75),Z4134,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1577 32),Z5197,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2305,(R Z6985 u89 89),Z2305,Z2305⟩,⟨Z3254,Z7464,Z3254,Z3254⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4334,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,Z6139,Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R Z7103 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3505,(R (R (R Z7552 u54 54) u82 82) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R Z1198 u85 85),Z4542,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1996,Z6742,Z1996,Z1996⟩,⟨(R Z2839 u115 115),(R Z7199 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3718,(R Z7644 u85 85),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3769,(R (R (R Z7680 u54 54) u85 85) u118 118),Z184⟩,⟨(R u96 Z1244 96),Z4602,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,Z6787,Z2025,Z2025⟩,⟨(R u49 Z2908 49),(R (R Z7221 u74 74) u83 83),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z385,Z4018,(R (R Z7761 u54 54) u118 118),Z385⟩,⟨Z1473,Z4916,Z1473,Z1473⟩,⟨Z2217,(R Z6889 u85 85),Z2217,Z2217⟩,⟨Z3111,(R Z7403 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z659,Z4202,Z659,Z659⟩,⟨(R u32 Z1630 32),Z5305,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2343 u110 110),(R (R Z7030 u54 54) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3335,(R (R Z7497 u82 82) u83 83),Z3335,Z3335⟩⟩,⟨⟨Z1010,Z4398,Z1010,Z1010⟩,⟨Z1858,(R (R Z6357 u82 82) u89 89),Z1858,Z1858⟩,⟨Z2645,(R Z7124 u89 89),Z2645,Z2645⟩,⟨Z3589,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z262,Z3832,(R Z7697 u89 89),Z262⟩,⟨Z1313,Z4662,Z1313,Z1313⟩,⟨(R u112 Z2058 112),(R Z6809 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,(R (R Z7237 u74 74) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4064,(R (R Z7787 u54 54) u118 118),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5063,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2236,(R Z6913 u74 74),Z2236,Z2236⟩,⟨(R Z3152 u121 121),(R Z7427 u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4258,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1653 96),Z5606,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R Z7069 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,(R (R Z7515 u82 82) u89 89),Z3432,Z3432⟩⟩,⟨⟨Z1096,Z4450,Z1096,Z1096⟩,⟨Z1911,Z6533,Z1911,Z1911⟩,⟨(R u49 Z2692 49),Z7146,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3642,(R Z7608 u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3870,(R (R (R Z7713 u54 54) u89 89) u118 118),(R Z296 u66 66)⟩,⟨Z1373,Z4726,Z1373,Z1373⟩,⟨(R Z2104 u33 33),(R Z6830 u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3032,(R Z7254 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4098,Z7832,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1556 96),Z5147,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),(R Z6957 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7443 u89 89),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z764,Z4294,Z764,Z764⟩,⟨(R Z1763 u66 66),Z6005,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2435 112),(R Z7086 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,(R Z7536 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z1159,Z4502,Z1159,Z1159⟩,⟨(R (R Z1971 u110 110) u118 118),Z6725,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2807,(R (R Z7166 u54 54) u118 118),Z2807,Z2807⟩,⟨Z3672,(R Z7632 u83 83),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z340,Z3974,(R Z7731 u89 89),Z340⟩,⟨(R u32 Z1430 32),Z4769,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z6857,Z2170,Z2170⟩,⟨Z3086,(R Z7276 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z621,Z4150,Z621,Z621⟩,⟨(R u32 Z1581 32),Z5212,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2314,(R Z6990 u89 89),Z2314,Z2314⟩,⟨Z3260,Z7470,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4344,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1827,(R (R Z6185 u74 74) u85 85),Z1827,Z1827⟩,⟨(R u112 Z2483 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3517,(R (R (R Z7557 u54 54) u82 82) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u32 Z1206 32),Z4556,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,Z6747,Z2004,Z2004⟩,⟨(R Z2866 u54 54),(R (R (R Z7204 u74 74) u82 82) u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3724,(R Z7649 u85 85),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3793,(R Z7685 u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨Z1255,Z4614,Z1255,Z1255⟩,⟨Z2029,(R Z6796 u82 82),Z2029,Z2029⟩,⟨Z2946,(R (R Z7225 u74 74) u83 83),Z2946,Z2946⟩⟩,⟨⟨Z392,Z4030,Z7770,Z392⟩,⟨Z1482,Z4924,Z1482,Z1482⟩,⟨(R u75 Z2224 75),(R (R Z6896 u54 54) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3118,(R Z7410 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R Z667 u73 73),Z4212,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1637 32),Z5383,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2349 48),(R (R Z7040 u74 74) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3351,(R (R Z7502 u82 82) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z1034,Z4414,Z1034,Z1034⟩,⟨Z1864,(R (R (R Z6381 u54 54) u82 82) u118 118),Z1864,Z1864⟩,⟨(R (R Z2650 u50 50) u51 51),Z7128,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3613,(R (R Z7587 u83 83) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3854,(R Z7701 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1317,Z4678,Z1317,Z1317⟩,⟨(R u112 Z2067 112),(R (R (R Z6813 u54 54) u83 83) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2996 u121 121),(R (R Z7241 u74 74) u89 89),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u9 Z465 9),Z4074,Z7801,(R u9 Z465 9)⟩,⟨(R u32 Z1522 32),Z5069,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),(R Z6934 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3164,(R Z7431 u85 85),Z3164,Z3164⟩⟩,⟨⟨Z724,Z4266,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5727,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2407 48),Z7073,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R (R Z7520 u82 82) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1112,Z4462,Z1112,Z1112⟩,⟨Z1922,Z6557,Z1922,Z1922⟩,⟨(R u49 Z2699 49),Z7150,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3649,(R Z7617 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z308,Z3875,(R Z7717 u89 89),Z308⟩,⟨(R Z1385 u11 11),Z4736,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R (R Z6834 u54 54) u89 89) u118 118),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7260 u54 54) u74 74) u118 118),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z579,Z4110,Z7838,Z579⟩,⟨(R u96 Z1560 96),Z5163,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3233,Z7449,Z3233,Z3233⟩⟩,⟨⟨(R u75 Z769 75),Z4310,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6059 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z7091 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3491,(R Z7542 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z1167,Z4516,Z1167,Z1167⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6734 u82 82),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2821,Z7171,Z2821,Z2821⟩,⟨Z3683,(R (R Z7636 u85 85) u89 89),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3984,(R (R Z7736 u54 54) u118 118),(R Z349 u67 67)⟩,⟨(R u96 Z1444 96),Z4779,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z6869 u54 54) u118 118),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3093,(R Z7280 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,⟨(R u96 Z1601 96),Z5236,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2319,(R (R Z7004 u54 54) u118 118),Z2319,Z2319⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7478,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4358,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1840,(R Z6205 u74 74),Z1840,Z1840⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7111 u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3525,(R Z7561 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u32 Z1215 32),Z4566,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,(R (R Z6752 u74 74) u85 85),Z2010,Z2010⟩,⟨Z2885,(R (R Z7208 u74 74) u82 82),Z2885,Z2885⟩,⟨Z3739,(R (R (R Z7655 u54 54) u85 85) u118 118),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3760,(R Z7665 u85 85),Z141⟩,⟨(R u96 Z1229 96),Z4582,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,(R (R (R Z6759 u54 54) u74 74) u118 118),Z2018,Z2018⟩,⟨(R Z2892 u118 118),(R (R Z7214 u74 74) u82 82),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z375,Z3998,Z7750,Z375⟩,⟨(R u96 Z1452 96),Z4906,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,(R (R Z6874 u54 54) u118 118),Z2203,Z2203⟩,⟨Z3103,(R (R (R Z7286 u54 54) u74 74) u118 118),Z3103,Z3103⟩⟩,⟨⟨Z646,Z4182,Z646,Z646⟩,⟨(R u96 Z1606 96),Z5263,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2336,Z7019,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7487,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z991,Z4374,Z991,Z991⟩,⟨Z1850,(R Z6293 u82 82),Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R Z7116 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3561,(R (R Z7570 u83 83) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3823,(R Z7690 u89 89),(R u65 Z225 65)⟩,⟨Z1267,Z4634,Z1267,Z1267⟩,⟨(R u48 Z2039 48),(R (R (R Z6801 u54 54) u82 82) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2968 u50 50),(R (R Z7230 u74 74) u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z403,Z4050,(R (R Z7777 u54 54) u118 118),Z403⟩,⟨Z1489,Z4945,Z1489,Z1489⟩,⟨Z2229,(R (R Z6904 u74 74) u83 83),Z2229,Z2229⟩,⟨Z3131,(R Z7419 u83 83),Z3131,Z3131⟩⟩,⟨⟨Z678,Z4230,Z678,Z678⟩,⟨(R u96 Z1644 96),Z5432,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),(R Z7046 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3388,(R (R Z7508 u82 82) u85 85),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4432,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1870,(R (R (R Z6474 u54 54) u85 85) u118 118),Z1870,Z1870⟩,⟨Z2672,Z7135,Z2672,Z2672⟩,⟨Z3618,(R Z7595 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z282,Z3861,(R Z7706 u89 89),Z282⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4698,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2076 112),(R (R Z6818 u85 85) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R (R Z7246 u74 74) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z478,Z4084,Z7813,Z478⟩,⟨(R u32 Z1533 32),Z5100,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),(R (R Z6941 u54 54) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3182 u54 54),(R Z7436 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z746 u11 11),Z4276,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5746,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z7078,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,(R (R (R Z7526 u54 54) u82 82) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4478,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1931,Z6641,Z1931,Z1931⟩,⟨Z2787,Z7157,Z2787,Z2787⟩,⟨Z3660,(R (R (R Z7623 u54 54) u83 83) u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3880,(R Z7722 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),Z4746,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2145,Z6839,Z2145,Z2145⟩,⟨Z3073,(R Z7265 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z591,Z4126,Z591,Z591⟩,⟨(R u32 Z1574 32),Z5185,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2302,(R Z6982 u89 89),Z2302,Z2302⟩,⟨Z3249,Z7455,Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4326,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6123 u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2469 48),(R Z7099 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3500,(R Z7549 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4534,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1990,Z6739,Z1990,Z1990⟩,⟨(R Z2835 u115 115),(R Z7195 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3713,(R (R Z7641 u85 85) u89 89),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3764,(R Z7674 u85 85),Z161⟩,⟨(R u96 Z1238 96),Z4594,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2022,(R Z6781 u85 85),Z2022,Z2022⟩,⟨(R u49 Z2902 49),(R (R Z7218 u74 74) u83 83),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z380,Z4012,Z7755,Z380⟩,⟨Z1463,Z4912,Z1463,Z1463⟩,⟨(R Z2212 u11 11),(R Z6884 u74 74),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3107,(R Z7291 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z653,Z4196,Z653,Z653⟩,⟨(R u32 Z1627 32),Z5267,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2340,(R (R Z7027 u54 54) u118 118),Z2340,Z2340⟩,⟨Z3326,(R (R Z7491 u82 82) u83 83),Z3326,Z3326⟩⟩,⟨⟨Z999,Z4386,Z999,Z999⟩,⟨Z1854,Z6317,Z1854,Z1854⟩,⟨(R u113 Z2551 113),(R Z7121 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3569,(R (R Z7580 u83 83) u89 89),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3829,(R Z7694 u89 89),(R u65 Z238 65)⟩,⟨Z1307,Z4650,Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R Z6805 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,(R (R Z7234 u74 74) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4058,(R (R Z7782 u54 54) u118 118),(R u9 (R u1 Z414 1) 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5058,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u75 Z2233 75),(R Z6908 u74 74),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3141,(R Z7424 u85 85),Z3141,Z3141⟩⟩,⟨⟨Z695,Z4246,Z695,Z695⟩,⟨(R u96 Z1649 96),Z5492,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R Z7051 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,(R (R Z7512 u82 82) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4442,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6509 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2676 u115 115),Z7141,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3633,(R Z7603 u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z293,Z3866,(R Z7710 u89 89),Z293⟩,⟨Z1360,Z4714,Z1360,Z1360⟩,⟨(R u9 Z2087 9),(R Z6825 u85 85),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3023 u51 51),(R Z7251 u74 74),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 Z557 75),Z4092,Z7822,(R u75 Z557 75)⟩,⟨(R u96 Z1547 96),Z5144,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),(R Z6953 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3206 u118 118),(R Z7440 u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u75 Z761 75),Z4286,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1760 u66 66),Z5955,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2432 112),(R (R Z7082 u82 82) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,(R Z7533 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z1149,Z4494,Z1149,Z1149⟩,⟨Z1954,(R Z6717 u82 82),Z1954,Z1954⟩,⟨Z2795,Z7161,Z2795,Z2795⟩,⟨Z3668,(R Z7628 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z334,Z3884,(R Z7728 u89 89),Z334⟩,⟨(R u32 Z1424 32),Z4761,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2162,Z6844,Z2162,Z2162⟩,⟨Z3080,(R (R (R Z7273 u54 54) u74 74) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R Z617 u74 74),Z4138,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),Z5198,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2311,(R Z6986 u89 89),Z2311,Z2311⟩,⟨Z3255,Z7466,Z3255,Z3255⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4336,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,(R (R Z6149 u54 54) u118 118),Z1821,Z1821⟩,⟨(R u112 Z2475 112),(R Z7104 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3506,(R Z7553 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4546,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1998,(R (R Z6743 u54 54) u118 118),Z1998,Z1998⟩,⟨Z2840,(R Z7200 u74 74),Z2840,Z2840⟩,⟨Z3719,(R Z7645 u85 85),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3771,(R (R (R Z7681 u54 54) u85 85) u118 118),Z185⟩,⟨(R u96 Z1245 96),Z4604,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2026,(R (R Z6793 u82 82) u83 83),Z2026,Z2026⟩,⟨(R u49 Z2910 49),(R (R (R (R Z7222 u54 54) u74 74) u83 83) u118 118),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z386,Z4022,Z7764,Z386⟩,⟨Z1476,Z4921,Z1476,Z1476⟩,⟨Z2218,(R Z6890 u89 89),Z2218,Z2218⟩,⟨Z3112,(R Z7404 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z660,Z4204,Z660,Z660⟩,⟨(R u32 Z1631 32),Z5306,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2344 u110 110),Z7032,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3337,(R (R Z7498 u82 82) u83 83),Z3337,Z3337⟩⟩,⟨⟨Z1011,Z4402,Z1011,Z1011⟩,⟨Z1859,(R (R Z6359 u82 82) u89 89),Z1859,Z1859⟩,⟨Z2646,(R Z7125 u89 89),Z2646,Z2646⟩,⟨Z3591,(R (R Z7584 u83 83) u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z263,Z3842,(R Z7698 u89 89),Z263⟩,⟨Z1314,Z4666,Z1314,Z1314⟩,⟨(R u112 Z2061 112),(R Z6810 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2993 u121 121),(R (R Z7238 u74 74) u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4066,Z7792,(R u9 (R u1 Z426 1) 9)⟩,⟨Z1519,Z5065,Z1519,Z1519⟩,⟨Z2242,(R Z6914 u74 74),Z2242,Z2242⟩,⟨(R Z3153 u121 121),(R Z7428 u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4260,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1655 96),Z5636,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),(R Z7070 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R (R Z7516 u82 82) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z1098,Z4452,Z1098,Z1098⟩,⟨Z1918,Z6535,Z1918,Z1918⟩,⟨(R u49 Z2693 49),(R (R Z7147 u54 54) u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3644,(R Z7611 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3872,(R Z7714 u89 89),(R Z298 u66 66)⟩,⟨Z1375,Z4730,Z1375,Z1375⟩,⟨Z2110,(R Z6831 u89 89),Z2110,Z2110⟩,⟨Z3035,(R Z7257 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4102,(R (R Z7833 u54 54) u118 118),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1557 96),Z5150,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),(R Z6965 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,Z7444,Z3211,Z3211⟩⟩,⟨⟨Z765,Z4298,Z765,Z765⟩,⟨Z1765,Z6029,Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R Z7087 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,(R Z7537 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z1160,Z4506,Z1160,Z1160⟩,⟨(R Z1972 u110 110),(R (R Z6726 u54 54) u118 118),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2810 u51 51),Z7167,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3675,(R (R Z7633 u85 85) u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z346,Z3976,(R Z7732 u89 89),Z346⟩,⟨(R u32 Z1431 32),Z4770,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2176,Z6859,Z2176,Z2176⟩,⟨Z3087,(R Z7277 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,⟨(R u32 Z1582 32),Z5214,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2315,(R Z6991 u89 89),Z2315,Z2315⟩,⟨Z3261,Z7472,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4346,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R (R Z6189 u74 74) u89 89),Z1828,Z1828⟩,⟨(R u112 Z2485 112),(R Z7108 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3519,(R (R (R Z7558 u54 54) u82 82) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u32 Z1209 32),Z4558,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2006,(R Z6749 u74 74),Z2006,Z2006⟩,⟨Z2872,(R (R Z7205 u74 74) u82 82),Z2872,Z2872⟩,⟨Z3733,(R Z7650 u85 85),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3794,(R Z7686 u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨(R u9 Z1257 9),Z4618,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2030,(R Z6797 u82 82),Z2030,Z2030⟩,⟨Z2958,(R (R Z7226 u74 74) u83 83),Z2958,Z2958⟩⟩,⟨⟨Z395,Z4034,(R (R Z7771 u54 54) u118 118),Z395⟩,⟨Z1483,Z4926,Z1483,Z1483⟩,⟨(R u75 Z2225 75),Z6897,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3121,(R (R Z7412 u83 83) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z669 u73 73),Z4214,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1638 32),Z5385,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),(R (R Z7041 u74 74) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3378,(R (R Z7503 u82 82) u85 85),Z3378,Z3378⟩⟩,⟨⟨Z1035,Z4418,Z1035,Z1035⟩,⟨Z1865,(R Z6425 u83 83),Z1865,Z1865⟩,⟨(R (R Z2651 u50 50) u51 51),Z7130,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3614,(R Z7590 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z275,Z3855,(R Z7702 u89 89),Z275⟩,⟨Z1327,Z4682,Z1327,Z1327⟩,⟨(R u112 Z2070 112),(R Z6814 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2997 u121 121),(R (R Z7242 u74 74) u89 89),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u9 Z469 9),Z4076,Z7804,(R u9 Z469 9)⟩,⟨(R u32 Z1523 32),Z5070,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),(R Z6935 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,(R Z7432 u85 85),Z3165,Z3165⟩⟩,⟨⟨Z738,Z4268,Z738,Z738⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),Z7074,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,(R (R Z7521 u82 82) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R Z1121 u54 54),Z4466,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1923,Z6569,Z1923,Z1923⟩,⟨(R u49 Z2700 49),(R (R Z7153 u54 54) u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3651,(R (R (R Z7618 u54 54) u83 83) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z309,Z3876,(R (R (R Z7718 u54 54) u89 89) u118 118),Z309⟩,⟨(R u75 Z1396 75),Z4737,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6835 u89 89),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7261 u74 74),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z580,Z4114,Z7850,Z580⟩,⟨(R u96 Z1561 96),Z5173,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),(R Z6974 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,Z7451,Z3234,Z3234⟩⟩,⟨⟨Z774,Z4312,Z774,Z774⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6065,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R Z7092 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,(R Z7544 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z1172,Z4518,Z1172,Z1172⟩,⟨Z1977,(R Z6735 u83 83),Z1977,Z1977⟩,⟨Z2822,Z7172,Z2822,Z2822⟩,⟨Z3684,(R (R Z7637 u85 85) u89 89),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3986,Z7739,(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),Z4804,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6870,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3094,(R Z7281 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u9 Z630 9),Z4166,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1602 96),Z5237,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2332,Z7007,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7479 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4362,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1843,(R Z6206 u74 74),Z1843,Z1843⟩,⟨(R u113 Z2507 113),(R Z7112 u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,(R Z7562 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u32 Z1216 32),Z4568,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2013,(R (R Z6753 u74 74) u89 89),Z2013,Z2013⟩,⟨(R Z2887 u118 118),(R (R Z7209 u74 74) u82 82),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3741,(R Z7659 u85 85),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44042 ok44042)
