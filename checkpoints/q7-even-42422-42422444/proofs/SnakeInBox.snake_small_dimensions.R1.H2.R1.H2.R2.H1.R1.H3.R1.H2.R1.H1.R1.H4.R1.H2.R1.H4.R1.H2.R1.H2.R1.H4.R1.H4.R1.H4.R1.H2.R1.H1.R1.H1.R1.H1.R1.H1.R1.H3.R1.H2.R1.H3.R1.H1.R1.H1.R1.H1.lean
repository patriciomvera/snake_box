import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s20627 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 10805788698) (lf 548875) (lf 548875)) (node (lf 16376103093) (lf 1107963581577969678) (lf 16376103093) (lf 16376103093)) (node (lf 15638241477) (lf 891820485607211076) (lf 15638241477) (lf 15638241477)) (lf 3252619)) (node (node (lf 114910844559503) (lf 639585921125171208) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094009373) (lf 115459861659686) (lf 4094009373) (lf 4094009373)) (lf 1684415537855774774) (lf 810737553593761820)) (node (node (lf 1302559) (lf 639588115316588556) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1107967979624480790) (lf 1646665) (lf 1646665)) (lf 3252619) (lf 900818892459933748)) (node (node (lf 1342104577880981514) (lf 8560235083095773691916) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 103367511432038939215052822) (lf 945863679390810148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3522871) (lf 6862900443329807499280))) (node (node (node (lf 84122371432581) (lf 747686059164614682) (lf 84122371432581) (lf 84122371432581)) (node (lf 855785096552431766) (lf 9002956941965119864846) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 132506789159081) (lf 1126008766681940038) (lf 132506789159081) (lf 132506789159081)) (lf 3383707)) (node (node (lf 1252047979033067543) (lf 6124994647185017716744) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309023) (lf 134153572876356) (lf 4228309023) (lf 4228309023)) (lf 136905775456441) (lf 837759151492251678)) (node (node (lf 270361) (lf 127552744914956) (lf 270361) (lf 270361)) (node (lf 1044949476249747592) (lf 9076897045045469675542) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3440913) (lf 900822190994817082)) (node (node (lf 12617883788) (lf 115458251046926) (lf 12617883788) (lf 12617883788)) (node (lf 8120901705) (lf 1108013059601661988) (lf 8120901705) (lf 8120901705)) (lf 3211591) (lf 6641584557038233780252))) (node (node (node (lf 221195) (lf 891803996489564198) (lf 221195) (lf 221195)) (node (lf 12416639157) (lf 107762206408726) (lf 12416639157) (lf 12416639157)) (lf 1966254) (lf 819744752043212816)) (node (node (lf 84628054252200188107210760) (lf 1098953083654012936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466977) (lf 16778215532) (lf 466977) (lf 466977)) (lf 68727732019293) (lf 837761900606865448)) (node (node (lf 100617059377319) (lf 7748326142271943819276) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712329) (lf 891797393312727066) (lf 1712329) (lf 1712329)) (lf 3490077) (lf 1135017068199903304)) (node (node (lf 3288719377) (lf 9224047654872394416142) (lf 3288719377) (lf 3288719377)) (node (lf 8389369885) (lf 9224263840848648126502) (lf 8389369885) (lf 8389369885)) (lf 3342675) (lf 9298113875234985246772))) (node (node (node (lf 43433863667727) (lf 76974940848136) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949019) (lf 134150754304026) (lf 67623924949019) (lf 67623924949019)) (lf 66528305913909) (lf 783715955561054232)) (node (node (lf 102814874558611) (lf 7748515291257270468616) (lf 102814874558611) (lf 102814874558611)) (node (lf 680003) (lf 1044917583901655062) (lf 680003) (lf 680003)) (lf 17114783967) (lf 963864889196724268)) (node (node (lf 128105521160329) (lf 882782497342373900) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135158341) (lf 1107970178648211482) (lf 64327135158341) (lf 64327135158341)) (lf 3326247) (lf 1144031964036055126)) (node (node (lf 16174686353) (lf 1098956382188896270) (lf 16174686353) (lf 16174686353)) (node (lf 778321) (lf 1098987168514752562) (lf 778321) (lf 778321)) (lf 3211625) (lf 88520081686540)))) (node (node (node (node (lf 1335443) (lf 1318962) (lf 1335443) (lf 1335443)) (node (lf 65424767508503) (lf 8560172033800502018062) (lf 65424767508503) (lf 65424767508503)) (node (lf 66528037642313) (lf 1044942872938086468) (lf 66528037642313) (lf 66528037642313)) (lf 3473785)) (node (node (lf 7674638256168252850312) (lf 9127100424) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107373) (lf 135251071254566) (lf 12685107373) (lf 12685107373)) (lf 140204310192311) (lf 900805692213452828)) (node (node (lf 86441664369572614550798350) (lf 8559928838321111941132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259970569) (lf 7748524306153106620438) (lf 57729259970569) (lf 57729259970569)) (lf 3318163) (lf 1080962877555081268)) (node (node (lf 1342130966965370890) (lf 9003056020057410568204) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 135804116164759) (lf 1107993268392067108) (lf 135804116164759) (lf 135804116164759)) (lf 3408193) (lf 6198817661073102192664))) (node (node (node (lf 110511187435657) (lf 945844442769276954) (lf 110511187435657) (lf 110511187435657)) (node (lf 1107989974220062870) (lf 9003056021156922195982) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1080992018976014504) (lf 1098993765584830546) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539327)) (node (node (lf 100615985504407) (lf 8559964864919107715080) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325111) (lf 134153707094086) (lf 12819325111) (lf 12819325111)) (lf 1153058410315186360) (lf 89620801503262)) (node (node (lf 1319065) (lf 137448349712396) (lf 1319065) (lf 1319065)) (node (lf 14027366541) (lf 891797393312612378) (lf 14027366541) (lf 14027366541)) (lf 3211543) (lf 963872580610580538)) (node (node (lf 3154436111) (lf 135249460641806) (lf 3154436111) (lf 3154436111)) (node (lf 16846151891) (lf 882796790993535014) (lf 16846151891) (lf 16846151891)) (lf 3424585) (lf 6715371534432717832222))) (node (node (node (lf 1206988891270258698) (lf 108862456250418) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416622761) (lf 10067214358) (lf 12416622761) (lf 12416622761)) (lf 13577380161131920359472) (lf 89619861979152)) (node (node (lf 101165808427158) (lf 7748380183268449107976) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564857) (lf 6125012669280108625942) (lf 1564857) (lf 1564857)) (lf 114852675792886373586534460) (lf 963862690173468712)) (node (node (lf 100067236438178) (lf 747674506507878412) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027399313) (lf 7305793443383040573466) (lf 14027399313) (lf 14027399313)) (lf 3473695) (lf 117653516173379)) (node (node (lf 3288670225) (lf 8559982882616152113166) (lf 3288670225) (lf 3288670225)) (node (lf 6376054815) (lf 1107976775717978150) (lf 6376054815) (lf 6376054815)) (lf 3473751) (lf 74769206878216))) (node (node (node (lf 10604380303) (lf 8559919828922833928200) (lf 10604380303) (lf 10604380303)) (node (lf 104466222637210) (lf 409636) (lf 104466222637210) (lf 104466222637210)) (lf 139104933028053) (lf 900809545872900120)) (node (node (lf 12550660251) (lf 9002902895471056437256) (lf 12550660251) (lf 12550660251)) (node (lf 178126521409602) (lf 747680004871340054) (lf 178126521409602) (lf 178126521409602)) (lf 1056893) (lf 810743601377476654)) (node (node (lf 1044936279962468488) (lf 76973062111244) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14295908548) (lf 891803990382395428) (lf 14295908548) (lf 14295908548)) (lf 3195179) (lf 1144050655733727352)) (node (node (lf 168229171806259) (lf 7231871352502177021966) (lf 168229171806259) (lf 168229171806259)) (node (lf 1827025) (lf 115455969345586) (lf 1827025) (lf 1827025)) (lf 3342701) (lf 10805690382)))) (node (node (node (node (lf 13221601413) (lf 15570575464) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 9224254820455253835790) (lf 30239992635415) (lf 30239992635415)) (node (lf 1621357445551554600) (lf 9224471022924181962820) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3219847)) (node (node (lf 14161240211) (lf 115457848393736) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 15570108466) (lf 12684992669) (lf 12684992669)) (lf 1144050111280234678) (lf 1116982328255512604)) (node (node (lf 122606218076311) (lf 82472767504396) (lf 122606218076311) (lf 122606218076311)) (node (lf 128106595147973) (lf 9076689879462610255894) (lf 128106595147973) (lf 128106595147973)) (lf 3482023) (lf 900819991971561526)) (node (node (lf 3020201997) (lf 1125976880844734476) (lf 3020201997) (lf 3020201997)) (node (lf 999917328870719638) (lf 108858899480612) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522881) (lf 6862900447727854010392))) (node (node (node (lf 900812294115631236) (lf 91270269943844) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825655833) (lf 1125977980356362254) (lf 3825655833) (lf 3825655833)) (node (lf 1007723) (lf 1108019656671527020) (lf 1007723) (lf 1007723)) (lf 734170311808974864)) (node (node (lf 118209782210711) (lf 8559982879317617229832) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 14093746258) (lf 12819292319) (lf 12819292319)) (lf 1702429936633856058) (lf 1080953531370700830)) (node (node (lf 160531650773029) (lf 675616913275142156) (lf 160531650773029) (lf 160531650773029)) (node (lf 1504253957957607438) (lf 1098962979258662938) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 3424537) (lf 109962102161480)) (node (node (lf 105015105872015) (lf 6124994650483552600078) (lf 105015105872015) (lf 105015105872015)) (node (lf 16846151835) (lf 1098969576328544294) (lf 16846151835) (lf 16846151835)) (lf 3440975) (lf 7895981169550786134046))) (node (node (node (lf 11611021453) (lf 1044943976006484038) (lf 11611021453) (lf 11611021453)) (node (lf 16711622825) (lf 10335059994) (lf 16711622825) (lf 16711622825)) (lf 16577896691) (lf 1080953530431176720)) (node (node (lf 17044376608779) (lf 9224119709167897591816) (lf 17044376608779) (lf 17044376608779)) (node (lf 1548465) (lf 9002704744784033169430) (lf 1548465) (lf 1548465)) (lf 140754468896956) (lf 783720904101576748)) (node (node (lf 57727112241189) (lf 945832893064970252) (lf 57727112241189) (lf 57727112241189)) (node (lf 185823102918722) (lf 891797395863027738) (lf 185823102918722) (lf 185823102918722)) (lf 3195173) (lf 138549404860494)) (node (node (lf 11879702697) (lf 9224065669270903930894) (lf 11879702697) (lf 11879702697)) (node (lf 1827031) (lf 945863679390810162) (lf 1827031) (lf 1827031)) (lf 3473761) (lf 1044909887320236040))) (node (node (node (lf 9346855575561) (lf 5682236760618164142088) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 15570108452) (lf 1548349) (lf 1548349)) (lf 9150688575524852891828) (lf 1080953530968047640)) (node (node (lf 10478020867438799962124) (lf 9076842994153359736840) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 8560036930209727168534) (lf 1630279) (lf 1630279)) (lf 2105597) (lf 95668451000366)) (node (node (lf 7181033517) (lf 8560172032700990390284) (lf 7181033517) (lf 7181033517)) (node (lf 48934106587207) (lf 108856349179940) (lf 48934106587207) (lf 48934106587207)) (lf 3326251) (lf 6346364587667236257808)) (node (node (lf 64325524299827) (lf 9002758783581515202574) (lf 64325524299827) (lf 64325524299827)) (node (lf 140752388227232) (lf 1108013059601662002) (lf 140752388227232) (lf 140752388227232)) (lf 3441009) (lf 78073983025166)))) (node (node (node (node (lf 40134926016521) (lf 16778535034) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407757334) (lf 9076689875064563744782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136904835899561) (lf 1044943972449714246) (lf 136904835899561) (lf 136904835899561)) (lf 3441021)) (node (node (lf 47830836387863) (lf 135249057988616) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 16778215474) (lf 4228341815) (lf 4228341815)) (lf 113643749955258445145505848) (lf 783715955963707422)) (node (node (lf 8191210140627843072142) (lf 9395650572) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595131529) (lf 9076743922658138800150) (lf 128106595131529) (lf 128106595131529)) (lf 3244301) (lf 1080963977066709046)) (node (node (lf 103365905588364) (lf 91268994875406) (lf 103365905588364) (lf 103365905588364)) (node (lf 5973401673) (lf 1044950569250865188) (lf 5973401673) (lf 5973401673)) (lf 3260741) (lf 9371657641756916432920))) (node (node (node (lf 1812045835) (lf 127554154201124) (lf 1812045835) (lf 1812045835)) (node (lf 8120639541) (lf 84672461881366) (lf 8120639541) (lf 8120639541)) (lf 1639378441399517228) (lf 756694357259911184)) (node (node (lf 963870386419859607) (lf 882780298319003656) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325151) (lf 135255500439656) (lf 17114325151) (lf 17114325151)) (lf 17114816699) (lf 774711505823563816)) (node (node (lf 30239724216359) (lf 693631310845132812) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965263) (lf 7305658335394219212826) (lf 7583965263) (lf 7583965263)) (lf 3277083) (lf 963880277192015939)) (node (node (lf 855780697969049742) (lf 7748308128972945932302) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 2056347) (lf 7748524314949199642662) (lf 2056347) (lf 2056347)) (lf 3195219) (lf 810734799580200990))) (node (node (node (lf 25840603766799) (lf 1126015366369067090) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341811) (lf 108861986488346) (lf 4228341811) (lf 4228341811)) (lf 16577880275) (lf 734172511369134104)) (node (node (lf 1270046982769172490) (lf 1044909887320375304) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 1450145) (lf 82466727821334) (lf 1450145) (lf 1450145)) (lf 14093889002893577273406) (lf 837764093187670060)) (node (node (lf 89462576903014139050622984) (lf 7231871351402665394188) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1089988771796639890) (lf 9076743924857162055706) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3326245) (lf 1080981569252753494)) (node (node (lf 11879686289) (lf 891790796242845710) (lf 11879686289) (lf 11879686289)) (node (lf 14967038111) (lf 1126007667169984562) (lf 14967038111) (lf 14967038111)) (lf 3228003) (lf 9396297740))) (node (node (node (lf 82209907429036952849055752) (lf 7231763262812585050120) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 16778215460) (lf 8389107771) (lf 8389107771)) (lf 69827109511223) (lf 734173611149213724)) (node (node (lf 87971467575436) (lf 9224470989938833129480) (lf 87971467575436) (lf 87971467575436)) (node (lf 14362935495) (lf 891795194289471510) (lf 14362935495) (lf 14362935495)) (lf 3187075) (lf 1116988376039227438)) (node (node (lf 3959808011) (lf 8560181039900245147660) (lf 3959808011) (lf 3959808011)) (node (lf 65426781003799) (lf 134148203626532) (lf 65426781003799) (lf 65426781003799)) (lf 3277107) (lf 6198817656675055681552)) (node (node (lf 12617973941) (lf 945833992576712718) (lf 12617973941) (lf 12617973941)) (node (lf 1876131) (lf 137447141638194) (lf 1876131) (lf 1876131)) (lf 3539313) (lf 1098966829294845966))))) (node (node (node (node (node (lf 17314627594) (lf 294945) (lf 17314627594) (lf 17314627594)) (node (lf 1499191) (lf 1125977980355887118) (lf 1499191) (lf 1499191)) (node (lf 16443547845) (lf 9002902928456405270596) (lf 16443547845) (lf 16443547845)) (lf 3375481)) (node (node (lf 97316510998665) (lf 9002650693891923230728) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107757) (lf 127554489745446) (lf 8389107757) (lf 8389107757)) (lf 140204444672215) (lf 819744752848519196)) (node (node (lf 17044242358287) (lf 639588116256112652) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729259987013) (lf 7305793441184017317910) (lf 57729259987013) (lf 57729259987013)) (lf 3260675) (lf 98966985883700)) (node (node (lf 1342130966965370924) (lf 945832894810177548) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 135804653068499) (lf 1044942872669356068) (lf 135804653068499) (lf 135804653068499)) (lf 3391803) (lf 7895918111459421437968))) (node (node (node (lf 92918464454789) (lf 84665751052314) (lf 92918464454789) (lf 92918464454789)) (node (lf 1107989974287311014) (lf 9076743918260092289038) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 136904835670185) (lf 9076897071433748742214) (lf 136904835670185) (lf 136904835670185)) (lf 3441023)) (node (node (lf 1252047979033116695) (lf 675614714251886600) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341879) (lf 115462009143366) (lf 8523341879) (lf 8523341879)) (lf 136905641238713) (lf 837756396606275614)) (node (node (lf 270353) (lf 9396125708) (lf 270353) (lf 270353)) (node (lf 1712325) (lf 9224480004834669281302) (lf 1712325) (lf 1712325)) (lf 3457297) (lf 102265520767034)) (node (node (lf 1433647) (lf 127552879132686) (lf 1433647) (lf 1433647)) (node (lf 5973286937) (lf 135247849947172) (lf 5973286937) (lf 5973286937)) (lf 3293511) (lf 7822230220953321111580))) (node (node (node (lf 1155085) (lf 1044926379994693665) (lf 1155085) (lf 1155085)) (node (lf 12416639145) (lf 108861718052886) (lf 12416639145) (lf 12416639145)) (lf 2080942) (lf 837759150552727568)) (node (node (lf 10330573028833030774792) (lf 1107960283042971656) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 401441) (lf 135256305746036) (lf 401441) (lf 401441)) (lf 114852675792889672658419772) (lf 900812295390167080)) (node (node (lf 819750800968704162) (lf 693631315676971020) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1974481) (lf 945840589646479386) (lf 1974481) (lf 1974481)) (lf 3359007) (lf 1135017065582231619)) (node (node (lf 3288703017) (lf 6125012664882062114830) (lf 3288703017) (lf 3288703017)) (node (lf 1826911) (lf 945847188461338662) (lf 1826911) (lf 1826911)) (lf 3391829) (lf 630578723279699976))) (node (node (node (lf 9961448981879765196810) (lf 630578717038575624) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8254873627) (lf 135250265948186) (lf 8254873627) (lf 8254873627)) (lf 68727329169461) (lf 810737553325326360)) (node (node (lf 10537361555) (lf 7748524298456525225992) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 82470620135446) (lf 1613893) (lf 1613893)) (lf 17114783935) (lf 1080958479508570156)) (node (node (lf 828759099802173576) (lf 891789696731332620) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12544308438262711230532) (lf 1125984577426128922) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3424553) (lf 1117024659922944112)) (node (node (lf 32439284441139) (lf 1107963581577854990) (lf 32439284441139) (lf 32439284441139)) (node (lf 778273) (lf 1107994367903711282) (lf 778273) (lf 778273)) (lf 3342697) (lf 891789696731193356)))) (node (node (node (node (lf 10872832132) (lf 13154656324) (lf 10872832132) (lf 10872832132)) (node (lf 34638307680295) (lf 882783599538503694) (lf 34638307680295) (lf 34638307680295)) (node (lf 66528037642281) (lf 9076843027138708570180) (lf 66528037642281) (lf 66528037642281)) (lf 3506553)) (node (node (lf 7674638256168252833928) (lf 91268592222216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 13153894450) (lf 12685107357) (lf 12685107357)) (lf 1144050661371822294) (lf 89620667285532)) (node (node (lf 86441664369572614550765582) (lf 639588120148426764) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99135164195684672269221896) (lf 8560181045397803286550) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 3326211) (lf 1116991674574110772)) (node (node (lf 1417261) (lf 9076842996352382992396) (lf 1417261) (lf 1417261)) (node (lf 135804653068487) (lf 1126007667169984548) (lf 135804653068487) (lf 135804653068487)) (lf 3440961) (lf 6346391613663047041048))) (node (node (node (lf 110512261243017) (lf 1107974029354909722) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515577) (lf 9076842997451894620174) (lf 1515577) (lf 1515577)) (node (lf 1117020815994978472) (lf 1108000964973789266) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 100066497421366)) (node (node (lf 118208171548823) (lf 9076473698983914684424) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 135253218738246) (lf 12819325103) (lf 12819325103)) (lf 1153058410180968632) (lf 86866653634590)) (node (node (lf 1319057) (lf 5682272791614206427148) (lf 1319057) (lf 1319057)) (node (lf 13960249484) (lf 945840589646364698) (lf 13960249484) (lf 13960249484)) (lf 3277079) (lf 1080966176089964602)) (node (node (lf 11142112670088899641358) (lf 137448483930126) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14967005339) (lf 891803990382493734) (lf 14967005339) (lf 14967005339)) (lf 3457353) (lf 7379454321087469649950))) (node (node (node (lf 9731940485) (lf 115459526115378) (lf 9731940485) (lf 9731940485)) (node (lf 12416622745) (lf 134150485868566) (lf 12416622745) (lf 12416622745)) (lf 16175145169) (lf 79170072240144)) (node (node (lf 828750302635278472) (lf 8560036922513145774088) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564849) (lf 693636809342795798) (lf 1564849) (lf 1564849)) (lf 139105067245757) (lf 1080956280485314600)) (node (node (lf 1384489) (lf 76969169682444) (lf 1384489) (lf 1384489)) (node (lf 16174948497) (lf 8560172040397571784730) (lf 16174948497) (lf 16174948497)) (lf 3490079) (lf 131952334995534)) (node (node (lf 7583703081) (lf 693632415188598798) (lf 7583703081) (lf 7583703081)) (node (lf 8523604047) (lf 1125991174495895590) (lf 8523604047) (lf 8523604047)) (lf 3318163) (lf 88519813136392))) (node (node (node (lf 11678122127) (lf 9224002615577585745928) (lf 11678122127) (lf 11678122127)) (node (lf 137451705696443) (lf 13153894436) (lf 137451705696443) (lf 137451705696443)) (lf 139104933028021) (lf 89620398850072)) (node (node (lf 837756402579759250) (lf 9224263824355973709832) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14295834821) (lf 7231871356900223533078) (lf 14295834821) (lf 14295834821)) (lf 1056889) (lf 819750800632234030)) (node (node (lf 1044936280432255112) (lf 1125976880844259340) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 16376307922) (lf 91266713174052) (lf 16376307922) (lf 16376307922)) (lf 3244331) (lf 1144052854756982908)) (node (node (lf 1482805) (lf 7748380186566983991310) (lf 1482805) (lf 1482805)) (node (lf 2105567) (lf 1108000964973576242) (lf 2105567) (lf 2105567)) (lf 3285391) (lf 725164211931660302)))) (node (node (node (node (lf 1122313) (lf 1319020) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 8560181040999756775438) (lf 65424633258023) (lf 65424633258023)) (node (lf 1621361843598065704) (lf 945864780647383110) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3244411)) (node (node (lf 115459056910483) (lf 127552476479496) (lf 115459056910483) (lf 115459056910483)) (node (lf 16980091053) (lf 884786) (lf 16980091053) (lf 16980091053)) (lf 2039929) (lf 1144003926019784732)) (node (node (lf 122606218043535) (lf 84671790792716) (lf 122606218043535) (lf 122606218043535)) (node (lf 110514274869385) (lf 9224263832052555104278) (lf 110514274869385) (lf 110514274869385)) (lf 3514795) (lf 100066497511478)) (node (node (lf 7315234853) (lf 9224470992137856385036) (lf 7315234853) (lf 7315234853)) (node (lf 1108007568553951382) (lf 1098987168514752548) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3547567) (lf 7895918115857467949080))) (node (node (node (lf 900812294652502148) (lf 3355738145) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8120639543) (lf 9076897040647423164430) (lf 8120639543) (lf 8120639543)) (node (lf 62129722712109) (lf 1126035154961088620) (lf 62129722712109) (lf 62129722712109)) (lf 734172510832263184)) (node (node (lf 819742003801809042) (lf 9224065665972369047560) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325175) (lf 134154512400466) (lf 17114325175) (lf 17114325175)) (lf 17114833147) (lf 1116982328389730334)) (node (node (lf 160532187643941) (lf 8559964867118130970636) (lf 160532187643941) (lf 160532187643941)) (node (lf 12322848423588720590862) (lf 1107970178647621658) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3490073) (lf 109956397858883)) (node (node (lf 12819226791) (lf 675618012786769934) (lf 12819226791) (lf 12819226791)) (node (lf 2056403) (lf 1107976775717503014) (lf 2056403) (lf 2056403)) (lf 3457359) (lf 6641611579735509680158))) (node (node (node (lf 11611119757) (lf 108862456561734) (lf 11611119757) (lf 11611119757)) (node (lf 16711622809) (lf 91269800181786) (lf 16711622809) (lf 16711622809)) (lf 16846332147) (lf 1116982327450206224)) (node (node (lf 32437673631771) (lf 882780298319118344) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 9076491721079005593622) (lf 1548449) (lf 1548449)) (lf 2089087) (lf 810742501865848876)) (node (node (lf 57727112241161) (lf 76973061996556) (lf 57727112241161) (lf 57727112241161)) (node (lf 185823237136450) (lf 9076689881661633511450) (lf 185823237136450) (lf 185823237136450)) (lf 3227941) (lf 139648916504654)) (node (node (lf 11879702673) (lf 747675606019506190) (lf 11879702673) (lf 11879702673)) (node (lf 2089183) (lf 1044942872669356082) (lf 2089183) (lf 2089183)) (lf 3514795) (lf 1044923633363648520))) (node (node (node (lf 82209907356971112272592904) (lf 639585916293333000) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094124085) (lf 884772) (lf 4094124085) (lf 4094124085)) (lf 9298262528114529304756) (lf 1116982327987077144)) (node (node (lf 10478164998020239958042) (lf 9224416946743304585224) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 47834058006599) (lf 9076545764274534137878) (lf 47834058006599) (lf 47834058006599)) (lf 2105593) (lf 954858789453594670)) (node (node (lf 3959791627) (lf 9002893890470824935436) (lf 3959791627) (lf 3959791627)) (node (lf 48934106488855) (lf 115454224252964) (lf 48934106488855) (lf 48934106488855)) (lf 3457327) (lf 6420151563962208682000)) (node (node (lf 64324987412517) (lf 9224119712466432475150) (lf 64324987412517) (lf 64324987412517)) (node (lf 876611) (lf 1126027458379579442) (lf 876611) (lf 876611)) (lf 3457393) (lf 891801246435426318)))) (node (node (node (node (lf 40134926082057) (lf 725164212468531222) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669463) (lf 9224263827654508593166) (lf 135802102669463) (lf 135802102669463)) (node (lf 128108474212521) (lf 9076843028238220197958) (lf 128108474212521) (lf 128108474212521)) (lf 3506557)) (node (node (lf 47832447000599) (lf 137448081276936) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 108864805060676) (lf 4228341791) (lf 4228341791)) (lf 113643749955257345633878072) (lf 783713201077731358)) (node (node (lf 1318945) (lf 107761535320076) (lf 1318945) (lf 1318945)) (node (lf 128107132035209) (lf 9076843001849941131286) (lf 128107132035209) (lf 128107132035209)) (lf 3293453) (lf 1116992774085738550)) (node (node (lf 12617908397) (lf 9529868302) (lf 12617908397) (lf 12617908397)) (node (lf 8120901719) (lf 115455969345572) (lf 8120901719) (lf 8120901719)) (lf 3293509) (lf 6715371531134182948888))) (node (node (node (lf 106507) (lf 7248052257) (lf 106507) (lf 106507)) (node (lf 3825541145) (lf 10066624534) (lf 3825541145) (lf 3825541145)) (lf 17114734767) (lf 774708755769425936)) (node (node (lf 963870386419851410) (lf 891787497707962376) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516145) (lf 137454523727976) (lf 516145) (lf 516145)) (lf 1144052860663513274) (lf 783718705078321192)) (node (node (lf 161631296618535) (lf 6125012663782550487052) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965257) (lf 747682207786909722) (lf 7583965257) (lf 7583965257)) (lf 3293467) (lf 1080973872671359048)) (node (node (lf 1450033) (lf 675618016679084046) (lf 1450033) (lf 1450033)) (node (lf 137453853360282) (lf 891803992932794406) (lf 137453853360282) (lf 137453853360282)) (lf 3227987) (lf 7822230222052832739358))) (node (node (node (lf 43432789811215) (lf 1108013059601661985) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341787) (lf 115459056353306) (lf 4228341787) (lf 4228341787)) (lf 16846315731) (lf 734173610880778264)) (node (node (lf 87421711769747) (lf 74774038855688) (lf 87421711769747) (lf 87421711769747)) (node (lf 9445588753034933305504) (lf 882787994900398102) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 14093889002893308837950) (lf 900814494413422636)) (node (node (lf 89464347826477860678582308) (lf 7305658327697637818380) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1744981) (lf 9224317877447106904090) (lf 1744981) (lf 1744981)) (lf 3162407) (lf 1080981565829988419)) (node (node (lf 16174686381) (lf 945833992576598030) (lf 16174686381) (lf 16174686381)) (node (lf 17114587295) (lf 945864778902454322) (lf 17114587295) (lf 17114587295)) (lf 3260771) (lf 725162012774154252))) (node (node (node (lf 79724190736521) (lf 7305550239107557474312) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074925) (lf 11140481062) (lf 4094074925) (lf 4094074925)) (lf 66528440148023) (lf 756694358065217564)) (node (node (lf 103364831715482) (lf 78074720927756) (lf 103364831715482) (lf 103364831715482)) (node (lf 1638599) (lf 945838390623223830) (lf 1638599) (lf 1638599)) (lf 3195139) (lf 1144009973803499566)) (node (node (lf 7181131823) (lf 891789699281633292) (lf 7181131823) (lf 7181131823)) (node (lf 65426780905495) (lf 135247849472036) (lf 65426780905495) (lf 65426780905495)) (lf 3309875) (lf 6346391609265000529936)) (node (node (lf 134153036562613) (lf 1044913185855258638) (lf 134153036562613) (lf 134153036562613)) (node (lf 1990819) (lf 1108019656671526962) (lf 1990819) (lf 1990819)) (lf 3277173) (lf 1107974028549603342))))) (node (node (node (node (node (lf 1204357) (lf 1318948) (lf 1204357) (lf 1204357)) (node (lf 31339772796967) (lf 7305793436785970806798) (lf 31339772796967) (lf 31339772796967)) (node (lf 134155989721284) (lf 9224263857341322543172) (lf 134155989721284) (lf 134155989721284)) (lf 3424633)) (node (node (lf 114908697043081) (lf 9224011622776840503304) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107741) (lf 11140956198) (lf 8389107741) (lf 8389107741)) (lf 140204444672183) (lf 837759151358033948)) (node (node (lf 52228882915343) (lf 7231763265011608305676) (lf 52228882915343) (lf 52228882915343)) (node (lf 40136939708425) (lf 9002893895968383074326) (lf 40136939708425) (lf 40136939708425)) (lf 3285391) (lf 954862087988478004)) (node (node (lf 1342130966160048138) (lf 9002956940865608237068) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 135804116164807) (lf 107759387836452) (lf 135804116164807) (lf 135804116164807)) (lf 3350935) (lf 5829873772398985314328))) (node (node (node (lf 92919001325701) (lf 84671052791834) (lf 92919001325701) (lf 92919001325701)) (node (lf 1107989974287310998) (lf 9224317870850037137422) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1117024664621449416) (lf 9224471024023693590598) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473791)) (node (node (lf 87421443301523) (lf 7231799291609604079624) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243487) (lf 127556637229126) (lf 4228243487) (lf 4228243487)) (lf 1153058410315284712) (lf 900809546275553310)) (node (node (lf 1319071) (lf 134149814779916) (lf 1319071) (lf 1319071)) (node (lf 1712269) (lf 84665751076890) (lf 1712269) (lf 1712269)) (lf 3490065) (lf 102259816423482)) (node (node (lf 3288719399) (lf 9530343438) (lf 3288719399) (lf 3288719399)) (node (lf 8120901657) (lf 137447141638180) (lf 8120901657) (lf 8120901657)) (lf 3342663) (lf 6420223629252828135454))) (node (node (node (lf 24740957921293) (lf 1044926383820439590) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 115458787917846) (lf 12416639129) (lf 12416639129)) (lf 1974385) (lf 900809545336029200)) (node (node (lf 101715094462601) (lf 747672308289945608) (lf 101715094462601) (lf 101715094462601)) (node (lf 96718788214909369626001440) (lf 137455329034356) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 114852675792889672658288700) (lf 92369916117032)) (node (node (lf 95668787273890) (lf 9002704739286475030540) (lf 95668787273890) (lf 95668787273890)) (node (lf 1712273) (lf 84669643505690) (lf 1712273) (lf 1712273)) (lf 3408159) (lf 1144024267454660680)) (node (node (lf 3288702993) (lf 693632411296284686) (lf 3288702993) (lf 3288702993)) (node (lf 6376054863) (lf 9076743931454231822374) (lf 6376054863) (lf 6376054863)) (lf 3359063) (lf 10805641224))) (node (node (node (lf 96217938927759) (lf 6124949611188743929864) (lf 96217938927759) (lf 96217938927759)) (node (lf 94905178124558541550665754) (lf 137449289236506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1675405039931916340) (lf 819744752580083736)) (node (node (lf 12550643867) (lf 8560181037701221892104) (lf 12550643867) (lf 12550643867)) (node (lf 178125716103234) (lf 1098960780235407382) (lf 178125716103234) (lf 178125716103234)) (lf 9445881521099733975230) (lf 1116987276527599660)) (node (node (lf 1044936280432255142) (lf 945832893065084940) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 134704470319301) (lf 91262820859940) (lf 134704470319301) (lf 134704470319301)) (lf 3522857) (lf 1135039058432458864)) (node (node (lf 168228903354419) (lf 1125977980355772430) (lf 168228903354419) (lf 168228903354419)) (node (lf 663585) (lf 1126008766681628722) (lf 663585) (lf 663585)) (lf 3178861) (lf 891801246301208588)))) (node (node (node (node (lf 9463472261) (lf 13288874054) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680279) (lf 9002893891570336563214) (lf 34638307680279) (lf 34638307680279)) (node (lf 62129453998121) (lf 1098986069003436100) (lf 62129453998121) (lf 62129453998121)) (lf 3539321)) (node (node (lf 10403111059) (lf 9127215112) (lf 10403111059) (lf 10403111059)) (node (lf 12685058205) (lf 13288128562) (lf 12685058205) (lf 12685058205)) (lf 1144050661371822262) (lf 963859940924637212)) (node (node (lf 87421577519247) (lf 9002650696090946486284) (lf 87421577519247) (lf 87421577519247)) (node (lf 99135754527527676485877768) (lf 891795196839772182) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 3350935) (lf 1144013272338382900)) (node (node (lf 3288703013) (lf 1098955282677858316) (lf 3288703013) (lf 3288703013)) (node (lf 135804116066455) (lf 945864778902454308) (lf 135804116066455) (lf 135804116066455)) (lf 3473729) (lf 6420178589958019465240))) (node (node (node (lf 756688309946753156) (lf 1125988427864424474) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825655861) (lf 1098956382189486094) (lf 3825655861) (lf 3825655861)) (node (lf 8255283307) (lf 1126015363751706706) (lf 8255283307) (lf 8255283307)) (lf 102265520676922)) (node (node (lf 118209782161559) (lf 9224047651573859532808) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 137452242026566) (lf 12819325087) (lf 12819325087)) (lf 2056315) (lf 963859941058854942)) (node (node (lf 1368227) (lf 675616912335618060) (lf 1368227) (lf 1368227)) (node (lf 1504253957957607494) (lf 1044919782924910618) (lf 1504253957957607494) (lf 1504253957957607494)) (lf 3293463) (lf 1116994973108994106)) (node (node (lf 11879702695) (lf 5682272792713718054926) (lf 11879702695) (lf 11879702695)) (node (lf 2056415) (lf 945847186716246054) (lf 2056415) (lf 2056415)) (lf 3539273) (lf 756691604051656734))) (node (node (node (lf 95118293082253) (lf 891820483057057825) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622837) (lf 135249997512726) (lf 16711622837) (lf 16711622837)) (lf 16174948529) (lf 963859940119330832)) (node (node (lf 101165808427144) (lf 9002758780282980319240) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564833) (lf 7305604289999667413014) (lf 1564833) (lf 1564833)) (lf 140754468946164) (lf 1116985077504344104)) (node (node (lf 26940786663461) (lf 882782497342259212) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 9002893898167406329882) (lf 1728595) (lf 1728595)) (lf 3522847) (lf 131948912164931)) (node (node (lf 7583703057) (lf 9002704740385986658318) (lf 7583703057) (lf 7583703057)) (node (lf 6375989279) (lf 9224480013630762303526) (lf 6375989279) (lf 6375989279)) (lf 3375457) (lf 747672307484598280))) (node (node (node (lf 11678236815) (lf 78074452492296) (lf 11678236815) (lf 11678236815)) (node (lf 137451571470490) (lf 13288128548) (lf 137451571470490) (lf 137451571470490)) (lf 9298276040563618513108) (lf 954852741401444376)) (node (node (lf 1286173) (lf 8560235080896750436360) (lf 1286173) (lf 1286173)) (node (lf 15369674949) (lf 7305658333195195957270) (lf 15369674949) (lf 15369674949)) (lf 1056881) (lf 837765199141748782)) (node (node (lf 3959808045) (lf 7305793435686459179020) (lf 3959808045) (lf 3959808045)) (node (lf 16376307908) (lf 1107976775717404708) (lf 16376307908) (lf 16376307908)) (lf 3260715) (lf 5756068777307456864272)) (node (node (lf 31339638579237) (lf 8560036925811680657422) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826977) (lf 1126015363751493682) (lf 1826977) (lf 1826977)) (lf 3375473) (lf 88520215789582)))) (node (node (node (node (lf 22541666230281) (lf 16375881844) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258007) (lf 891790798793261070) (lf 65424633258007) (lf 65424633258007)) (node (lf 136905372803301) (lf 9002956972751445442630) (lf 136905372803301) (lf 136905372803301)) (lf 3391869)) (node (node (lf 1237015) (lf 9127690248) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 16375513138) (lf 16980091037) (lf 16980091037)) (lf 66528440393833) (lf 756694358199435294)) (node (node (lf 8191210140627843104918) (lf 9395535884) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035271) (lf 945838392368316438) (lf 128107132035271) (lf 128107132035271)) (lf 3547567) (lf 954863187500105782)) (node (node (lf 7315234829) (lf 84671925010446) (lf 7315234829) (lf 7315234829)) (node (lf 1108003719927611542) (lf 1107994367903711268) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178821) (lf 8855148807692109463576))) (node (node (node (lf 900812294652559497) (lf 108856349065249) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825639465) (lf 9224470993237368012814) (lf 3825639465) (lf 3825639465)) (lf 68727060930605) (lf 734173610343907344)) (node (node (lf 963857191877664914) (lf 747672307484622856) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819226783) (lf 137453047332946) (lf 12819226783) (lf 12819226783)) (lf 140204713140411) (lf 1134996726899245086)) (node (node (lf 160532187676709) (lf 9002686724887965515788) (lf 160532187676709) (lf 160532187676709)) (node (lf 1712209) (lf 1125984577425539098) (lf 1712209) (lf 1712209)) (lf 3522841) (lf 954873083104755784)) (node (node (lf 11745419407) (lf 7231799294908138962958) (lf 11745419407) (lf 11745419407)) (node (lf 1728667) (lf 9076680881059448520742) (lf 1728667) (lf 1728667)) (lf 3539279) (lf 6862972508620426952734))) (node (node (node (lf 774704907479523460) (lf 1098987171535028294) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 9150418326558640242840) (lf 10335174682) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16443662547) (lf 1134996725959720976)) (node (node (lf 10404224882845128286218) (lf 891787497708077064) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1515697) (lf 9224065673668950442006) (lf 1515697) (lf 1515697)) (lf 14093889002893577470014) (lf 819749701120606252)) (node (node (lf 57727112224777) (lf 1125976880844144652) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430150867) (lf 945840591391571994) (lf 14430150867) (lf 14430150867)) (lf 3260709) (lf 963886879429279828)) (node (node (lf 16174686383) (lf 78068681310222) (lf 16174686383) (lf 16174686383)) (node (lf 1826975) (lf 107759387836466) (lf 1826975) (lf 1826975)) (lf 3162467) (lf 725157614727577612))) (node (node (node (lf 82209907429036952849072140) (lf 6124958618387998687240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 16375513124) (lf 4094124077) (lf 4094124077)) (lf 2023543) (lf 1134996726496591896)) (node (node (lf 10478164998020239958028) (lf 1098953083654602760) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1468220762355195970) (lf 9224119716864478986262) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 2105585) (lf 963865988708352046)) (node (node (lf 7181131821) (lf 9076680866765797359628) (lf 7181131821) (lf 7181131821)) (node (lf 65426781003847) (lf 127550328553508) (lf 65426781003847) (lf 65426781003847)) (lf 3162419) (lf 6862873421732043227152)) (node (node (lf 64325524299813) (lf 882783596854001678) (lf 64325524299813) (lf 64325524299813)) (node (lf 23757406274) (lf 134148204101682) (lf 23757406274) (lf 23757406274)) (lf 3482023) (lf 945844441963970574)))) (node (node (node (node (lf 1188989886728896521) (lf 82465788272662) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 135802505322663) (lf 8560235084195285319694) (lf 135802505322663) (lf 135802505322663)) (node (lf 136905372803273) (lf 1098987168515063878) (lf 136905372803273) (lf 136905372803273)) (lf 3539325)) (node (node (lf 47832447049751) (lf 5682272789415183171592) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 115461874925636) (lf 8523341883) (lf 8523341883)) (lf 136905775554793) (lf 810737553727979550)) (node (node (lf 270367) (lf 108861046964236) (lf 270367) (lf 270367)) (node (lf 1044949476249747652) (lf 9224416954439885979670) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 3211535) (lf 1135007172595253302)) (node (node (lf 11812577420) (lf 107761669537806) (lf 11812577420) (lf 11812577420)) (node (lf 5973401625) (lf 1126015363751493668) (lf 5973401625) (lf 5973401625)) (lf 3342661) (lf 7895963151853741735960))) (node (node (node (lf 1812062219) (lf 137449758998564) (lf 1812062219) (lf 1812062219)) (node (lf 8120639529) (lf 91269531746326) (lf 8120639529) (lf 8120639529)) (lf 2081008) (lf 783715955024183312)) (node (node (lf 1253401) (lf 945830694041714696) (lf 1253401) (lf 1253401)) (node (lf 516129) (lf 16375513196) (lf 516129) (lf 516129)) (lf 2072701) (lf 810740302842593320)) (node (node (lf 161631833489447) (lf 693631311784656908) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436416017) (lf 9076545766473557393434) (lf 5436416017) (lf 5436416017)) (lf 3391773) (lf 1080973869248479299)) (node (node (lf 3288719405) (lf 9002686725987477143566) (lf 3288719405) (lf 3288719405)) (node (lf 8389369941) (lf 9002902911963730853926) (lf 8389369941) (lf 8389369941)) (lf 3277139) (lf 7896017198347805163550))) (node (node (node (lf 43433863553039) (lf 137449758998636) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959840795) (lf 127553684439066) (lf 3959840795) (lf 3959840795)) (lf 2007157) (lf 756694357796782104)) (node (node (lf 102815008792731) (lf 1107960283043086344) (lf 102815008792731) (lf 102815008792731)) (node (lf 565315) (lf 891795194289356822) (lf 565315) (lf 565315)) (lf 17114816759) (lf 94568939372588)) (node (node (lf 89464347826477860678582280) (lf 9076545758776975998988) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 48933972369477) (lf 1044919783193903130) (lf 48933972369477) (lf 48933972369477)) (lf 3211559) (lf 1117010366271782998)) (node (node (lf 11879653521) (lf 1044913185855143950) (lf 11879653521) (lf 11879653521)) (node (lf 778333) (lf 1044943972181000242) (lf 778333) (lf 778333)) (lf 3309923) (lf 725164211797442572))) (node (node (node (lf 114908697059469) (lf 7748272096877392019464) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074909) (lf 107763280150566) (lf 4094074909) (lf 4094074909)) (lf 69826975031351) (lf 774708756574732316)) (node (node (lf 846764701413228684) (lf 5534662810227242549260) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14362935495) (lf 82470620250134) (lf 14362935495) (lf 14362935495)) (lf 3219847) (lf 819754099167117364)) (node (node (lf 7181033483) (lf 9002902897670079692812) (lf 7181033483) (lf 7181033483)) (node (lf 103366625961301253300994070) (lf 137447141163044) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326259) (lf 6420178585559972954128)) (node (node (lf 134153036562613) (lf 78072573739022) (lf 134153036562613) (lf 134153036562613)) (node (lf 16242213026) (lf 1126035154961088562) (lf 16242213026) (lf 16242213026)) (lf 3309941) (lf 1125988427059118094))))) (node (node (node (node (node (lf 1335429) (lf 11141390374) (lf 1335429) (lf 1335429)) (node (lf 65424767508519) (lf 7748515294555805351950) (lf 65424767508519) (lf 65424767508519)) (node (lf 1908841) (lf 945863681135755332) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 84671522357256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 134151559610406) (lf 12685107381) (lf 12685107381)) (lf 136905775308983) (lf 900809546141335580)) (node (node (lf 86441664369572614550798358) (lf 7748272099076415275020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259986953) (lf 9224254824853300346902) (lf 57729259986953) (lf 57729259986953)) (lf 3293443) (lf 963869287243235380)) (node (node (lf 1342130966965354506) (lf 9076743917160580661260) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 118211661586583) (lf 1098986069003108388) (lf 118211661586583) (lf 118211661586583)) (lf 3375425) (lf 6346382606463792283672))) (node (node (node (lf 92919001391241) (lf 891801247240732698) (lf 92919001391241) (lf 92919001391241)) (node (lf 1107986675685179542) (lf 1044913186124136462) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1117024664621449384) (lf 1044950569519480914) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506559)) (node (node (lf 100615582834835) (lf 7305586267904576503816) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341855) (lf 13288439878) (lf 8523341855) (lf 8523341855)) (lf 1153058410315284664) (lf 900806791725080606)) (node (node (lf 1319069) (lf 135249326424076) (lf 1319069) (lf 1319069)) (node (lf 1613965) (lf 882790193923653658) (lf 1613965) (lf 1613965)) (lf 3522833) (lf 963872585778118714)) (node (node (lf 3288719375) (lf 134149948997646) (lf 3288719375) (lf 3288719375)) (node (lf 1827027) (lf 1108019656671526948) (lf 1827027) (lf 1827027)) (lf 3375433) (lf 6641584558137745408030))) (node (node (node (lf 1206988890464952330) (lf 1125991177113255974) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 16711622839) (lf 127553416003606) (lf 16711622839) (lf 16711622839)) (lf 13577380161132188794928) (lf 900799095143686160)) (node (node (lf 87971199107208) (lf 7231871349203642138632) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564861) (lf 137455463252086) (lf 1564861) (lf 1564861)) (lf 114852675792889672121417788) (lf 954855490918711336)) (node (node (lf 100066833784994) (lf 9224065668171392303116) (lf 100066833784994) (lf 100066833784994)) (node (lf 16174948553) (lf 1107970178647736346) (lf 16174948553) (lf 16174948553)) (lf 3440927) (lf 117658683621454)) (node (node (lf 7583703085) (lf 7748326143371455447054) (lf 7583703085) (lf 7583703085)) (node (lf 8523604055) (lf 9076843010646034153510) (lf 8523604055) (lf 8523604055)) (lf 3424599) (lf 9127862280))) (node (node (node (lf 95668115996815) (lf 630578717978099720) (lf 95668115996815) (lf 95668115996815)) (node (lf 138001528610971) (lf 11140382756) (lf 138001528610971) (lf 138001528610971)) (lf 1675407238955171892) (lf 837759151089598488)) (node (node (lf 10671579283) (lf 891787500258377736) (lf 10671579283) (lf 10671579283)) (node (lf 1459212463588810818) (lf 1107967979624366102) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1056895) (lf 1144008874291871788)) (node (node (lf 1044931881915957384) (lf 1044912086343630860) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 134154714497220) (lf 882796790993436708) (lf 134154714497220) (lf 134154714497220)) (lf 3162411) (lf 1144046257687216240)) (node (node (lf 168229171789875) (lf 747675606824828942) (lf 168229171789875) (lf 168229171789875)) (node (lf 106390194915959185433296928) (lf 1044950569250865202) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244397) (lf 76973061971980)))) (node (node (node (node (lf 13221568645) (lf 14094180434) (lf 13221568645) (lf 13221568645)) (node (lf 65425170161715) (lf 9076680867865308987406) (lf 65425170161715) (lf 65425170161715)) (node (lf 66527500509225) (lf 1126007667170312260) (lf 66527500509225) (lf 66527500509225)) (lf 3187075)) (node (node (lf 14161207443) (lf 108860778528776) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 14093533234) (lf 16980091061) (lf 16980091061)) (lf 1117028513516011702) (lf 1080953531236483100)) (node (node (lf 105014032031895) (lf 9076437672385918910476) (lf 105014032031895) (lf 105014032031895)) (node (lf 114912455614661) (lf 9002902903167637831702) (lf 114912455614661) (lf 114912455614661)) (lf 3449251) (lf 837769597188259894)) (node (node (lf 4094009381) (lf 1107962482066817036) (lf 4094009381) (lf 4094009381)) (node (lf 1108007568553951430) (lf 1044943972181000228) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3506497) (lf 6641539518842936737816))) (node (node (node (lf 900803498022609028) (lf 91262015537185) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3825655849) (lf 1107963581578444814) (lf 3825655849) (lf 3825655849)) (node (lf 893035) (lf 1099005860212736104) (lf 893035) (lf 893035)) (lf 117658683621443)) (node (node (lf 100615985488019) (lf 6125012661583527231496) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 127557442535506) (lf 12819292335) (lf 12819292335)) (lf 1702428837122228282) (lf 963857187447791646)) (node (node (lf 29140078370853) (lf 6124994649384040972300) (lf 29140078370853) (lf 29140078370853)) (node (lf 1504246261309030414) (lf 84669643391002) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 3408153) (lf 1144016570873266234)) (node (node (lf 11879702671) (lf 675618011847245838) (lf 11879702671) (lf 11879702671)) (node (lf 1826971) (lf 1044926379994791974) (lf 1826971) (lf 1826971)) (lf 3359055) (lf 7895963155152276619294))) (node (node (node (lf 10537279629) (lf 891820487016497220) (lf 10537279629) (lf 10537279629)) (node (lf 12416524441) (lf 137449020801046) (lf 12416524441) (lf 12416524441)) (lf 1153054011328954544) (lf 963849490866397200)) (node (node (lf 1269787) (lf 9076545756577952743432) (lf 1269787) (lf 1269787)) (node (lf 1548473) (lf 693636813235109910) (lf 1548473) (lf 1548473)) (lf 140754468946108) (lf 1144006675268616232)) (node (node (lf 22542605918217) (lf 891789696731217932) (lf 22542605918217) (lf 22542605918217)) (node (lf 1522263958689046594) (lf 9224254827052323602458) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3178789) (lf 136350381572174)) (node (node (lf 11879702701) (lf 9076491716680959082510) (lf 11879702701) (lf 11879702701)) (node (lf 8523603999) (lf 891820483057057842) (lf 8523603999) (lf 8523603999)) (lf 3408225) (lf 747686057956655112))) (node (node (node (lf 1187857) (lf 5534662808028219293704) (lf 1187857) (lf 1187857)) (node (lf 137451705688218) (lf 14093533220) (lf 137451705688218) (lf 137451705688218)) (lf 9298276040563618513076) (lf 963859940656201752)) (node (node (lf 51129237069837) (lf 1044909887589253128) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026937276696404100) (lf 7748380190965030502422) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2105599) (lf 837765192699297838)) (node (node (lf 3154485259) (lf 7748515293456293724172) (lf 3154485259) (lf 3154485259)) (node (lf 1761367) (lf 107756703334436) (lf 1761367) (lf 1761367)) (lf 3309867) (lf 5829855753602429288464)) (node (node (lf 33538661834789) (lf 747675610717143054) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712289) (lf 127550597431346) (lf 1712289) (lf 1712289)) (lf 3408241) (lf 78068681285646)))) (node (node (node (node (lf 40133852274697) (lf 16510099574) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633159703) (lf 9002902898769591320590) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506789388489) (lf 9076743949046417866822) (lf 132506789388489) (lf 132506789388489)) (lf 3416479)) (node (node (lf 30238650343447) (lf 134149546344456) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 16509747250) (lf 1564735) (lf 1564735)) (lf 113643749955258445950812216) (lf 774708756708950046)) (node (node (lf 8191210140627843104910) (lf 91268860657676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147913) (lf 9002956946363166375958) (lf 128106595147913) (lf 128106595147913)) (lf 3178761) (lf 963870386754863158)) (node (node (lf 59926403915789) (lf 9529753614) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553853078) (lf 1126008766681628708) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3195205) (lf 9297870665461944008728))) (node (node (node (lf 1006739467) (lf 108862456250404) (lf 1006739467) (lf 1006739467)) (node (lf 3825639449) (lf 9224480000436622770190) (lf 3825639449) (lf 3825639449)) (lf 1639371844329750572) (lf 711647910458277904)) (node (node (lf 963870386017198226) (lf 74770146426888) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325167) (lf 15570141288) (lf 17114325167) (lf 17114325167)) (lf 16980598971) (lf 1144003926154002462)) (node (node (lf 1368103) (lf 9224047653772882788364) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 747682203894595610) (lf 5436465225) (lf 5436465225)) (lf 3244315) (lf 963880282359513160)) (node (node (lf 12819226767) (lf 7305586271203111387150) (lf 12819226767) (lf 12819226767)) (node (lf 16846053531) (lf 9224254833649393369126) (lf 16846053531) (lf 16846053531)) (lf 3162451) (lf 7379508364282998194206))) (node (node (node (lf 1171471) (lf 115459526328402) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 107762474844186) (lf 1531963) (lf 1531963)) (lf 16846348531) (lf 1144003925214478352)) (node (node (lf 1270031589472165898) (lf 945830694041829384) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 1515681) (lf 747680004066017302) (lf 1515681) (lf 1515681)) (lf 115457138711704186634616894) (lf 837764099630121004)) (node (node (lf 57727649128457) (lf 747674507313201164) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 9002956948562189631514) (lf 14430134419) (lf 14430134419)) (lf 3309861) (lf 1144030864524427348)) (node (node (lf 11879686313) (lf 882783596853886990) (lf 11879686313) (lf 11879686313)) (node (lf 17114587351) (lf 1107993268392067122) (lf 17114587351) (lf 17114587351)) (lf 3195235) (lf 10805673996))) (node (node (node (lf 82209907429036952849072136) (lf 639585917232857096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 16509747236) (lf 4094124061) (lf 4094124061)) (lf 69827109511255) (lf 1144003925751349272)) (node (node (lf 103914386186381) (lf 1125974681821478920) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762757849154) (lf 882787994900512790) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 3162371) (lf 1080959579020197934)) (node (node (lf 7181017099) (lf 9224254819355742208012) (lf 7181017099) (lf 7181017099)) (node (lf 47834326425623) (lf 7248166948) (lf 47834326425623) (lf 47834326425623)) (lf 3195187) (lf 5829873768000938803216)) (node (node (lf 11363716799950966136868) (lf 891790796242960398) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1990885) (lf 135247849947186) (lf 1990885) (lf 1990885)) (lf 3506545) (lf 88520216379406)))) (node (node (node (node (lf 1188989886728962057) (lf 84664811528218) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 135801968320663) (lf 945833994321805326) (lf 135801968320663) (lf 135801968320663)) (node (lf 136905372803241) (lf 1107994367904022598) (lf 136905372803241) (lf 136905372803241)) (lf 3359103)) (node (node (lf 1252030385236410391) (lf 675614713312362504) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228309039) (lf 13154222148) (lf 4228309039) (lf 4228309039)) (lf 136905775554745) (lf 819744752982736926)) (node (node (lf 270365) (lf 115458116829196) (lf 270365) (lf 270365)) (node (lf 936859236700815496) (lf 1107967979624955926) (lf 936859236700815496) (lf 936859236700815496)) (lf 3375377) (lf 1144014371850010678)) (node (node (lf 103365905588364) (lf 108861181181966) (lf 103365905588364) (lf 103365905588364)) (node (lf 5973385241) (lf 127550597431332) (lf 5973385241) (lf 5973385241)) (lf 3162439) (lf 7896026202248525037592))) (node (node (node (lf 122891) (lf 141304022384676) (lf 122891) (lf 122891)) (node (lf 8120639513) (lf 10066739222) (lf 8120639513) (lf 8120639513)) (lf 17047617710) (lf 810737552788455440)) (node (node (lf 10330573028833030774806) (lf 1044909887320260616) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 466993) (lf 16509747308) (lf 466993) (lf 466993)) (lf 68727732084845) (lf 819747502097350696)) (node (node (lf 161631833538599) (lf 7305604284502109274124) (lf 161631833538599) (lf 161631833538599)) (node (lf 7583965201) (lf 882790193923768346) (lf 7583965201) (lf 7583965201)) (lf 3440925) (lf 1117002669690388552)) (node (node (lf 3288719401) (lf 9076473702282449567758) (lf 3288719401) (lf 3288719401)) (node (lf 6241820701) (lf 9076689888258703278118) (lf 6241820701) (lf 6241820701)) (lf 3293523) (lf 7896026211044618059816))) (node (node (node (lf 43432789794827) (lf 1126034058066739316) (lf 43432789794827) (lf 43432789794827)) (node (lf 8254873651) (lf 10335649818) (lf 8254873651) (lf 8254873651)) (lf 68727597867061) (lf 774708756306296856)) (node (node (lf 10671595675) (lf 7305793433487435923464) (lf 10671595675) (lf 10671595675)) (node (lf 581699) (lf 945838390623109142) (lf 581699) (lf 581699)) (lf 17114816703) (lf 954857689941966892)) (node (node (lf 128104447402121) (lf 9224119711366920847372) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995625029) (lf 1098962979259252762) (lf 51132995625029) (lf 51132995625029)) (lf 3309863) (lf 1135024764781297750)) (node (node (lf 16174686377) (lf 78072573624334) (lf 16174686377) (lf 16174686377)) (node (lf 778329) (lf 108858899480626) (lf 778329) (lf 778329)) (lf 3342691) (lf 76968230133772))) (node (node (node (lf 114908697059465) (lf 8559928836122088685576) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107765) (lf 108862791794726) (lf 8389107765) (lf 8389107765)) (lf 1684412239320891446) (lf 783715955829489692)) (node (node (lf 103364831715468) (lf 5682236762817187397644) (lf 103364831715468) (lf 103364831715468)) (node (lf 1753287) (lf 1098960780235522070) (lf 1753287) (lf 1753287)) (lf 3227907) (lf 837768497676632116)) (node (node (lf 7181131787) (lf 9224263826554996965388) (lf 7181131787) (lf 7181131787)) (node (lf 103367511432038939215151126) (lf 891820483057057828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424565) (lf 6641539514444890226704)) (node (node (lf 16376070325) (lf 1098956382189010958) (lf 16376070325) (lf 16376070325)) (node (lf 16443580645) (lf 7748524331441874059332) (lf 16443580645) (lf 16443580645)) (lf 3211639) (lf 10805755926))))))
set_option maxRecDepth 524288 in
private def p20627 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142a2f3cc7f069d178627d8c4b05e917761a785b705d1174e170850881e3047c07845cb867a33ba07ac27d01e91616275861a8993048426444c789d2131a289c2430a250ba616e82e8893713ac24d449989d61262079c11f01e5135e27384d689b3139c26c44d589ce1352039c12300e50b9e16e82e685cb0b74172449789d6125a261c4e909850bd616f82f480f3048c03c4075824601d2061c121018502fe09080be8183048406044c589d21312223c4ed088d152e2e9854a80071614001457d8b0a15f229dc5cb0a7514b62e5852c8a37172c28d45b38bea16ca2b9c5f50ae5171e30385c68b53181c2d445838c2e160a2e8c5eb0bf514e62f585388b9f18042f345198c0214622e6c6110bc10fd62ee83f487cf17441f3458f8b9e0f9a2c6c5cd07cd0b162c782c48a17163416240038a16000a1a9c2e106a5041e08e8106821304740844077824601da17bc2df05ed042e08e810a89e3049c67544cf89e2133a61bc12b19cd0ef613f83bc89e7048c66e408b8256022a044c12b0111021e095808681f3049c07c40fd824e03f208cc12502310456092811489df13b461b40cd82520332063c129018d032609480c8828704b40a14145825a0512268c4f109a112ae27984aa828f04b40a34149825a0522254c4f30951129e27984a6894b13cc2524117824a045a272c4ef09c9133627884cc8c2704ac67645d982523392029c29100a5158e30385628bab07a42b681868b270fd430785d48b0f161c1624591858a164c2c8457983d206242b6c56d0af116fe086806889630fd463485dd0bb2172c30085bf0c2612c41a9456185be158267bc00d197d31062d985f50b91153e6208c908a0704d41fa85030a9d183e307854f0261311662286128bb710b42ed4cf5840631a2629c2df18a5325e64b833099e7176c1a9455d8aba04f265dc25f197533c6086806c8bbf177c1fa44b188fa12c261fc1a9187d33be00b81c5008a1602676c34b03c20222267c295099d33ae00680f899d30d041f8444989da1122673c349010d03fe09380fe898f0a142634ce5815a09140644ce3883a107c018452387ce148c08544c9873a026405f43bd89d20ef423184c899c307cc54645618ac204f2293c5270b2616b266fc5f70a4b174c2924cdd839a0cfc03a4cdb88a233661ff83fc870f0e1c05a461b824208fc1d280bf0a66126a2a0c61b0ba6150266bc2dd0b79335622883fc8a9b100c1fe45158a2a1532669c263030d3346189802e999f08e408f83a5017d038e071800a8b170b14060858b0a63181c298460b8b160b122c0c121018601e429886070a41086630682190a2a1602299c60b0ba614ca291c5430b99144628885228c4317b42a1c6210a8517fe30885fe999b0ba4665cc8b0265332628a8526989b31341fa40f5823e03d2663c20b193933162ca82e8998717541fa453d8a7a185c29745f38a2217ca2d5c6090bea16aa660c00d0015159628a8564997f02340054cbd98c6167a30ac6170c29322e2ab859b8b96166a29ac5150a6916f6172859587ea1654281c60f0ba913de1a980030b7a17ac281401f8006007c27b85178c1e145a2b0c56119160bd265dc21109f932e6048800a996732c465940e181c2002a07dc12701f532de1f384d70c3e173265ac12705160aa416d4c3985aa0b2461c44f588a60ff21f5c3eb07da0b6a227c4f5089d16262c482c4987f0fd461f8184996705240b14cab99560b12658c12d02c532be1088a888c0b115c245451382820882287c50f0c0903c628980f080a7049c02980fc8b87185c2e14cad858a327c655c5870c3f188430f45298c2214a22ddc0d90b7614de3008536907f1004177483d869a024a29fc83d107e0b6a07ac0f503ee14fc2bfc6070afd32a622b83fc8a27150416285130b1d329e09281290f11329615482688adb17ac2b640cb8252032a26dc4e7078e136a651c4dd0921328627383cb09b5327e27384da993b13b42248c9b858a17cc2fa858c993316ec30086128b8b18842e24c978bda16be31085ae8bcb183c2f24c958aba04ea2ebc5d707e914ae2f5852a8b47172c2d14c938082323c62a4c91807e06a40c4457198de156a286c50d0ae1323e283856e991b14342b04c8b8a1a169228ec6110a3913f627e813e8a0b15e42828c898a06000a643c00f0015321627a84ef087916862d086110b7115ae17484f98b2a13e42a9c4f7000514062b581310a02154a641c2e106c231f22acc50d0ab10d4617083508b6f318c2db4c578006315c09a4c8184260dd463c4c7f8b9616fa2edc5db07e931f61fa83510bb7176c63dc5eb0b7915761fa855d0c22175a63cc2e106a607a463bc5bf0b9615ea634c3f518d207a22bbc011001513f62ae84fd0aee07a263acc3b0aed31ce10981e898e3176c1fa45758aea31be307854e98db31ac63483f498d707cc0f34c698bb6319e2f5857898cb31040c344ff89fe000a631c60f0b29318612e81e898bf01ec0354c5d827e313e627855c8a130fd42ee85078a12141c0014c5b826631660018c578a9e183c27b4c5580820622629c2f718a31684627c4fd09f713ec0014c4d8bae312e30885a098930fd461f8188988f18042b54c458a02310e2ec83f498830fd461fc56b0c02176261ec569187718442ae434f85c20d3a61cc12d037130de19d81cb081a112261ac14102c9) (ReplayFast.packedGroup 6 0x16e41b089ff139a010412e850709ee15ec1b781e90406328a2dccc7d0bba0d441b785b90b82328c61d85c30406385230dc9d313e2279c1b081f313de064c30d4e219c0e383c63e4e1f93a627c44f389f306c207cc12f8d5a9c3b280c21689fc9c370ddc2ee4e198326287a70bce0f198938560be813e9c2710c42844e11885e287a707c431085e28c2706cde30b81382e6d689e09c130c0427c4e0786c2269a6c3c22f1b0d179e17085e686c70e7c1b1458b8242162a11dc123047532de08e8cb69beb0a646fa452f824614ba2c4c2730b110c3e18782da9c0b0b7427f45cb8746172a666c2dd1999170e16f8002873b08dc1ce44c5874a170a0b4c3c10989059e0b482d502cd36e61d28db8888f09142234d85832a3612651c4571945362622b8d88898f0f042634513855e144a6f4c2b11bd1378615c8de09b6f0ae46db4e0384a603222d0c3611a660dd42d04e01849e03226ffc2cb05aa08826fec1ad029137ee1bd82f49bf3087c0a44df78742102424c41cf839e06e26fac273045a142a0a0c1d1055e05040dc4df385aa0b440fc45c3847e1262297c275038a16421b1c0c306c6170c2974df185d2378c2ce458b874a08fc2c54dc99886311c4214dc7885a37226bfc3cf1afd08ee11d80150392371c0614def8a22142a6f6c2d305b2066a0d0c1a1147533966728a749a0306440984843807e34023e8c3d107211f3642187d102a21f32421c14f02aa210a6f5c0df01f937a605883d90229379e01e80029bcb064c6e54de38082000a2ddc5bb06a537861ed84e49bbf0e1417f4c9986a232642574cc585ba331263ec2e118f9377626e843c9ac304ac09382d305b235826edc42d07e937661bc8c789baf049c09283b901d60b4c166826a9bab00ec01f87d49ba70dbc17f4dd186ee084463c4dcf8fea0ed43f54dcd825604940344dcb8bf6079a6dfc3051b7d0e1e0928129011e0e1a6e4c4bf1a45371e298860a9b8b0f3c15381089b7f36fc40584f91b8704ac092803f1b8513e616e84f8898b0a142624dc380d21fa26e0c50503d136fe00887d691db09140a348e391c223b418188e2862f0c5c17d41a1932e040c528419d833a0b440d04dbd839a0cfc2244dbb80b20a940854db9847e125a6dbc3db023116de1b0834f0b6e0b9a6dac517003936ce1bb834e9b630ae41ed81169b5f117c57f4dad86c236326d5c2b309c936a621e8da7888636960ea844e966f2ba40468b369b470bec17f8da187a232d26cfc3d91a91367618482e49b3706d40a44d99895612326cbc30505c9365614580e501f5364e1ed84429b2301bc0354d8d9b1a0ba26c7c03f000536362db83509b1709ac0754d21829e04ec690855a9abf10c46af4d8989ba122a645c4871915071e21a81c69b0f15942c8820b02b50e761ce80be8b130a641168588888f02a406441c7838e111a244c3d7056612242724d85885e352a6c1c253019933a600680fe871b0e3417f453d8a7a02fa642c3f9084d0ea664283a8996b321467443f1990a32d216dcc8507e109be64282da84db097c1318a54840309b4163826e83ff080416781fe8bfb00dc283446788ce0d4463f85fc8c3704d430d83509997332c1734d8185ba142265bc3cf054e32da6bfc2a709b135f630f84d89af70fec07484ba9af308fc1d284991aef11242f986089aeb054c09d4d7384c606223dfc44919be01da3d4c19302611e6e3d487bf01321e6a6b8c21103c935be286818698b3316468a45278a4e0c326b6c36105cd35ae6388d6998ce07926b3c40d026108a611482e69acb0b7c2844d63885e15e22c0c0170b01106e016841b005d35860cd80549abf097c634447f842a11fa65cc00d1971348e69184389abb054409d4c8f991e352a6adcd4f03cd15c60a881310ae204ea6acc5570261355e01e85069aab16541734d53815e0452280c501030d354630a858e8c2f00dc30b4d4f98ee0d426a6c03b0a0d18962f986249a9700ec0c245938322164a2dec3030b79352615a81169a8f0abc12282229a8b01b40348d4383a6022a67ac1a302da33d26a0c203028d0ab6156826899eb33d40a44d3f86de0d6c1ac4539842a07a206bcc890a72035a69ec11500d934ee10981e49a730d0c2274d37871e02d269ac9f5060a21da699c37505e932ae65584d885fb0d3c180836f05f9344e18c8d129a6331640984c8b848e129a18ac31505f508a66458130844f08a4164822698e709746394d2f86060b92696c291033534ae0d1813e9a530854634436586ca0bba451c2131145349e214842504a2129a692c15110d10ea61d483f09a4717946614d2198de345268fcc6305c913e627c82e49a3b073c0cd4cd988a6336268dc00f0061346610a8d069a2f0c4417d4d15829e04c2689c00f107d3446080806c9a1f06a409f43e78b660f9a686c31105f9342e0f981349a1310041fe4d0783e60792682c2450169340e180835b05dd34060d4818499ff064c09a4cfd80f600c267dc30705e9179e2f383f48b4316841a74cf98a563222677c5070af60792676c19319b933ae18282f499cf0dd41bc8adc99cb0d845354cdd82aa04c230dcc7f0aad185e03884ff0a32011a308c5070c0f155c2b785f48c0307cc0f285fb8aea04d22eac25d0ba917d609881850bd7052c0d181448a9b114c2a6447f8bae17fc23f457386c20d3a0d5c1ab0ae6)) (q (ReplayFast.packedGroup 6 0x26bc2084b67829601bc018483d907a0ffc20a82df1c9e02440478e511c922dbc5938b8515b600f412e842f18d2177c108850d1c9a2d9a724c3031c9139360c48cf5030d392616f8e491c9a2cba728ce4d173d393e16f8e4d173520f620a82df1c9e395c7288e47167e20f45ea4e5787fe0b7c72b803d0a1239542178bee9cab0ffc72a4e579c9a2d7272aca5d0fd22ada303c1930c0d393e1ff82df0122393c7288a9c9ca700fc0c98c569ca30b7c6c78d569c9f309c726c42f1c9700fc2844e49807a13e26abc59d1a5d31de16f8d5694eb10bc63b4415864e105453a8a6b15160234723ca5705be2a7c3f4c42f03261fa2722cc0d07fe3022721cb4f04ba2f62720c2df198929d61938a749c7f10bc5244e2182a23882571c37718fe0d4a53ac41514822a7c1bb842f05be33ca2e7c2df1bcd165e51f808d14a915ae12e8186882b0bc45718597080a105453a85cf05be15ac71bca3b157702345284a7586ee02541788ae30b2e101420a834d14ea0d8455d85e69c43084409e4abb812629cc1dc842d14f1105655d82df1c4200f4001859d05d20d8416f803d00061704284835306de0dd420a4e219bf638840468a5516ca297a710ca4916ca28fa6fdca4b011a298255dc377007e176e16f84f68b2f165c18183ff05e22b8c2ed82df148e2adc41ec03d1acd176e18182df06ee20f455b83b906a6176c55d483d812a20f268fc5c106a515ae01e856a93af275c592459785e22b8c19282df05ca13e42cb859b007a312c1fa8e2d05ea0dd468f842d1b4b297c0468a489a3f347c51c83b9149d347e0468a651c6e298a523ca47011a2972571c411135e2b8a672c3ff156d2b8e20d8ae308092d961b081f31c412b8e16f8dad15c60c1417285970b36312c17a836f06ea0fd420acabd085a2b0c5628ddd082a3622571cdad112d281e2178ae293cb0c0c45f49d7811a2b624d7c3ff064a37346d285b893472dd40a98b648b9f0b8c67244118822267a2e6c3f51886330c2cd85cf18de10dc17244119c7e100c4ce8e3f13ca0c944d189af07fe281c4eb82df060634bc2cb859d0b3617342ac83f5134a21b40aa841093af0ecc50e49af880626bc4eb4cff843e051a4f2c41b0806267420d89a3140e0ecc4d049af85be0ffc4ed89df13ba023c18189af05ca165c2cd8c4b07ea37ec21689e31c6e27924d1c325080633fc4ce83ff134634bc2cc8c7b06a60dd471b89a899ff100c4ce8a0785be0ffc4d189a5135633fc697441b883638fc03d80e700d1106e71f841b1a3d0c5e18b8a069c7f0c5c193899c883701ec202841b014a01a220dc005083510ce0c98c008823337421984109c5f0c141b08e2e9c7b38040184da587aa0f4c0368da5087938ee02085dc9c73074c1374d67885e142221bcd67086d38de1ff8da789ba369c6ee4e3586ee0bda719c42f156d101619384049c630d845544d1f98be01ec03483d5056b0ad408a459f860638b468f859e9c5f0b9c65e8e2d86ee0bd2715c42f1bc6177a714c0410b85389e07d805487d70fac1c84de587a20eea6b8c1930082315a6aac1270256015267fc42d0b2912be25f84ae99970b746aa4c77998631bc67f47f987ee3892266cc77069d0c5e0ff831688330c146654317862e106426647e98082097463245dd860a13e22bac25d1bc910663f48da3132e1774171840506b60b741fc83f71ac6266c20c835906de0ecc2ba8e0f07ea168c6758cc110d910664cd8d630bba0b74048808f083226a46b88c711ad6319c10a87f903cd106616e83b31c1e35ac101841898fb0a2c07d44cd899a31f20d9c1b302920acc22149ad8082097428281e68ff326cc12e89ac899b13344cb47c1848a0322266cd6305c60db41d383b3064a133416d87c10ff21fdc25f87fc9c2f0ad408c441987ee051c0a584190266123463784dd1c1e330a6b4c1d30111358e6b189a68aab04cc6b485549c1715642be8e16999b07cc70b4c7d934233347058c7c999b0c5c4cb8d631336286e66681470406079450d857a999b052c6664e2589ba1232711c5570af6385e70b81329c430ba470fc59d0ab233fa70bc14b1a8207923f6c7ed1b4538560af80329c0f0fdc10f84dd028e123420c82510955363618282e6862f0c5c4cf87e91b4517762ee8e07144117761b089a0862f0c5c6c685dc9c1710bc5164d8d9c0e1fa419289a1074e0b6a662c42f07e917762ee8cc5085e287c6b8c3b31c1d358e0f9899a8bbb17744d44a1b8b360ba22eec3750bb9285e0b8813093e7054416e855b13e605c40be8d3093e7177c284855902de04c22adc1511aba32542af855b0a0e31bc0bb813093e307cc6b849ef8b86177a4f0c36f194515d650d8a15071b097c6f24317862e0b741c68575076628844ed89f90772271c4dec04104ba186e2828c6a8aeb0b742ba89ff13c228d421885df0ab2143430d81931459186e218825f05ba04c40c181391abd15d64cb82dd07ee383c2ef8559133607cc09a8e1706b61fa470c8575070616e619282da8aeb0d6404889ab04da31b21c6c2dd13a627c44f389eb076627cc12f843118d90c5e2dc831709ba0ee430d8d8d06c227fc50b89cd071a010412e8443137a28b40d182111ac50c5e2dc82e31c1e387c7058c7d06c227fc50b8a35071a097c4de8405145a084418b819303d2220c2ba8d148b730b74710861b0772) (q (ReplayFast.packedGroup 6 0x6cc21b85e503e6173416e8e611c32315a18bc317120d179656885cd00aa30fc52c443783e60b7472941b380aa10dc30881b317be39844fe41b39c52184421b85e505ba025402a8a1513ee01040c98d311756033c0d946119c5210dc02a8bdf085e184250acbe107fe2f7221bc5e5086e010416e85070abe38847398b56886f38a421b45679b86368a21bc5e5012a39d421b8055019e2eec0d98a14886f39c4020825d032610bc0c384370acd06ce0da8443036601b473bc3d3022939d602a8aa7007a39ce16e85070ade39662178e589ce301547314e6f98320ffc60e4e6d87160bfa2f2ce6d0bca39ba4cace61132939be02a8a589cdb173461f8091101e368a61fc09100aa2a8a2e6ce290b9a0154553461183260b7402a8611007e30fc5d545e59002368a21bcc6305ca179463784369cd70eb42dc45cd8b9a38a61718e288b9b1734734c0551519391e1b08e469ccf097c0f44e6581b202740f44e6395520ffc5524b65855e06e224ac49506f211fa2e6cb650b9939866e68da285fb17042ce82fd05cd2d965b282e300aa38a45364e5f820609740208e5d89fe14dc06c4cf5835213f262ac25d0ad633d462a43e787ce0cb272dcb8f07fe2e4a72cc1930ad538a60028da307de35841954611832618422e6c5cd1c51184616e803f0c2117362e68e5780aa39565368e49900a368a2e6c2dd085e064c2e64e299c520ffc02a8aa91c8f20546d14e45832e185a714c055154a20446d14e1f85ba392a6b3cd930229353657b808f17a134c60a88d309a172bdc0468b3e99cb3534048808f159531462d78330988b29040478a9c984f28f40478a8095a310bc6134a17942e28f2490c921011e2b42617ce45080610046174c29950202445294c27832615b2603c4d1097515b612e856b0ada31aa5afcae107fe2b92596cb2d07fe2cc22b5c0410ad52d7651d808f14dd2b3e558808f1491238e4718091011e2b3a51ccb5d184e023c51c4b5d819e02446134b5799ca2af24f7c2df18a238b2257c4dd0975068601d8041127901564f784af0122068402a803b008224e258ac403164d2ace16f8d6716ed27be4f78055034212bc04882df0a0e24542b78a5104ba29d453944af834212bc02a8ab300762542559c4af03420b7c6b38b9a94eb0654727498985be000c6ab4941807a2502490cb17011a2d5a471cb15011a2d520d0c05505be068447189190076262428385570ade34040a5815114f605146228a9291c7068402a891900762a4c16f85070aae342a0d0c05505be06840f9889111c6024416f81f3112226f453a894291c707cc257805505be29d44c148918076064462b41a180aa0b7c47180910342248401d85070aae0fd444884031c8d248649284031235068616f81a10076000c6ab81a105be00ec2838e41032215bc471809116ba09740c384310766395456241a191c6024402a892106060684489492192420ffc49248e3895e015416f88e316be00ec28383f5085e301c2018c2891c712bc16f8e1f0076141c00185571566355c4714ab387fe2aca70fc4af00aa247a6a6cafb011a2d0a613ca4516cf023452d498995161004548497196ce25c4201898896cf0ffc200897296bf2614201896e96bb2d741ff8b5e91c70b7c2a98c6309fe146417182f1000a309c0cb84f91b2e011c098830116ce238a685c2df0aa6318c27f8519000a065c27c8d97008e04c41808b67111931d649e809112c912be25789ef80aa246401d82df152610bc4f74c6582a23402622c1a31b092e9601c80028ab700ec6b244af895e156c16f803b083600ec51d8abb04ba29cc217819518c912be2ad8055122910b62168c45095d29560168c37006516f60c88dca8ab70b7c2ad8d4d0b79285e0468a528b7b16f450b461d8082141a29ac5350c39285e2ad8ae300aa0b7c2ef8e2912220234489455b80aa0b7c2ab83f50ab60ffc448c42f0b2a064409a85db83e62af22cac42f1245156e16f83f5085e15ec2ab85950ab6176c6808891029609740f48203028e2a122adc2df0ab6054450b489185be0fd4217803b083636922edc2df07ea16f621780551245165616f8e3307e914760cb8d0a88370ddc2ed44158072141a202c9f118ea388202ac05508061004202405580aa0b7c20a841b008214242178a9e8837024452b441580aa105454e44118af6079a02ac5950a3a024402a84110836295471d888c8b2b015416f803f0a0e15bc2ab8a691526064c2178843026206142f58a7a8a3b105402a8a8e8343010427c40ed85be16f206ac03f085e359202ac41100aa106c06a809101da06845288e3b111106860f982df137a221c52f8e1f1b2d03b65308e3b112d035620880550836105416f8ab301aa2e6c2178595174903560f982df112216742ac857d026a31ac031c173000501560768e490122023c72882df007e141c2bd805514a209740f48a67042228ea02ac2df007e13fc29b85070af615bc27d851d00ae0014528825d03d2080c0a481a1034603540c0805500c5394616f81f3007e141c62b857b18d605d41fa4e4981da104416f8d8f0bbe10c47244e4f885e061a076c41508222acc16f80ec9c9b0b7c01f850681db29bc0f9803f18ae064c558405580de03b40c580549c930ecc5624ba5882a106c6cb88bc9123365c44849af85be165241ec42f08622e92208c2f1107a) (ReplayFast.packedGroup 6 0x31ce15880df07aa04542788bba94c700b41218a62984b04bc41d4c1f814e002a5e5c0a701912ef614681f8977702bc0054a63852209bc0eb8a6296d3037453cc28b1949298e0ec802c813f33e404f47778242047c091811d0f0a00843bb4a4785c2141a27cc03b09f1285e13982350b0d27ce15781d504dd26b606680b28fef0a1c0fc47ed87f2349a258c2dd02f708440bd8e7f09611586182814f0ac11f4616f850686c70efc1b145e585c213da2e6c4e7196d165e0968ca88a6f04b466a44cd8862334a25ec12d197111c62188d72886f003c6684417801a33f217ec1a9007e27c20bdc5090b5605ec4f841b18362167c16e8de305fa38cc2ef435d83463122144c28904d106c60d8841705ba397c73082dd06ba010473c89e286bb0b74730835d0fd228ba20bc1b105ba105c12e8b951a5210bc5c8441785ba1fa402081b11cf2307a0d8c41703620b7472f843688cf080c63044379cc21fb421b82dd007a154c63784670406051c0a5813303c63862233c03d08cd10de73082dd0fd21fdc6d141b1899a06c416e8e5f13b106c620b81b1019e02540da8d6700d9105e20b8e7b00820b7473c8a88882f11c421b82dd082d11c621b8e7b16d110de21b84711cc2120626e8da308860b3416c81b888e339ec16e87e9177510de16e85cd1d021fa45e544178b9a10da17ec2fd00820b7420b44678a0e15ec630441786ee13da17ec2fd012a105c1a682ff07a20e4a228c12d19b1105e16e8451082d057e0af8146882f2aac17ec48108ce0bf46ee841705f50bf623384bd08ae0b7417e835b08e207ac4d642fd85ba0bf225ece470b2d119e04a834d08ce12743e88d8888cf119c1b0859688cf119c20382dd1cde1fa472d446789ba115c04a8ca9025a17941b080950bca119c5b4821104ba353c0f4446783e614dc12b84bb097a119a2f2c2dd1779165e16e8df08a6f07cc6ad44818a6e033c1a6859719b604b424082dd0b9a2f022cbc597069a033c2404597972e30945688c208903379417f447f825a002a02fc05f08fe12042cb45058426343a02fc47f090238dc02f847f090206cc0048505142e39cc1fe84531bf5141623f848100be06cc00489f3148e32a45318a7919b237ea23fc5e508fe2a4a27ac0410a0a31ca23fc4f508fe017c63c81b3001232a453b4c7989ea11fc02f81b300120b7465487e9157d2b1e63782031d0a04c223fc37508fd29e61b081f31a763a220a1c203028513d62b384f514d917fe2ce836105d113d62b384cd85ba1fa45534481899a120402f80091c36167c1b08a9119b22a52266c4f5099a12041bb805f05ba386c2cf84f715c60d842bd85ff02fe14e22ffc0091572336456144f5801206cc654805e899b12041bb8cf2896308442eb850918d230ec0bc813e890312042b38a8c890312042b38a6c8903017c0d9800909ea017c0d98e710ace2aac2668aa888ff0b7402084f688a3010473c435d84ba376202fce8b08a238a42288a9908a229e42288e8b096206cc00482dd19060d841ae8ac519aa167c563821506ee017c27b817f18f1017e10a83770bae14246b5847f189614a42ff81ed093638d405184810c06017c2a18dc49907386c258c56708a22ab210ecb29011a2b720d8c21d0362052204fc11d0242027a228c43105ba3a2c2288e050b2e097c6418e830962298a741c4310012336c0768a469c0b11441bb8e8299e70b746794c839d16320c6fd4c99860238b2228c5671d1610c4546825f1c0a06cc0048aa707fa11445548361097e3262702ce8f151a38145554e8f94b202345214e8b9d022a647458e8114f13a361ba834e958310bc5604e8b9d020b743f48ac09ce70d847398e898b3a0ba25d2c2dd17493a1e0898068977b2c3c2e68bbc9d0b052c0a14dd9842a3762669c04119a53a0e16e843119e53a0602084311b0139fe0bf817d09f939f616e84149cf70b742e64d198486088a266c37906c2133468c4e7986f213da73ac00909e938a67148a4e9ccb09741098cf49c0b0b74694453784c2010416e8e05191213dc29b8c671cc939ce0f98e0a83cf17141c040638ab215f409a806303cd153e218825f0a9d39c60048ca89cbb15f412f81e69ae701046b94d3b8afa34ea729c215142938ae01e81030a5632222eac42f032601042ea4e29811a2992710c1f30719386601e81031cb9298e531808d149914ae29580a29c1311442384dc1993e317608585158a2a18a2238c49d08e10bf66f182fc98ab127424545678ace30fe70482fa8c3b07a430e857a9853177c2868c54982711641fe4a1595a6084459e445b88b60ff24f8c21118b906ce02a8e29154e01540d98e2914da2a340468a5905ba1fa20d9c055036638a452149959486023c551461182a21ea22f2c2dd1c551736020825d0b5708446e044f9861213e221bc8311b4506ce0d98e4903660154536430d893216ac1864317832606120d9c317036620246d143179cd206ce18b81b305ba26f218bc1b3086e179422e85cd05c60b7430889f10af6141c01f8995062d18460d984370bca184401f8a15132b02444ca4a158366173421b85e50c2200fc22e82e3062d18460d981f30b9a0b742838e231851179616e89bd00aa17940488b508bcb173402a8c12886f06cc308809115a210dc4ca85e48c2317340d984370bca0b8c22e8611062f398401d83168c23)))) (q (q (ReplayFast.packedGroup 6 0x18f210cc0b905ae0b340fe8221088e02e416b82d305b20b3465183eb1b9a12020fec12d182607f2006c219001a0f9431242199bae0036405800d043230fa006c80b1bda0fbc1958043001a35544068dbf0f891db601d87dc8433373410c40d781ae178234dce131059035e08180d6858702e416187d48adb06442b646259016017c407400d801a35822f0c0b90ffd15fe05c881b06f620aa099c14f0265155616f83f1989e04ea1c3c00f06321552199c38706662112178c84105e21f3a1c3c14f02a620e2188c3f1192102e6404831101720e1c0478125025202cc10183e5104e214c2ea88368aab04ac094802e88330ed420c45278372110a278c2df0bc10c4618880b9011e049409480b30406106620c857b05be370c283441983d20ecc40c826110010c461f280b885e30c1c42240b98172203a08dc14f18b503461b08418817302e4068811b0012023402a81fd9952111a05cc0d105e204a409283ed071e02e4188808d040607f412e880083fb07a42bd8c7f101e0d4c1ba881681a3203c0fe805f011a002406884f110150c461f68125025234da0fec80f0237049409480b506de1592068c80f06d620342bf8801102a0b4c16b81fd0256049409382d9025220140f9852706c2202c21b87c502360014188881102d605543d387a102660344523855686230c4441f411b825204ac21b87c5102a07cc09280b3016a080c6458555029605544088311023515fe0928129011a02cc05a820306de0d4c09281270b8215f40f4825701d515966e185e48a4f049409387a30f76034c6ad44f18a9a111e1f683ba87e330f468743e5824a049c16982cd01220edc6c543e3835215c21d0c1e3027d0cce0aa815310610b0e3f087db1cbe1f7215ec1a902750a466e185070ade0a4441084cd108d0a466e1829110ba1ff40d481f6852310c42668dc91b9d0866020803f0fd507de21781848283086424c411b880210aa08cc3cb09ce073465640f7816e0452071c48f09c9036e12580c8804b0e8400c840f0a4e01da010c025088e0082057c2f30665008608e811f004200943bb86790c32002a04fc3e505860af41f184490c4a1362012c0210242047c08e87850562009404f83d50231027e010811f024204743c2809f0cb22eea04fc11f024200340ce80af0f0d009608f81210042048c3b680250f0e01ec0574025823e048401081230eda01ec0ce40218042009404f80db01f1027e04f812d18e6008204fc02500420ac4148809f01c603f4086822081c7027c14880f701c6009401082b10516088408683f101ee038c010812100ca13c40ec409f81ee038c012802105620484091809f05a20a2c5b28141010e0fa406f8116813f008414880f701c600941588121023607dc1378ce9013d0fc60908123015e1dc204fc083013e074c0e8802c8523009401082cf1bd507de06e80fc83b3020c04fc09f001505063b9877102da1dd207bc0250339038e223802081c305742b2860c815f07dc41d81910fcd029e0968220804b0084223800d00420484091802500f600b4318800b015e144c62f4025809e009204fc65f02da1982041c6670015009600680210562048408d812314c600b43b881410ee605b45b4877480430484010811d02461dbc027811d0242008432d809f0106038c3c581f7014e0094145828d0f221e3c0b6878d18f232fc2894025813e008408e81210106038c3c580a70cb60384010811d0242020c071878b03ee048c3b7811b0f2205b43c680250482090c63c878e81c70a440cc40a7823a0484091876f00461e24674828d0f1e04bc40140838246047409080210ede0b440ec81d30f161e340b6879119d2027c08e81210042196c0704025855e38e2010c0a7004a0084041809f023a03fc148869701c5029e1228bbd004a00a401380830bb2047407b87b70f7a1ee417c80a681ef07dc612811d0f561ebc17c87ad014f0bcc3f1819110690096041809f0246047407f8291051a1dec08e81230c6a038c08e81230efe00940fb8c250ef1020e04f8245001a048c08e80830c6a32fc0644083813e091434d857f01ee046c04183f104de0abc08e800d048a03240538cf702e61a860b686988aff047434b857e8d37027c1228123023a013431a857f99ee032204fc09f0242048c08e80f9001a01ec3b7857f0c3309145e5457f8246047431a800a85831a9400541f7832606543ef41598c3215fc0fb409f82b21df401082c1048a047407c808307e2027c06480a702e605b434b800a82e71a84005409f8efa03e4041815900420b04122811d0d360a3404f86970f29027e3be80f902b20084041869b058e09141f8811d013e1e040b987b48d37091408d811d04de0abc0648699183d027e0ac877d004e008407c8083023a080c16387810f4a1a6434d87b3001604bc053809f10391e0612287968efb03e4091811d001a0b043bd8159048a389c63e82c705a21e040b6877d0f2f06e45e5847e858305641228123023a0a44160863501fa00343cacc1f019105660908123023a1dbc0ac82c18522013407e415982460474090876f07ca0b0c16082bd07c6046c009878b14f21e440b6878d02820abc0e981b90f1204dc419826f052a0a343cb878f025e05642b1881f0c4617c413184d9038e1e6421d879490670474090878b04821e3c097881f04ba20ca63ccc250f11) (q (ReplayFast.packedGroup 6 0x554578449f829e054c1098ba08413268c0a78155175d013e12982cf05aa082402786f280f70064334404f84a2094c104865d049a198c2f08631048e1994027849f094601ec34d874e80f704bc00c8669068201ec29b476d94ce054c53846f38336197a104c209009e128c1a0832100f60bfa34dc7710ed908262f0804f093e128c128824704120d9434d87110d861c543b683570ee6054445b469b8d36006c00b86388d370bec3b687730de6237446a88d70d360dd436483d1071d1dce44487710d7e0544449476d825a222a104c2fb0bc2013c24f84a3025a094412382090eda1afc31c801706ae1dcc3b8888a8ee7234c18188d48ee3084c44c4357825a0d5a3b6c12d0e2a1db4449876f82a2222a3b6c8bb13ca22e23a7c69b116d0826126870104a21b0c02784a3059e0b540cd82088e6b1b1436182f30d911c5600a801b0c891c161cf83a30e691a6e096869a8de722dc5b8830716e91a6e462815111b10d9600383f906c919b60698aca8c4b08441098a4c8c331afc00d87108bc30d14251812507a60d146d4407b80f6049229bc66b0cca002417f80b70cde0c8433482f3172a2b7410a8b70872b0f641c743638d7e026c36443138dba0bcc37042098db604bc22340ff81fe1c5c04b86ac81ff026404d869e81eb1a1c34682f30d15013e251825104a6013c0038033005a0d2409282eb063a0d2417f807b87ae36a2028caed15e60dd4577404f84a6094424f84a3049a091c0048007006600b41a481250a6e004c22e822b059e0b540278c37033203fc02882e3062617841ca80b700f61d5438a87050dbe03d4336407b801202dc03d83630d0619f4340868d01eb04bc04d8a3a80f7198c32f866f025e29dc6738a6e80a3398418e404f800e00cc0168349024a1174115804300a2013c03d8c390412002400385370066004c09682e3062617841ca80b701ea1bcc38a866d0c321d5207ac009016e04b407a867f0d061a3432c86198272026c51e40f5877e0d8c331865f025e03d22f0c6c70cba0d8c33d439587b202cc1ca425984b20f3c2f0456d825a090c2b6460b825a34622f0c25d04be1456083851509ad176e1e483cf0ec116e612e8b588aff09142b6c2b30445159638b82f30e2115060e881b88a7f002409680b51a8e02ea29bc3fb001213de1e8835889e3053c2aa44af8322323a211c12d0026005c00a87010d7a108c0b342098682082418e448187f20d041a18424888f04b45338a6b111229c418481530d8510de36586cd08121b0a20cc1d71961082610482fe880b1d3c179873e87ef378415c838902290fbe539819512290a4e2a080f283b70a4c0ed819a87db176c54943e5953207cc56243a984ba097c5324387870e25ac12e8946870f098c12f893c870b00ac6584357919623c410988d88043101c09680210f9a20bc0a987c8866708f42058498861f073403b4035816a00d405d42f1801201541fe42e7852a03ea16dc88905b322340f9889685af080c73342d396b6097c5a142cd86060b9a161c3471bb9003600689f285230034735426f801a16e2112c00d1b4508260068da083fb0034187412b801a0ea2094c00d1969049600682da81af003413740b982be186470a406789ce0a8c3054035848a0332006c00d064e02e401a83e5024a0ee403380d704be2162092c03507ca02e46e182df0a0e15bc3eb812501ae02e2093c4030a6d04966e18a7510ad035e2f083770ac9019e6e185e110960ddc03340b98172374c40640b9801a0c9c6e68dd5006a0f942f2880e80cf17944254035824e019c16f8041017200d440c40b98a0e376c4094067801a0c9c3ee803b00ce209c16f869b006b00d405c8067104e15fc16f800d064e07f41d984f7105102e66e6803501720fb40338397001a0c9c0fe82250522049c2f08103001a0c9c16f837b01ae13c47158209024a04ac3c181290f260b4c16c85cb033e1ec2148c035102d08962f0800d064e07f401a80670fe61fec16f837b00060ecc68f87f483fb01043b64127901a019e01a800d01720fb4093806705223432033c129001a04ac21b82d705b205ac09382cd017200d411283ed028e07f4033829187660e4a093c2cd006a00341f683ef05b2139421e8d17089d019e09380670bc107f619987d30f9605443e741278bc20494094879a80cf019c04e809b194d019e2f0812502521e7404b87ae806b019c0fe803500aa0d5c17f880c806b07f401a800d024e0866007847e83fb0b641f7800d00ce10042278ddd088d049e006806707ee049c1768358824f00d4006806708020b5c16c816b05a6100c26883f7059a0e144048269024e07f4257853e83fb00340338403080220241fb8385006a0b5c16c816b05a613441668269024e07f4257885e83fb07cc40085751025049e0068327024e20dc42a88270fca10c42b641279a82106201acdc300ce003420082d7080612ac1fb80b9059a0884247836f05b205941f7844f0bc20fb43fc83bb070a00d442a8837109221042028850806b1784095812905be13c4180803508820bc40d189f11011019e0fe8219069a11641d983fd00ce377c406406785b20b346e681b901720b3416f82d70442049c006812b064e04941f782d900ce0b0c220844f070e32cc2408290824f1784092812702521a0c32c80970cf112060958807008a18e41f5c6410272) (ReplayFast.packedGroup 6 0x135a32bc3ad02510ca61e883290249189619181248c430b7c1fa4619869201a2123c3f9048d17866c1848e8b77377422181d516c9162643e886f10ee06c4438458187aa0eea231c3d51a910ef613981e30b12160c13242c5838609ec162415988c605641de40b98632003c05c847e8ac70b1c16881b88a7b00f408183770b7514860e88163059206e226cc4dd1bba36a42268d38894b33ac65e8d968943166c172444f971a07cc60a444580fe01a21dfc2b91ced03ce1df853d01e502be19b80ae81c3102c070833288470a841e6810a811318940448a3c87d70adc272420d867a0e8c10643c39b7a337c13f436399aa139219fc62709b10c8614d8108862b11a425341c180b2070403b430f815239da052c0a5019102be1e280ae8583120c253427f867e0c3a129c251172206544a74251832606444bd424780aa002a106c2370b01056e16f8c4d1a6501ee38a807b0c61022610a8cae80cf04b42f0874e809f019c106804f094a049404484e10879022616a844e80cf019c106804f000e0944126824704a6128409282c10112056c20e803304d60b6c37e426b84fe228c455415b841a056a0aec1cb03861b8a044c40700ce0c540278007025a0944126824704a608ac04486fd0e260d8c019841d0e32072c19c815d0ac617c4224408984d6083409284a100ce001c128824704a60b540448033083a056e0ad812483b3002400381d88583002405983d9016d0226004812d011223142f088a1022602ca135c20d024a12840338315009e001c0968251049a091c129802d04d623141b186fd0f06178461c8e87114109ae106812504d60f54034427f825a178410b88dc84d70c541238c3907d6091c18a8c3904d6094c1288007005a019c027824d04fe1bf4375805d110621cc0f9887684ff0b6c3c1426b8e2604e43784067841a0c54027825300260494033827f0c620064334826b083a0b0403483db08790b0661c844084ff083409280670642004c18a804f048e094c38a826b094210743be80150c82002405b864d01361dcc23e83d30cad019e033844502b70f4c21e406785aa0834009808906420c54027812d048e094c03384a5041209ac23a873102b6006c227873a82b7015c0048007059e0b24332867103c61484041867707aa09a41518ca10cb6033c313854b1b89019e1e182d5041a004c044805706420c54027824704a608ac16784070582199433586710a4219dc27382a307aa196c08e84d1033619d432f827f025e070c03385870ac6187c2a1815b1942085c08542c189420b54106801301120c8418a804f04a2091c12981210036108c20e86190582026c04b873707b21a92160c5210e8a0a8c27383c305820f5403642c180ae0024003822b059e0b5403282c109a2066c08587410db6150c13f81c30b0d14861ed843b00d9108e00487190efa02dc3ac809b0ee611f41e987668643004c1068315009e0934123825305aa198c211801b0c7e1c04044812504d6101c190841d0e110c861e187030cc61bf422281cb06721df4383809b0882015c032869d08920a84310810a84d712947368320841b0c541268253041a09ac3318423003618fc1a48700841b0d14129824d04a21dec3bc86630f021c041d18703048e1bf419a8315009e08ac31f8783039230e402b877f00ee12943a7851f0a42149423a861f0a6217dc06084ef041a1c24650843b0e191e06129824d04a21dec3bc8663048e1bf419a8315009e00241a483470c7e1c240e487830f0210f420384a5090602dc383809b0a6d1e0e31f8703025a1ba4035813900ba21d23c0cc3900ae1efa3bdc007005a0d24019426b8682094c1238251062a1dec027812d059e0b243bf84a50412078c135477f87f2112c214426b8efe006c38a872106963774135477f8012001c3348083003209ac318834b1bb91cc6335801b0e611dee3328619002a0d243204777889611021b1c8c5119a07cc45a4331889610f218ac04f04a2093412382530d7a1ddc252831504a21ddc02784a50662094c32e824d0d7a091c35f8009024a1dec20e83630efb0f5c21e477b800e00cc16d477784a2001c12987770ef600cc1a4812507a61ddc129800704a21dec0198349024a091c1fd83d109211dee198824d04a21af43bcc04f05b51dde1288331049a1af4027800704a600b416d438b8c72001c01686c50cba1afc00480b30d2a01a404b805b10dd0cc6128825306620d0432e86c3002e0d1431c43158716101c1f4865d02421afc00482cf05920c542258441072e1b2c3f68c39016613b41a4810d0c7209a40e68dbd0d8217cc6fa438b880e1b1419a86c9078a112c22086cb0fda30e41a480570c72325c6de4331849a094435e82530cba091c35f804f001204941c5833106c702dc36483630ee611f41e986ce8eeb2be41ba8afa8663013c1c584a504a2094c12381250786197435f83d907ae1a5404b82a106621b0c309c41d08790cc634a86c500260fe41808017066e10a431c861300ae042c2a485b306610e2e129824704a204941e180130cba1afc16a847509421dd41c5848307b20c8436786950d860a8c04b80170c72022402b8dc08eeb04941fd83d309211dce5808ae703e62c823b8c6390de7005c36145e1842a08444674537825a14dc454449f825a127c1ab8537913e0544450449f825a082424f8ad70947))) (q (ReplayFast.packedGroup 6 0x1c5c0d38b47076e2fac1bb82ff17c5069e01081e70052039400480bb1602069c256871f0e2e033c63e8683096e0bfc38e8be307820ddc1b985cd17d60cd409541a78e2e0fec25d870f05fe2f8c1bb8beb076e2d1c06982e70d0503960108029025a2ecc0f383fb001212b411380950a7e02d412281c3044612ec14b81a7019e099c069853f012a04b45d985db01ca19ac313854b021606a4173867e834f04b40048227016a091411182c7052e070c04a85db0a2a041c397854503f2160c386827304c900a60f38021001200a40d381e103de095c00483fb06b2176c09684ad044e09a438f87170cd6189c2a581ed1b8a0a1c1bb82ff19ea2efa143c12d19ea2f120f6c12d04ae00241fd835903da2f1427e82598346110a0f6c04104ae07a4523857a83c300241fd802906b2008400383f9025a080c05d81e103da084412c81b1176a195c17742598042002410180bb025a09620f6c12d00120fec1ac81e103da09661dc8a1483db07b411cc0410ba5069e00483fb00520d640f38021025a12b40d38203054202ec0f083b905c228540f28af3050e097402081a3189207b62178b1e83cb027412e8726834f0fec004802906b200841dc81a705c216e431641a78772079c010812d095a069c59e81e505fa06a428a8ad30a7e1bea0f2c3fb07720084004802906b22d640968b3d03ce176c25689cf1cc22d4c0f283210a96189c335871f044e14fc03641e58e5e374428a41a784ba1872014c1e70bb60fec00484ad053a07b425d81e501761c7c38b866b0c4e18a430f854b0e1e09643c880db0dfa09cc15384e7023a09746e28057019208ac1278c390b22069c01441e587f607b425d829d06b6079c0108009025a12b411380950a7e02d41228223062a0a5c16382cb03ca08e4143c25d04cf1cbc37681a909a908e60968b6d04ba2f240cd81930dad07962ed811d025a145408387610df61cbc3b485470a8613ac1cd850f0b8e0dfc1a885c10afa079413982390b0e125c0d281f316d907b6010800903da07be14380ba83db095c14e81e70bb60474010812d095a089c38f871709ce0a9c33586270c52152c134879101b61bf41548dc519ea015c0968b6d167a07b40f782670b2206ec0d381b90dd50aa614e8021025a2a240108041025a089c31585aa84d3176c09682270e3e19ac313854b054e2bcc28a810b019e015c0d482690dd50a760108009040602ec14ac12d011109a609682ab0ac609a20f3c0210d6e0a540f3812d044e022434f41e78d5a04b4113869f08fa2c0417f8be306ee0ecc0f3429580420fec00480070a7e02ec05a8699048a070c25d817302da1a5c144c1db087d0a1e68281c283cf1ab4004812d01761a7c23e8beb03c32f141088b18838704b43b6402187f6124401082af08850396173869280531ba435d81e70396070c37b81db0da1008607284b70c0a013c1fd849108ea04b425680a7012a00a401085db050e07820f3c6ed142e1aea0f0c72f0d260a546ee81db001a0566373809f82da1bea010c60501ca093402783fb092211d40048007095a05cc35686b70cf21a7414e83c7052a135c06b861f00421a540eb81d10d421a5a010c1bb09ce0a7450b81230042027c31a81e10d6100a61fd84910c0a013c05380e5096e12b423a809502b2002405a860507f612440968d8300521e520acc1590ec21adc39787530e8a0f2414d80d305e60e6408383810b8e151a0acc2890552056439081e70d490aa6356872703cf034c28a41598012001c1cc815902e61aa414e82f30ef2135a0acc3990a2a19ac06986230e46171c179838081cb181402783fb092211d425684bb0552029c04a815901ca195c144836703ce1d043af86b50ea20e6417987790cd50d9e33c868d051203d4343866b07321de2072c0e50f250a261ee828883cf056423a84ad0782195c0f3828987c20f1c1e5879b0e6d079e30283fb09761244154804f014e195c1e0811f02b2139c04a8475025a12b40f38287854e19ac313854b0216015c2dd41e78d5a1aa40f386a482b30fec30280090922013c25d82a9014e02d417f809508ea1d8435b876b0ea60f2408e84e9076209a414482d104e20a1c14586e70e1a1a4c1e081e70e8a0d041c2812b0d9e08d4097858d02b21d5c175836718aa0c722c6c4350ece107620e8d3883cf0e64179833703cd0ec627487530762039409481250d261d1419a83c107320bcc0f3c1e70b1914562ed82a70a291e6e3a386a90ea60e642e64799889637723cbc63d00b61bc23cac0690b751e4e14582688f1713b427587628ef71e2c4f5476d8552088a2c7c3c50c2a163a381c7030ef61db23c8c10106de03fc04e866489ab0f3c62e84d48b1f048c1cc858e8f1f0f44092478d86f2085c38b478b9386279c4d881b113d114ce26283a5017f14cc05f45fb8bf631aa3c4c901032a277a3c3c92503e624523c2c4851b551e0e1f48da8862f00fc18b42b580d20ad403547819c0e32a23bdc14f02aa2a0a147ca43051e29323bcc6230b8e0e0226dc47d09b5163e19e858e8ee70bcc02d8a188ee30bcc19b832c851f0dd4522424d851e09323b7c3d302491c5609687150e050e2e05e877107151cc60ef81648e13013c254470391261dbc444467789ce32aa33aca8f152a0d8454544db8546136a235c4e7053a35f450b424d849a11ac0fd466b854e) (q (ReplayFast.packedGroup 6 0xc32033c12d044e025c06d80670026070434f86b304660e6c1038699027206fc0708bc70d62103c1a386a4840f08cc09682b7037210ec0dd86b1081603840f6c21117e10706009812d013a1c6c1cd81ed03821bac15b81b90876074c38987190c82102c02d83c28383004c0d181c104e2137c06b844d088107060df82a5047a13ac08e83350a161644288860d03820ccc320834b0e3107b609682d5059e092c61c81ec80cf04b411380db012e032c16a82cf049630e4033809d03db1bac37e819b0daa04bc5b681a913c5019e096869f0d32019c09c8b6d02aa2f1a083c0eb068a01a206dc6bf013a1a5201ac0c900fa03ac01083f9025a00d430c806d1b1210ec034842500fe2c6c0728167086d00d6064807d01d600840968035056e06e46c481d103a62b9c57989bf012e2c6c0a886950d8a016c31c4035806a032403e82ff005204b40e1822716022b9c5888af3137e069c01f86eb0dda1a6437c82a10466078c12e83c9073613c437481070a8e036c29880c10cc1070e26e8020834f04b457981a9137d06961cd83990e7d0326010800901910566191836880fb0084004812d08ea01f405d857f016901f61d98475025a089c07582ff0052008402881590d3e06940d383750e26070c034807d04a6079e0ce86d4838704b44db81a900b61bac32082b7037b074c0dc41a7825a089c58481a70e220bcc38941a78d3e18641a481a71371069631582ff034a00a20d3c64100b61c4a0d2c78d06f605ec5ed405180a206945df8377178906961bc837b1771056610982170ee903ae3b7802081cb04b429b80eb01c904ae3c880ff0cb503ae0a784a281cb04b429b8ad702a62b82069c12d0e0500a601080090052032605d812d056602d412284dd0445025e1fc842b068e3212044c12d0112054c0aa89d2811304b44ee814f13d900a601084dd005200d43938009025a089c38b80970eba022406481e30e0e09740168bbd01d5032601a80970eba008425980890e4e1d7c13c84e905fe04b411387170d5a0a6c08e8b0115b22ba457c82070192034c346812b01ca150c2c381bb031a34b4370412b825a015c0d486f5056e06e40e9874700b61932072c041025a089c38b86ad0846314a064c3b91595022609682270111025e01a802101ca12cc249812d044e1c5c39383fb07f21d7c04b870708de078c22f80c8812f1ab409682270e2e025c06d866e81cb00a401a87270d5a008400484b301ca04ac5de80eb0cda1a32095c75f09260fec1fc812b0e0d039609682270e2e1c9c356800903c61c1c5de80eb0d1a034c016cac904262b4a014c6ad006a1c9c14d811d00420fec00383f905aa0b3c115804f0eba039433780290e0e0904124871701fe123c364816d02b209dc13a82790d1a1b843af8199009a076c0168427093d05b60df81cb0dea10ec3ac4159874a13ac2c8858b0c1a004c24f840703fe117424d4029804204b401481eb01ca19bc027875d006a1c9c01083fb07f21c5c07f81e309661d7c095c46f1b5d0396027875d006a1c9c01083fb07f204b4122824b0e2e123c38381e309661d7c237845f15fe03265d8821717f5022607f8e030cdd00d625c8020805313741134021804200d401481ed025a089c0448716813f1cbc23b872c805300d401481e70042027c09584b7025a089c12b81f902b211f40b680e508ba013c256871d019236543c886650d0605a429a839c82db11f412b81f9009e1fdc37e4159825a089c14a871e825700a4010812d013e089c12b81f907f60bfc25d81e70012039423483591c0604b41138791051d039602784a6813f00d401481e70bb600841fd8009025a12b404a853f017602d412281c3044612ec14b82c70596066c04f80e502b2093409586fe82b3039408e812b0dda1b5c0de827b1afe19dc31382350a961b046dd8cb1004e190a095c25d020e152c19f40e582b21cba04fc26701ca11dc04f872e81cb1cb40b686f8810b29b40f98aa8806b00840f3811d0bb600a407281a704ca14fc00480b50176080c12281c3025a088c16382cb034a0dd40cd82670012001c0428b7717d206441db812b006a25a2042c009000e064c0ca8b7312960edc09580359c4e021401a42678dce11dc37241a587f612ec1ba82df001204b4256824d062a0d645f4819b16e62eb40c9842f0dce1b5c36886d3034a11ac2ae426586ea0dec1d98afa834f039401481e7004207b417f81a684af11dc23d871e83f31da423e871a834f04b41138af9034e1e4438f84771c061c6a0f6c0210a7e110a072c02900420fec00480e503da14fc05d80b50dea09140e184bb0e4e05b414486e083db04b4113871705fe069e0968af9042e2eaa072c1e700520084004812d01ca14fc05d80b50dea09140e182230e4e0b1c165816d03361b82072c761025a089c38b84790eba013c072876107660a9c273862f0bb6025c57d81a706b60ee41a78e0d1595069e0968ae907662bec56c862f023a1d541cf8afd032610bc37085d70bbe056c0ce8c4b0a1a0c9c17b884315ee0cdc1af852281cb0324337402983ce0084004802901ca02ec58081a7020607b450041ef869610f20f6c069075a07861a28124834f03940148021001202ec58080ff03ce069c04e866f0bb612b43b0866b0c4e152c6e28057025a2ecc0d486f5187203220d3c0290042002407280bb1602) (ReplayFast.packedGroup 6 0xcf403c819d0d7101e60968281038a011403c8865040e219a0e7c0b1000e00bc1fc814b00f610ac0e781e703f2103c3438645008a067436d41f98ca61a44022819d0dc9079e0588007005e0fe40a5842b00f6073c01088bf0322079c0588007005e0fe40a5842b00f600841fd8e2506ad05760588021025a001c01783f9084a059c0ce815d0d86197435c8639086e19ec00b804510d105760ce83f9084a001c017812d00f605743a781cf03f2066c46588ef032a1b9436d86e30daa0cec1098d78839f04b40e7424b825a1c0c03986b8816300641ec8128804300641ec812d0162089c01082c30249008600c80b107b20bec1d98390803300640108124847b02145f08ce116e102fe11f80bf1b71083e1fc812d1962059c0ef842483f7004c00d80170d7a18fc0ee8cb083f3196432f80450c61048609181210c6100861ea802083af075c0f6c07b0c721bcc32e41d787f210ac16d870b0d7a1c0437f874f081e097445841d38f0e24620e7c8651a4a218a00cc3430031071e06f80fa8033006421e41c3838607e43ae41c384ae1d8423c87168337066c3b1840d0e7d066e205840f0e7505b611f853282d3102c6bc415986261b6a064c19312a101ce1f781910326248a01ac64103c6190a00cc4dd003100ae31d80170cbd009e09681dd004e058a00cc343003100960dc8440803300ac0278019059e0b54012819b0dc90096015804f00321d8c0648021057201cc01a8341090236f439f80f709de10da00cc025019200ac01082b900e600d42fb85250bda16bc0278335068212042208c3900ae006407b811f0d9103de003812d01ed006616782d5039201d403b80430032066436d40358bee1494064802b059e0bfc19a81c50682110461c805700ea010c0228034823f1b1405786c2806b00841298deb01e9009606480250eb236f420483410e6d00960648021057201cc01a802b059e0b54012819b0dc636f41a084090db500961678335038a00946de81c7081213441a08740804b013c19a8007025a0d0424084410e961cec61c82f300ae009436580f7849e00bc0b340c98056008415c8073006a0b3c16a84ad0192066c31d40c9809e194c32882cf066a03242688654819310d414181c70bde1854261845f03fe18fa039c34b02d9014e326863b0c9219141798252806b12cc015804f07d2008415c83fb00120fe4237846d0482092c07b83b702b100ae01082b9025a12b4111802b089605b403e845d006a36c402b808101ae132c20382ff066a0fe409683410852058c00980c900a603e4146828b0086047c1e180730eb21d2c39d851f0b5e02ba08fc64d0c82194432a86490c86191431d863f05e610d40f18bde819303240e186510c661954324864509da047c1e08169078a0e646a841c387861a3c3b2874b0e760f040b484e90b1d00d6010802b0572112c0b6812d07f20d042408441085207440dc810d006901f622583f9094e109c0d3807c82db0704032844081bb0a641de402b825a008415c82230012001c0b68db7016e00ac1a583470e6200c4066402b825a008415c822302da36c41db84a905fe0cd401581c101ba1c643b18651046611ec22081b90e96074436581c306821cea0e1c39b05e60064207830c81bb070425480dd0882194c003812d0372074436683410e7e1014018840d003223920e0c12d037a110206ec4a9025a03742058341086e05940d3c1d1088103760968223066a03743208dbd0be2143c220839b025a06e42b181cf03a21b5435f823d0666126c22e81fb0dfa04bc5cc8375171d03761cd812d046611ec5158bc7093206a430485f31b7a112431e81bb037100ae3c58009004236dc05b812d0e2e1d743ac823301ba1b240b3816503ae00ac01381bb03a21b846f987370c9a1bd43838409024636f414f827b193503761198759066a102c0e58449088217bc30a85f9004236c415c812d0372073c0e986e10c9a037439382990a5d037601084ad096a03743af868d086a131a0b6c4a9025a008415c822305fe0cd402b808102ca035c13880eb087601940d387170eba1b243ac864d046605b420581c30246083a0d3c335025a069c0f6871b0ec6194c11781cb02460704132820f993a0f0c107820883830704132c40d06821cfa103c20b1bdd070609681c083db0cd413281ed0e26081c3a54265847a04b4320865108f6102c0e5885b178e331c5f841ed866a0d040f687110e76081e23d81c283db07241798024838704b420581c1978e2e840a783c2834f1afc36686c508f60d04361843705e6306a0d2c013078503ae035834b088102060d7808100d503263ac864d0ebe36f434685ef0c2a05a203ec44b07f204b421384250636058a01ac00707f204b421481631c0600ba014c16907820a4a010c12d004200a4075807d019200d402781c3044e12a40d28e03025506960d2806d137e069c34c844106961e5a0d2c2b7020e0d043bf4107825a07440b1844503710386070869900ba18d2070c06100b618f204bc04f025a025a06dc34b009e001c096806719c61cc204bc41f0e61019e003834b068e00c201ac02109ba041c01a80c900fa03ac17f8029004204b4113812b00ce093c06580130056009c04b809d0e2219043b98712812f06941fc812d0d3e1acc3528233012e1094358840903da2f1a04bc335025a1cc4354840705e6))))) (q (q (q (ReplayFast.packedGroup 6 0x347a0fdc10301470ddc051406385ba018a0fcc017195107be1828d6c8283119414c82330281079e0c88c58822b0f64055811483c3097c4fe41df807e06a41f841db807614220ecc2fb1cda07f202ace57044a015473441d7808200ec49f41cf85c234c20e3c24f11d90716490808d01222c5a0e0c2130ba9065e00085df02ff05fc0bb8dca80ab065c2018055044a02145548aa715a229641c683b9155906f61128a7e836708945ff41a7844a28120cfc225179d065e0d98055031f089454d416d8562354a0b1c2f307320c2a0aec303059a34fc17a4119807612ba07dc2e1092900b607d802c822f08d416240fb812a394a014c285005103e61e2877081ef10bc18b40f387b60fda06fc2a701bd03c6158830e81130ffc7044081885e181a03ec1971a2900960c7859080331a5c36e805b0c75005e00b80e90031005e00c878f068204b41f48ddd004a015c00b8081187210f426f822300fa006400482fb00ce0222012c019004a03a61a1878e804b01f4012801700320dbc1fc877d1bba10f409284df06820d1417d8067085201a41c7870906ca02c443f8a13094a2822069c7890322064c485408188820d2c02c407f84ba312203ec07d002e00643c7843d088604b4070833118721cc203ec0170032002409683d709be13742b6812500fa07440dc81070c320bec12780b3072d01f600c83d7024a04b42208777068e0d2c07b8730804b01f4012807f002e020409280e1088604b406940e183de01a2069c2ab0a81009603e808100fe005c00c812d024a038416382d1059e00943cc816480fb005c040807f0032137c26e8125004a11340d340258c160024096807d049e02cc01282fb072d01f6096807d02c901fe0ff807e804b02fc0928069068e009203fc081025203c403f82d5059603a400b800907d2019c4d680f880ff03cc06982c7059e020409280cd00cf001c018806700fe0702069c0d301ae137c07d80e081a703a4079811700320bec00b84ad0592013c062811901a60ecc1c740d387f210ac04a812d07ae110c06981b90d7e1a5436686cf00ae0a8c23c84d4822f006417d8117009e0464040839682330fec7124117810203e207dc2ab088503ce07480f3002e020400480b301f300641fd82fb024a0e5c3bf84dd1b3103ce027825481e3020409240e9803203a41aa836a81d3001c00c85d900660bec1fc8c8b0856080c1b7812d05de034c35e86cd0d8e0b6c2308447150e2aa42b08aa081c30fec60340df879e042a05fc349024902c60cd8436811326b41cb4079833601e2040c3d1003101ee16a80cc80b30384354864900b21bc203cc08910fd01d66d88442806b04b40de4017802e00641ec81e0802f00640588017015638040038031018d00ae2418396802f00ac00b828d038d00ae00b80df002e0b9c00b80b1000e00bc00c83d907f60fe409680df0056049401a846f009e31f425d8db10906020425481630efd00d606f801901f20ca41b6402b800e00bc00c83fb07f204b423980fb18fa0b4416784bb02c60b040eb4017802e00641ec826e80430e9405f401780e6067401a80170162001c01780210daa1b6c31d802b074601d40f58887111a22242ba889480eb19f409686d3112a221c430888b111a22243e3827d085e00e410581e30476140201ac0170162008400c83d90cca03a43348631067a1964003802f0242011403a80790cba01ec117803480f304b41248df302c501d63188659008a07140c58669067a001c01781210cc6218403d865d00f232c416482cf009e045c156867300ae199c27580750a2237d203cc2d103a20ab40ec40178162001c0178021025a033c0ae804f00f2005c33286310cb2198c116827d01e60714022886100f6197404b816303a219c433084ed053e03c2079c01701d3067432f4017800e02c40ae8079003200bc010801701d235ec0798119009e001c01783f9095605b40ed8419085105b6003802f0db61b4c01582da823304b424e819d02ce1c5435c40f38032013c067802107b20c541db8705033a0e4c36a86d30cfa1b7c04a823104fa03ca074c0190162120c17d83b3072901e600c83d9049a35ec1db848305f60e3a00bc3d9024a0cd40278007005e048400b87010dfa1a0431f81fb0462011401ac7c300f1005e02780cf000e00bc0b680170d0e0114322401787b204941a1827b046e04841338035002e011412b82650d361a2c347820b0426120c08c8692806b09a4074803482db09ec11b8007005e04b40cf826710c2006c00b86390c66058c0dd816c833f09ec11b812d0e221a1c32281c502db1f641348917041603c20aec0b1000e00bc010812d02ba073c0f3820f02ce077c1678249080e067c10381f90e7e19a438886870c8a0114134816d122d07e601080b102ba073c0f38007005e083c124812d02ce101c0ef82cf033e081c13986730ca607e438581c5041909ce01080b1000e00bc25680cf02ba073c0f3820f045609240968167080e077c167819f040e099c09084eb04e618c433181c501ba03a43334273825a09a40b689170322299a134c919032229a20b6c211042605b2133c6650c82172c3414265825a22d40c8886484af22dc0c88866840f001c017812d0daa1b9436d86d30cbe00ac444888b111a07cc108858483cf001c01781210d9a1afc361865d0c7219ec275823f002e) (ReplayFast.packedGroup 6 0x2400380830e4e02640b94019824a005c1f483ba801b009400b80190f1e049417f83a707a60f5413e802d001a110a016c09f002e08041fd8009025a124405d8059006a1c5c01681e50d5900d604f801706ee09741694019804a006400b812d07d20c941a1834506820eec0ce838705f609f422085631872118c21e80fd07d60adc083806701960e2402980f5008a0562012c01704021c8c01286ed00b601740928325006a058a02ec02507a6110a01ac18b05fe0c941a28341006a014a02dc78f064a0d140ce86430dae00d602e80d2804b005c1008723025a158c68e86d7006a10f40748024806b002400b8201000e118c0b983d3056e00d4321826f00b6034a012c01704021c9c004800708c605cc08e812d0ac6347436b809f07f61cbc00684e7054e1c3c24880bb013a11f426d8af315ce18a40c682050049003609685631872003421e4051825a014202cc09f04ba027c00b825f15a901466ff8b648033027c00b820107f600240968129077637941e983d505fe02d4043849100320144393871704ba00b200cc0870032005c0948de500120eec1ea80b5013e03fc02c4087802e04a46f2800907760f5405a83d3025a37fc5b2844280b3000400b8de507760f4c04f83fb025a110c0d18563187210f40ea800d083a12440e18ad3137e2c8c01e825d0415006600b812907760f4c21e800700b200bc00b812907760fa400c81dd010e0c9c0a58de500120f5405a82ff07a6027c1fd812d1b52107c2458443044e068c0e180f902062ed45e28af303622cf2081c009016a04b4113809f01fe2b4c588803d0aa903fe07f821102561e7a07cc09f025a1dec50784b1137d016600c801702520eec1e9812d0a42110a00cc01702520eec1e980070066006408184428033001c01980170252379400483bb07aa02d417f83d307f207b40c7842b0852013c1178167064e067400c80d302b221ea00cc19d05fe0fec09680590032158c006825304ca124413580f8845f0bfc04f801704020fec0968589045e01642b1800d092209ac38780f904f9063e00b8129049a0eea0b3c09f002e04b411d88df118e22946e888e082530e9c094826f000e04941a2802f068604b40b382750a421dda0b3c007005e06741fc8429049503e62b28712813f027c0d1844108860d0c3b740ef87f21094003812d005e059c05881ed11b1027e00b820101f2027c1e8826f04ad027e00b820101f2063c04f82ff01de0d041308613063909861938257833a09a436b41b3832606444b440ef81f2005c10087230e4e0bfc07783fb00121c841798b41086211c42b7859b18fe06cc1ac825717b506ce1ad835105d22f6c5e781a7864608fa0c7c2ff002e080407c872707a61c8c094872104de0bcc1298163833a1b5a04fc017040203e439386ed07f21cb404f83d308760bfc391872b02521c8421282f308122f7204fc017040203e439380ef07f6122c04f8b4708e215a42b78c3b0b3604b45d98b7b0e4e0bfc3918be305e604ec6ae872105ca053c5f88bd711ba0bac6894105868610f207cc26d01df005c54c40d981b2097c12e8b6281b32fe41318b4481170004284407588b213dc0924023802e116a009c1dd068a012c011808a800300040d983b3076a09cc16e801300ea08ec10082dd05be1a8c377872500c2069a03ac013000206cc1da8074802700040358345020900060c781b307660ed413982dd05be004c1128b49180a03e400083451a8601940258bcf04c2058c07787290c5a1a8c04e800b011e2c0a000c0f904e606cc1d982dd05be089460283b51692068c0008bcf04c201a408084710ade14ec06c416387660ed410040f984e6089400980f906820c7a07cc1b3074e004c081827305ba089416f8a0511be063c0d983b51a9209ec137896d01f201c41cc864682070d146b440f9831e09cc16e822505be281413d801311be06cc1da8b4905c225b403886470c9618dc1e2810306fa17242d980f88027004c1a08105847e06ca009c1b3002608fa077c1a300020fcc2bc401385ba0b7c139818f05f206cc1d98c05076a2d24427884d00260cd41f48343068a0c944b68c01020a03bc1ef832d0b6a33240b183990e7a191c13f805700b6352435341638eb6193c0b1827e81df0b7416f80ef0e720c2c2d385af065e058e02b8d4904f503be16e82df078a09dc19684c101de16c42d481630e86133c344410585ba0b8416f87490e661d3432583990616169c2d685c5199209fc02b8d490d560414081837c82c70cdc0b141b3836609ce112827284f7193c3a4805b0d5d09ce13983b3076a0c9c13d820105be067436c827d84da2ab213dc32705be094a13cc3db06c5063e0c783230f1d0326064898303222e6a064c195019109de16f83e684eb04b40b3427385be0b8455141b385ba0b8416f81b2831f0b7416f818e84cf0ad40458d43059634f20adc5e71a06056a12bc2e1192505be64a8cc302de183a12acbc317d22d5427a8c2a849f10bc2188c2c849b0f4c3c1424989ca149a11fc3a7024908de11b8da88477390c131825f167d08de1f584e508820b2c69c422f914223240d888ae845b06540c9894c841f064401d85590a1a17d2060c23f0181055e0e88c3481870e942878531098a055c061420d99e201b408983ba841710c4624420784be0c420ffc9670a0a39342af41fd86ea)) (q (ReplayFast.packedGroup 6 0x38e0038cd481c3000461440df8002372206dc0010fd1035e0008e44819b00046b840cb800234c2063c00118ad03160008890818700044de40c18002378a05fc0011bcd02ee0008dc6816f000469140b5800e3422059c00719ed02c60008d8e815f001c66c40ad800e32fa055c00109f502a60008552814f000427f409f8002322204ec0010bbd026e0008c708133000466140978002310a043c00107e9020e00085d680070004001407b8002185a03cc0070a9901de000850280cf001c2bb400b800e002a032c00118d1017600383fc80b70dd42f240598002046a02bc0010a0d014e0008c6c80a307cc530404f8166367c05b404d8002097c01f861a808b0dd40ad40438002392a018c37519d500b6000817a80570c142d04027800e336a012c0011ad500660008d5e802f000458a8225165211745968303165e128466240099982001e003801906861104004827503a232c402784810031002600c83450012031c220800900320fa40128e1700a2009c00b865d06820e2a00bc0190682005a012c019005a0d040f68017887a0094004801707f204b421480e50e9e00ac4798cbb119500ae17d800900320fa400b819b006200ac3c286710e32026c3ac403185f6002400c83e9002e066c206802b0f0a19a4388809b0e6d00b600c8057087a00241f483350d9618e40e68027078601dc28f85af06820bec058811f00561b22013c019068207b2003c0090032001c1a083451c7a00ba012c1a300320d0c220400980320d0c004400d83220f8a004c01700320fa421e8441004a0034004800707f204b41a083450b7e00bc290842903da00b405b82030f0a02c40778027119623cc2188206805b000400c8345004a0d0400685bf088204b4003802f0a4207b41fc8429087a005c1f483eb090602c4077887f1196153c47940258032001c012802d018a0d041a18345006210f422082b7020d00b600c8343003200340168035868a16fa016c44118720332013c0b105fe01e439a8a12804b009c03d8027015602a41fd85e1001a043401240278156003408780a9021a009c0828018804f00641f4801707f604b407180db088206e40e8834100cd00960068017025a04440878248803304941d7800c802b000464a400d801a027c00b83a8801b003400a802509c2013400a802509c6138400b82010032003402b83fb087606bc395802701c6013c0168065024a190c01a86c1008610341a087208087027c00b820100321c3c00681af002a009427184e107f6009c071804f01ae09c421d872b09da00b402280650c86048c02b80350d8236f42fb85f90a4a361c27980430322058a01ac12d02ca32c420381a4805b005c10080250e46009c39383c5002a138400c870f001a015c004800702e60a8404e810b0a9216cc05780590e41009e00b8201004a1c8c21d872b0672005427080190e1e11d400680570012001c241872d0466009c0b98069079a02fc3908df718a2180a013c017004a03cc6f24025802e080400c870f002a11d400683fb0012001c3978491091a139c01a82a3009e1bb40d781b701ae09c40128065022a190c0418723087a328404b86c1024208c431481c90b21009600b801907f60054248800d01c204941c18de48033005423a800d00ae005c1008009000e04b401282bb057e00643968027091237a43978173006a0f3c3768c9f036e188c313854b01be02541108513048a1b0406180828033005400b8201090a00643974027802a0fec249848b09c600940068017040204b4013802d044201b4121843b0d82072c3954027802e0804391801507f6124c24584e10e4e0e6c0128475001a015c04a821b004e1c84029804500b318640924053837604b43768441037e1b042108164808b003400b82010876019439581cd0c85009600a8475002e08040048007008a1cbc242872d004a03c41df80830436014c21d87230e560ce46bc84070816055c3604053802a1384026800c804f0f1417980af18820e02012c01704020054022872f090a1cb424487270736003427184e10012009405380b5004e01360758124804f005423a800d002e080421d872300d21cac01383390d820ccc2058d76804b002400b8201000e05cc00a80450e5e121439684890e4e11d40068057045609141218083004a1b0402682a50dda10ec391872b067205a2026c3c90216151c29884c8808b005423a800d00ae027c00b820107f60024003812d09a6139c01a86ed036e0064396848b1bd205cc08e83cf054e327c31186270c3e143c2a580df012a088411582450482161c04186ff03e236e200cc00d002e080401a86ed036e005423a80570012001c0278487014e1c9c04a83c70032044c0b982a71b8100662698019020a08fa01ac4d304b1005601a8125002e00546f08104806b0f5400ac01704020054397803507a60faa01ac06d00190056006806d0012005c100800702e6003402b812d006a01143878227012a037c2a385310a960a9c273811d055e14fc0d782230c1602b4167804f04821b04041872d0dfe0e940608117199e005436b86850c8601340cc4045802e0804269800d08fa1c9c070878e806b000400480170402001c0b982a7079e003402b809f025a327c313854b01be042404a82270e1e08445e6804108620d74036402d825a089c1fd83bf0562122c0278220804b) (q (ReplayFast.packedGroup 6 0x157c0c884ad0352041c6878181029a037406240a5811a03c2037c03b032203ac0d4855f0ade04fc0c081e3018d016e01d88fe808f0654090401d869a0074006804104ba03a406080570af607a41018199008d01661128adc808f347c4f08ba2803b003402c8b73003a0294006805f001238ec45b401d801a2dcc02c8047129600e40378b6f003a22dc007824703f2016c5bd401d801a01bc5b78039026e1f442e180a90abe07f428b8b7b08ae02d45ba8209060e35d400e81a31b2101be01c806f13122dd203ec62118fe0dd41a94059801a3952023c00d13aa0164023800d16e601f4052c32716dd01f6006803d00be177400488b680b300341128b70808f0034023800d13aa252c0d4803d001a291c02c406f974a07f45bd802703362de2023c9db12a206a4077800d008d01662b78d8516ed011e2b78d8517350036148800c805f0c946d3400d801a00bc1d9891e805f003402c802f00b2037c006840103f22464493825d190100be02080c1148e07f42ab84d9131618444c7400d808e00341d980fc801b003406f8047080207e41d981910072015c05385570ade1464017807d01d239646154069885e2ac2023c0df00b2011c01c8a470aae31942e181fd015604ac007824703f22ae2023c039148e15bc2e181fd080207e40848a96805f003c18c80f1008e01bc68d802f02c20294034412b826e1c0c0958ab881bf037c096816b076625ba0b5c0df025a016406083b30b3a259406180e91a5e26144c38027130104b606f85950471037e06f803900ae15ec2b78557076606446808a8f04ba06ba06fc0590072170c0fe8a470ade155c096816b01be31945e980c31cb230bc0fc416b8072170c0fe8a470ade2a2c084c0c3021104b601c85c303fa291c2b785570bfe04b46328a911cb22ada096c039148e15bc084c407015e2a545618e5916ae07e207ec03900ae155c6328aae81bf319460540cb8b4631fc0b5407d97d201f446b400d8212037c00680cb11f6010402b855718ca27ec0d280c3025a28a2065c0411412032c482400d81be01040848059001a05cc0c5896703f2248c5688970801b06a4006819101d603f42b7842f030209745f7418b83fe262a0b5ce8d1a0634ca06fc10901be05ac20081f90316240c48782130baa242a0c5c10901be05ac20081f9031a016408480df02d610040fc8041148e03042ab80af0b82062c0ce80e9018628ca0cec87700fa27f20c5cd1306b63a344d4416b93ea03a40618a0f004e283206fc16b01be062c20081f90766261c7328964831701040c881a901d603f42b7842f0302097454940df82d610040fc80410316067473280df131d06760cc8968831701640d4804102d6064407580fd0ade10bc0c0825d080207e40bdc05b17ed05ae020810902d625847328975004e25cc568892282d706a40c880eb01fa15bc217818104ba2f52084c16b031604241d9804102f6030c02b85570abe15bc0ce8a1d18ca241a0c5c16b0082042401381f9076606dc02b818a836f27e40618a20831715bc2af81a9031603dc0618be8821305ac084818d876606320c7c055004506364fc80e9144504261d9816b0352010409b80cf00ae15bc07b810882d7010452385570ade15ec0c6818f036e05440b541b793f6242412e8d01032206be0f48139030106964fd80e91455063e02c80410b861704523856f0abe063c687820319460dbc2b9819d831607e20c7c18d0082291c2b7855f057a06a40a880f7031e39945f7418f97e2262c12e8191030106360c68041015e360421789fd018628b20c6c0590082170c057818d0b861704523856f035203dc0c780c306c23a345fb418f97ea3994618418d83f20104523856f0abe17fc0c5c1a901ee35745ab4059844a01620b5c041148e155c069813080b306740b5818f0082016402a80090316042c52381930abe30646ae817101150166020805d03f2114c0d280590316002402f818c80b30c9c02c418f833a05ac129818e833b0674057816b036e115c05a81f900aa00240d7818b0082016602c800303e617fc5e7418b831623520dbc19d015e05ac0d28041036e06360c68327179d0636193818c836f000c2ff41af983a23a40c9804102150676203816b035e115c05a81f9033a06345e741af815e094c0d28a8d0c02084c55541a598462f840e08c1c833b36b4731419b86c22e942e0835080ef07cc03b418f831e073c5524199885e022a065c1910195063e06781d6822710bc089418d81b630020c5c0db11cd05ee5f38965001a27e20b9c151020d05be020808a81bf10bc0c980de82d708940b4c3b31545059e077856e82cb015c2b74163838e05aa042c085018d00960f9802482b707cc0acc0571c45055e0f980c6827702742ac809b18ce333206ec1e3104a208c06e40f9842a03e2096c40301c504ae61d84dd04b204ea094c5590139048e0c98121813a047e2868e4e823b015c2084119823222ca08dc50d013904660048946822f318c04c411580061672089c09918de1ea2000c00102dd001e0038278822300042c9410f8002076a085c00118b1007e000801e8213000412a41078002077a082c00103cd01fe000807e8207001c3c040ff800210b207ec001023103e60008cee81eb000462440f38002186a078c007190d03be000841481d700042fe40e9800213d2072c0010b55) (ReplayFast.packedGroup 6 0x8c2e785a5008205dc5ec8bed00622ff2017c023003e013c06680c30082173c2d2808b08a210bc06e8bd517de00bc01b892281bb2fdc0e68be8819b05bc218842f00f22fe2027c01f026e013c4ff87ef0fe2010405480a718de311c066404f809e014600f802300a231dc06bc3b301d62fe2028c023032631dc2ab856f01b9013e020801f0046035c02789ff13f234d402889f4809f007c06b802301e62f4402788d681e7173c2ce80c301e62f540f78bf481f30c1402840f38082291c2b785570326037607b85eb0261035e020801f026e035c3f887ef13fe27e452385570ade03364fe80410326033472781f7026208d40fa825b037e06aa06bc01f01ae008c2e780af17d1035e01180c3039e0104523856f0b9e07f45fb80d7064e06ca06bc041032e13345f780dd17f1030e0e788da810b0c1403bc59d05c9014608a8d6c809f013c2e7859c809f05ac6c6402185b204d200fc01f004221c402789cd00a227444e5843100c9014622889c902aa044c4e5404f83e601440bf80770326272a010c01f00420ecc04240218042007c011804f010b01040538057188e39640428a30809f114406182e30082030405385a5188e39644408a1f039a06c402f8a2f009e26ea061c041014e311c72c80791415008600f80410186029c6238e591459007e00f8021007e0ecc06b40eb88621882028c1f301e6031c0ba808a803f008400f803f033a2d5200fc02300a20084443803f0bba007a023c431030d007e01f80b10bc616940ad8b4d008e2d2c18381551a66007a023c04708a22d3a010c02300a2008401e81dd0bba2a7a042c431010d00860118c770ade396444a401f860e104c00f89ef00410146011808500a200fc03c80d782ee2992028c08500a200fc0ac408598ee00f40ee825d02860c9c491404f804e013a01cc9c70072241a011c085044a2dc40118b97008e2762042c225010a008c5f28431008627da042c225133e008c1128084817310c40db4085955a10c40428aa6813f035c0954085807e01ee12f812280e305c44814047886200fc02b809e806f0c240aa803700e1008e1128a8d044a267c11280b90046063c5c6805f16fe0c9c02380791725011e4a780550b2e2e5403d83b3171e2e445c6842f008e03ec12e821c8047008c0b380b8804702e41128085064e035c01f802281af017c54d402380aa165c011844f182e03e44ca4085844a094401f80848173089406b8a6c80f7253c05c88bb02c601ea06bc22502d2089425680d708ba060400480eb07722d44217893f00522d420c0c45108a6117401f807900ba223c02b80b10aae16740c08b571b3a30020c0cced154903ae06d8aa680e301c407540d781ae08940c081d103e60024705819b0bfe25b20cdc19b03a3074460141818432035a0abc19102ad050e0c885570ade15ec680818103d2052c0a140d7844a00fc06b80b103ca07cc2ff8433018d07960f28c0281af00fc193825102ae035a0f2ce311d11035e4be88e901ae30720f1c0371281077e72c8a4883bb097408f41db88aa075e1ff805c822f045c6ce40b7832602da0eacdf915f9074611e8e311435019612f8064823f064c08f80ae839f01040cc41b582462f52032c193015e14340c181a300c905b612f84310395004e00981b51b3601b40738d9302d903f602080fc830f097c0c3406581322b1c03241cb8076072a0c6c37b1a2206320e6c375006233ec60441878076061a0e5c19102a5072604b8c470326044c0a581450346352c1c38182802711fc0da8012838f006455a406b8076106a009c06b002605120e1c9131b0a297a0e0c3bb07d235120b1c32704a501260248cf0809f087c6fc8cff1bfa058c02741bb860a020c62582f51a7e332a0dcc30519ad050e0d181428313097c0a4c42f008d027e2b7825f0312027c0d18c6705ae0522023c03b008d06de72e809c835f03bc0ca856f099906a6571808682bb0c9411f4081810e168c2cd815c8093350c2df4029832200ec10780810bd2146c21c80290091069602189f4833b015c04041878322061a0cdc1f30189065e02b855719b90636295809e82e705cc04e41539ade027200ac1530029062e12f825d15a905f612f843100a505de218808a82e714342664171886205820b5c2e30ce9001e15c800682cf015473a407f808201fa0b2c1f31c450586107809c829b258400488d2825b0544000817702fa15c2088c151022104ae55185671539032609080c8820b00ec0824121829e00040be81771a41042e0cc8bd48213018c0cb410786b20dbc67540c98192022a07ec1650ad50326085817109e100760f985fa801b0ecc148801d001a03241dc8b2a8193007400680fd12a200ec12e8b9b0192059c72740fd801a00745b940eb9b6a02a2006c3b907660032074c03b125500360068a5b003b0a4400e40df807e066200ec3b9003901be217810e803b007403789390076022c05ac42f165d01be1dc806e815f10bc04e406f80de02bc00e80b5122600ec0548c6f18ca297205ac913080207e401d85c30332347c1ba8b60815f0ee400e8913003a01bc01d8a570b86355c2ff8a61015e2972037c06f003a398452c406f80de02d401f88fa816b0664491406f877202d400e8191007601bc02b855718ca27240578157139902d61dc80b481bb10040fc40b5803a271401d80570ade)))) (q (q (ReplayFast.packedGroup 6 0xa606d8a528043089400eca8d003a29a40108043133500866c08001029600840438029082e0c04250402981922232011c14f060a3454114855106b6312c0834021821e246200ec01d034a010c00e89f70ab6014200ec02100ce007403a8029179e013c0208d0b00762584064802311a5013e006804f047606d2027c0cf00e500a6546800d009e033c0208093064e08340d981a30051013e0278057011a0c9c0d04057864e01c2027c04f00ae15bc19381b301ce01ac0c24075803a0034033802117a22fb45f4819302e62fa40cc803b064e31d2039c41b1a1501ae0d1806c803b019c0108b7316de2dc4006832716fa252c5bb803b032a106c00e89d680cf01ac0338bcf0192043c0a6406780ce03c446a8105064e258a033c0f100ce043c064886680e306a4087893080d700845b98b6f16e2003407883270092252c0358ad88053046c0c240238002020c0a58c4b1932105a010c34d0046008404881a717ae2f3c6a68b3f008200a2010c023004200dc5b7800d08aa075c0388bd302222582038c45503ae0c941d3823680df04341d58069888a0492014c2170fa200a40c64021951603c40348327004101a60068b7d064e252c1da8b77035e2c92010c09d0ab201a40c88d15004101a643381d30265008e545803d00aa008a032c25f163901260248581038101762188ac080b700fc02d404d949602b45304049806a012201ec45900b900e601f803b11f900c60f180388057004c00140298abe34aa00fc997003e000c533401f801a007a011c45900ba0bb41918074803b098c0a940038046000c00e89d5007e2aca00ec003132e000c00f83b30046000c00e8029005629bc1dc8031016a387a018c451007a06c463b80bf0af60194018846702bd00c6018804c80cb11440818a071b01013646180f9174d00c62e085a500620dd42b988c0805700ac1dc8b26805731dc7208b848053010c0118003003a00fc2178b8513122e7a00fc83d00850076193801d007e000c41e808a803b000c48a801d0772294200ec25d029229ca001c003005600a400f801d140601344e284bd00e101360208263023e27f2015c029000600740118e0f00560244178845500c900ae00f802900060024707809d041e23ea014c3b3003b000c4cd801d0006007c01489a100be00240264029803e000c00e802b134212b4067805f1ce6002447d89a5085e00a2026c9ab02da23ea015c01d000600ac4e280411b0210bc4fe402b803e000c00e802b138e3844070402b80be0024026802b02c223fa026c02b085e272a015c0db1349007600e899d0007000c015802301aa00fc3e880d6800700fc011801d005601340cc87d10006155c2bd859d199a2af40ed8d2f156d01361da804c805700ac00e801f004601a4037804280d300fc085805f00121f4405585570a5206744b4810f1a0203740a5814704060ee45a281fb15fa33fc0bd402b805600fc034808a8057007c011802b007e1f44001808b0ade07f468f83771c7e02cc039814b028a33fc0d180f7157d00ae011801f003a00fc3e8857b0ade013402f8009005601ca026ca5701b62a7a00ec04d003a27f405781130a1a052c0a281a31b0a0142026c01d009901be2178be880cb04ec07089cc803b0074032801f014a0c9c069806f029604c42ac83b91c1e027200ec32700ca007447f89cb085e00ec0e4815700f2273200ec0d304ba036c070801d1c1e01e4516405b8082016a032c32700ca008c00f80a500de052c01f80738fa201cc6ac406f801e051c0a281ad0f822952032c023007e1f442ab856f0af601cc098802b829605140a381a3040631840e1401f803e0ed40158065003e008c43b806f13ea0ee403d8a0280df00ac03289f9003e0ee40118e1d00de06a44d9406f811a019c087890280cb00ac026c0df152500ae037804d003e008c01583b910da383c0dc8a0b00ca2842015c04d134200ac026802300f2383c093807d146e0194517404d809a01be1da801e809b008c00f804d077200fc0588199013a10c447b8085181d0136011802b009a01e4058824f0139013601f80b1033201e420180e303fa05dc619402b8046013401583b300de030c0f980c500ee029a061c3b3110628d4506807b9b2e10c44d7406f807e01bc01f80c3076602c4042807a81870ecc608802f181901be3e881648057013400f802300de0ee409b80c3018a00ac0be8a24805700ac05340c5942238845054077860a018c03b402b860a07cc06881ef06c238bc01585b702aa16742cc83710afa174463581411a0d01be0118e51009a008c01f806f181a177447a406f81aa008a026c04d00dd030e5168a351ac60e32037c32701a601bc054c1f3018e04d40bf812880df28b4037890c809b00fc00f80570aae0ee405481f3009a031409a8193064e2642054cabd007e10bc0c98153018e097c1f240a791023884442407b807e1f442ab857b00f607cc635813504be064c47b407b91f223d4017c43100f5007e00f802f138a00fc027c003015e2d12017c01f005e013c0118877008202a40538c6f188e030c2ee89f481870c9c4fe80d319da13344fd8451140501461938902805f0144017403788aa100c02e402f809e007c0118c770aae15bc06180cd005e00dc0758bf901b22fa4238853d03460752075c19319da13340138bf281bb10c42178bf8806f) (q (ReplayFast.packedGroup 6 0x294c0188a3d19e2068c04c8193150900c600d859f1c5a36cc29c8a83060a0d6c0448012805f008c03a801b00660072011c327122e00ec018401d800a2a0200dc02b14fe006c5368059001a23ac01788e68037002403b891c802700ac03b8022800b006c01b8013000a00bc01f801c806f001400d800d002600fc4fe8a3103c2014c02789a703b6289a009c01f000b010400d815d005608940108045001a01dc002897f008e38840ed897c800b00dc03b8041008a064c00d800d0042004c0ae8225007211540178977000a01ac435806f00b500be0c9802104be00bc00c80af00021434028c139013100e603b8041008a064c00d800d004205740288e2101b600e2028c0a9132500de03b801b008a0034010804102ba00dc3c3838d12510116028804502ba022c1da80c11271014600d815d00ee00344aa40458036008412f814900830574112804112a602b45c840418082057402e83b512850106020801b0042004c006802b044a04140228c0f11ee3084036806f00bd01160b680208083006c010800d02ba00dc1f683b501b216f4029898c803700ac542815d005601044a48195003600dc54380bb00fd0106015801b006e2a1c03f84bf0161006e0ae804502ba00ac112801b12b2256c4a48041005601fa00dc14902ba00ac12e825f003600ac02840458056011202fcb3b001a2d8a011c023119d011e4ad897f009e25e2021c08b010a323403181790741010612f8053150e115402f808b0a1a011c48b8009111500e61da894480370edc01640138056004c01c801b12922dac0c4807e8037006c03f40398012222c01c8327016629f201cc2250186015a009c025008601040098039007e02cc4374039802601e40098037064e00e4030825f016e047400f819103e624d2030c013007e01ea009c0130086010403083b3076a01940c58067160a014c56d4067874e0ed402083270646099a032c0b30116030444e406188aa00dc02083b303ae05740328061115a2c1c27c893680c3010c22a803700c22bac0278a3a80cb24cc03280b515c1010e0208225114e010c587803708aa2c0c0eb80bf161501660a7800100ad010e11280590086004c01f89b680b308940068059162638845864041844a019c040845503ae2c2c58683b500b200ac5668193008609740208151014902060338225161e2c341da805915a22b32033c08b00120ed403380c101d101fe1d9802c80f70ecc4e04079807e26d203ac021175101b673e80a6804700244ae4005800a008a030c0050101017e00280aa80b7001408c4055800a03c2019cdad150e01f45d9802700e22eba016c02d00ee257a016c02d044a2f02016c327176e002405988d0805300ec05b4009800a0022012c02d0041007600689aa8017002c002c0250009006e12f80b5122d0016014805f005629f4012800500520d34112809e800b015400e821100b604fc09e80730296068c00e802906ee0154108805f000a168c29682f51c6a028c05083010202018405e801b00da00cc43c405b987601ea012c029069a007404a802501250156014805f00aa067c00e808700510156010802b064e011603b8956805300a40108029005a0072014c02b0052024452980410063019c0de402980520084014801d042200340e3402980562a02012c3af0c4900760148025011a023c52d801d0052311401880290ace2d740358ace806300ac0148c26803b00ac0148c27006200740228025011e00a45b34045801a0094047808d008a0c9c02d4045841a068c03f4031804a00a4047808d064e39840188056805300ac012808d008a015403a8b3700522cea03ac055008a00ac542802b008a036c53d4055808a01360158a66808b01740228021004a023455d800d14ca097c05a83271225011602f8025011a017452b403d83460272012ca4900560094112803d018a0154002804d16022be457f8037008a2bea026c025018a0c9c0268a87125e2b5c04580790a1a011c57a404d807a2934062804d006e08945218073018a015400280cb148901360628025064e2b9406480c6804b1174067802b009a01d463780c5064e0344109802514750346497851d15ad013601e8af3001a2b9c064804c819f089457c80a7018a0c9c498822515f200f45808055000a032c0778ce4807b031401e81d9064e2b74066c0ad1259013604980cf011615f4527800504be31ac02640c9818a00341a680370122022c28681df038a238c7108ad4807b031402a80e3007a0c9c51f80c78116156404980cf1b4a37ec28e8910818b290402e805f147101460288056818701041da8b3880a300ec49d401d80a2007205fc051022d0056028801480fb014403e40b780a2054a05ac051039502ce02881b88163014405b408180a20202056c0510ab502ae02881ba80030144000404580a2011203fc05100fd029e0288620814b0144280409d80a203d2029c05100a5026e028809a812f014404b409980a2060a012c0510049022e028809c807f00fc02b408780a206a2042c0511b01016e028805a8107014466b407b80a2020a03bc03b00ad01d6028809880e70144043400380062662038c05101d90086028802080d701440c980fd0039019e0288d6480bb010402b405b80b6022a02bc08b00a30144006805c80a300ac2178a848097012c2df404f825a05da021c22515d9) (ReplayFast.packedGroup 3 0x25341168028802700140038b85004200345c5825f003e089400d8dd1190203fc56d8b89170e083401381a3002a2e0a003c021002e00342588007003a004c00d401d800a007c00e800b0096012200ec0b3113d001e01084b1001a007c00b80090026006c1d78dad00e20cac1a1803500d210f45af800715c9005e724801b00ba00840068b3504be36b46408b311666005c0714013813631ec00983010105004e17c836f06a5000e112801b003a008c0178a7d0116018c0f98a87000600b403880b300fa2a0c00983ff03f1000e017801d004629f4045806303e62a1c0f5805d007e000c0398c7f0b4615f404b8c4704be))) (q (ReplayFast.packedGroup 2 0x405c80190a1a003609780508017003400140078042000e0158003000b0014003801f009a002c008800f001a392400d8049004a0332003c04d000a001c5c08005044a006c0098009016622f2009c005004200345ce825f003e254401d80e515be00f410640078042001c0068b8b04be2e1400988b90012) (q (ReplayFast.packedGroup 1 0x14001800b00020024006400b800a000c0058121113500360038005000601dc045850d0afa015c0088043021200340f4401180aa246a007c25f0116) (ReplayFast.packedGroup 0 0xae001c0028003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20627 : (runProg 6 (evenMask 217) (s20627,get4 s20627 0) p20627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h101 h103 h108 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u102 := (R (R (R u101 (R (R Z1920 u69 69) u97 97) 101) u103 103) u117 117)
  have u109 := (R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u103 103) u117 117)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u112 (R u109 (R u102 Z2376 102) 109) 112)
  have good : Claims4 f s20627 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6174 u10 10) u74 74),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z7126 u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u113 Z2551 113),(R Z7736 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3854⟩,⟨⟨Z389,(R Z6743 u118 118),Z389,Z389⟩,⟨(R u32 Z1533 32),(R (R Z7220 u10 10) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z3025 u51 51) u57 57),Z4138⟩,⟨⟨Z724,(R Z6887 u82 82),Z724,Z724⟩,⟨Z1818,(R Z7351 u89 89),Z1818,Z1818⟩,Z3322,Z4430⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z7016,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2214,(R Z7524 u82 82),Z2214,Z2214⟩,Z3579,Z4773⟩⟩,⟨⟨⟨Z178,Z6298,Z178,Z178⟩,⟨(R Z1407 u89 89),Z7155,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2673,(R Z7790 u118 118),Z2673,Z2673⟩,Z3881⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6766,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z7254 u10 10) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3087,Z4210⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6911 u10 10) u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1869 u108 108),Z7395,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3394,Z4514⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z7046 u10 10) u74 74),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2259 48),(R Z7555 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3644,Z5075⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z6414,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1440 96),(R (R Z7178 u10 10) u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u119 (R (R (R Z2836 u103 103) u115 115) u117 117) 119),Z4002⟩,⟨⟨Z590,(R Z6803 u82 82),Z590,Z590⟩,⟨(R u32 Z1637 32),(R (R (R Z7286 u10 10) u74 74) u118 118),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z3166,Z4270⟩,⟨⟨Z967,Z6939,Z967,Z967⟩,⟨(R u112 (R u102 Z2067 102) 112),(R Z7435 u89 89),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,Z3456,Z4582⟩,⟨⟨(R u32 Z1209 32),Z7067,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2364 48),Z7604,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3706,Z5636⟩⟩,⟨⟨⟨Z320,(R (R Z6714 u10 10) u74 74),Z320,Z320⟩,⟨Z1485,(R (R Z7199 u10 10) u74 74),Z1485,Z1485⟩,Z2962,Z4066⟩,⟨⟨Z650,Z6841,Z650,Z650⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7314 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u119 Z3254 119),Z4346⟩,⟨⟨Z1035,(R Z6982 u89 89),Z1035,Z1035⟩,⟨Z2144,(R Z7481 u118 118),Z2144,Z2144⟩,Z3506,Z4690⟩,⟨⟨(R u96 Z1247 96),(R Z7092 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2458 48),(R Z7702 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3794,(R Z6058 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1370,Z7131,Z1370,Z1370⟩,⟨Z2645,(R Z7754 u118 118),Z2645,Z2645⟩,Z3862⟩,⟨⟨Z404,(R (R (R Z6750 u10 10) u74 74) u82 82),Z404,Z404⟩,⟨(R u96 Z1547 96),(R (R Z7225 u10 10) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z3044,Z4151⟩,⟨⟨Z748,Z6895,Z748,Z748⟩,⟨Z1834,Z7363,Z1834,Z1834⟩,Z3326,Z4454⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z7024,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2231,(R Z7529 u82 82),Z2231,Z2231⟩,Z3615,Z4921⟩⟩,⟨⟨⟨Z185,Z6322,Z185,Z185⟩,⟨(R Z1412 u89 89),Z7160,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2677 u115 115),(R Z7824 u118 118),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3886⟩,⟨⟨Z544,Z6773,Z544,Z544⟩,⟨(R u96 Z1599 96),(R (R Z7262 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z3103 u108 108),(R Z4222 u103 103)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6916 u10 10) u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u102 Z1963 102),(R Z7402 u82 82),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3424,Z4531⟩,⟨⟨(R u21 Z1160 21),(R (R Z7051 u10 10) u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u109 Z2333 109),(R Z7578 u89 89),(R u109 Z2333 109),(R u109 Z2333 109)⟩,Z3654,Z5196⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z6498 u89 89),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u96 Z1450 96),(R (R (R Z7183 u10 10) u74 74) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2865 u55 55),(R Z4018 u103 103)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6811,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u96 Z1644 96),Z7294,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3184,Z4290⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z6946 u82 82),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u112 Z2074 112),Z7444,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3464,(R Z4627 u103 103)⟩,⟨⟨(R u32 Z1218 32),Z7076,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2408 48),(R Z7625 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3721,(R Z5973 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z6725,(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z348 u67 67) u69 69) u103 103)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R (R Z7204 u10 10) u74 74) u82 82) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2984,Z4082⟩,⟨⟨(R u109 Z660 109),Z6853,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u50 50),(R Z7321 u89 89),(R (R (R Z1737 u2 2) u38 38) u50 50),(R (R (R Z1737 u2 2) u38 38) u50 50)⟩,(R u48 (R u32 Z3280 32) 48),Z4370⟩,⟨⟨(R Z1039 u82 82),(R (R Z6987 u89 89) u118 118),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z7492 u82 82),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3519,Z4726⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7097,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2474 112),(R (R Z7713 u89 89) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3817,(R (R Z6102 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z6210 u10 10) u74 74),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1374,Z7136,Z1374,Z1374⟩,⟨(R (R Z2651 u50 50) u51 51),Z7767,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3868⟩,⟨⟨(R u65 Z450 65),(R (R Z6757 u10 10) u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1559 96),(R (R (R Z7242 u10 10) u74 74) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z3051 u115 115),Z4178⟩,⟨⟨Z763,(R (R Z6901 u10 10) u74 74),Z763,Z763⟩,⟨Z1847,Z7368,Z1847,Z1847⟩,Z3335,Z4474⟩,⟨⟨(R u21 Z1101 21),(R Z7030 u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2237 u108 108),(R (R Z7534 u82 82) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3619,Z4926⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6350 u82 82),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1419 32),(R Z7166 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7846 u118 118),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3974⟩,⟨⟨Z557,Z6787,Z557,Z557⟩,⟨(R u96 Z1604 96),(R (R (R Z7273 u10 10) u74 74) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z3131 u45 45) u57 57),Z4238⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6921 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z7408 u82 82),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,Z3434,(R Z4558 u103 103)⟩,⟨⟨Z1191,Z7055,Z1191,Z1191⟩,⟨(R u109 Z2337 109),(R Z7585 u89 89),(R u109 Z2337 109),(R u109 Z2337 109)⟩,Z3683,Z5216⟩⟩,⟨⟨⟨(R u102 Z289 102),Z6578,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u96 Z1457 96),(R (R (R Z7188 u10 10) u74 74) u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2921 113),Z4034⟩,⟨⟨Z620,Z6817,Z620,Z620⟩,⟨(R u96 Z1649 96),Z7304,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z3210 u110 110) u118 118),Z4314⟩,⟨⟨Z993,(R Z6952 u82 82),Z993,Z993⟩,⟨(R (R (R Z2108 u9 9) u45 45) u57 57),(R Z7456 u118 118),(R (R (R Z2108 u9 9) u45 45) u57 57),(R (R (R Z2108 u9 9) u45 45) u57 57)⟩,Z3489,(R Z4642 u103 103)⟩,⟨⟨(R u96 Z1232 96),Z7081,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 (R u109 Z2428 109) 112),(R Z7690 u89 89),(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,Z3761,Z6005⟩⟩,⟨⟨⟨Z354,Z6733,Z354,Z354⟩,⟨Z1519,(R (R (R Z7209 u10 10) u74 74) u82 82),Z1519,Z1519⟩,Z2996,Z4106⟩,⟨⟨(R Z692 u10 10),Z6872,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1765,Z7326,Z1765,Z1765⟩,(R u112 (R u96 Z3306 96) 112),(R Z4390 u103 103)⟩,⟨⟨(R u21 Z1046 21),Z6995,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2191,(R (R Z7513 u82 82) u89 89),Z2191,Z2191⟩,Z3525,Z4736⟩,⟨⟨Z1314,Z7104,Z1314,Z1314⟩,⟨(R u112 (R (R Z2487 u108 108) u110 110) 112),(R Z7721 u89 89),(R u112 (R (R Z2487 u108 108) u110 110) 112),(R u112 (R (R Z2487 u108 108) u110 110) 112)⟩,Z3828,(R Z6127 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z6230 u10 10) u74 74),Z160,Z160⟩,⟨Z1385,Z7143,Z1385,Z1385⟩,⟨Z2669,(R Z7782 u118 118),Z2669,Z2669⟩,Z3876⟩,⟨⟨Z519,(R (R Z6762 u10 10) u74 74),Z519,Z519⟩,⟨(R u32 Z1573 32),(R (R (R Z7247 u10 10) u74 74) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z3077,Z4198⟩,⟨⟨Z775,(R (R (R Z6906 u10 10) u74 74) u89 89),Z775,Z775⟩,⟨Z1860,Z7381,Z1860,Z1860⟩,Z3375,Z4498⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7040 u10 10) u74 74),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2247 48),(R Z7546 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3637,Z4936⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6378 u82 82),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1426 32),(R (R Z7173 u10 10) u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R Z2759 u38 38) u50 50),Z3986⟩,⟨⟨(R Z563 u67 67),(R Z6796 u82 82),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1608 96),(R (R Z7281 u10 10) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u109 Z3147 109),Z4254⟩,⟨⟨Z941,(R Z6932 u82 82),Z941,Z941⟩,⟨(R u48 Z2038 48),Z7414,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3446,Z4567⟩,⟨⟨(R Z1195 u85 85),Z7061,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u109 (R u101 Z2341 101) 109),Z7598,(R u109 (R u101 Z2341 101) 109),(R u109 (R u101 Z2341 101) 109)⟩,Z3699,(R Z5239 u103 103)⟩⟩,⟨⟨⟨Z308,Z6650,Z308,Z308⟩,⟨(R u21 Z1477 21),(R (R Z7193 u10 10) u74 74),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u113 Z2933 113),Z4050⟩,⟨⟨(R (R Z644 u9 9) u45 45),(R Z6833 u89 89),(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,⟨(R u96 Z1655 96),(R (R Z7309 u82 82) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z3235 u55 55),Z4327⟩,⟨⟨Z1010,Z6961,Z1010,Z1010⟩,⟨(R Z2133 u97 97),Z7472,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3496,Z4678⟩,⟨⟨(R u96 Z1241 96),(R Z7086 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2434 112),(R Z7696 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3769,(R (R Z6035 u10 10) u74 74)⟩⟩,⟨⟨⟨Z379,Z6738,Z379,Z379⟩,⟨(R u32 Z1523 32),(R (R (R Z7214 u10 10) u74 74) u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z3006,Z4122⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z6882,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z7344 u89 89),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,Z3318,Z4410⟩,⟨⟨(R u21 Z1056 21),Z7003,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2205,(R (R Z7519 u82 82) u89 89),Z2205,Z2205⟩,Z3559,Z4768⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7121 u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u113 Z2510 113),(R (R Z7726 u89 89) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3832,Z6158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R Z6177 u10 10) u74 74) u82 82),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1360,(R Z7127 u89 89),Z1360,Z1360⟩,⟨(R u113 Z2556 113),Z7738,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3858⟩,⟨⟨Z391,Z6745,Z391,Z391⟩,⟨(R u32 Z1534 32),(R (R Z7221 u10 10) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z3031,Z4142⟩,⟨⟨Z735,(R Z6890 u89 89),Z735,Z735⟩,⟨Z1821,Z7353,Z1821,Z1821⟩,Z3323,(R Z4438 u103 103)⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R Z7017 u118 118),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2227,(R Z7525 u82 82),Z2227,Z2227⟩,Z3591,Z4778⟩⟩,⟨⟨⟨Z179,(R Z6305 u89 89),Z179,Z179⟩,⟨(R Z1408 u89 89),Z7156,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2674,Z7794,Z2674,Z2674⟩,Z3883⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6768 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z7258 u10 10) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z3093,Z4211⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6912 u10 10) u74 74) u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u102 (R u101 Z1951 101) 102),Z7397,(R u102 (R u101 Z1951 101) 102),(R u102 (R u101 Z1951 101) 102)⟩,Z3395,(R Z4522 u103 103)⟩,⟨⟨Z1148,(R (R Z7047 u10 10) u74 74),Z1148,Z1148⟩,⟨(R u48 Z2260 48),(R (R Z7559 u82 82) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3649,Z5120⟩⟩,⟨⟨⟨Z247,Z6425,Z247,Z247⟩,⟨(R u96 Z1444 96),(R (R Z7179 u10 10) u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u119 (R (R (R Z2839 u103 103) u115 115) u117 117) 119),Z4006⟩,⟨⟨(R Z591 u10 10),(R Z6804 u82 82),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1639 32),(R (R Z7290 u10 10) u74 74),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z3180,Z4274⟩,⟨⟨(R Z983 u67 67),(R Z6941 u118 118),(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u112 (R u102 Z2070 102) 112),(R Z7437 u89 89),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,Z3460,Z4583⟩,⟨⟨(R u32 Z1212 32),Z7069,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2401,(R Z7613 u118 118),Z2401,Z2401⟩,Z3708,Z5955⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z6717 u82 82),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u21 Z1486 21),(R (R Z7200 u10 10) u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2965,Z4070⟩,⟨⟨(R u109 Z651 109),Z6849,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1712,(R (R Z7315 u82 82) u118 118),Z1712,Z1712⟩,(R u119 Z3255 119),Z4354⟩,⟨⟨(R Z1036 u82 82),(R Z6983 u89 89),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z2162 u10 10),(R Z7482 u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3510,Z4710⟩,⟨⟨Z1255,(R Z7093 u82 82),Z1255,Z1255⟩,⟨(R u48 Z2460 48),(R Z7703 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3800,Z6065⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z6194 u10 10) u74 74),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z1371,(R Z7132 u118 118),Z1371,Z1371⟩,⟨Z2646,Z7757,Z2646,Z2646⟩,Z3863⟩,⟨⟨Z405,(R (R Z6751 u10 10) u74 74),Z405,Z405⟩,⟨(R u96 Z1548 96),(R (R (R Z7238 u10 10) u74 74) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z3046 u115 115),(R Z4158 u103 103)⟩,⟨⟨Z749,(R Z6896 u118 118),Z749,Z749⟩,⟨Z1840,Z7364,Z1840,Z1840⟩,Z3327,Z4458⟩,⟨⟨Z1095,Z7025,Z1095,Z1095⟩,⟨Z2232,(R Z7530 u82 82),Z2232,Z2232⟩,Z3616,Z4922⟩⟩,⟨⟨⟨Z187,Z6342,Z187,Z187⟩,⟨Z1413,Z7161,Z1413,Z1413⟩,⟨(R Z2678 u115 115),(R Z7825 u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3927⟩,⟨⟨Z545,Z6777,Z545,Z545⟩,⟨(R u96 Z1600 96),(R (R Z7263 u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z3104 u108 108),(R Z4223 u103 103)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6917,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z7404 u82 82),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3427,Z4538⟩,⟨⟨(R Z1173 u55 55),(R (R Z7052 u10 10) u74 74),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u109 Z2334 109),(R Z7579 u89 89),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3656,Z5198⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z6506 u89 89),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u96 Z1451 96),(R (R Z7185 u10 10) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u119 Z2872 119),(R Z4019 u103 103)⟩,⟨⟨(R Z616 u108 108),Z6812,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 Z1645 96),(R Z7296 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3191,Z4298⟩,⟨⟨Z989,(R (R Z6948 u82 82) u89 89),Z989,Z989⟩,⟨(R u112 Z2076 112),Z7447,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3465,(R Z4634 u103 103)⟩,⟨⟨(R u32 Z1219 32),(R Z7077 u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2409 48),(R Z7626 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3756,(R Z5974 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z6730,(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z7205 u10 10) u74 74) u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2985,(R Z4090 u103 103)⟩,⟨⟨(R Z665 u69 69),Z6855,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u102 Z1749 102),Z7322,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u48 (R u32 Z3283 32) 48),Z4374⟩,⟨⟨(R Z1041 u82 82),(R Z6991 u89 89),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R Z7496 u82 82) u118 118),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3521,Z4730⟩,⟨⟨Z1307,Z7100,Z1307,Z1307⟩,⟨(R u112 Z2475 112),(R Z7716 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3823,Z6110⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z6214 u10 10) u74 74) u118 118),Z141,Z141⟩,⟨Z1375,Z7139,Z1375,Z1375⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7777 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3869⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z6758 u10 10) u74 74),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1560 96),(R (R (R (R Z7243 u10 10) u74 74) u89 89) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z3052,Z4186⟩,⟨⟨Z768,(R (R Z6902 u10 10) u74 74),Z768,Z768⟩,⟨Z1848,Z7369,Z1848,Z1848⟩,Z3337,(R Z4482 u103 103)⟩,⟨⟨(R u21 Z1102 21),Z7035,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2238 u108 108),(R Z7536 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3620,Z4931⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z6357 u82 82) u89 89),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1420 32),Z7170,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2738,(R Z7848 u118 118),Z2738,Z2738⟩,Z3978⟩,⟨⟨(R Z559 u67 67),Z6792,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1605 96),(R (R Z7275 u10 10) u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u109 Z3134 109),Z4242⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6926,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z2002 u55 55),(R Z7409 u82 82),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3437,(R Z4559 u103 103)⟩,⟨⟨(R u119 Z1192 119),(R Z7057 u89 89),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u109 (R u101 Z2338 101) 109),(R Z7586 u89 89),(R u109 (R u101 Z2338 101) 109),(R u109 (R u101 Z2338 101) 109)⟩,Z3684,Z5222⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z6582 u118 118),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u96 Z1458 96),(R (R Z7189 u10 10) u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2924 113),Z4038⟩,⟨⟨Z621,(R Z6829 u89 89),Z621,Z621⟩,⟨(R u96 Z1650 96),Z7305,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3211,Z4318⟩,⟨⟨Z999,(R (R Z6954 u82 82) u118 118),Z999,Z999⟩,⟨(R (R (R Z2109 u9 9) u45 45) u57 57),Z7459,(R (R (R Z2109 u9 9) u45 45) u57 57),(R (R (R Z2109 u9 9) u45 45) u57 57)⟩,Z3491,(R Z4646 u103 103)⟩,⟨⟨(R u96 Z1235 96),(R Z7082 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 (R u109 Z2430 109) 112),(R Z7691 u89 89),(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,Z3763,Z6006⟩⟩,⟨⟨⟨Z375,(R Z6734 u82 82),Z375,Z375⟩,⟨(R u32 Z1520 32),(R (R (R (R Z7210 u10 10) u74 74) u82 82) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2997,Z4110⟩,⟨⟨(R Z694 u10 10),Z6873,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1770,Z7330,Z1770,Z1770⟩,(R u112 (R u96 Z3309 96) 112),Z4394⟩,⟨⟨(R u21 Z1050 21),Z6998,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2198,(R (R Z7515 u82 82) u89 89),Z2198,Z2198⟩,Z3540,Z4737⟩,⟨⟨Z1316,Z7106,Z1316,Z1316⟩,⟨(R u49 Z2500 49),(R Z7722 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3829,Z6134⟩⟩⟩,⟨⟨⟨⟨Z161,Z6234,Z161,Z161⟩,⟨Z1396,Z7144,Z1396,Z1396⟩,⟨Z2670,Z7785,Z2670,Z2670⟩,Z3878⟩,⟨⟨Z522,(R (R Z6763 u10 10) u74 74),Z522,Z522⟩,⟨(R u32 Z1575 32),(R (R Z7248 u10 10) u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3078,Z4199⟩,⟨⟨Z777,(R (R Z6907 u10 10) u74 74),Z777,Z777⟩,⟨Z1863,Z7386,Z1863,Z1863⟩,Z3378,Z4502⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z7042 u10 10) u74 74) u89 89),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2248 48),(R (R Z7547 u82 82) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3639,Z4940⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R Z6381 u82 82) u118 118),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1430 32),(R (R (R Z7174 u10 10) u74 74) u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u119 Z2822 119),Z3990⟩,⟨⟨(R Z564 u67 67),(R Z6797 u82 82),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1629 32),(R (R Z7282 u10 10) u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z3153 u117 117),Z4258⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6933,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2047 48),(R Z7418 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3447,Z4574⟩,⟨⟨Z1201,(R Z7063 u118 118),Z1201,Z1201⟩,⟨(R (R u109 Z2344 109) u110 110),(R Z7600 u118 118),(R (R u109 Z2344 109) u110 110),(R (R u109 Z2344 109) u110 110)⟩,Z3701,Z5240⟩⟩,⟨⟨⟨Z309,Z6665,Z309,Z309⟩,⟨(R u21 Z1480 21),(R (R Z7195 u10 10) u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u113 Z2936 113),Z4054⟩,⟨⟨Z645,(R (R Z6834 u89 89) u118 118),Z645,Z645⟩,⟨(R u96 Z1658 96),(R Z7310 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z3236 u55 55),Z4330⟩,⟨⟨Z1011,Z6962,Z1011,Z1011⟩,⟨Z2136,Z7473,Z2136,Z2136⟩,Z3498,Z4679⟩,⟨⟨(R u96 Z1242 96),(R Z7088 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2437 112),(R Z7698 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3771,Z6038⟩⟩,⟨⟨⟨Z380,Z6739,Z380,Z380⟩,⟨(R u32 Z1530 32),(R (R (R Z7216 u10 10) u74 74) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z3009,Z4126⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z6884 u10 10) u74 74),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R Z7346 u89 89),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115)⟩,Z3319,Z4418⟩,⟨⟨(R u21 Z1057 21),(R Z7004 u118 118),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2209,(R (R Z7520 u82 82) u89 89),Z2209,Z2209⟩,Z3560,Z4769⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7122 u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u113 Z2519 113),(R Z7730 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3847,Z6162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6178 u10 10) u74 74) u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1362,Z7128,Z1362,Z1362⟩,⟨(R (R Z2574 u82 82) u118 118),Z7740,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3860⟩,⟨⟨Z392,Z6747,Z392,Z392⟩,⟨(R u32 Z1535 32),(R (R (R Z7222 u10 10) u74 74) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z3032,Z4146⟩,⟨⟨Z739,Z6891,Z739,Z739⟩,⟨Z1822,Z7359,Z1822,Z1822⟩,Z3324,Z4442⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z7019,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2229,(R (R Z7526 u82 82) u118 118),Z2229,Z2229⟩,Z3613,Z4904⟩⟩,⟨⟨⟨Z181,(R Z6307 u89 89),Z181,Z181⟩,⟨(R Z1409 u89 89),Z7157,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2675 u115 115),Z7795,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3884⟩,⟨⟨Z539,Z6769,Z539,Z539⟩,⟨(R u32 Z1580 32),(R (R Z7259 u10 10) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z3099 u108 108),Z4214⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6914 u10 10) u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u102 (R u101 Z1954 101) 102),(R (R Z7400 u82 82) u89 89),(R u102 (R u101 Z1954 101) 102),(R u102 (R u101 Z1954 101) 102)⟩,Z3397,(R Z4523 u103 103)⟩,⟨⟨(R u21 Z1149 21),(R (R (R Z7048 u10 10) u74 74) u118 118),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2261 48),(R (R Z7560 u82 82) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3651,Z5194⟩⟩,⟨⟨⟨Z261,Z6426,Z261,Z261⟩,⟨(R u96 Z1445 96),(R (R Z7181 u10 10) u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2840,Z4010⟩,⟨⟨Z599,(R Z6807 u89 89),Z599,Z599⟩,⟨(R u32 Z1642 32),(R (R Z7291 u10 10) u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3181,(R Z4282 u103 103)⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6943,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R (R Z7439 u89 89) u118 118),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,Z3462,Z4586⟩,⟨⟨(R u32 Z1215 32),(R Z7071 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2406 48),Z7616,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3716,(R (R Z5962 u10 10) u74 74)⟩⟩,⟨⟨⟨Z334,Z6718,Z334,Z334⟩,⟨Z1489,(R (R Z7201 u10 10) u74 74),Z1489,Z1489⟩,(R (R Z2970 u50 50) u57 57),Z4074⟩,⟨⟨(R u109 Z654 109),Z6850,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u50 50),(R Z7317 u82 82),(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R (R Z1735 u2 2) u38 38) u50 50)⟩,Z3260,Z4358⟩,⟨⟨(R Z1037 u82 82),(R Z6985 u89 89),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2170,(R (R Z7490 u82 82) u89 89),Z2170,Z2170⟩,Z3515,Z4714⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7094 u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2469 48),(R Z7704 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3810,Z6066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6198 u10 10) u74 74),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1372,Z7134,Z1372,Z1372⟩,⟨Z2647,(R Z7760 u118 118),Z2647,Z2647⟩,Z3864⟩,⟨⟨(R u65 Z443 65),(R (R (R Z6753 u10 10) u74 74) u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1557 96),(R (R (R Z7239 u10 10) u74 74) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z3047 u115 115),Z4166⟩,⟨⟨Z761,Z6898,Z761,Z761⟩,⟨Z1843,(R Z7365 u118 118),Z1843,Z1843⟩,Z3328,Z4466⟩,⟨⟨(R u21 Z1096 21),(R Z7028 u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2235,(R Z7532 u82 82),Z2235,Z2235⟩,Z3617,Z4923⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6346,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1414 32),(R Z7164 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u49 Z2686 49),(R Z7826 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3931⟩,⟨⟨Z548,Z6778,Z548,Z548⟩,⟨(R u96 Z1601 96),(R (R Z7264 u10 10) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3105,Z4230⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6918 u82 82),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z7405 u82 82),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,Z3428,Z4542⟩,⟨⟨(R u119 Z1181 119),Z7053,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u109 (R u101 Z2335 101) 109),(R Z7581 u89 89),(R u109 (R u101 Z2335 101) 109),(R u109 (R u101 Z2335 101) 109)⟩,Z3660,(R Z5200 u103 103)⟩⟩,⟨⟨⟨Z287,Z6533,Z287,Z287⟩,⟨(R u96 Z1452 96),(R (R Z7186 u10 10) u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u119 Z2876 119),Z4026⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6815,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u96 Z1646 96),Z7298,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z3205 u110 110) u118 118),Z4302⟩,⟨⟨Z990,(R Z6949 u82 82),Z990,Z990⟩,⟨Z2083,Z7450,Z2083,Z2083⟩,Z3467,(R Z4635 u103 103)⟩,⟨⟨(R u32 Z1221 32),Z7079,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2410 48),Z7632,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3758,Z5977⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R (R Z6731 u10 10) u74 74),(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R (R Z7206 u10 10) u74 74) u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2993,Z4094⟩,⟨⟨Z671,Z6863,Z671,Z671⟩,⟨(R u102 Z1755 102),Z7323,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u48 (R u32 Z3284 32) 48),Z4378⟩,⟨⟨(R u21 Z1044 21),Z6992,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7499 u82 82),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3522,Z4733⟩,⟨⟨Z1309,Z7101,Z1309,Z1309⟩,⟨(R u112 Z2476 112),(R Z7717 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3826,(R Z6114 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6222 u10 10) u74 74),Z158,Z158⟩,⟨Z1376,(R Z7140 u118 118),Z1376,Z1376⟩,⟨Z2665,Z7779,Z2665,Z2665⟩,Z3874⟩,⟨⟨Z512,(R (R (R Z6759 u10 10) u74 74) u118 118),Z512,Z512⟩,⟨(R u96 Z1561 96),(R (R (R Z7245 u10 10) u74 74) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z3054,Z4190⟩,⟨⟨Z773,(R (R (R Z6903 u10 10) u74 74) u82 82),Z773,Z773⟩,⟨Z1850,(R Z7378 u118 118),Z1850,Z1850⟩,Z3339,Z4486⟩,⟨⟨(R u21 Z1105 21),(R (R Z7038 u10 10) u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2239 u108 108),(R Z7537 u82 82),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3632,Z4933⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6365 u82 82),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1424 32),Z7171,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2749,Z3982⟩,⟨⟨(R Z560 u67 67),(R Z6793 u82 82),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1606 96),(R (R Z7277 u10 10) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3135,Z4246⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6929,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2030,(R Z7410 u82 82),Z2030,Z2030⟩,Z3439,Z4562⟩,⟨⟨(R u119 Z1193 119),Z7058,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u109 (R u101 Z2339 101) 109),Z7595,(R u109 (R u101 Z2339 101) 109),(R u109 (R u101 Z2339 101) 109)⟩,Z3688,Z5224⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6590,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1463,(R (R (R Z7191 u10 10) u74 74) u89 89),Z1463,Z1463⟩,(R u113 Z2927 113),Z4042⟩,⟨⟨(R Z639 u9 9),(R Z6830 u89 89),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1652 96),Z7306,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z3233 u55 55),Z4322⟩,⟨⟨Z1005,(R Z6958 u82 82),Z1005,Z1005⟩,⟨(R u109 Z2110 109),(R Z7469 u118 118),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3493,Z4650⟩,⟨⟨(R u96 Z1236 96),(R (R Z7084 u82 82) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 (R u109 Z2431 109) 112),(R (R Z7692 u89 89) u118 118),(R u112 (R u109 Z2431 109) 112),(R u112 (R u109 Z2431 109) 112)⟩,Z3765,Z6030⟩⟩,⟨⟨⟨Z377,Z6735,Z377,Z377⟩,⟨(R u32 Z1521 32),(R (R (R Z7212 u10 10) u74 74) u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2999,Z4114⟩,⟨⟨(R Z697 u10 10),(R Z6875 u118 118),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1789 u3 3) u51 51),Z7331,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u112 (R u96 Z3310 96) 112),Z4398⟩,⟨⟨(R u21 Z1051 21),Z6999,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2203,(R (R Z7516 u82 82) u89 89),Z2203,Z2203⟩,Z3553,Z4740⟩,⟨⟨Z1325,(R Z7118 u89 89),Z1325,Z1325⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7724 u89 89) u118 118),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3830,Z6142⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6237 u82 82),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1404,Z7152,Z1404,Z1404⟩,⟨Z2671,(R Z7788 u118 118),Z2671,Z2671⟩,Z3879⟩,⟨⟨Z531,Z6764,Z531,Z531⟩,⟨(R u32 Z1576 32),(R (R Z7250 u10 10) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z3080,Z4202⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6908 u10 10) u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1865 u108 108),Z7387,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3384,Z4506⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R Z7043 u10 10) u74 74),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2249 48),(R Z7551 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3641,Z4946⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6398 u82 82),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1431 32),(R (R Z7175 u10 10) u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u119 (R (R (R Z2834 u103 103) u115 115) u117 117) 119),Z3994⟩,⟨⟨Z565,(R Z6799 u82 82),Z565,Z565⟩,⟨(R u32 Z1630 32),(R (R (R Z7284 u10 10) u74 74) u118 118),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z3158,Z4262⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6935 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2048 48),Z7421,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3452,Z4575⟩,⟨⟨(R u32 Z1203 32),Z7065,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2360 48),Z7602,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3703,Z5241⟩⟩,⟨⟨⟨Z310,(R Z6686 u118 118),Z310,Z310⟩,⟨(R u21 Z1483 21),(R (R Z7196 u10 10) u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2946,Z4058⟩,⟨⟨Z647,(R Z6837 u89 89),Z647,Z647⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7311 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u119 Z3248 119),(R Z4338 u103 103)⟩,⟨⟨Z1014,Z6969,Z1014,Z1014⟩,⟨Z2138,(R Z7474 u118 118),Z2138,Z2138⟩,Z3500,Z4682⟩,⟨⟨(R u96 Z1244 96),(R Z7089 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2456 48),(R Z7699 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3773,Z6042⟩⟩,⟨⟨⟨Z383,Z6741,Z383,Z383⟩,⟨(R u32 Z1531 32),(R (R Z7217 u10 10) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z3018,Z4130⟩,⟨⟨(R Z721 u110 110),Z6885,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7348 u89 89) u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3320,Z4422⟩,⟨⟨(R u21 Z1058 21),Z7006,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z2211,(R (R Z7521 u82 82) u89 89),Z2211,Z2211⟩,Z3561,Z4770⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7123 u89 89) u118 118),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R Z7732 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩,Z3848,Z6166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6182 u10 10) u74 74),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1369,Z7130,Z1369,Z1369⟩,⟨Z2628,(R Z7749 u118 118),Z2628,Z2628⟩,Z3861⟩,⟨⟨Z403,(R (R Z6749 u10 10) u74 74),Z403,Z403⟩,⟨(R u96 Z1546 96),(R (R Z7224 u10 10) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z3035,Z4150⟩,⟨⟨Z747,Z6894,Z747,Z747⟩,⟨Z1828,Z7361,Z1828,Z1828⟩,Z3325,Z4446⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z7020,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2230,(R Z7528 u82 82),Z2230,Z2230⟩,Z3614,Z4906⟩⟩,⟨⟨⟨Z184,Z6314,Z184,Z184⟩,⟨(R Z1410 u89 89),(R Z7158 u118 118),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2676 u115 115),(R Z7818 u118 118),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3885⟩,⟨⟨Z541,Z6770,Z541,Z541⟩,⟨(R u32 Z1582 32),(R (R (R Z7260 u10 10) u74 74) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z3101 u108 108),Z4215⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6915 u10 10) u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u102 (R u101 Z1957 101) 102),(R Z7401 u82 82),(R u102 (R u101 Z1957 101) 102),(R u102 (R u101 Z1957 101) 102)⟩,Z3399,Z4530⟩,⟨⟨(R u21 Z1151 21),(R (R Z7050 u10 10) u74 74),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u109 (R u101 Z2332 101) 109),(R Z7564 u82 82),(R u109 (R u101 Z2332 101) 109),(R u109 (R u101 Z2332 101) 109)⟩,Z3652,Z5195⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),Z6446,(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨(R u96 Z1446 96),(R (R Z7182 u10 10) u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2864 u55 55),Z4011⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6808,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u96 Z1643 96),(R (R Z7292 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3182,Z4286⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6945,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u112 Z2073 112),(R Z7442 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3463,(R Z4626 u103 103)⟩,⟨⟨(R u32 Z1216 32),Z7075,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2407 48),Z7621,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3719,(R (R Z5963 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6720 u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1508,(R (R (R Z7202 u10 10) u74 74) u82 82),Z1508,Z1508⟩,(R (R Z2971 u50 50) u57 57),Z4078⟩,⟨⟨(R u109 Z657 109),(R Z6851 u118 118),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z7318 u82 82),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u48 (R u32 Z3274 32) 48),Z4366⟩,⟨⟨(R Z1038 u82 82),(R Z6986 u89 89),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7491 u82 82),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3517,Z4718⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7096 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2471 48),(R Z7712 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3813,(R Z6081 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z6206 u10 10) u74 74),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1373,Z7135,Z1373,Z1373⟩,⟨Z2648,(R Z7762 u118 118),Z2648,Z2648⟩,Z3866⟩,⟨⟨(R u65 Z447 65),(R (R Z6755 u10 10) u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1558 96),(R (R (R Z7241 u10 10) u74 74) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z3049 u115 115),Z4174⟩,⟨⟨Z762,Z6899,Z762,Z762⟩,⟨Z1845,Z7367,Z1845,Z1845⟩,Z3333,Z4470⟩,⟨⟨(R u21 Z1100 21),(R Z7029 u118 118),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2236 u108 108),(R Z7533 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3618,Z4924⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6349 u82 82),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1418 32),(R Z7165 u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7834 u118 118),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3951⟩,⟨⟨Z550,Z6780,Z550,Z550⟩,⟨(R u96 Z1603 96),(R (R Z7272 u10 10) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z3130 u45 45) u57 57),Z4231⟩,⟨⟨Z894,Z6919,Z894,Z894⟩,⟨(R (R Z2000 u37 37) u55 55),(R (R Z7406 u82 82) u118 118),(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,Z3433,Z4550⟩,⟨⟨(R u119 Z1184 119),(R Z7054 u82 82),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u109 (R u101 Z2336 101) 109),(R Z7582 u89 89),(R u109 (R u101 Z2336 101) 109),(R u109 (R u101 Z2336 101) 109)⟩,Z3680,Z5202⟩⟩,⟨⟨⟨(R u102 Z288 102),Z6535,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u96 Z1456 96),(R (R Z7187 u10 10) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2892 u118 118),Z4027⟩,⟨⟨Z618,Z6816,Z618,Z618⟩,⟨(R u96 Z1648 96),(R Z7302 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z3208 u110 110) u118 118),Z4310⟩,⟨⟨Z992,(R Z6950 u82 82),Z992,Z992⟩,⟨(R (R Z2105 u9 9) u45 45),Z7452,(R (R Z2105 u9 9) u45 45),(R (R Z2105 u9 9) u45 45)⟩,Z3488,(R Z4638 u103 103)⟩,⟨⟨(R u96 Z1229 96),Z7080,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2411 48),(R Z7688 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3759,Z5978⟩⟩,⟨⟨⟨Z353,Z6732,Z353,Z353⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z7208 u10 10) u74 74) u82 82),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2994,Z4098⟩,⟨⟨Z680,(R Z6869 u118 118),Z680,Z680⟩,⟨(R Z1762 u97 97),Z7325,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u112 (R u96 Z3300 96) 112),Z4379⟩,⟨⟨(R u21 Z1045 21),Z6994,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2189,(R (R Z7512 u82 82) u89 89),Z2189,Z2189⟩,Z3524,Z4734⟩,⟨⟨Z1312,(R Z7102 u118 118),Z1312,Z1312⟩,⟨(R u112 Z2485 112),(R (R Z7718 u89 89) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3827,(R Z6125 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6226 u10 10) u74 74),Z159,Z159⟩,⟨Z1380,Z7142,Z1380,Z1380⟩,⟨Z2666,Z7780,Z2666,Z2666⟩,Z3875⟩,⟨⟨Z518,(R (R Z6761 u10 10) u74 74),Z518,Z518⟩,⟨Z1572,(R (R (R Z7246 u10 10) u74 74) u89 89),Z1572,Z1572⟩,Z3075,Z4194⟩,⟨⟨Z774,(R (R Z6904 u10 10) u74 74),Z774,Z774⟩,⟨Z1854,Z7380,Z1854,Z1854⟩,Z3351,Z4490⟩,⟨⟨Z1114,(R (R (R Z7039 u10 10) u74 74) u82 82),Z1114,Z1114⟩,⟨(R Z2240 u108 108),(R Z7538 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3633,Z4935⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6366 u82 82),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1425 32),Z7172,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R Z2757 u38 38) u50 50),Z3983⟩,⟨⟨(R Z562 u67 67),(R (R Z6795 u82 82) u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1607 96),(R (R (R Z7278 u10 10) u74 74) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u109 Z3141 109),Z4250⟩,⟨⟨Z936,Z6931,Z936,Z936⟩,⟨(R u48 Z2035 48),(R Z7412 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3445,Z4566⟩,⟨⟨(R u119 Z1194 119),Z7059,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u109 Z2340 109),Z7596,(R u109 Z2340 109),(R u109 Z2340 109)⟩,Z3697,Z5237⟩⟩,⟨⟨⟨Z300,(R Z6634 u118 118),Z300,Z300⟩,⟨Z1466,(R (R Z7192 u10 10) u74 74),Z1466,Z1466⟩,(R u113 Z2930 113),Z4046⟩,⟨⟨(R (R Z640 u9 9) u45 45),(R Z6832 u89 89),(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,⟨(R u96 Z1653 96),(R Z7307 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3234,Z4326⟩,⟨⟨Z1008,(R Z6960 u89 89),Z1008,Z1008⟩,⟨(R u109 Z2122 109),Z7471,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3495,Z4670⟩,⟨⟨(R u96 Z1238 96),(R Z7085 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2433 112),(R Z7695 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3767,(R (R Z6034 u10 10) u74 74)⟩⟩,⟨⟨⟨Z378,(R Z6737 u89 89),Z378,Z378⟩,⟨(R u32 Z1522 32),(R (R (R Z7213 u10 10) u74 74) u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z3005,Z4118⟩,⟨⟨Z705,(R Z6877 u118 118),Z705,Z705⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7343 u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3317,Z4406⟩,⟨⟨(R u21 Z1052 21),Z7000,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2204,(R (R (R Z7517 u82 82) u89 89) u118 118),Z2204,Z2204⟩,Z3555,Z4751⟩,⟨⟨(R Z1333 u10 10),(R Z7119 u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u113 Z2508 113),(R (R Z7725 u89 89) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3831,(R Z6150 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6293 u82 82),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1406,(R Z7153 u118 118),Z1406,Z1406⟩,⟨Z2672,(R Z7789 u118 118),Z2672,Z2672⟩,Z3880⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6765 u82 82),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R (R (R Z7252 u10 10) u74 74) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z3082,Z4206⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6910 u10 10) u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1866 u108 108),(R Z7390 u118 118),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3392,Z4510⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z7044 u10 10) u74 74),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2255 48),(R (R Z7552 u82 82) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3642,Z4996⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z6400 u82 82),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1432 32),(R (R (R Z7177 u10 10) u74 74) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z3998⟩,⟨⟨(R Z588 u10 10),(R Z6800 u82 82),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1636 32),(R (R (R Z7285 u10 10) u74 74) u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z3163,Z4266⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6937,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2050 48),(R Z7434 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3454,Z4578⟩,⟨⟨(R u32 Z1206 32),Z7066,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2361 48),Z7603,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3704,Z5357⟩⟩,⟨⟨⟨Z315,Z6706,Z315,Z315⟩,⟨(R u21 Z1484 21),(R (R (R Z7197 u10 10) u74 74) u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2959,Z4062⟩,⟨⟨(R u109 Z648 109),Z6839,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7313 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u119 Z3252 119),Z4342⟩,⟨⟨Z1025,Z6970,Z1025,Z1025⟩,⟨Z2141,(R Z7480 u118 118),Z2141,Z2141⟩,Z3505,Z4686⟩,⟨⟨(R u96 Z1245 96),(R (R Z7090 u82 82) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2457 48),(R (R Z7700 u89 89) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3774,(R Z6045 u82 82)⟩⟩,⟨⟨⟨Z386,Z6742,Z386,Z386⟩,⟨(R u32 Z1532 32),(R (R Z7218 u10 10) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z3023 u51 51) u57 57),Z4134⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z6886,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R Z7350 u89 89),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩,Z3321,Z4426⟩,⟨⟨(R u21 Z1062 21),Z7008,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2212,(R Z7522 u82 82),Z2212,Z2212⟩,Z3566,Z4771⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z7125 u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u113 Z2550 113),Z7734,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3852,(R (R Z6170 u10 10) u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20627 ok20627)
