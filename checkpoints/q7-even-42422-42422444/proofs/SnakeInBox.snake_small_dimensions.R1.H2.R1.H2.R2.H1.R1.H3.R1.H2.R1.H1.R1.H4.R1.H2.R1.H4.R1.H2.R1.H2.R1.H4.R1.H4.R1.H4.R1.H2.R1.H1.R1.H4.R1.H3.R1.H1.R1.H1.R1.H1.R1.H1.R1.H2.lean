import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14138 : Store4 := (node (node (node (node (node (lf 2113540) (lf 4228341791) (lf 2105597) (lf 747680007018823702)) (node (lf 98966516727957) (lf 100344827939109294114947084) (lf 3211591) (lf 108857154650162)) (node (lf 1368103) (lf 5973385289) (lf 10805526578) (lf 1368103)) (node (lf 3288702993) (lf 62129722466349) (lf 882782497342373900) (lf 3288702993))) (node (node (lf 110512261177481) (lf 1613893) (lf 3326217) (lf 84667898675226)) (node (lf 84122774184073) (lf 61028197556295) (lf 3359067) (lf 129750560243762)) (node (lf 101716168335525) (lf 104576584825608357357961290) (lf 8559928836122088685576) (lf 101716168335525)) (node (lf 1378133375436881971) (lf 1144046262788145326) (lf 8559955861018387841038) (lf 1378133375436881971))) (node (node (lf 9887797121271134789636) (lf 14362935495) (lf 3277083) (lf 1062939679261343780)) (node (lf 121508719730837) (lf 14027448465) (lf 3211631) (lf 1071967769371230282)) (node (lf 8560118009301034107016) (lf 6376087639) (lf 747672310437429256) (lf 8560118009301034107016)) (node (lf 12819292327) (lf 16711852213) (lf 909805195557945358) (lf 12819292327))) (node (node (lf 13892837519) (lf 128106595131529) (lf 3260715) (lf 8187691050)) (node (lf 270353) (lf 119311307415701) (lf 3539327) (lf 270353)) (node (lf 1433647) (lf 9445732885817342951584) (lf 1062924286098554888) (lf 1433647)) (node (lf 67623924949035) (lf 16712016089) (lf 81367216242708) (lf 67623924949035)))) (node (node (node (lf 4630585349) (lf 12819292335) (lf 3219847) (lf 1071939182068645910)) (node (lf 1237015) (lf 112713566560397) (lf 3162443) (lf 108859839004722)) (node (lf 100617059377319) (lf 14564384921) (lf 10805526610) (lf 100617059377319)) (node (lf 11879702697) (lf 1639378441399271468) (lf 1062926485121548300) (lf 11879702697))) (node (node (lf 1171597) (lf 1459212463588810756) (lf 3326221) (lf 891797394118197274)) (node (lf 7969822190145161560200) (lf 61028197523471) (lf 3408225) (lf 909834882371895364)) (node (lf 128104984289447) (lf 120960977551514) (lf 666607517144612872) (lf 128104984289447)) (node (lf 12416622757) (lf 111225898279995991730552880) (lf 8559964868217642598414) (lf 12416622757))) (node (node (lf 13758603405) (lf 40136939708425) (lf 3522847) (lf 1044926379994791974)) (node (lf 17044242358287) (lf 16174948553) (lf 3457393) (lf 1071984262045827154)) (node (lf 1417261) (lf 14967070927) (lf 891787497708077064) (lf 1417261)) (node (lf 3825639449) (lf 138555109834932) (lf 1071934784022396942) (lf 3825639449))) (node (node (lf 9346855575561) (lf 8560262142083443753096) (lf 3309875) (lf 111056177938474)) (node (lf 1319057) (lf 14295802005) (lf 8855419023669752184856) (lf 1319057)) (node (lf 61026049810471) (lf 132506789159081) (lf 639588118403596300) (lf 61026049810471)) (node (lf 12617998490) (lf 8255135803) (lf 81369363791892) (lf 12617998490)))) (node (node (node (lf 2483200005) (lf 96718788214909369626001440) (lf 3293443) (lf 1071939182068908054)) (node (lf 100066162573463) (lf 121509793800333) (lf 3342667) (lf 1071967769371164722)) (node (lf 12215238823) (lf 16711885001) (lf 630578717978099720) (lf 12215238823)) (node (lf 11879686289) (lf 139104127393965) (lf 891789697536802828) (lf 11879686289))) (node (node (lf 1663119) (lf 14228717765) (lf 3408145) (lf 1062934181703204890)) (node (lf 1270046982769180699) (lf 122609439662223) (lf 3539297) (lf 107760327475268)) (node (lf 97318121808009) (lf 8389369885) (lf 8559964864919107715080) (lf 97318121808009)) (node (lf 12148056213) (lf 132507057856689) (lf 909805195020877838) (lf 12148056213))) (node (node (lf 43432789811215) (lf 114912455614661) (lf 3309861) (lf 1062940778772971558)) (node (lf 122608365592731) (lf 6107603027) (lf 3252619) (lf 122608365592731)) (node (lf 59926403915789) (lf 14966972575) (lf 1062924286098292744) (lf 59926403915789)) (node (lf 12416622761) (lf 16711868599) (lf 8559964871516177481748) (lf 12416622761))) (node (node (lf 82209907429036952849055752) (lf 181425459003467) (lf 3350935) (lf 891820483057057842)) (node (lf 1315075283132653572) (lf 12617996333166656897046) (lf 8855419042361449857082) (lf 1315075283132653572)) (node (lf 131403519221927) (lf 131957033337000) (lf 8707529812508821061644) (lf 131403519221927)) (node (lf 8389107741) (lf 1153060608667254972) (lf 81372048146452) (lf 8389107741)))) (node (node (node (lf 40134926016521) (lf 1548473) (lf 3482023) (lf 747682208726433818)) (node (lf 1253401) (lf 1695823) (lf 3375445) (lf 130849266352178)) (node (lf 31338833174537) (lf 67626072694859) (lf 630578722809937928) (lf 31338833174537)) (node (lf 16174686353) (lf 1648379043718479918) (lf 76974001897484) (lf 16174686353))) (node (node (lf 24740957921293) (lf 179226167279687) (lf 3277077) (lf 882795691481907236)) (node (lf 1286173) (lf 7583965201) (lf 3342697) (lf 1044943972181098566)) (node (lf 6789194545579406164104) (lf 16980353237) (lf 8559982879317617229832) (lf 6789194545579406164104)) (node (lf 101717107859607) (lf 1007699) (lf 1071934784022134798) (lf 101717107859607))) (node (node (lf 1216014783430770703) (lf 128107132035271) (lf 3309863) (lf 108856349179946)) (node (lf 8191210140627843072142) (lf 46734814781461) (lf 3391869) (lf 8191210140627843072142)) (node (lf 103915460010125) (lf 1827025) (lf 882780299258789896) (lf 103915460010125)) (node (lf 16711622809) (lf 17047404726) (lf 8707556838504631844884) (lf 16711622809))) (node (node (lf 1220629) (lf 59928551710789) (lf 3227973) (lf 1062957271447273522)) (node (lf 98967590600869) (lf 122609976533143) (lf 84671052791834) (lf 98967590600869)) (node (lf 131403384938639) (lf 1958091) (lf 738667312890281996) (lf 131403384938639)) (node (lf 12685058205) (lf 1056895) (lf 1062930883168321556) (lf 12685058205))))) (node (node (node (node (lf 872488965) (lf 8523341855) (lf 2105585) (lf 882787994900512790)) (node (lf 116558702772373) (lf 100344827939109294114897932) (lf 3227975) (lf 1044943972181000242)) (node (lf 161631296618535) (lf 5973385241) (lf 8658042930) (lf 161631296618535)) (node (lf 7583703085) (lf 1639378441600868428) (lf 891789696731332620) (lf 7583703085))) (node (node (lf 110512261243017) (lf 46734412161093) (lf 3178765) (lf 84670583029786)) (node (lf 119307280507029) (lf 43435743043599) (lf 3490139) (lf 130850071887922)) (node (lf 92919941079177) (lf 104576584825608357357961242) (lf 639585922064695304) (lf 92919941079177)) (node (lf 1482805) (lf 1974385) (lf 8707529813608332689422) (lf 1482805))) (node (node (lf 11611021453) (lf 14362984647) (lf 3293467) (lf 90168141430820)) (node (lf 8117288054694580748428) (lf 14027432137) (lf 3285391) (lf 111058862358602)) (node (lf 163830319906859) (lf 6376087583) (lf 74770146476040) (lf 163830319906859)) (node (lf 12819292311) (lf 16980287669) (lf 8560199055398266290190) (lf 12819292311))) (node (node (lf 113811198828687) (lf 8560226109437932765320) (lf 3309867) (lf 107757643005994)) (node (lf 1319071) (lf 14564368533) (lf 8043492068447412797464) (lf 1319071)) (node (lf 26941189349415) (lf 62129453998121) (lf 1071931485487513608) (lf 26941189349415)) (node (lf 67623924949019) (lf 68727731871803) (lf 81369363726356) (lf 67623924949019)))) (node (node (node (lf 1409392645) (lf 12819292319) (lf 3227907) (lf 82471559774230)) (node (lf 1252030385236410391) (lf 130306155323589) (lf 3195211) (lf 111056177938482)) (node (lf 100067236446375) (lf 14564368585) (lf 8658042962) (lf 100067236446375)) (node (lf 11879702673) (lf 16980517101) (lf 1071933684510507020) (lf 11879702673))) (node (node (lf 1269901) (lf 1459212463857246212) (lf 3211535) (lf 8560181047596826542106)) (node (lf 1269787) (lf 114912858267791) (lf 3440993) (lf 909834885056249924)) (node (lf 101716168335497) (lf 122060489179290) (lf 8707529810309797806088) (lf 101716168335497)) (node (lf 103915996881045) (lf 111225898279994892218925104) (lf 747675608972312590) (lf 103915996881045))) (node (node (lf 13758734477) (lf 48933166964745) (lf 3178789) (lf 91267652796454)) (node (lf 52228882915351) (lf 14027399313) (lf 3482023) (lf 127551536955474)) (node (lf 24741897609229) (lf 14967038159) (lf 909801896485994504) (lf 24741897609229)) (node (lf 12416639157) (lf 16644735156) (lf 78073513525262) (lf 12416639157))) (node (node (lf 44531361898505) (lf 1663051) (lf 3391803) (lf 129749620506666)) (node (lf 1351717) (lf 990910679573102740) (lf 9371927857734559154200) (lf 1351717)) (node (lf 61026049810447) (lf 136904835670185) (lf 666609714020384780) (lf 61026049810447)) (node (lf 12752216218) (lf 2072701) (lf 1044916484390141972) (lf 12752216218)))) (node (node (node (lf 4630683653) (lf 1564861) (lf 3318163) (lf 82471560036374)) (node (lf 117658348617879) (lf 130305886822541) (lf 3457357) (lf 111058862293042)) (node (lf 1384489) (lf 14564270233) (lf 7231754255613330292744) (lf 1384489)) (node (lf 16174686381) (lf 1135039063399170220) (lf 1044912086343893004) (lf 16174686381))) (node (node (lf 1663131) (lf 14228750533) (lf 3440913) (lf 84670583291930)) (node (lf 1270064576834273307) (lf 131405532684431) (lf 3211625) (lf 909835981883523142)) (node (lf 128104984289445) (lf 14832853205) (lf 693629112761401352) (lf 128104984289445)) (node (lf 1499191) (lf 9445818464107209818288) (lf 78070828908558) (lf 1499191))) (node (node (lf 43433863553039) (lf 119310502125765) (lf 3326245) (lf 1071947978161930278)) (node (lf 8191075032088930599054) (lf 6107619411) (lf 3449251) (lf 8191075032088930599054)) (node (lf 90673421238059478307602444) (lf 106390194915959185433296928) (lf 1071931485487251464) (lf 90673421238059478307602444)) (node (lf 16711622837) (lf 17114521783) (lf 8707538824106122330132) (lf 16711622837))) (node (node (lf 79724190736521) (lf 181425459019851) (lf 3408193) (lf 909834881834975282)) (node (lf 1315079681179164676) (lf 14564384967) (lf 9298140900131284402234) (lf 1315079681179164676)) (node (lf 131403519221903) (lf 136355079848104) (lf 666609718852222988) (lf 131403519221903)) (node (lf 12685107381) (lf 14093889002893577273406) (lf 882786896328556564) (lf 12685107381)))) (node (node (node (lf 9740205143287027277828) (lf 1548465) (lf 3547567) (lf 891797393312661530)) (node (lf 13745439023113) (lf 44535523139655) (lf 3391829) (lf 8187953202)) (node (lf 57727112241161) (lf 50033349713947) (lf 639585917232857096) (lf 57727112241161)) (node (lf 3691421747) (lf 1648386740299874350) (lf 8707908114877520871436) (lf 3691421747))) (node (node (lf 42334217707533) (lf 179226167328839) (lf 3277079) (lf 90165456814116)) (node (lf 15944730714125) (lf 14027448525) (lf 3178861) (lf 108859839103046)) (node (lf 8560081976655523119240) (lf 14832803997) (lf 738665109035188232) (lf 8560081976655523119240)) (node (lf 12416639143) (lf 1007667) (lf 78073513263118) (lf 12416639143))) (node (node (lf 11745239183) (lf 119310502125705) (lf 3162411) (lf 111055640870954)) (node (lf 270367) (lf 12544200349672429731860) (lf 3416479) (lf 270367)) (node (lf 130304812884133) (lf 1810649) (lf 891787498513547272) (lf 130304812884133)) (node (lf 33539064487979) (lf 2039929) (lf 738671706104954900) (lf 33539064487979))) (node (node (lf 46732801155093) (lf 42336231399437) (lf 3293509) (lf 1071964470836232242)) (node (lf 11544101029) (lf 14430036119) (lf 10805198898) (lf 11544101029)) (node (lf 131404458745999) (lf 15973843146) (lf 76969169731596) (lf 131404458745999)) (node (lf 16980091061) (lf 1056893) (lf 1071938082557280276) (lf 16980091061))))) (node (node (node (node (lf 1409359877) (lf 12819325111) (lf 3162371) (lf 82468875419670)) (node (lf 116560313385109) (lf 121509793849541) (lf 3293511) (lf 1062958370958917682)) (node (lf 161631833489447) (lf 14564384981) (lf 17247977522) (lf 161631833489447)) (node (lf 7583703057) (lf 1639371844329504812) (lf 909804095509250060) (lf 7583703057))) (node (node (lf 92369178460297) (lf 1459212463857270853) (lf 3244301) (lf 882790194863439898)) (node (lf 6789122479188201341064) (lf 61028197556239) (lf 3318163) (lf 891820483862380612)) (node (lf 128104447402149) (lf 104576584825608357357895706) (lf 666607514997129224) (lf 128104447402149)) (node (lf 29140480991253) (lf 62129856946281) (lf 675618012786769934) (lf 29140480991253))) (node (node (lf 13758505101) (lf 1646665) (lf 3326235) (lf 91264968376358)) (node (lf 8117414157133615939724) (lf 16174948557) (lf 3309935) (lf 8781695125257353756746)) (node (lf 163831125213227) (lf 8523603999) (lf 74772293959688) (lf 163831125213227)) (node (lf 12282290327) (lf 16913465556) (lf 1044913185855520782) (lf 12282290327))) (node (node (lf 927837191354318991) (lf 8560262138234951729288) (lf 3326251) (lf 108857154650154)) (node (lf 1319069) (lf 14832804037) (lf 8043618169236979400728) (lf 1319069)) (node (lf 34637770743847) (lf 1621357445551554600) (lf 74774978641928) (lf 34637770743847)) (node (lf 67623924883483) (lf 8523833435) (lf 882786895388885012) (lf 67623924883483)))) (node (node (node (lf 2483134469) (lf 12819226783) (lf 3252619) (lf 1044917583902031894)) (node (lf 1252047979033116695) (lf 114912724033677) (lf 3244363) (lf 1044946171204288562)) (node (lf 11678318759) (lf 16711885013) (lf 17247977554) (lf 11678318759)) (node (lf 16174686383) (lf 16980484301) (lf 76974001635340) (lf 16174686383))) (node (node (lf 1663117) (lf 116561924391109) (lf 3244303) (lf 891797396802551834)) (node (lf 32437673631771) (lf 122609439695047) (lf 3473761) (lf 1062957271447388228)) (node (lf 128105521160359) (lf 6241869901) (lf 666607519828967432) (lf 128105521160359)) (node (lf 12685058213) (lf 132507192107241) (lf 78070828843022) (lf 12685058213))) (node (node (lf 112711552868493) (lf 57729259986953) (lf 3195173) (lf 909818389697478694)) (node (lf 86441664369572614550798358) (lf 16174948497) (lf 3506545) (lf 129750560243794)) (node (lf 59926403964965) (lf 17114587351) (lf 74772294025224) (lf 59926403964965)) (node (lf 12416639145) (lf 16913170612) (lf 8781695092272004923406) (lf 12416639145))) (node (node (lf 82209907429036952849072140) (lf 50033081294923) (lf 3473723) (lf 130849266352170)) (node (lf 24741763391493) (lf 1761367) (lf 8855220867485170778140) (lf 24741763391493)) (node (lf 61026049777679) (lf 136355549880520) (lf 7231790286609372577804) (lf 61026049777679)) (node (lf 4094124077) (lf 14020102025499227422780) (lf 1062930883168059412) (lf 4094124077)))) (node (node (node (lf 4630814725) (lf 1564857) (lf 3326211) (lf 7453232287984164061210)) (node (lf 117659959230615) (lf 8117504253868195217548) (lf 3277139) (lf 127550328815666)) (node (lf 22542605918217) (lf 16711884953) (lf 630578720125583368) (lf 22542605918217)) (node (lf 11879653521) (lf 1957999) (lf 1062926485121810444) (lf 11879653521))) (node (node (lf 111061010333836) (lf 1630279) (lf 3457297) (lf 747687701452734500)) (node (lf 1270064576834289691) (lf 5436448841) (lf 3228009) (lf 8560199086184591867974)) (node (lf 128105521160357) (lf 14832853197) (lf 7305604282303086018568) (lf 128105521160357)) (node (lf 31339772796967) (lf 9445818464106941382832) (lf 1044913185855258638) (lf 31339772796967))) (node (node (lf 1216014782356914191) (lf 128106595147973) (lf 3162407) (lf 91267653058598)) (node (lf 8191210140627843104918) (lf 1522266157846528083) (lf 3187075) (lf 8191210140627843104918)) (node (lf 97318390243469) (lf 1827037) (lf 74774978379784) (lf 97318390243469)) (node (lf 12416524441) (lf 17047683254) (lf 693635709831168020) (lf 12416524441))) (node (node (lf 7674638256168252850316) (lf 1679437) (lf 3473729) (lf 107757643006002)) (node (lf 1315079681447600132) (lf 119311441649815) (lf 82468875280406) (lf 1315079681447600132)) (node (lf 105015105872015) (lf 1958125) (lf 8707538819708075819020) (lf 105015105872015)) (node (lf 12685107373) (lf 17114718399) (lf 8707773011286746021908) (lf 12685107373)))) (node (node (node (lf 9740205152083120300036) (lf 1515697) (lf 3178761) (lf 891797393312727066)) (node (lf 48929945329673) (lf 44535523106831) (lf 3473749) (lf 1071984262045827122)) (node (lf 57727112224777) (lf 67626072694811) (lf 7231763262812585050120) (lf 57727112224777)) (node (lf 3959857203) (lf 17114734831) (lf 666610813532012558) (lf 3959857203))) (node (node (lf 42333143932933) (lf 117661570236615) (lf 3408153) (lf 1044925280483164196)) (node (lf 85837127663781805736230924) (lf 14027448521) (lf 3244397) (lf 8781695123058330501190)) (node (lf 8560118005452542083208) (lf 16980353229) (lf 738665111182671880) (lf 8560118005452542083208)) (node (lf 12416639127) (lf 679987) (lf 8560172033800502018062) (lf 12416639127))) (node (node (lf 13892722831) (lf 128106595147913) (lf 3195179) (lf 5503336490)) (node (lf 270365) (lf 12544200349672429617172) (lf 3383707) (lf 270365)) (node (lf 130303739076749) (lf 1810641) (lf 909801897023062024) (lf 130303739076749)) (node (lf 34638576115755) (lf 2040041) (lf 738671710936793108) (lf 34638576115755))) (node (node (lf 10182836931263069331460) (lf 59928551710733) (lf 3342661) (lf 107760327360562)) (node (lf 12080971941) (lf 999917878962077846) (lf 17247649842) (lf 12080971941)) (node (lf 1071961176731410574) (lf 1941613) (lf 882782497342308364) (lf 1071961176731410574)) (node (lf 12684992669) (lf 1056881) (lf 81372048408596) (lf 12684992669))))) (node (node (node (node (lf 2483101701) (lf 12819325103) (lf 3195139) (lf 1044917583901769750)) (node (lf 116560313417877) (lf 130305886871749) (lf 3342663) (lf 1071965570347876402)) (node (lf 161631833538599) (lf 14564384969) (lf 8187953185) (lf 161631833538599)) (node (lf 11879702701) (lf 13429788193594314162220) (lf 76971317280780) (lf 11879702701))) (node (node (lf 109962438246537) (lf 1459208065542299652) (lf 3293453) (lf 7453376403172240179226)) (node (lf 7969822190145161576584) (lf 52232104501263) (lf 3375457) (lf 8781541999571487998020)) (node (lf 97318121824393) (lf 122060556427466) (lf 7231790284410349322248) (lf 97318121824393)) (node (lf 101716973625493) (lf 111225898279995991998988336) (lf 675618014934253582) (lf 101716973625493))) (node (node (lf 11611119757) (lf 57729259987013) (lf 3391773) (lf 91264968441894)) (node (lf 8117414157133615890572) (lf 14027432081) (lf 3342703) (lf 1062977062656868434)) (node (lf 163831125229611) (lf 14967070935) (lf 882780298319118344) (lf 163831125229611)) (node (lf 855785096552431766) (lf 16913465524) (lf 1062927584633438222) (lf 855785096552431766))) (node (node (lf 1187857) (lf 8560262142083443769480) (lf 3457325) (lf 108859839004714)) (node (lf 1319065) (lf 121510330671253) (lf 7896107267041817853976) (lf 1319065)) (node (lf 25841409253391) (lf 1621361843598065704) (lf 1044909888528777224) (lf 25841409253391)) (node (lf 94905178124558541550665754) (lf 8523833403) (lf 909808493555761172) (lf 94905178124558541550665754)))) (node (node (node (lf 4630618117) (lf 17114325167) (lf 3260675) (lf 1062931982679949334)) (node (lf 118209782210711) (lf 130306960629957) (lf 3293515) (lf 1062960569982206002)) (node (lf 12215189671) (lf 14564368537) (lf 5460866824533992112136) (lf 12215189671)) (node (lf 11879686313) (lf 16980484269) (lf 882782498282045452) (lf 11879686313))) (node (node (lf 1269903) (lf 13691846853) (lf 3293455) (lf 909811792627712026)) (node (lf 50031738740763) (lf 113813078204559) (lf 3514795) (lf 1071964470836346948)) (node (lf 128104447402121) (lf 6241820749) (lf 675614714251886600) (lf 128104447402121)) (node (lf 12685058197) (lf 132507192074417) (lf 891790796242960398) (lf 12685058197))) (node (node (lf 918828892453732493) (lf 57729259970569) (lf 3227941) (lf 909818392381833254)) (node (lf 87421577519247) (lf 5839167571) (lf 3424627) (lf 130850071887954)) (node (lf 59926403964941) (lf 14967038111) (lf 1044909887320375304) (lf 59926403964941)) (node (lf 12416639129) (lf 17114800343) (lf 675621311321653268) (lf 12416639129))) (node (node (lf 82209907429036952849072136) (lf 181424653697099) (lf 3506491) (lf 8187953194)) (node (lf 29139809902597) (lf 47834326425623) (lf 8043699252721969889338) (lf 29139809902597)) (node (lf 97318524477583) (lf 136355549880488) (lf 666609716167868428) (lf 97318524477583)) (node (lf 4094009373) (lf 16980484285) (lf 1071938082557018132) (lf 4094009373)))) (node (node (node (lf 1122313) (lf 1564849) (lf 3350935) (lf 747682206042079258)) (node (lf 117659959279767) (lf 8707854109071898132620) (lf 3342675) (lf 129749620506674)) (node (lf 57727112241189) (lf 51133398212635) (lf 8707493781512778776584) (lf 57727112241189)) (node (lf 16174686377) (lf 69826572574799) (lf 1071933684510769164) (lf 16174686377))) (node (node (lf 1155085) (lf 179225630408775) (lf 3490065) (lf 90163309264932)) (node (lf 981886983952629915) (lf 7583965257) (lf 3309929) (lf 909835984567877702)) (node (lf 128104447385737) (lf 14832804045) (lf 693629114908885000) (lf 128104447385737)) (node (lf 30239992635415) (lf 9445818463007429755056) (lf 1062927584633176078) (lf 30239992635415))) (node (node (lf 1216014783430656015) (lf 110514274869385) (lf 3211559) (lf 107756703334442)) (node (lf 8191210140627843104910) (lf 1744981) (lf 3219847) (lf 8191210140627843104910)) (node (lf 130304007577765) (lf 1827033) (lf 7453367386077380771848) (lf 130304007577765)) (node (lf 16711622825) (lf 16644751542) (lf 693635711978651668) (lf 16711622825))) (node (node (lf 7674638256168252833928) (lf 44535388921925) (lf 3178821) (lf 1044942872669356082)) (node (lf 99517413531813) (lf 14967038151) (lf 82472029798422) (lf 99517413531813)) (node (lf 131404458746023) (lf 1941707) (lf 738667310205927436) (lf 131404458746023)) (node (lf 12685058221) (lf 1153061708313116862) (lf 1044916484390404116) (lf 12685058221)))) (node (node (node (lf 9740205152083657170948) (lf 9445588753034933305504) (lf 3211529) (lf 909811792090644506)) (node (lf 84628054252200188107210772) (lf 52232104534087) (lf 3424599) (lf 127551536955442)) (node (lf 97318121824421) (lf 67626072629275) (lf 639585919380340744) (lf 97318121824421)) (node (lf 3959873587) (lf 132507191861423) (lf 666610815679496206) (lf 3959873587))) (node (node (lf 9887797121270329483268) (lf 13826064583) (lf 3244315) (lf 90168141168676)) (node (lf 103914386137229) (lf 16174948559) (lf 3342701) (lf 1062960569982271562)) (node (lf 8560118009301034123400) (lf 14832738461) (lf 747672308289945608) (lf 8560118009301034123400)) (node (lf 105015642742935) (lf 203417839091762) (lf 8560181040999756775438) (lf 105015642742935))) (node (node (lf 113811198713999) (lf 128107132035269) (lf 3244331) (lf 129749620244522)) (node (lf 270361) (lf 14564368581) (lf 3473791) (lf 270361)) (node (lf 1062952877965025420) (lf 1777873) (lf 1044909887320637448) (lf 1062952877965025420)) (node (lf 32439015923739) (lf 2040025) (lf 747678907507195924) (lf 32439015923739))) (node (node (lf 10182981059645284720644) (lf 59928551661581) (lf 3162439) (lf 909835981346619442)) (node (lf 12081004709) (lf 5973401685) (lf 8187691041) (lf 12081004709)) (node (lf 3288719377) (lf 68727060930605) (lf 76971317215244) (lf 3288719377)) (node (lf 16980091053) (lf 2105599) (lf 1044916485598543892) (lf 16980091053))))))
set_option maxRecDepth 524288 in
private def p14138 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26c27247d38226040a3e8c2e904611f3e26b87cd800e1b823e5c31f03ca1c323e4c14f0ee11f1e00a82268f8b051c21780588f870a8c20447c180261efe3b082288f7b0bec120420384060fca1a9c0cd08360d4a3ddc11702051ee609180fa8f6f089c23b845a89ab005426a47718ee209ba3dac11702091bd637a84628f67104408247b1838a0442264c4c909bd1ebe091810c8f5b005412384d48187030c06281f90109018e03187a883fb07f40af47ab831a0eca3d4c20d01ad1e9e01181d501511e9612982308f47120411b47a1848a0dc22e8c2a104dd136615084f28423136410845318ba20014298479f8e1e05123cec40708151e6e1a880d68eaf05243ab479983ee061c10f47958f2a050a3cbc70f0285129e26e8197045e0b14396419383260eca191c4a706451e560a480fa8a73092429c4793857e08fa3c8c12502191e3e127873a8f1b117c138478b83a204fa26ec3b7032e064c07d41a980261d8426e4135826a06a407e403f829e00fa3c4c13704ba0dc23b8c77109211e1e20b84c68f0b102c3bd845f095912ae15184ab046d1e0e05780588f030b5c3bfc761045512b612284ac8efb112c26b477b8ec2089a3bcc005081d1dde15f83b28eeb0e941b2442f885e118a3b9c261046110a6113803f085211f23b8c41702851dbe128823e8edb095411f44d7822a135a3b5c16b02851da600384128ecf059c083476584aa09023b1c231045e0c1419b83608ec311dc000475f8016104a3aec16702851d6e12682388eb306c439c475582921d543abc11301f51d5613a8381045e09141b24535849e14d23a9c739024606b4086810f0412087a3a8c00501c91ca60d48728835706ac07f474f82e21d3608f810c8e970a441194749800a104a39dc2790012089a372c14d09b512b6256823e89bb09e416c86e489b7047426bc00701e112ce25980f0884f109c23144d382f20432265c111021e058408984ca89a3058408844cf853208fa265c40d0285130e03480030816101c01f44bd828612ce0898161021912c6050808287070fac1d18382895f053c13e8388895b0a6413744ab84de12961228275045d128e06d86d90471128613e826e893f0e9c264840087f30ba411940bd865e02f21f9c3f907e501c6070807080db038403643ab87fa0eaa04fc0df013d0fb61fd83ec874f0ff41d34471895e128a072c47101c911162388444885311c4214442188e21082221c4a50885109e25284268927132c24944678996119a1dfc4d3077d11ae269849e8883136c235443989ba1282212c4c30881107e2618438882b134425e440789a21092202c4d70965100e26b841e877f133c1df435389620d4a200c4ad06a50ffe25583528003101400040e5882a000206dc4070001033606d80cc80df038403740e381c21cea03bc0e900ed01d607480748187039406140c581ca031206cc0e301b1035607180d4876b100c1da43b388060eca054c0e70151034e07180d281af038c06b43f787fe0fda1f8c40107e11d1e1598242881f103c0004745802a08a2217c4a5085d1d0e08d81048a1b1b6422e4505863e09ca27ec50507760ee427e45058a0a0ef42864741820e1046000841108b11cfe00680f08e7b0bbc279c23b0903000424084d7080d13c6245839b0983135c260437f89e20dfc279471f84fa053c26646fb848e089a266c71f028910b6005803e866b032402c829780021bec2164265891e1312131c26306be0992141c2c3066a0d82063c0e5018d07be1aa8359052d0376183834b057a0d8205ec223056a0a0a01cc0dd03de00e405e4437899a12bc21b473b830a0ae4036444984ae08ba20dc41b089110d60f281448833106421a4739824603f239bc261045d135611384d501e1132620c84c88e6b11dc23f44d989b61362399c71102091356228847b894a11ea24ac001092a130c20744a981361076000801f080a135420e42dd86a612a416e4731830e057a397c16702061b4c38943b788060b241db472d88060eda239c333066a08ca108c47304211c2e1d2839888cb119438582368e57059c08144a98952126e26d849a887f134421f40a581ce02920d3c1a70e53048407e472781021c9c04344618882130c2304727861e1c8a392c26f0de20512053c0e70626029a391c0e7014d10ae21584d709151c8622b848a88eb13442164409846e1204204848b04dd111e26d844687530ff41d482110992132c23a44a786a6128426e84a68977116c26a84ba8e3f1bc4138471d82ce1c6e37c845d02851c660d880fe8877130c21d4485894a121238bc6fd04e51c5638781468817102c000471382ce051a388c44b08a9105e20b84648e1f118c209c0010823104c208470d84e61bc40a3470b882e121a246c4d70855117e268848c881b117c078840d089d114e20b84528e130a24119470781ea1c16225845a8dbf000436f80f48e0705a40a14701848e08da225c4d50895108e26a84228dff09c437ec001091a1bee268840a8df3115c08146f7802a03c237ac48f04e51bce37382268de3118c247c4a5091d1bbe13c82708ddb09cc11d86eb8db2122a374c27104561b9e244847789aa11da372c01304551b8e07986e180021b7e22584d508091b7613c822a8db7118c0a346d989ae120236bc4d108bd1b560b486d1020e1b4e22e845789ae115a368c169028d) (ReplayFast.packedGroup 6 0x232e1de88c987721982463c3dd07951c6e0d8871b0e3123161dc869290eb003c43a48c383621c640b4871b81fa0524089871a918305a40a18757020522fe1de88bd877218fa45dc1690e1e1f5a45cc647116f0eec32a48b587ba22ce07f83cb06730ce41e348b18cde0eec32e45ff877617fa2d8c2b30ffd12b613c84ac89fb1e4409280fd0b6203ea1e9c80309f905e6159817907a61fca3e9c09b049e1072256c4ad044d1ebe43686988dab077c0db86d48ea705a441e80db0292115c3e980fa830f1ca43dc87af030e1d4a3a0c169036e1d02457c3bb0d8522b61de86b2874f0b641d3875108f91c4e0ef870f0e2522ae24680589153003c2bb48a78012093c3bd46db882605ac36d44bb89760e123e2c0c903be1f1244ec89d10bd22960a681428dcf1f9437386dc91471a5c0a684d69143161c25ec14b04f61f1c22884630979227e12787ec889b11343ba489d84f21f1a158c2b10556087a44dc2f70562090a44cc19f1025225e22887c788f6123c25687c6888b09c422280b4912b053437b484f87721a22047c16b0f2d00863a382b302f21fcc2698021109e023a010c747056605e43f984d3011e008411f46d1884a02d2179c1df0da1096e179825b0481224e0b581469123078c333488f829a0054000840b08961b5c37b488d85e60902261c1510985222e08d81028ddf0c6c377485384f2214a444c2a30e2d221e15188428ddb0a8c3764885829a1e7a435c00f10d5220e0a780409103053c0a2487f801a052c36f487d801a052c209887b8dbe118c0ce814490f30eec30947bb822e0fb2388c1170e221eea43bc1c5099521d613f877e8f830b643e0487384fe1dea25ec4bd07d921c613f86fa90df00440d280f290db0eec367483183be1e7a1f5c3eb106121ae123877a8843001c21048698c76219e1dd864290cb19d4431c3bb0d61218634a83bb0d95217e0a6845108c61bde25e86f690bb104c231875c90b705843d8485987b60d9a427c195109d215e0a6885583be0512419c1c51065214e12380130ef521461de854e909f043408881cd028118f62a785678776159a31ac63d023618d226ac24502261352426c5b310970eec2e5484987720ef42dd473584920b6439a4847849208da422c24d0f45210e18d8716903f0394124881e908307943cf483f8492157a210c6e10dc9007e04d824f074e108400f483d82d21e5a3c6c4b90ee91d863b083a688f31e3423c44958636125416a4481890220e239ac2290e6a20e241dc38106c920e61778238906f0d541ad82fc899f0914267483584f21e12290c2470a4120ce0a684ca82e305c4085483181ea0e261c48415089d20be124877a905b07040bb81109057083c1ea4205840a07aa414c205040e0442413c47d0451207610783f68a4309242904807863609c23d3c1e50da116b60b485ac8e03026400f46ff84ba090224fc31b0dfd0386070849e8b9b0054403428584a20a1215ec2bb057901b60c2806c87db003440e4331839a1c0209ec33107d904ee09e821d0275170e0a7814287230cf41c8443786261e9a1d3c009049e08a219cc1ff06720fc2195c3ad06dd0af615e822e80db0ae40368437074d0ca61958355065116fe0ae80fa893716fc2e682a10b8510f624d843c904b003c3bf43a7830a0e9a24fc1850572127a411c13701f51bf637e826e90430f741b647ad87ba0dba235c1170f590ffe152816b0ee10bc61ff846b05e1207e2438236903b052c0784269902a09a2187c30f0151206e0b583988323064403b481985be0b9410f4817838a1fca074c2a502da03a240ac241057a090a409c70702891136202844c9023095c120480f854a1c5a406c2d7010d074e1e281d3079907d610280ff03ea03f2405c25506e11c4638880f090130f741e343ed83e20fb2403c477089608a403d80f2900b0f741b942c18806036a0e7c1cf021d017e160805e900707440e5810e9003057407f47ff84ba08fa3fec2a309e510a613d84288e03072c07e415985521c020abc15b02ae07aa0aac15502b207aa1e9c24307a60e821dbc3b70f261cb23f3c18d0fce1fd411f45b984fa09c20dfc1bf022116c60878209039613f2134c269048116be2d785b1054a0aa433f45b18d220a8c34345af8b7216bc15085b080bf062c02f807486230c44186823081bb03741a58231060a087a141c34705051fee13d82268f530d3c3d440c7867e031a3fcc33b018d1fde07f81d101f5111622284908feb0b241da47f382f2044233bc683049219da0fbc0fb03ee03f23f8c2fb01291fbe09280fa8843108423e47ed8136007a3f5c1ff03d51fa6097810c85070c1c141442b854a09ca142c28504a6087a0fac1cd01cd03a6139842b00b1039e0c781f503d5009607480e702460092280c71905d513ee28083b909f51df608a81030efa11523f3c2bf073e06341da429184ae11241188241047e0a4415d83050696087a3f2c27904dd1e660db87b2811f01941a7808f041600bc06a439183fe0e441f84427860e0c4c04a403f829e00fc21381428ec70a4c117412d825a06ec08744fd89fa1e623a9c4fd0ea50d8627e8762850713f414140dd89fa037210fc4fd06c107ae27e821e83d307a410981ea8fc7013401347e1889603c23efc123021d1f7614487368fb7071408747d985f6090a045c43b01151f5e0f281468fab)) (q (ReplayFast.packedGroup 6 0xd361eb834d07a91e1e149815d076620020d0c1df03411c863f3810c8787059c15181030e4209ba1d9c0fb046608bc1e1839306ea0b72099c19102aa04ca160c01301360b02162c22f058a20841ee835907650ed60ef8714807f09fc01f43ab841220aa1c0c2a30f450c5608b814b0df503861c080e0852b0d6c1af8294856f0c541da418383060adc1d5438391d60e0c410470d8f7a07143ed836b0e191e0e0e081bb03211dce15287830855110e21a81e508850b2e1b08232809b013403b82cb045d1c3617d83d68df7193436987028c570954315443d877216321f2c41310bd08ae22e84c107ca0e6a0e4c16b0ed61e1c385409f884611dc020822b0172203203dc07b03920b6c21e809e88031a241dc868084470ad41978222817b0cbc1808401092602f21c6c33d071a0fc2355c19b1131065e1ac835f05f904e61ee882106e6065c09c467783621c6443886ab0795081e0c481111006081a329c25103d50b161188821058a0d82315c241047e206403a42c18582006a2b6c2450fa1156e42c83d68a73049443845278012233c46e80090a27233c2a6450f91de06240c844f1877a1512182c305002600241de8524826704cc07d44498892004c00780090a1d11262248527000615b2224c00b000a144a186c3050ab200142f943058026002429442c789e210aa0f9c485091e12aa013c12f004d072e0f981ca80eb0d2c10f405b8dfe1dcc22487ff060a0cdc1a5881903d5011618688f2804f04341308737004e0b1c02d804500e90aee3b2876d04aa0d2c15d44658ed60aa423242e187220f3209fc1d5027d0aee117823105760b82213c42704d114d629a82470a7114d629a862a83171cd428a40c38df6089c127855a8107030c04140d7805600a406b4075831601d21f0c3b9077a188a16ec19706d21fd2111c30104460b7218ac3e103d50be617c824283b3076418a8722809b0b1c026406f857201ba09dc13b027e063c38c45ab8b56194c322420783e6081c0c844b5874a1dd41c2841509691926086810f01fa03ec1cec209073918d60a784af07c60512226c11d089a1b922a4c2a102d21c32067c0cf0121106e31a8115023a19221f9c3f30a8e1524123854e87e719dc126824f0ce103360ee834503be0784066841b07e522b60a5800d0f2d01b60b3816900d919fe456867e81a7034c06b48f185ca08ca221c463088602ca40ac3bd0cdd01be0c2806e8257090c40a834903d5024e0508092824f049c095819090330aec12fc25f045d103620681448087208c09b804307a7097401341d18432074419d439d873a0f4a170c39d05c118a61ce862886670e7419941cb873a072a073c39d01cd08361ce820c89fb0e7447844fb873a13f2158c39d05610d861ce881882ab0e740aa4157873a055a141c39d050507d61ce81f485230e7414840dd873a0372142c39d0509087e1ce836083d70e7410f4191873a07aa026c04d03210e761ce84fa92170a8c13744d985de1362484c2a10a09241e24785d0920b044c38e4903863e1b42383c7070eb90a5e14b805692030b0400e47eb854a227a3e4c00302961e7a284c287045d0e761dd83bd0a110db61ea839d06d91d3613e81670f911bd637a81428e231b8426d46e982ce1c4235bc16905421dc2171c0a305c6020a170c2e105ce087a355c1d70c9f063c09f462981fa03fc08f87ea841b0624088820d03d5189e13d86e881cf03f407380fe8313043c0c48110832b049c0b7810c80ef065403b40d38416025406942cd859a189c35b86b2859b0b3435d831f0c510b3618d83190c59071e08681c683330b340cc4131826203ea0fec18f03f9081612b87d08397072c102464d82d2040a30cc16f0e9906fe0bb81be897712ec0a1433b8102021419d80c48c2f185c18d831d0d55185e358831f0d51185630a86550c2e0c7c32646158c320c7418c86148c33193c30c47ab857e0e7c3d54199833201d217ac12501f901fe04d800500fd02a617a80a901210cce1998305068e087a3c9c27b04e1096612c879306d9194e0b3816b0ca521c60d880fc8e6b003c43843fd80261cd2070c3fd01c110a600784288fdb00143f6407380e6009a1dbc197076d23fe0c781ff02bd23f620b8854803f0b6400f4733822e1cca164c25d06e5064e164819291f704bc08744d78dc2135a47cc72306b6031221dc7ff04ba10ea02fc7ff04ba04bc02f47a1855e090a1d1c3a30f410eb61d6836c8f431b6422b82370f42040a375c6eb100d23de1ee812f06e523d6092810e91e70c141eb48f181fa03fc090815491df07040ba811087670dcc0cb83b291db003c07248eb87ba0f12474c1b30226042a473c35d0769239615088428d6f0c7435b48e3854a210a37cc6f901b5238635083770d25227e18d827280bf043402f80268f43044c3d047678026227a2e4c1670b910e8e1d18398804300841d68178882310443b348df8012104a05ac0c9016923761dd856491b709ec0a584cc91b30ef4319c3bb0c65235e1de88788c9f0c6c32747338e6603c246ac8c90cb9234e0f284cc895b11f424884ac8eef0bec309408d811a103a368c0c90da2103a1f5c1a307d510ee1ee882106e6065c3bb408d88760232468c3b90c95233e1de83b90aa9061e1dc88ce804b00940c348cf877a192a00fc013003d23361de84e187721a8a20dc41b09c1) (q (ReplayFast.packedGroup 6 0x9401cc64f0072206420788bd002a0ee413bc5bb01ca124437787eb04ed103e31d85b3002a039438b84ad054a0cd634b831786ea1a6213bc6a302ff0dd435040398c9e00e41de8867077600542e586550e2619ba01cc64f077a212c43380ab0072018c00a83bb0c261b440ef866e807302ac18f80630c2600542058475081e1094209846308a2032418f8317002e1e1413d827704da0cd402a816102fe01c4337810d0862077c42a8113088e02c443780388c9f245c4324641801e002c2f241278f06049c0874639801e18e2313c00f0c4d15462a787750aa118e613d86f30f2518be3ce88828c3f073c39145db80121d4a2e8c24104860ab4142459383ca224a2bec1df0db514462be8005001614422bec525000615aa2a0c5410a4a001c2ed4541802215022bbc2a50f89151e1828547000a179229dc577002a002429d45778c72001c2a340b5863e02d21d7c45908c62302137c0fd0c9e03fa11ec85d0eae1be20fec0fd03fa03fa113c49108fa09bc11e822686d305342288463075d0cf6075836883a307540e8405b8252016a0fdc33d03f506660cc887086030c0c180409f801e027a16ec2dd0e4115760f289028a9309ec062401d8236093c3c7801d111514f629e80030aed0aae155876e8a83001429d44f38296077c20644c986ea162a258c3750d0d12a6242848f046f0a842e884a5046d064e40281930f59120e1de855c88ff0f542bd4337866e0baa23cc0290b0d117e014857a8587052c161442b805215fa208c3d50afd102634c858702d209ec0a5877087d7052c3c986f10e0505ce0b98190858b098416243d7801a00442b540bf805602fa1eac27b0f090f4e0b38715033e10421d1c3bd0b250b0e13d82c2873f0ef4334438d88561a621c4c4c90405041e0b4810686e70a94137436d822a066a05ec2b5017908ae154816d04550da608081150a810b0e161800086b709ec24f406d84f60b64412401d86ca01b400e434b8f76003437042c385861b7a171c2d910e90b0e0d1809e8283053437440bf802a00342be40a385421c5c16984f28143073c0a0409791b21902041c2e90fa208cc12282750811018e3d881c50fb2025c1a8806280931f4417480a104660b0c133835b01460b8c04180bf00910cfe13c86dc85fb114c248879282f320340bc836909a50b3e40783e90db50b2609782c8857f004420942b786c20f1212ac2b707ad04e61fc82e90fce0e34475405b80b6095409c42b7848a21620a8c15107121cfa132c2cf0945066e20986e308b2066a12cc1a3101108b60a6801504f21e041f5422b89820e8a0a3c1690542051c1f383e9073609941394147854205a42a4822b028d087e13d8824812302443d48094831b02540898700825b0f541eb834d103a1ec40cb82fd043d04a61ee8765031a096409682f7025207341b087e6831b1db43b2834b04aa04344058373031a1eac1cf82bf056e0d84147822c839b1e0c0c8882b022106660d887d100460172050c0a105d208cc258808503f2012203ac075048104e61ee813906e608540e6834d07aa0db41fb405d85d20212021c1370ffe010c3c483d300ba0662069c62f077a187a049c2490e89018617d87d901a6018404942d1800a12a2112c14b001a204a062c0c504720b3c16984790449031623f848308ee117c11282d104e1012619f80490189126e24d86b50d8a0a8c35e46b585520a9435a4891841e0f62382c14b001a1e7a291c3bb0a451b960a6814b0b11199e18c831f0c4119061f086208c5b0a8438b461d85260fe230dc14b0e3916b645287050dc916ae26e822e8a8315042af81170a79025e17d8096861708bc119802509f60c2c1334443872a16ac0b685ac87230e940b4889883f70e441f881fb01fd078e0f186591122186a0f1c44303c6079434444438c3a078431640bb8176110a0f1c1e303be199a2cac91b0b2a052c320491b829e243c2bb49198766087a3ebc14d0e3911860a6840c850708cc1418230816b07943eb846101691b76248847d04e20b4436e46ed85de1bb248bc3bd122b0ee433e43b7801e004c2b7436986d20eda3dbc00f04fe1eda489c3bb0b0d22a600a88a892231b341dd8696921f05440a6857e921b0eec2d947b78f6e170a439c00f10e523ce00a80090a79231e08d83648a7f150c28d81670a7d135e00384d690ff069443f47b5823e04840c844fd823e048427e86f7835a0642229c14b08a6105c37b43eb918e0fac475455b85da156a0cdc19b02091b4e0a687b50da60512467c067009d225e13d889707d9135e0a584d689cf045437c430782960512180c30105fe139a17ec30705f91be60b386f89133053c25d488384fa02ec0058882847b091414c823c911b073c052442f885e015a417c007001a1442410c2531119073e0ea81ce90330c7434d831f0d150c7618d831d0d251f160b587c48e17099438544b384fa002c24f43af896622920e4c14d039103ce3e680f280ff1de420f807e870709e436e822705ae09141c140d385f61f6404980a106a2034a054c0a9012d0dbe1d7836e8f3701843cd416f82de1e0c2874811838a025a12bc81104ae01d61d98075047d0ece15e876e81e7047400380f280f70c0c03d42c7801220ba0ebc2a5058d04ee0eb813a868b0ecc07f4203868a080a406c2b3047d1fd600487608fcf0f741e281fb118d) (ReplayFast.packedGroup 6 0x4435185550c161de43a4809b083e0da442184e509d6138c3508299072e02b411f84e900fa0e2c12c82dc817b0ef416440bb8aaa16340a5874908a2136c094869e811b02342158427011b02344588031011a00bc04b8869017a1fcc0d980bf00c2032c18f83bb017611e205fc5fd0d36069415f8469034102f605e80bf01970eec2f440bf8022018418f83bb0c5a1a6205ec5fd0d36077c0d28225017d0236465802f0062025c45f84a50fe6134c40b81b302260ee424583bd0be2140c27f860b00220bbc15f849509020234065849f08a20da41f680bc894b00c401788bf012e0ee424583bd0be20ef400888e50d45122e1de869288ff232c458445f87761a2a229c6a309b2182a05dc14b0175113646f885e888f159422686cc888b109c215c68107761aea213c3bd109d109633a858708a6197220cc6950cea1a5c39a8586882321e4302440f835a0f32204c005101d0ffe44d836107fd073e0e281ce87e31d2c47587e707e10ffe11887a50e96226c329425f851a097a0e7c811012a073c106418980161772050c1c50f621f6c0c480a101210ade1ef82b687d705841da418d838a06343ed439986361bb211bc0e5090e124411b4297800601a414b43738f46129437e436d9102000c3874049805e01221b1c26906b70d6c1de864286b70eec13442fd8552206a15cc2e90e1109b615487a284d322f431d425b8ebe118c2e14227848a01d20bcc1c50fe105b61e883df04d1049e3de82fb038a109a058c3bd00a9016e1c186cc80ab219c02d8055116202c41dd81270252218408e802b0b321f341f640c98b2a0322093c3bb0056166425e81a88193001c3b4887a816309ac09388dc80ab219c02a805b84d6049c1dd8565000e0db432a40558776190c02a88b1077609ac04b812701620dd42b280630d9e184c02d87690aee218422885cb023a0fb405fc0290b3102c61dd80b1000e0eec3b483690d9902c613581270ac901561dd8643077609ac04b88b103be049c0d488f3097a159403185990c261da4231878510aa052402a80290b95015613a840b087e11d406486d1016209b405c88cf00a90086010817880bf096c01c8043918a1a2a01cc25702da02fc12d803905720bf41ad8363005600bc021843d05e60ee4424827b044e1a841ba805f0d450d8e12d80390772188a1adc91505710bf601c825b017e05b446482b98086188433a8695005600bc2c3865d0b6609ec113869706ea017c34c422782ce053c3db84bb06c61c720b6c03904b6025c05f816d122a0ae411342f387721a7a164c3b90be1089e015843c82db00ac33a863b0b0e09ec32e814b044e1a543ff87c70532118c204875d0b6216ca05fc257017e05b412d802511a102fe01c8097017e00ac0b6825b11a2096c164843d077212f431f42c984b6245215cc00f07a90ac61dc85ba817f00e404b802b04b618dc32b80bf08fd05b612d86470cea009401c825b0c4205b4015858682db096c31d82b10b6605b432e42b184f6096c31d865d113a052c1ff833484ef0ef4457425b877a22bc093c257077a06bc0d481270072096c101800f0776025c1e9802f0b9509760cf871484b700ac3194227822e225a101c3bb0b3106be1de88b083530eec1de86b0824f049c0cac3bd116d049e1de80250776190c01c809710c60eec0158127097a1662093c8630072009404b802b11521042074c6ff11f60f4416440238f7a1f6c0e280230fe10306009823c807303a401c88c5018103a61de80c180720186457868a80bf0dcc24783ae8073095c01c806100be203412280c1122a00a418d86390879030601c805f101a0914030867508f2206431c405f80c200e4074805f06b600a421e405f80c21a6432e803901d2017c012864708f203043c98491082e1e9c34d40c180c22062043c3a51131017e02f806109c200e403080e900be021c464802906360ee431f864b07d61632043c061007203a402f808700c200e4014831b077218fc17e858c810f065418d845f0c4e18e416b82d9048a096c47785e1047e0ac409381af0182021a02fc0610cba018434c803903521ffc14c805f0c8e05a43e5869a8353018431d80e900721a540b68647022e061644b847882db00a445040738e16227a02fc25d025e01cc02f40e980c202d648a867480c30ef40304071801e1fea030c06106ea00e4038802510c600a41dd86550d9e22c42cc82f30daa003c13d84170eee089a038c03910c600a41dd86430b3219bc13d814b0f8e118c42a4061807202d401483bb0d9a01c40308598816b1ab433181df0052163c30b871e80e3111c2154061801e053c47e84ac807300e4207806101d202d41ba8025002e0ee442486a30c9609dc007807081d301842078039016a009442483b90c961a8433081a902ce1c6c2f8407186361fac152816d01d2075c2458203091a130426f80570732106415c818500e102d6207891500c3103c01c86750b66018401286470d360c5c152816d0f961972030c0ab0d2e09e401286470f0a004c2f480610c0a19740b380b50d35103e1de840e86b7003c1ad440f881e00e405588630776111421285cb0caa22c40d88713002617f2222c3bb0b960eec22286cd04f21e14458801302ce1c6c2fe4447801e23b425644458156194413c88350026177c03086010c8a03240ef8615088910964008034881f)))) (q (q (ReplayFast.packedGroup 6 0x2cc32e408b860e013c00d80930115028604185fc81270ef415180ab0dfa024c38b408b835e006c1de808b06ee22ba045c0330d7e022c361409f813e1222049c32d07761ff41c085650a16141c1a0824b056a0c8a031c3bd11b9006e027801b00c614ec2a0882f000e146c29982e90a9a1c242a583990a5e04e40504063812e006c094804f00c6006c05f809281730dd434840938826118c40c88890a961a4c04984350d2205341ba80b8817f018c00d804f0826118c2898377017e03a635083b90d2d02fe0a680b3086a0de435140b98d1e221c34b40b3829a1dac23280b308b600643f040b3855205ac217876a8127036c2468413098a118c154816b04da164c3b582fd108a22941cd80590712060a031c8d50037006c003809300c6148a049c01b000e09c2031c01b009e018c04980b9016602fc30e80e8817f001c07982a3017e077c0a688570e4a118c13a848f0466227c174822481e7001c24140bf877a1582049c00709e1018e01680b280370c1c027801b012e024c209846310ae15f40728491017e018c44380c98d9a0dd436740bf8826118c42b857d077a1b041ba86be8127025c0728491073e018c40a401b8036025a03dc2a9108d006e02780db0806104c234846301ca11f424380bf04d603241de80f30afa077c42b811d0492024c163884709460cbc153829d05fe05fc0d282db0932127421c8493050201a41dd801b06421b4403d417f87d605fa08ec3790d5d03ce331824904da0de433640c98826118c1de854501e615f41ba8562817f02fc08e82e90e1208cc13a8287077a03242bf84c30cd5047608e88d882a3036c24680e5098e0aa40b586db0e7a0e6c0668058823b104c23483bd077604741da816102a205fe0d088e90dc505460d285fc823b0eec33740f38a8a215c2b040bf81e60de405f40f384e215f427840e9877a089205fc3bd0ac502ee1dd851881730ef411140b3877a0962058c56d04d9018e1518504809f013c134835b009f013c031840081231ec40e280908117078444240678776109c35d40638776018c02786ba80c7109c027c063025202fc031804f00ce022c058862b0d16017c34d853b0e1a18142ae838a81630ee40278063017e019c045862b016a1a4c44e86a100be14ec1ba83970d45022e03380bf00c602c404588a10d1502c60318067009e02c431582be81630ee4315867c80cf013c05f806301d2019c2a6862b0cea001c1f2808c80cf02fc031804f01d20ee41358555000e019c33e83e511c1019e01682bb017617c2027c0bf00c605fc058802d00be0c7434a854d009e19d41278007023a1d840798001083a0b5c0d180990b9a02142f4404f80be1534003811d0d161c442058421029210fc34b82930ec609144808067009e00ac05c80970cce079405940b1817e05fc031815104420bbc02f83b90d2a1a2c058824f0a990bbe03180bf02fe05441bc831d0d2a161c34c82ef01190c761dc817e82a30c7402f882f07721a5434585870a9a04740a583ed02a21034228869707d2123c1ba838c863b0de41dc86950cea1a641bb816b0d2e16b412b854c82ff02fc031869f063a163434d802d00be15541d886a3084205fa1d8c0070d260e5e471838b8056025a18ec69f07160de418e86a30cfa0bbc1bb86a08717052c006805f0e22155218ec69f06f21a8c0b583770d42095c2d68554825316ec1dc85b2817f2354031c3bb00c60ef42e5406380c606bc05f83bb06f20ef436740bf863a03a409483bb077a159422680be82530eec18e83bd02521ac218ec3bb063a00b41de86cb0b320bbc05f431d87760c741de82570d610c760b583bd0d9615941bb85ad0d990c1e1de884a85df09fc0b5808685bb01a4480417d876205f2166c27f114d09c61de8536824f1c34093415186d2118413e848f02a20f8c13842c38d46162c0f28704857f1aa402a8674853f0aac1ff4223802a088a12cc00d000e1452112c011000e14a2111c0070ab1078e3f2848f10bd032e2098368817f0ddc3664079801a00442b94021805e01e4010802900620d8c04b805f00fa02fc0f2845f00aa161c3e4854c817f197402a866880fb1b0c02a869a80430d8c01780790062025c010807d0052134c08980cb116202fc48940cb8cde166434d800d09e501f6014822300fa1994359859103c60b3446d407d80fa032c458422380fa22c40f280cb0d66164435282cd0296133413a83f88197244c0f2830708c6123c1dd869912121a2a03ec66f0b321a6c006814b106101e603c8031004200a41de807c817f00340a581e5081901e61dc8079004222fc018802900be0ef4330867d0b1a155415d814b0d3e1f3426d40798772232c010802f117e00c40148079017e025c40b83bd0d121a4c28184ff0b1a182c00682ef09021cf424a849f053e088a05fc097077a206434486930b1a1a8c006814b0542114c42d86f4817b1b3c22386ca816319d42c3842508fa01c2056c27b058d02361bb869681170ee431f86610b1a12f4349407d917a00541dc88cb0b1a0b0c3494063816209da030c09b01161de2010c02100fa0084458802f03d2023401080630062017c04b8329111a018402a869b0a9a199c30281e50fa901f606585fc80430d8c0468031005e0ca405e88ef1136018c06a805f111a07a404b8021077a232c18e88ef11360fdc02f88c50772) (q (ReplayFast.packedGroup 6 0x23612483790d3205a43db808c818b020c18280630776166416383d304f62134018804281070c141dc83bd0be215542c682d90492020a04fc2a3054a1a9a045c0f10675003e003864f08fe1c640d880cb0292022c04f884d001e00c402f400f83621c640a480070c9e040409c880106ea003c41e87ae813f0ee41de8849005e00c401486230086163418d809e811706c423f80cb10e21c64003864f02fa010c062884d011604dc38d81690f5e0dd4014842b10c2193c123811311fe0f1c1ed8367096e11ec03882030831022e0d880cb000e193c062884d10e2044c38c8149020204e4400800f011610443cc818f8d3621040c4c02f012d022e0d8880110e21c64045826f071e2022062c8710e320ee41de8427031204dc34f8247018a09ec13c858d02ba05fa0c4c3bd077206c408081390aaa200412485490b1905f60d8847f01960de40be88c30f5d05f60188848827721ac34a4139836221c438c88b50cee04ec19c409f8f2609ec04f412783ca0c7c26640f38632189a078c8f90e4d033e15083af003a1214247827b047609cc1698586803b241c1d7400980120072065c0fd01e603fa05fc02d00bd003e00780090a2902f60aa80fa811707540de80cf03a1020e476882680fb05a42e4404384ee010a003c12f08fe001c0658363000e020c045813906ea01f430e8049017e0eec34c80bd008502fe34d887d0b3101f630e87d107f2091413a807d10c20eec08b85870c3616ca03ec07d0d861aec3e185ca817b051c340408b86c6001c09c808b0c3a23341dc83bd0b1a0c5434f408b86ea001a024c89b10420aac0f54007824e11fc02a8139000e0d8c0a6804910c20ba43e883f906f2045c384824504ea12d41a5859680930d8c0038139029a0ef41dc87d107f20de434f86a3048a09d408b84b4800f11fc09c800706c6012402ac17f122101260a6805507f209d443081170fae01241dd868b0b6600bc04b866711a50126430869b0b960124208802f036e025c0ef86d280ab1f441fc824504ea109c1de83b900861f0c42480490c1600bc41c86eb07c1001e23f800706f200c415d836305721f44102824500aa022c19e80bd0e3a243202ac101077a144c0bf884908361f5a003c47f00be0aec1b1800702fa01f4045833d017e0154078840d08a2113c0f0848f0dae10543458587030718d42dc417f87720ef4350400785760d8c0be8055029a017c19e807d0056025c0f2840d0776001c28940558d7e015434b417d80be0aec1b183b9077a144c35084210d3d051625483ae825f0ba438c83f903620b82093c1010332049c097413f8366046c126855b0eb504be38c887100ba063c09f412785d21f4443883f903620dac0fd83c8823b1d5c3ae40f38292241205fc2590a7902d600182dc81670d5c15b40238046049a02ac0eb00a901760d8805c807309ac01c40218042006a049c9190481020e14782e70465006e00d826900360d6a027c1890af1006e00d8129060e006e00d8015012602d4049801b0022013c05982a3010602c2059c0930036004400680a100860a241fc80b1859217a2050c43d0b0d024e00d80150352024c00d8011009e0ef41dd86c305460282049c01b002a06a400d801101260a241de83bb07f217f2049c01b001a009e1de82028037006c09483070037006c1ba8092803702fc02780b30126009c00d80b1046a16bc07987a3025e23ec3f48245041205f41b840b18ce602c433a40f38f46091c346869501461a7205fc0b3009e006c05f83bd07761b0c1c08245048e23dc36540bf804e06a2059c3770127009c0278093017e02cc33a86970cba1a2c15181e28167024c0278027017e02cc20980e508a2118c079868f01eb0a8c38b82d30ff903ce19f88950cb502ce049804f004e02fc3398679054602ca05fc0b5005a104c22880bf0cbe162437288ad07da21dc2658161022607040dd81c6817f0f9446a40b1814619ea049c04f004e006c05f83bd082603942488093016219a444786be817f0eec1de8413017e22c442f86cc817f118c356866310ae00cc31240b18702242c122824704f223dc36340938d5a0da43314027812604a4049804f017e009c1ba8033008608d42d78372804f024c027802706f203ca013c0bf0126006c0278235006616bc019802701ca121c24884ab016102fe02780bf01260ddc079c0e5090e12442558042817f024c02780bf012e010c40c8888817f0de40278093017e0a24117824504da02aa05fc41308c6025c46a86e50ed60b0a058c68d0d1e1a440e4865a81270c1c027809301ca124424384aa81270c1c04983bd005a22ba049c093006609da049c0bf06ea013c05f8093077a032c05886c081970a1c1fc40bf877a104c2288463011603d41dd819d028a19ba049c09306ea013c04983bd017e142412287a3055221b205fc0970d8215f433440938826114423183bd011603d40d285d70bf2215c2f1408b921e1654335401b8116006c049802b105d024e045800700c5022e0458093025102ce32b814d10ee1cf430140ab919a1a62049c04f0116024c059837501561a6432e82cf0d3502ce0278093011602cc34b80cb0cb902ce15183b911961cf435088330c1502ae05188cc8127022c049837d06ee23841dc868a8127022c027809306f2010a049c5130126232c46683b901661a82049c6970d32) (ReplayFast.packedGroup 6 0x9d4398803d0b5613b2005c08d0015004e13f8390801711fc00980a100161d4c055401386f200060098001001e00761de83bb0bf9004e000800f01610006021800100ce007402f8013077a16fc0898101001e1e1c186802901b6115c0818443006e0dd4336403786ea01f2009c067001e00043c3801d00be151c009802908fe08f41584013846a19d401c865d0bb60c5a000c067006e000400e805f00da004c031875108fa12fc02d406d80fe018a02dc3bd0776016a01bc0670002007402f800f006e151c0368751097e11f423f864f047a0e0c01485b680db003c2a38543047a00a428d4037803a18ac000c0010013024c09e400180da007402f800f020201bc03380370f0e20042df815d00561fdc089878b042e00a40008097000a1ecc0d980a901ae1e6c17c4001803a017c00781010a8e104c06d800108b212dc20184770206002429f406f80da019c01b87870b7e044c0418097000a01ba04bc01d00be018a041c01d00be003c2a385130ea2104c06d847d09721164201800988fe0024327406d80da020c049c3bd10c1020e036801d00be018c0028751023612e43d981b301061ef417d82548107046c037c79911ad01b600e805f00ce01b401580370fb21ef40628299048a144c3a887170972199c0378843012d01be34a865d077e046c463823d0866038c480406d803a017c062851300da0ee434f83b9074e19f400e847f012608f42dd406d81b6100c072847d0d2a1a5c302811b0f1e1fb4113867480cf007402f8018803b010c00e806700d9007623f801d019201b432780c1060d0076064806f00da007408c847f0f0e0ef41dd8861060e1b340b3808301710326014801c80df0074036806f00c611fc00283bb0ea2104c23e83af00fe092439d83bd019101fe09a83bd0c9e1e1c12f83dd116a0fc40d181ad05ae0d8403f8133069a070c208406f80da018c00283bd00de2182036c40100da007423f80290026033a036c06d0c9e007407981198e6e208c09b82610fc503ce062802908fe033e11e8128818b0014289406d80da193a05cc2a3027501b600e806d01ca121c24884ab005204a2036c01d000a144c0368787077211fc0bf869f0056025c01485bb0106201c2488417023a0f0a036c65d0d2a01b43c38697010600a42d9408383e604e2036c7870d2e1a6c32e802b012e07a4194866703ca049c2778149051a07ec098872d06fd007600e867f003a02e403385830ce21a2434082d901e50076021808d01060464007801d05b201b4067821f0b15007608c800f01720314041813f04f6197400e87ae827f15ec3a9858a8107046404182d9043e0282041c083023104ee1e187570ee1020e2c3827b0032020c09d41198c9e02e609f8119011a1a3c32d858500161d4c05c413f811a04640a28163001e04fc32c87530961058e0468684828b058c0b28145001608dc1ba88cc828b02340a2857a82cb058c08c817e82c70234340811902c6002c11b833482c715ec2c18589028b05142644119811a006400b8119077216340b1847f0d26010613e804082c7002c2c64119811a197434085870d160464005862f0b6600bc31040398d0200e42a6413f8a22002c02f8582819b0334455413d85e61a5209cc463096e1d543ae406f823603943d98487097204fa020c14f10ba0394317800104b61e7c25f842302ca12bc1c28041085a07c403781e7088210c208cc2a30e99030e072847d01861dec41f86b88007000c294800300161452083c1fd03f2031a082c473064d031e3fc80c70465027e28682390476126c123875b0a3a027c2ab40c58c8215ac0098580811b0064046847f077a003c0628257020d031602f837907760ef43d7874107a61ddc3d085ca811b11fc1dd83bd020a02341dd83bd018a0416082800b0b31041600785fc818b0eec1de8599020a0f4c1dd83bd001e1b0c2e585fd018a0dd420586cd080e220c0c44105877a003c0828107011b0de40464105877a003c0828107876e17cc005858e820b00641de83bb00ce03940d4847d0b32023404186c30d96091c03840f1826e064c4114083826e208c1ee81f706de0cac0af40198032144c031801988fe00640078511047a003c05080e50826124425f8463075e020c1dc88cd109217c41bc83750d261a84259802f07c1020e34d869906f20dd402181830d2d006600c8083001e0ef400183bb0cde0ef411e884d0062024a041c083035d000e00280030add020e1dd800f010603c4046c3bb077a023436740f1800a000c2b940c58d761b3c0a286c281070de41dd83bd0b32000c20984590002108c07284bf09220e541dd83bd0d761b0c2cc85070bfa0dd404186cc803300640d44083829e0db412d819f03ba076c0b187430105024e315804911360b94065809304660dec26e81fb05661d1c1e2840f03a60f3c06240cb851e23c2062c3a102f605ca041c083036a0464082408384fa1284020829b07520e1c1fd82110279006600c803f80c6144a00cc083001e0c14062844508fe0284065804306f20ddc00c83b902fe0b8c2f840198f5e1a5c0b4814f0f6e00fc00c86fa819709ec00783050f09031618283bd0776019c23f859907a621341ea804306f21e843d787410eed02b614a8336811b104c22c816904ba041a036c5e10af601b432d4083801e11fc04180c50b0e153404680ad0d15))) (q (ReplayFast.packedGroup 6 0x7b4205847501ca11f424b8077024a01ec3bf8229048a090411f82ed05320b5402c805707720cb41a180af040200ec0c081e708de11b42388467064a1b9c0a940818222058403b8125006e044c023802500f2021405a8080810b11fc0128037008e01dc0928113077a04440b080790ac2053c040c08100fe0212045c47f016a053c2b082d90a55021625c8085074602ec127883b114d021618285170aea15c43e9859a810311fc01b8025060a04440b083b5008e00b401580d30f0a09e41de863080f71a543fa854c80f311fc182879680ef11fc01b8025060a104c231810b02c21e52034c0e5090e056423f80e5090e08d4136807b07e605442af404791ea1ca401b8025060a011c01c85bf0426085c0898009007e093c20984b710b20732023c02509a2005c013803f06ee02d414b804305461112022c64f06c600043948029008e1fcc287847f0222058410d88f5004a00dc0228009004e00fc12787b700a901160ad83ef06ee103c05680450726239c2804047808e06b430c8782808f1ca4023812501f21e440ba815709a6064a023c0ff0e52011c4778156808f071402381ff004a01a4222816d078d01a6034810901f901a60178037008e07fc1098729004a0c140e383c7079a0f7c175835506ba035403b8299103e00fa023c0290c32057a020c1c10071003e00785ea806f1d6423f8047006e084c0d38069008213ec38c814900f21ec401181cf06ee058422282ed013e050a03cc8ef006d01a629c804700f200ac0178017004e002401f871906ee01a412781490852010a03cc047034e00dc10981b100f1013e2b0818b0abd011e02387b1038a1f7c293816101521c62023c02501021114042804f0142011a027c21d009d02160408445017e1c640d887290195020623f8539046a1c640d887290e720524066802b01a20b5c1e581d90109011e38c81b10102011c06640799002022a000c363000203041b18001077201e206bc2ed0319029e09780d6811b1924090811f1052029c10380e680fb023403e80d881c7061c45c409585da0252058c0b10041035e3de87db086e05e2058c64900ea044c05840d18a4e034429a87be81a320c407283f3104d006e0bb801a816b043c089811102c20a5c26780b4809f008410c815f009d033e010835903de0c2a066c1fd0e4d032e023872680371fcc00d87b502e2064203bc065005201da064c16b01ca0aa406d86db098e03341cd40118052172c008800b0cdd029e0e581f4807b044c00b8445001200fc01e8026809f048440180f88083013c02040a1814e1c8a013c027014101f610a807c81670d7c059400b87a6002a063c24900d20b02062c265045103060ca864a817b1b64202855b047102e63248020814f029c18482408163091416840ab81ee043c1ce810c81530524051c41308c6050c23f4097837e00e2049c3bd0a210176012805d0fa20c4c30f408d86a20d3c1214087855a0b2a041c4fb004101fe22480e480fb084c105820c80f30eec323406f80162352036c0250041019e00d80750f0e04bc00980cb07660ddc1298213105207ac063806d00ce00d2036c12b06660a0a033c0d1016d018e0fb8331032100de0d38157006e03ea02dc52100b6147202fc2670461016e124824d0b79013e0df804f006e07da027c74f037e06440dc81bf0f6a043a020c817003500f612680b480731ca427e80bc806f1ed40ab81aa8033200c37b40138e52055c07d80ff035a1ed2003c5fd000e1ac2005c0370026002c1bb80e9029a0de405580151079002e00c803700260054005805f007a017c289811500860ee444b80290b19006601b8013002a002c00c85b300721a2c1bc83770d2e1f5c0a0811510c210ec2a64039801600dc00980190b66059c34d8235007204543eb872f0d2e0f9c1f481d7062d006634d801500320de415783770d3208fc34b8169048a1edc45d838b0b0d006611a868b007204540c240138c9e002c00982910032001c01b80010a8200f600b84e70a250066005829f0027002c12b8041006d002e200800b006e004c01e80150052005c37c80db022e006201ec037001600f400a8043002e059c15180f50e2a1c5c1f4869a807b00a4009c0370026002a00cc13d06f208ac055401790922132009c017014222b40b48012802f010c050827b02961adc23580ab027a08b41ee80e9075a1354195400b8c9e100400c800106c600f41bc804f002e0ddc00580e8807b0064000836300860a8c0f9845908c6016a00cc03d0251002e0038001029a1f5c42e80ef0022002c03180190fba14b2031c3b9058a0892005c14d0fae1c1c08b80110015016e1b9872b01da1d7201ec0370c9e1004018803c809f013c055851302d21df40a6837702fd013e34c854d022a193422a83770896228a020c51309ae028201ec007009e00f40208043014602aa020c68b0d32051c34d403d808200f2027c02907ad0106003804307720dd42f886a1002205343e780410052028201ec3750d2e053400385e90022063a01bc00106c5006603c804e80270de4055400b8bfe17aa000c001005a002a007c6950d06153c1fe8606801700041bb803700020de400c80f10016003c04685e10bda15ac2f580130bdd00de0008379003203c4007800b011a17842f6856b0bca17bc2f5814f0df6041c0b483a50226021c07d81f70ea6) (q (ReplayFast.packedGroup 5 0x17ec05885628047005c2fc85610162183a00ec02105ea029c39c80170bee157c058853080330084025822f003a0b7c39c872905ea055413380210e7203f400b8729003200ac01480130122065c4488110803b012c1194019886e0c3c1184013803a23bc01080290c32018c084806d038a0cc401780310032004c07f8629009a02cc1e682e50092033c06a81eb057a019200ec01d0082008200ec01d00ce00740108649006e01f408f805d020e008c01a803303820f4400c88b2806f00740538020804b008427d80250c7a168405885a8806701d412885d1010e090a011c021011a00cc05b8105068e0d241214005804219240898075048a13ec00285e70d1a1a3c3a8878c800b11fc0b5802109f60a9400285e90bd617b403985d4800b11fc152816b004219240898075048a02c4002840901ca036c20e89010dfa1b6c248848d01be0274035832d0ee6016427c820106860d4a00ec0210082007405c401f88fe171404786c8803b008409281230079005e0978020801f0d8c000864f008a007c0118037004a111400b8247049207140418567001d005e00b8037004a0c14222803b036606ec0e281c10106029401c826300fe030c3d184a308fa0a7415382ed04520cbc1808047007e0144027801c80a313dc27a82f0809f0b040288060808f18142f4854d018e161a01dc7c1077a12040e285ce8047007c1b180010c9e00dc0128023060a00fc041800907aa0b34021837700a9008e0208026803f011432783630002007c0118077024a011c01d8037004a1114027805b077a1f042ce404f80b617142cf85c710a621cc2e0802d0ad100ee2228125022600dc01283050076013c124841d0946026404a404f88fe0224182854d0ac2157c06482470ac621cc04b85148077111401b8025060a00ec06d83bd07e602f42a7403b806e00941828249077a1f0406d85eb0db2100c06b875a803f0d8c000864f008a01dc0928113008e00dc01283050076111400f80e500d211f4027805304920312029c44501ea0ef42a583790aa5013e2228037004a0c14072847d00d2030c029804f0ac620b401c405381ca11f420984b70492207c20e890104520a9c1818053065e028c07083650c1a026c2fb401f888a016c00f83bd0b3e147c16885a680770d8c000864f008a01dc09280370226009401d801f077a0c142e2859f0a3e1f4c2d3401f8a3616742d985b5003e169201dc001022205841b1864f008a01dc09280370226011c0128305010201e407280db08fa100c01d808b00ae0b6434a86050ece153202bc5ed0ad614942f5802d0f1e179a01dc47f0c9e0d8c0008037004a0c1408881610e2a) (ReplayFast.packedGroup 4 0x1e0024002847f0006000401483bb060e00440058015000d002623f800100060014007801308fa0eec013814b001a21fc355819b0016001c3998113060e00244028031048a01c40214013804e000400680e4801f0ef4002c06f0007038c01080eb0003003c000802100061fbc009803101f600b43dc80050079004e00b80050042004c00187ef0f7203fc1ba812d068a0c441e0828b00bd005e1bd8021000603ec3f784a70042000c07d80ff035a1ed40bb81bf000a004c1fa83d90742065c41b80dc800b008400180ff035a1ca4009811102de006c03380fb0f6a083c03a83d907560bdc1e08233050a0dea001c00300da004c2688017000a052404980a28007005c03680050292004c00184d10145001601080ab0042012c11782450e72004c3948155029200b401580190222029c0bb801d000a0ef400b85530c1202c42f7400588fe004c088816102861174202846300420bd4053801701fa044c39c8787005200143ba80230e92007c2d14023877a154200fc47f0ba617d42ec85770bd9001601082f5014e005c39c87870052009442883bd0009007623f8013022205840a1845d080a008417a80a701fa044c39c87870052008c0178775003a007a017c0170c22)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14138 : (runProg 6 (evenMask 217) (s14138,get4 s14138 0) p14138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h69 h85 h89 h105 h114 h115 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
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
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have good : Claims4 f s14138 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u32 Z1575 32),(R u112 (R u96 Z3306 96) 112),(R Z7325 u105 105)⟩,⟨(R (R Z506 u66 66) u73 73),Z1948,Z3644,(R (R Z7698 u89 89) u105 105)⟩,⟨Z936,(R u48 Z2253 48),(R (R Z6530 u89 89) u125 125),Z936⟩,⟨(R u32 Z1215 32),Z2750,(R Z6982 u89 89),(R u32 Z1215 32)⟩⟩,⟨⟨Z186,Z1712,Z3359,(R (R Z7437 u89 89) u105 105)⟩,⟨Z593,Z1989,Z3733,(R (R Z7726 u89 89) u125 125)⟩,⟨Z1017,Z2316,Z6742,Z1017⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z2838 u115 115),Z7047,(R (R Z1275 u9 9) u17 17)⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1815 u67 67) u97 97) u115 115),Z3446,(R Z7547 u105 105)⟩,⟨Z716,(R u112 Z2065 112),Z3820,(R Z7799 u105 105)⟩,⟨Z1041,(R u48 Z2402 48),(R Z6811 u105 105),Z1041⟩,⟨(R u123 Z1404 123),(R u122 Z2988 122),(R Z7145 u105 105),(R u123 Z1404 123)⟩⟩,⟨⟨(R u69 Z341 69),Z1860,Z3522,(R (R (R Z7642 u85 85) u89 89) u125 125)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2177,Z3886,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1148,(R u112 Z2487 112),(R Z6864 u105 105),Z1148⟩,⟨Z1484,(R u122 Z3092 122),(R (R Z7227 u85 85) u89 89),Z1484⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1603 96),Z3320,(R Z7349 u89 89)⟩,⟨Z512,Z1957,Z3661,(R (R Z7704 u89 89) u125 125)⟩,⟨Z967,(R u112 Z2275 112),(R (R Z6650 u105 105) u125 125),Z967⟩,⟨(R u96 Z1232 96),(R (R Z2759 u50 50) u53 53),(R Z6987 u89 89),(R u96 Z1232 96)⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1736 u33 33) u50 50),Z3380,(R Z7454 u105 105)⟩,⟨Z617,Z1996,Z3759,(R Z7741 u105 105)⟩,⟨Z1022,(R (R Z2346 u105 105) u125 125),(R Z6757 u105 105),Z1022⟩,⟨(R u122 Z1348 122),Z2865,Z7062,(R u122 Z1348 122)⟩⟩,⟨⟨(R u69 Z282 69),Z1822,Z3467,(R Z7582 u89 89)⟩,⟨Z735,(R u112 Z2073 112),Z3829,(R Z7819 u105 105)⟩,⟨Z1095,(R u112 Z2429 112),(R Z6830 u89 89),Z1095⟩,⟨(R u32 Z1425 32),(R u122 (R Z2995 u121 121) 122),(R Z7154 u105 105),(R u32 Z1425 32)⟩⟩,⟨⟨Z354,Z1870,Z3560,(R (R Z7660 u85 85) u105 105)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u122 Z2182 122),Z5047,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1161,Z2673,(R Z6894 u105 105),Z1161⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R u57 Z3124 57),(R (R Z7241 u89 89) u105 105),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1642 32),Z3325,(R Z7379 u105 105)⟩,⟨(R (R Z559 u67 67) u73 73),Z1968,Z3670,(R Z7708 u89 89)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2285 112),(R Z6720 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1241 96),Z2780,(R Z7002 u105 105),(R u96 Z1241 96)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R (R Z1762 u66 66) u97 97) u114 114),Z3393,(R Z7469 u105 105)⟩,⟨(R (R Z639 u5 5) u9 9),Z2021,Z3764,(R (R Z7753 u105 105) u125 125)⟩,⟨Z1027,(R u48 Z2364 48),Z6773,Z1027⟩,⟨(R u122 Z1353 122),Z2879,(R Z7120 u89 89),(R u122 Z1353 122)⟩⟩,⟨⟨Z309,Z1845,Z3495,(R Z7613 u105 105)⟩,⟨Z766,(R u57 Z2089 57),Z3854,Z766⟩,⟨Z1114,(R u112 Z2436 112),(R Z6834 u89 89),Z1114⟩,⟨(R u96 Z1450 96),(R u123 Z3035 123),Z7182,(R u96 Z1450 96)⟩⟩,⟨⟨Z379,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3613,(R Z7688 u89 89)⟩,⟨(R (R Z906 u17 17) u50 50),(R Z2212 u59 59),Z5743,(R (R Z906 u17 17) u50 50)⟩,⟨Z1181,(R (R Z2677 u114 114) u115 115),Z6912,Z1181⟩,⟨(R u32 Z1535 32),(R Z3208 u125 125),(R (R Z7247 u89 89) u125 125),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨Z160,(R u96 Z1648 96),Z3335,(R Z7422 u125 125)⟩,⟨Z565,Z1977,Z3707,(R (R Z7714 u89 89) u105 105)⟩,⟨Z997,Z2312,(R Z6730 u125 125),Z997⟩,⟨(R u96 Z1247 96),(R (R Z2810 u51 51) u53 53),(R (R Z7021 u105 105) u125 125),(R u96 Z1247 96)⟩⟩,⟨⟨Z261,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3417,(R Z7512 u89 89)⟩,⟨Z671,(R u48 Z2050 48),Z3800,(R Z7776 u105 105)⟩,⟨Z1036,(R u112 Z2386 112),Z6787,Z1036⟩,⟨Z1394,(R u57 (R u49 Z2910 49) 57),(R Z7124 u89 89),Z1394⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1850,Z3505,(R (R Z7634 u85 85) u89 89)⟩,⟨Z775,Z2145,Z3874,Z775⟩,⟨Z1138,(R u112 Z2474 112),(R Z6841 u105 105),Z1138⟩,⟨(R u96 Z1458 96),(R u123 (R (R Z3051 u115 115) u121 121) 123),Z7197,(R u96 Z1458 96)⟩⟩,⟨⟨Z459,Z1930,Z3635,(R Z7692 u89 89)⟩,⟨(R (R Z931 u81 81) u114 114),Z2233,(R Z6307 u89 89),(R (R Z931 u81 81) u114 114)⟩,⟨Z1193,(R u117 (R u113 Z2719 113) 117),(R Z6958 u125 125),Z1193⟩,⟨(R u96 Z1557 96),(R u48 (R u32 Z3274 32) 48),(R Z7273 u105 105),(R u96 Z1557 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u32 Z1582 32),(R u112 (R u96 Z3310 96) 112),(R Z7343 u89 89)⟩,⟨(R (R Z507 u66 66) u73 73),Z1950,Z3645,(R Z7699 u89 89)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2255 48),(R (R Z6531 u89 89) u125 125),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1216 32),(R (R Z2755 u50 50) u53 53),(R Z6983 u89 89),(R u32 Z1216 32)⟩⟩,⟨⟨Z187,Z1723,Z3372,(R (R Z7443 u89 89) u125 125)⟩,⟨Z595,Z1990,Z3739,(R (R Z7729 u89 89) u125 125)⟩,⟨Z1018,Z2318,(R Z6747 u125 125),Z1018⟩,⟨Z1307,Z2840,Z7048,Z1307⟩⟩,⟨⟨(R u69 Z276 69),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3447,(R (R Z7551 u105 105) u125 125)⟩,⟨Z719,(R u112 Z2067 112),Z3823,(R (R Z7802 u105 105) u125 125)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u48 Z2405 48),(R (R Z6818 u85 85) u89 89),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u123 Z1405 123),(R u122 Z2991 122),Z7146,(R u123 Z1405 123)⟩⟩,⟨⟨Z346,Z1867,Z3524,(R (R Z7645 u85 85) u105 105)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u122 Z2178 122),Z4932,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1149,Z2647,(R Z6865 u105 105),Z1149⟩,⟨Z1485,Z3115,(R (R Z7231 u85 85) u105 105),Z1485⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u96 Z1604 96),Z3321,(R (R Z7352 u89 89) u125 125)⟩,⟨(R (R Z533 u3 3) u9 9),Z1962,Z3663,(R (R Z7705 u89 89) u105 105)⟩,⟨(R (R Z984 u81 81) u115 115),(R u112 Z2279 112),(R (R Z6651 u105 105) u125 125),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1235 96),(R u117 Z2762 117),(R Z6988 u89 89),(R u96 Z1235 96)⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1737 u33 33) u50 50),Z3384,Z7455⟩,⟨Z618,Z2010,Z3760,(R Z7747 u125 125)⟩,⟨Z1023,(R (R Z2347 u105 105) u125 125),Z6759,Z1023⟩,⟨Z1350,Z2866,(R Z7100 u105 105),Z1350⟩⟩,⟨⟨(R u69 Z283 69),Z1827,Z3488,(R (R Z7587 u89 89) u125 125)⟩,⟨Z737,(R u112 Z2074 112),Z3830,(R (R Z7822 u105 105) u125 125)⟩,⟨Z1101,(R u112 Z2432 112),(R Z6831 u89 89),Z1101⟩,⟨(R u96 Z1440 96),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R (R Z7157 u105 105) u125 125),(R u96 Z1440 96)⟩⟩,⟨⟨Z360,Z1871,Z3591,(R (R Z7668 u85 85) u105 105)⟩,⟨Z883,(R Z2184 u105 105),Z5050,Z883⟩,⟨Z1164,Z2674,(R Z6906 u89 89),Z1164⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z3158,(R Z7242 u89 89),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1643 96),Z3326,(R (R Z7382 u105 105) u125 125)⟩,⟨(R (R Z560 u67 67) u73 73),Z1969,Z3675,(R (R Z7711 u89 89) u125 125)⟩,⟨Z989,(R u112 Z2286 112),Z6721,Z989⟩,⟨(R u96 Z1242 96),(R Z2786 u114 114),(R Z7016 u105 105),(R u96 Z1242 96)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3394,(R (R Z7473 u105 105) u125 125)⟩,⟨(R (R Z643 u5 5) u9 9),Z2022,Z3794,(R Z7769 u105 105)⟩,⟨Z1028,(R u112 Z2375 112),(R Z6782 u89 89),Z1028⟩,⟨Z1360,Z2890,(R (R Z7121 u89 89) u105 105),Z1360⟩⟩,⟨⟨Z310,Z1846,Z3496,(R Z7614 u105 105)⟩,⟨Z772,(R u57 Z2095 57),Z3861,Z772⟩,⟨Z1121,(R u48 Z2471 48),(R Z6835 u89 89),Z1121⟩,⟨(R u96 Z1452 96),(R u123 Z3044 123),Z7183,(R u96 Z1452 96)⟩⟩,⟨⟨Z380,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3615,(R Z7689 u89 89)⟩,⟨(R (R Z907 u17 17) u50 50),(R u123 Z2223 123),Z5745,(R (R Z907 u17 17) u50 50)⟩,⟨Z1184,(R (R Z2678 u114 114) u115 115),(R Z6916 u125 125),Z1184⟩,⟨(R u96 Z1546 96),(R Z3234 u59 59),(R Z7250 u105 105),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R u96 Z1649 96),Z3339,(R Z7425 u85 85)⟩,⟨Z567,Z1978,Z3708,(R (R (R Z7717 u89 89) u105 105) u125 125)⟩,⟨Z999,Z2313,(R Z6737 u89 89),Z999⟩,⟨(R u57 Z1258 57),(R (R Z2813 u51 51) u53 53),Z7022,(R u57 Z1258 57)⟩⟩,⟨⟨Z263,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3427,(R (R Z7515 u89 89) u105 105)⟩,⟨Z676,(R u112 Z2058 112),Z3810,(R (R Z7781 u105 105) u125 125)⟩,⟨Z1038,(R u112 Z2387 112),(R Z6795 u89 89),Z1038⟩,⟨(R u123 Z1395 123),(R u57 (R u49 Z2911 49) 57),(R (R Z7127 u89 89) u125 125),(R u123 Z1395 123)⟩⟩,⟨⟨(R u69 Z329 69),Z1853,Z3517,(R (R Z7635 u85 85) u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2159 u58 58),Z3875,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1139,(R u112 Z2477 112),(R Z6849 u105 105),Z1139⟩,⟨Z1471,Z3052,(R Z7204 u89 89),Z1471⟩⟩,⟨⟨Z475,Z1931,Z3639,(R Z7693 u89 89)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u123 Z2235 123),(R (R Z6506 u89 89) u105 105),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1194,(R (R u117 (R Z2731 u85 85) 117) u125 125),(R (R Z6971 u85 85) u89 89),Z1194⟩,⟨(R u96 Z1558 96),(R u48 (R u32 Z3280 32) 48),(R Z7274 u105 105),(R u96 Z1558 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u96 Z1599 96),Z3317,(R (R Z7346 u89 89) u105 105)⟩,⟨(R (R Z509 u66 66) u73 73),Z1955,Z3649,(R Z7700 u89 89)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2269 112),(R (R Z6532 u89 89) u125 125),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1221 32),(R (R Z2757 u50 50) u53 53),(R Z6984 u89 89),(R u32 Z1221 32)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z1733 u33 33) u50 50),Z3375,(R Z7446 u105 105)⟩,⟨Z612,Z1993,Z3756,(R Z7734 u105 105)⟩,⟨Z1019,Z2319,(R Z6753 u89 89),Z1019⟩,⟨Z1315,Z2841,(R Z7057 u89 89),Z1315⟩⟩,⟨⟨(R u69 Z277 69),Z1818,Z3449,(R (R Z7571 u85 85) u105 105)⟩,⟨Z721,(R u112 Z2070 112),Z3824,Z7804⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u48 Z2411 48),(R (R Z6822 u85 85) u105 105),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u123 Z1406 123),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7152 u105 105),(R u123 Z1406 123)⟩⟩,⟨⟨(R Z351 u67 67),Z1868,Z3525,(R (R Z7653 u85 85) u105 105)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u122 Z2179 122),Z5007,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1159,(R (R Z2651 u50 50) u51 51),(R (R Z6868 u105 105) u125 125),Z1159⟩,⟨Z1486,(R u57 Z3117 57),(R Z7238 u89 89),Z1486⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1606 96),Z3322,(R Z7377 u105 105)⟩,⟨(R (R Z538 u3 3) u9 9),Z1963,Z3665,(R Z7706 u89 89)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2280 112),(R (R Z6652 u105 105) u125 125),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1236 96),(R u117 Z2768 117),(R (R Z6991 u89 89) u125 125),(R u96 Z1236 96)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1759 u97 97) u114 114),Z3385,(R Z7460 u125 125)⟩,⟨Z621,Z2014,Z3761,(R Z7749 u105 105)⟩,⟨Z1024,(R u48 Z2350 48),(R Z6763 u125 125),Z1024⟩,⟨(R u122 Z1351 122),Z2867,(R (R Z7111 u85 85) u105 105),(R u122 Z1351 122)⟩⟩,⟨⟨Z289,Z1828,Z3489,(R Z7605 u105 105)⟩,⟨Z747,(R u112 Z2076 112),Z3831,(R (R Z7826 u105 105) u125 125)⟩,⟨Z1102,(R u112 Z2433 112),(R (R Z6832 u89 89) u105 105),Z1102⟩,⟨(R u96 Z1444 96),(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7159,(R u96 Z1444 96)⟩⟩,⟨⟨Z377,Z1873,Z3594,(R (R Z7669 u85 85) u105 105)⟩,⟨Z895,Z2189,Z5111,Z895⟩,⟨Z1167,(R (R Z2675 u114 114) u115 115),Z6907,Z1167⟩,⟨(R u32 Z1521 32),(R Z3181 u58 58),(R Z7243 u89 89),(R u32 Z1521 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1644 96),Z3327,Z7415⟩,⟨(R (R Z562 u67 67) u73 73),Z1972,Z3703,(R (R Z7712 u89 89) u105 105)⟩,⟨Z992,(R u112 Z2287 112),(R Z6724 u105 105),Z992⟩,⟨(R u96 Z1244 96),Z2787,(R Z7017 u105 105),(R u96 Z1244 96)⟩⟩,⟨⟨(R (R u69 Z244 69) u85 85),Z1765,Z3395,(R Z7490 u89 89)⟩,⟨(R (R Z644 u5 5) u9 9),(R u48 Z2041 48),Z3795,Z7770⟩,⟨Z1030,(R u112 Z2376 112),Z6784,Z1030⟩,⟨Z1362,Z2891,(R Z7122 u89 89),Z1362⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z1847,Z3498,(R (R Z7617 u105 105) u125 125)⟩,⟨Z773,(R (R Z2105 u9 9) u33 33),Z3866,Z773⟩,⟨Z1133,(R u112 Z2472 112),(R (R Z6838 u89 89) u125 125),Z1133⟩,⟨(R u96 Z1456 96),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z7191 u89 89),(R u96 Z1456 96)⟩⟩,⟨⟨Z403,Z1924,Z3617,(R (R Z7690 u89 89) u105 105)⟩,⟨(R (R Z908 u17 17) u50 50),Z2224,(R Z6265 u105 105),(R (R Z908 u17 17) u50 50)⟩,⟨Z1191,(R u117 (R u113 Z2708 113) 117),Z6927,Z1191⟩,⟨(R u96 Z1547 96),(R u123 Z3255 123),Z7267,(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u96 Z1652 96),Z3351,(R Z7435 u89 89)⟩,⟨Z580,Z1984,Z3712,(R Z7719 u89 89)⟩,⟨Z1005,Z2314,Z6738,Z1005⟩,⟨(R u57 Z1261 57),(R u117 Z2815 117),(R Z7042 u89 89),(R u57 Z1261 57)⟩⟩,⟨⟨Z265,(R (R Z1812 u97 97) u115 115),Z3433,(R Z7516 u89 89)⟩,⟨Z697,(R u112 Z2061 112),Z3813,Z7783⟩,⟨Z1039,(R u112 Z2388 112),(R Z6799 u105 105),Z1039⟩,⟨(R u123 Z1396 123),(R u57 (R u49 Z2913 49) 57),Z7131,(R u123 Z1396 123)⟩⟩,⟨⟨(R u69 Z330 69),Z1854,Z3519,(R (R (R Z7636 u85 85) u89 89) u105 105)⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z2162 u58 58),Z3881,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1140,(R u112 Z2478 112),(R Z6856 u105 105),Z1140⟩,⟨Z1477,(R u123 (R u122 Z3080 122) 123),(R Z7214 u125 125),Z1477⟩⟩,⟨⟨(R Z480 u9 9),Z1934,Z3641,(R (R Z7696 u89 89) u125 125)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z2237 u105 105),(R (R Z6508 u89 89) u105 105),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1198 u85 85),Z2734,(R Z6972 u85 85),(R Z1198 u85 85)⟩,⟨(R u96 Z1559 96),(R u48 (R u32 Z3284 32) 48),(R (R Z7277 u105 105) u125 125),(R u96 Z1559 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u96 Z1600 96),Z3319,(R Z7347 u89 89)⟩,⟨(R (R Z510 u66 66) u73 73),Z1956,Z3651,(R Z7701 u89 89)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2273 112),(R (R Z6649 u105 105) u125 125),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1229 96),(R Z2758 u53 53),(R (R Z6985 u89 89) u105 105),(R u96 Z1229 96)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1735 u33 33) u50 50),Z3378,Z7453⟩,⟨Z616,Z1995,Z3758,Z7737⟩,⟨Z1021,(R (R Z2342 u105 105) u125 125),Z6754,Z1021⟩,⟨Z1347,Z2864,(R Z7061 u105 105),Z1347⟩⟩,⟨⟨(R u69 Z281 69),Z1821,Z3452,(R (R Z7581 u89 89) u105 105)⟩,⟨Z723,(R u112 Z2071 112),Z3825,(R Z7818 u105 105)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u112 Z2428 112),(R Z6829 u89 89),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1407 u89 89),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7153 u105 105),(R Z1407 u89 89)⟩⟩,⟨⟨Z353,Z1869,Z3531,(R (R Z7659 u85 85) u125 125)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2180,Z5015,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1160,(R (R Z2652 u50 50) u51 51),(R Z6873 u125 125),Z1160⟩,⟨Z1489,(R u57 Z3118 57),(R Z7240 u89 89),Z1489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 Z1607 96),Z3323,(R Z7378 u105 105)⟩,⟨Z557,Z1967,Z3668,(R Z7707 u89 89)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2281 112),Z6714,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1238 96),(R u117 Z2769 117),(R Z6994 u105 105),(R u96 Z1238 96)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3388,(R Z7461 u105 105)⟩,⟨Z634,Z2016,Z3763,(R Z7750 u105 105)⟩,⟨Z1025,(R u48 Z2359 48),(R Z6768 u89 89),Z1025⟩,⟨(R u122 Z1352 122),Z2873,(R Z7119 u89 89),(R u122 Z1352 122)⟩⟩,⟨⟨(R Z299 u66 66),Z1834,Z3491,(R Z7611 u125 125)⟩,⟨Z761,(R u57 Z2086 57),Z3837,(R (R Z7829 u105 105) u125 125)⟩,⟨Z1105,(R u112 Z2434 112),(R Z6833 u89 89),Z1105⟩,⟨(R u96 Z1445 96),(R u123 Z3031 123),(R Z7177 u89 89),(R u96 Z1445 96)⟩⟩,⟨⟨Z378,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3595,(R (R (R Z7672 u85 85) u105 105) u125 125)⟩,⟨Z897,Z2204,Z5720,Z897⟩,⟨Z1180,(R (R Z2676 u114 114) u115 115),(R Z6910 u105 105),Z1180⟩,⟨(R u32 Z1533 32),(R u122 Z3202 122),(R Z7244 u89 89),(R u32 Z1533 32)⟩⟩⟩,⟨⟨⟨Z141,(R u96 Z1645 96),Z3328,(R Z7416 u105 105)⟩,⟨(R (R Z564 u67 67) u73 73),Z1974,Z3706,(R (R Z7713 u89 89) u105 105)⟩,⟨Z993,Z2304,Z6726,Z993⟩,⟨(R u96 Z1245 96),Z2795,(R Z7018 u105 105),(R u96 Z1245 96)⟩⟩,⟨⟨Z247,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3397,(R (R Z7501 u85 85) u89 89)⟩,⟨(R Z667 u73 73),(R u48 Z2047 48),Z3799,(R Z7775 u125 125)⟩,⟨Z1031,(R u112 Z2385 112),(R Z6786 u105 105),Z1031⟩,⟨Z1374,Z2892,(R Z7123 u89 89),Z1374⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z1848,Z3500,(R (R Z7633 u85 85) u89 89)⟩,⟨Z774,Z2136,Z3868,Z774⟩,⟨Z1134,(R u112 Z2473 112),Z6840,Z1134⟩,⟨(R u96 Z1457 96),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z7195 u105 105),(R u96 Z1457 96)⟩⟩,⟨⟨Z405,Z1925,Z3632,(R Z7691 u89 89)⟩,⟨Z920,(R u123 Z2232 123),(R Z6267 u105 105),Z920⟩,⟨Z1192,(R u117 (R u113 Z2713 113) 117),(R Z6952 u105 105),Z1192⟩,⟨(R u96 Z1556 96),(R Z3261 u125 125),(R Z7272 u105 105),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),(R u96 Z1658 96),Z3352,(R Z7436 u89 89)⟩,⟨Z588,Z1988,Z3719,(R (R Z7722 u89 89) u125 125)⟩,⟨Z1016,Z2315,(R Z6741 u105 105),Z1016⟩,⟨(R u57 Z1267 57),Z2823,(R Z7046 u105 105),(R u57 Z1267 57)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1814 u67 67) u97 97) u115 115),Z3445,(R (R Z7521 u89 89) u125 125)⟩,⟨Z714,(R u112 Z2064 112),Z3817,(R Z7798 u105 105)⟩,⟨Z1040,(R u112 Z2389 112),(R Z6807 u89 89),Z1040⟩,⟨Z1403,(R (R (R u57 Z2916 57) u58 58) u59 59),Z7139,Z1403⟩⟩,⟨⟨Z336,Z1856,Z3521,(R (R Z7638 u85 85) u89 89)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u122 Z2176 122),Z3884,(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1145 u85 85),(R u112 Z2481 112),(R Z6863 u105 105),(R Z1145 u85 85)⟩,⟨Z1483,(R u123 (R u122 Z3081 122) 123),(R Z7220 u105 105),Z1483⟩⟩,⟨⟨(R Z483 u9 9),Z1943,Z3642,(R Z7697 u89 89)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 Z2243 48),(R (R Z6529 u89 89) u125 125),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1209 32),Z2749,(R (R Z6975 u85 85) u105 105),(R u32 Z1209 32)⟩,⟨(R u96 Z1560 96),(R u112 (R u96 Z3300 96) 112),(R Z7282 u125 125),(R u96 Z1560 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14138 ok14138)
