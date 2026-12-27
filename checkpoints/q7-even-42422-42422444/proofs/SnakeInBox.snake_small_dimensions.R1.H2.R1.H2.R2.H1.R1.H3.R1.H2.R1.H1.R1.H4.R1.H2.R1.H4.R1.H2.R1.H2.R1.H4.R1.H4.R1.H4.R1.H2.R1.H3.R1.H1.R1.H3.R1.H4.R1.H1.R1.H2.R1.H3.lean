import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s13231 : Store4 := (node (node (node (node (node (lf 155653) (lf 12249124504285802504204) (lf 3514795) (lf 9372026963314640552008)) (node (lf 117659959279768) (lf 6241869907) (lf 3318163) (lf 141300800766022)) (node (lf 103365905588364) (lf 958501) (lf 9372026936926361485336) (lf 1071933684510507020)) (node (lf 8389107771) (lf 140204310421719) (lf 8043744273325080887326) (lf 13556596774))) (node (node (lf 9887797121271134789636) (lf 130856783577295) (lf 3408159) (lf 141296639508488)) (node (lf 990879889489035404) (lf 8389369947) (lf 3408249) (lf 17248927854)) (node (lf 7583703057) (lf 69826572574799) (lf 9371657643955939688476) (lf 409614)) (node (lf 4228309023) (lf 69827377979451) (lf 8855274919476792344620) (lf 1107996566926999602))) (node (node (lf 44533509398537) (lf 133055538430163) (lf 3277107) (lf 115459526115342)) (node (lf 1319065) (lf 6376054815) (lf 3506559) (lf 81365202747400)) (node (lf 1098981675520925844) (lf 111225898279995991998988336) (lf 9371783744745506291740) (lf 9932521492)) (node (lf 2105529) (lf 114852675792886373586534460) (lf 9371909855430677545006) (lf 16778215494))) (node (node (lf 46732801155093) (lf 16577650899) (lf 3424585) (lf 10805100582)) (node (lf 1384489) (lf 1826977) (lf 9371765723749927010320) (lf 13556596744)) (node (lf 12416524441) (lf 139104933028053) (lf 6863008537417445982238) (lf 9076707901557701165092)) (node (lf 14497218761) (lf 2105599) (lf 9298077849736501100602) (lf 14497218761)))) (node (node (node (lf 2483101701) (lf 121509793849485) (lf 3293455) (lf 9372026969911710318676)) (node (lf 972878685320454292) (lf 67626072694859) (lf 3473761) (lf 134151224066118)) (node (lf 3154436111) (lf 16040943819) (lf 6641539521041959993372) (lf 134149814779916)) (node (lf 8389107757) (lf 9372063017957968363734) (lf 9371927861033094037534) (lf 16778215462))) (node (node (lf 112160656195725) (lf 7583965257) (lf 3424553) (lf 10805100552)) (node (lf 4228112399) (lf 8389369933) (lf 3506553) (lf 17249026170)) (node (lf 32439284441139) (lf 140203907735783) (lf 6862999529118679597084) (lf 14093533198)) (node (lf 17114325179) (lf 140204713140459) (lf 9372080991117006307372) (lf 1126015363751493682))) (node (node (lf 936845490254913676) (lf 102762974726248130400632852) (lf 3424565) (lf 88520618721300)) (node (lf 2751766533) (lf 14967038159) (lf 6420169578360718196752) (lf 81367216062472)) (node (lf 135252682408119) (lf 140753663295664) (lf 9298140883638609985564) (lf 134150351650836)) (node (lf 9445588753034933305504) (lf 115457138711704186634616894) (lf 8043618184630142189620) (lf 134153975529546))) (node (node (lf 117110136316053) (lf 5973401625) (lf 3244363) (lf 2105382)) (node (lf 3959808045) (lf 1810593) (lf 5829873772398985314328) (lf 9395355660)) (node (lf 8254890043) (lf 1135043461982863572) (lf 7527109338470707314718) (lf 11006738468)) (node (lf 181425459019851) (lf 3162371) (lf 8043735281518988918842) (lf 181425459019851)))) (node (node (node (lf 13745036271621) (lf 43435743043599) (lf 3522833) (lf 9298239996915272777818)) (node (lf 6107389981) (lf 121510733439179) (lf 3285391) (lf 1157555959674814538)) (node (lf 12752126127) (lf 68727060930637) (lf 7526983236581629083676) (lf 9932275726)) (node (lf 12685058205) (lf 113643749955258445950812216) (lf 8043618178033072422952) (lf 115454224416818))) (node (node (lf 43433863553039) (lf 14027432137) (lf 3244331) (lf 141303753916424)) (node (lf 122058542678175) (lf 14832804045) (lf 3244411) (lf 137449758998636)) (node (lf 1482805) (lf 140203773485231) (lf 9371765730346996776988) (lf 16375513102)) (node (lf 1056831) (lf 9372081034554964132026) (lf 7527109347266800336942) (lf 16509747250))) (node (node (lf 3422724115) (lf 16443416787) (lf 3473729) (lf 88520619032596)) (node (lf 99517413531813) (lf 778321) (lf 6420178585559972954128) (lf 115454224154632)) (node (lf 8120639541) (lf 16846348531) (lf 8043537107742221467678) (lf 90167201546276)) (node (lf 1736908) (lf 9445881521099733975230) (lf 9371846809433940754486) (lf 135254024044626))) (node (node (lf 116560313417877) (lf 5973286937) (lf 3391821) (lf 137449758998566)) (node (lf 19998916652) (lf 1712289) (lf 6862900447727854010392) (lf 90169349013516)) (node (lf 8254873651) (lf 2023543) (lf 8043618172535514284062) (lf 137449960325156)) (node (lf 129207314800843) (lf 3260675) (lf 9371909862027747311674) (lf 129207314800843)))) (node (node (node (lf 1155085) (lf 131406606491851) (lf 3490073) (lf 10805583886)) (node (lf 4093878293) (lf 999920078253867210) (lf 3482023) (lf 1157559258746617938)) (node (lf 3288702993) (lf 8389500973) (lf 8043492070646436053020) (lf 1107975676205760526)) (node (lf 4228341815) (lf 1153058410315055288) (lf 8855220876281263800364) (lf 945866977925742642))) (node (node (lf 26939175854093) (lf 1522266157846519826) (lf 3391789) (lf 88520081588236)) (node (lf 270361) (lf 6376087631) (lf 3539325) (lf 1157562559697469558)) (node (lf 93091568025198314593222676) (lf 9372026984762366017742) (lf 8043618171436002656284) (lf 9932423188)) (node (lf 2105535) (lf 68727732084845) (lf 9297996778346138517550) (lf 13556596806))) (node (node (lf 5570453523) (lf 9003002018649834406036) (lf 3211591) (lf 17248321572)) (node (lf 1324087980348211239) (lf 106390194915959185433296928) (lf 8043492064049366286352) (lf 135247849373704)) (node (lf 12416639145) (lf 68727597867093) (lf 8043564129339985739806) (lf 11006427172)) (node (lf 179226167279687) (lf 1056895) (lf 9372026953419035902006) (lf 179226167279687))) (node (node (lf 14429708441) (lf 14564368585) (lf 3277139) (lf 141303619682354)) (node (lf 7315234853) (lf 1990891) (lf 7600842268271616311320) (lf 76970511974412)) (node (lf 137451705696443) (lf 69826975031351) (lf 9371783745845017919518) (lf 409638)) (node (lf 128657491853515) (lf 3350935) (lf 9371927876426256826426) (lf 128657491853515))))) (node (node (node (node (lf 17314234372) (lf 14027432139) (lf 3547567) (lf 9372026965513663807564)) (node (lf 10330573028833030774804) (lf 6241869899) (lf 3375457) (lf 2105414)) (node (lf 846773498580074636) (lf 16577847527) (lf 6198817663272125448220) (lf 1107962482066341900)) (node (lf 4094074909) (lf 140204310323415) (lf 8855419026968287068190) (lf 14093533222))) (node (node (lf 112711552868493) (lf 5436465229) (lf 3211559) (lf 10804641800)) (node (lf 990895282853224596) (lf 6241869853) (lf 3424633) (lf 17248977012)) (node (lf 11879702701) (lf 69826572574767) (lf 8043537106642709839900) (lf 135247849472014)) (node (lf 8523341879) (lf 68727731871803) (lf 8855364991469339918380) (lf 1126010965704917042))) (node (node (lf 82209907429036952849072140) (lf 133055538446547) (lf 3309875) (lf 1318926)) (node (lf 1319057) (lf 8523603999) (lf 3539327) (lf 90162369511432)) (node (lf 9002857885867424645268) (lf 13577380161132323012656) (lf 8043735265026314502172) (lf 111060607123476)) (node (lf 1450145) (lf 1153060609606779068) (lf 9298140893534214635566) (lf 115462277578826))) (node (node (lf 46732801122309) (lf 1108007568621101266) (lf 3457353) (lf 17247551526)) (node (lf 10920724719606218129416) (lf 1810649) (lf 8043618164838932889616) (lf 14093533192)) (node (lf 16711622825) (lf 139104933028021) (lf 8043600158137004769310) (lf 9224281854147646013476)) (node (lf 1663051) (lf 2105597) (lf 8855364999165921312826) (lf 1663051)))) (node (node (node (lf 1409392645) (lf 990906280989769868) (lf 3440913) (lf 9298140915524447191126)) (node (lf 2080612371) (lf 6107586635) (lf 3490145) (lf 141304022384710)) (node (lf 7449468967) (lf 16846250187) (lf 6715326497336932417564) (lf 135249326424076)) (node (lf 8389107741) (lf 9372063017957968363702) (lf 9372026940224896368670) (lf 135247849947174))) (node (node (lf 112161729937549) (lf 7583965201) (lf 3457321) (lf 1318920)) (node (lf 6375596047) (lf 8389369885) (lf 3539321) (lf 141303216980076)) (node (lf 1378131176279400466) (lf 140203907735759) (lf 7822230220953321111580) (lf 1126015363751493646)) (node (lf 17114325167) (lf 9372081034555501134042) (lf 6863008546213539004462) (lf 884786))) (node (node (lf 114361021759633) (lf 12544308438262711230484) (lf 3350935) (lf 909815645347594260)) (node (lf 3557138469) (lf 17114587351) (lf 6862891436130552741904) (lf 9932275720)) (node (lf 3825655833) (lf 16577896691) (lf 9371927859933582409756) (lf 90163309232164)) (node (lf 14295867593) (lf 115457138711704186097745982) (lf 9372026952319524274228) (lf 135253487173706))) (node (node (lf 98966516727957) (lf 8120901717) (lf 3260747) (lf 17247862822)) (node (lf 163831125229612) (lf 2105561) (lf 6862891440528599253016) (lf 666609713215078412)) (node (lf 8254906427) (lf 1135043461982863540) (lf 7600896314765679738910) (lf 130852890460196)) (node (lf 120410416455883) (lf 3195139) (lf 8043744288718243676218) (lf 120410416455883)))) (node (node (node (lf 22541666230281) (lf 61028197556239) (lf 3408153) (lf 9372026973210245202010)) (node (lf 6107160595) (lf 122610245066955) (lf 3408241) (lf 14094180434)) (node (lf 130854635831471) (lf 68727060930605) (lf 7600770212876601507868) (lf 11006148622)) (node (lf 16980091061) (lf 13872528070710259286072) (lf 7896134297435675148328) (lf 573490))) (node (node (lf 43433863667727) (lf 1728595) (lf 3260715) (lf 725160913262510092)) (node (lf 1318945) (lf 16980353237) (lf 3391869) (lf 1157559260625666158)) (node (lf 29140480991253) (lf 140203773452495) (lf 7600896313666168111132) (lf 16509747214)) (node (lf 96718788214909369626001440) (lf 9298289549712696230074) (lf 7600896323561772761134) (lf 16778215474))) (node (node (lf 5570207763) (lf 14295916693) (lf 3506497) (lf 141297177165844)) (node (lf 11544101029) (lf 761945) (lf 6862900443329807499280) (lf 311304)) (node (lf 3825541145) (lf 16577880275) (lf 6862963501421172195358) (lf 1098968476816818212)) (node (lf 47834058006599) (lf 9445881521099197104318) (lf 9371864823832450269238) (lf 16375513196))) (node (node (lf 954862087519273109) (lf 8120901657) (lf 3490125) (lf 1318962)) (node (lf 19998916654) (lf 9445732885817342951584) (lf 7600770210677578252312) (lf 76969169698828)) (node (lf 1007675) (lf 69827109511255) (lf 8855274911780210950174) (lf 1125990074984267812)) (node (lf 1053962173398221003) (lf 3293443) (lf 8855419042361449857082) (lf 1053962173398221003)))) (node (node (node (lf 24740957921293) (lf 1071978771065200842) (lf 3522841) (lf 88520619204628)) (node (lf 6241361941) (lf 1126021967399051474) (lf 3506545) (lf 1157562557281550418)) (node (lf 7583703085) (lf 7315497005) (lf 8855148809891132719132) (lf 311310)) (node (lf 4228341807) (lf 1153058410180837560) (lf 9371729710346070769708) (lf 13556596786))) (node (node (lf 44531361898509) (lf 120410953392339) (lf 3506477) (lf 88520081850380)) (node (lf 270353) (lf 8523604059) (lf 3359103) (lf 76968364179464)) (node (lf 134702322458773) (lf 9372026984762366017710) (lf 8855274910680699322396) (lf 1107966880112754708)) (node (lf 1548449) (lf 68727732084797) (lf 9371783754641110941742) (lf 14093533254))) (node (node (lf 1220629) (lf 1761367) (lf 3260743) (lf 1125990077601628196)) (node (lf 161631296618535) (lf 1827033) (lf 7895963147455695224848) (lf 111055640870920)) (node (lf 16711622839) (lf 68727597867061) (lf 6862999530218191224862) (lf 111061680865316)) (node (lf 179226167328839) (lf 1056893) (lf 9372062982216054931510) (lf 179226167328839))) (node (node (lf 1499289) (lf 16711885001) (lf 3293523) (lf 141303753916466)) (node (lf 7315234829) (lf 16242262246) (lf 9371765728147973521432) (lf 909804095509250060)) (node (lf 137451705696443) (lf 140204444672215) (lf 7600959365160463040542) (lf 130849266090022)) (node (lf 128657491869899) (lf 3416479) (lf 9298239979323086733370) (lf 128657491869899))))) (node (node (node (node (lf 872488965) (lf 14832738507) (lf 3178765) (lf 9372081008709192351820)) (node (lf 10330573028833030774792) (lf 8255152219) (lf 3408225) (lf 130852689133638)) (node (lf 1433647) (lf 16510730471) (lf 6346391615862070296604) (lf 115458116829196)) (node (lf 8389107765) (lf 140204310323383) (lf 9150566932148176764958) (lf 884774))) (node (node (lf 112711552966797) (lf 5436465169) (lf 3309863) (lf 141297176444936)) (node (lf 990895282853224588) (lf 8389369941) (lf 3449251) (lf 17248993398)) (node (lf 11879702697) (lf 62129856700463) (lf 6862972507520915324956) (lf 111057922768910)) (node (lf 4228243487) (lf 69827243499579) (lf 9371873825534146887724) (lf 14093533234))) (node (node (lf 82209907429036952849072136) (lf 1744981) (lf 3326259) (lf 2105358)) (node (lf 1351717) (lf 14967070935) (lf 7895891089861657165840) (lf 114696)) (node (lf 1499191) (lf 13577380161132188794928) (lf 8855419025868775440412) (lf 115458653700116)) (node (lf 2105521) (lf 1153060609204125884) (lf 9372062977818008420398) (lf 13556875338))) (node (node (lf 99516339658901) (lf 5973401685) (lf 3539273) (lf 141301337702438)) (node (lf 12349472937) (lf 1810641) (lf 7600959357463881646096) (lf 15972810760)) (node (lf 1531963) (lf 136905641074869) (lf 9371765731446508404766) (lf 115459727441956)) (node (lf 181424653697099) (lf 2105593) (lf 9298086856935755857978) (lf 181424653697099)))) (node (node (node (lf 2483134469) (lf 1695823) (lf 3457297) (lf 9371927891819419615318)) (node (lf 3959676957) (lf 8255135827) (lf 3514795) (lf 13557309514)) (node (lf 7449468943) (lf 8389533805) (lf 6862900449926877265948) (lf 738671705165299726)) (node (lf 16980091067) (lf 9372063017957968232630) (lf 7600842277067709333544) (lf 1108016358136594470))) (node (node (lf 25840603766799) (lf 14027448525) (lf 3522857) (lf 2105352)) (node (lf 6375858207) (lf 14832853205) (lf 3187075) (lf 141303619682412)) (node (lf 1378133375302656018) (lf 140203907735727) (lf 8043591149838238384156) (lf 884750)) (node (lf 516153) (lf 9372081034555501134010) (lf 7896026214343152943150) (lf 15972810802))) (node (node (lf 936845490254913676) (lf 134704738771155) (lf 3408193) (lf 10805739540)) (node (lf 3020201989) (lf 17114587343) (lf 7600761199080276983824) (lf 11006148616)) (node (lf 8120639543) (lf 16846332147) (lf 9372026939125384740892) (lf 945846087204519972)) (node (lf 1671368) (lf 115457138711701987074490430) (lf 7896044233139708969014) (lf 14093746258))) (node (node (lf 116558702772373) (lf 5973385241) (lf 3293515) (lf 141303216980006)) (node (lf 163831125229612) (lf 1777825) (lf 8043483061248158040088) (lf 666609714020384780)) (node (lf 483379) (lf 1117027414004367540) (lf 7822257243650597011486) (lf 134151425392676)) (node (lf 129206509478091) (lf 3219847) (lf 9150548933142830039098) (lf 129206509478091)))) (node (node (node (lf 40133852274697) (lf 61028197523471) (lf 3424537) (lf 9372063014101892137072)) (node (lf 6107389983) (lf 138003407855819) (lf 3441009) (lf 17248698450)) (node (lf 130854635831471) (lf 62129722466349) (lf 7822131141761518780444) (lf 90167201529870)) (node (lf 12684992669) (lf 13872528070710125068344) (lf 9372026945722454507560) (lf 7248330802))) (node (node (lf 1216014783430656015) (lf 1522263958689046546) (lf 3309867) (lf 738678858970333196)) (node (lf 270367) (lf 14832738461) (lf 3416479) (lf 1157560360539963508)) (node (lf 64324987412517) (lf 140203773452463) (lf 7822257242551085383708) (lf 7748371182666264117268)) (node (lf 1564861) (lf 9372076526007534436538) (lf 8043618181331607306286) (lf 130849266565170))) (node (node (lf 417811) (lf 16443449557) (lf 3522881) (lf 1098966829697499156)) (node (lf 12080971941) (lf 1056857) (lf 7379409277394614468624) (lf 7248068616)) (node (lf 8120639529) (lf 16846315731) (lf 8043555122140730982430) (lf 1107975676205776932)) (node (lf 1468220762757857351) (lf 9445881518900173848766) (lf 9371900852629469298742) (lf 16778215532))) (node (node (lf 1302681) (lf 14564384981) (lf 3195219) (lf 2105394)) (node (lf 1417261) (lf 1925351) (lf 7895918115857467949080) (lf 9395552268)) (node (lf 12752224443) (lf 69827109511223) (lf 9150422816960100646942) (lf 9224471005331995918372)) (node (lf 119860593524939) (lf 3318163) (lf 9150566947541339553850) (lf 119860593524939)))) (node (node (node (lf 42333143965709) (lf 122059751022794) (lf 3391773) (lf 137449759055994)) (node (lf 4093878285) (lf 1126021967399051466) (lf 3539313) (lf 2105452)) (node (lf 3288670225) (lf 68726792233005) (lf 9150296715071022415900) (lf 4698030094)) (node (lf 4228341791) (lf 2056315) (lf 9371765739143089799212) (lf 111057922768946))) (node (node (lf 26939175854089) (lf 1089990970954121427) (lf 3195187) (lf 17248124940)) (node (lf 1319071) (lf 6376087583) (lf 3383707) (lf 76969169485832)) (node (lf 846777897163456660) (lf 9372026984762365821102) (lf 9150422815860589019164) (lf 909808493555761172)) (node (lf 2105533) (lf 114852675792889672658288700) (lf 7600959373956556062766) (lf 884806))) (node (node (lf 29139004497941) (lf 65426781003847) (lf 3293511) (lf 1157562554194542628)) (node (lf 161631833489447) (lf 1827025) (lf 7379481334988652527632) (lf 409608)) (node (lf 12416622761) (lf 139104664576213) (lf 7822230222052832739358) (lf 909817291930681380)) (node (lf 1646665) (lf 1056889) (lf 9372080996614564446262) (lf 1646665))) (node (node (lf 1761433) (lf 14564270233) (lf 3342675) (lf 141304022384690)) (node (lf 90673421238059478307602444) (lf 958573) (lf 8043618169236979400728) (lf 945832893065084940)) (node (lf 4094124085) (lf 140204444672183) (lf 8043708244528061857822) (lf 135247849472038)) (node (lf 1679437) (lf 3449251) (lf 9372026955618059157562) (lf 1679437))))) (node (node (node (node (lf 1409359877) (lf 13758980237) (lf 3244303) (lf 9372026966613175435342)) (node (lf 84628054252200188107194376) (lf 8255168603) (lf 3440993) (lf 141303216980038)) (node (lf 3288719399) (lf 16846282987) (lf 6420178592157042720796) (lf 130851279847436)) (node (lf 4094009373) (lf 135805189939383) (lf 9298140884738121613342) (lf 16375513126))) (node (node (lf 94568470151309) (lf 5436448785) (lf 3326247) (lf 10804838408)) (node (lf 8117414157133615890572) (lf 6241820701) (lf 3473785) (lf 16778535034)) (node (lf 11879686313) (lf 69826438094895) (lf 7600842270470639566876) (lf 1098989367538040846)) (node (lf 8523341855) (lf 1702428837122097210) (lf 9372026947921477763116) (lf 115455969345586))) (node (node (lf 82209907429036952849055752) (lf 64327135158293) (lf 3391797) (lf 88520618557460)) (node (lf 3020234789) (lf 14967070927) (lf 5829873768000938803216) (lf 81366410756104)) (node (lf 65424633258023) (lf 1153054011731607728) (lf 9150566931048665137180) (lf 9932996628)) (node (lf 2105505) (lf 69827243729007) (lf 9371765743541136310324) (lf 130855440597066))) (node (node (lf 117108525703317) (lf 8120901719) (lf 3195211) (lf 1318950)) (node (lf 101166882300068) (lf 2105565) (lf 9372026932528314974224) (lf 16509747208)) (node (lf 4094124083) (lf 139104664330421) (lf 7379535385880762466334) (lf 945846088949710884)) (node (lf 181425459003467) (lf 2105585) (lf 9371873833230728282170) (lf 181425459003467)))) (node (node (node (lf 2483200005) (lf 61028197556295) (lf 3490065) (lf 9372026971011221946454)) (node (lf 6107160605) (lf 8255135819) (lf 3539297) (lf 17248632906)) (node (lf 61026049777679) (lf 7584194637) (lf 7379409283991684235292) (lf 81367216062478)) (node (lf 12685058221) (lf 9372063017957162926262) (lf 9371765736944066543656) (lf 111055641034802))) (node (node (lf 43432789811215) (lf 14027448521) (lf 3195179) (lf 130852689133576)) (node (lf 10551960982613844549646) (lf 14832853197) (lf 3219847) (lf 141303753916524)) (node (lf 1378133375436873746) (lf 140203773485263) (lf 6863008536317934354460) (lf 15972810766)) (node (lf 516145) (lf 9372081034555501002938) (lf 9150404811357684154414) (lf 16375513138))) (node (node (lf 172051) (lf 14832804051) (lf 3440961) (lf 17248190484)) (node (lf 3557072901) (lf 778329) (lf 8043483056850111528976) (lf 3355754504)) (node (lf 3825639449) (lf 16443662547) (lf 7895963155152276619294) (lf 11006165028)) (node (lf 1736904) (lf 140204578889967) (lf 8043618185729653817398) (lf 134154512400466))) (node (node (lf 116560313385109) (lf 8120901705) (lf 3342667) (lf 141303753916454)) (node (lf 19998818348) (lf 2105553) (lf 6420178589958019465240) (lf 81373255860236)) (node (lf 8254873651) (lf 1135043461982617780) (lf 7896044219945569435678) (lf 135250937036836)) (node (lf 129207314784459) (lf 3227907) (lf 9298122885732774887482) (lf 129207314784459)))) (node (node (node (lf 40134926082057) (lf 131405666967755) (lf 3473689) (lf 9372081028500401651824)) (node (lf 1946329101) (lf 9224371956933029675210) (lf 3457393) (lf 1157555960211685458)) (node (lf 130854635831471) (lf 8389501005) (lf 7895918118056491204636) (lf 1071946878649925646)) (node (lf 16980091053) (lf 9445854497302812229816) (lf 7600842279266732589100) (lf 137447141326898))) (node (node (lf 9346855575561) (lf 1522266157712302098) (lf 3326251) (lf 1157515273583230988)) (node (lf 270365) (lf 6376087639) (lf 3506557) (lf 1157562559563251828)) (node (lf 64324987412501) (lf 140203773255855) (lf 7896044218846057807900) (lf 945837291111497748)) (node (lf 1564833) (lf 2072701) (lf 8855274920576303972398) (lf 1126030756914511922))) (node (node (lf 679955) (lf 16443416725) (lf 3547567) (lf 1125988427461771284)) (node (lf 12081004709) (lf 729121) (lf 7600770206279531741200) (lf 130849265991688)) (node (lf 8120639513) (lf 2007157) (lf 7379481342685233922078) (lf 11006263332)) (node (lf 179225630408775) (lf 2105473) (lf 9371927874227233570870) (lf 137455329034356))) (node (node (lf 12282224793) (lf 14564384969) (lf 3227987) (lf 17247862834)) (node (lf 3020201997) (lf 1990887) (lf 8043492068447412797464) (lf 1107962482066243596)) (node (lf 137451705696443) (lf 66528440148023) (lf 9297996769550045495326) (lf 115454224252966)) (node (lf 128656686547147) (lf 3326211) (lf 9298140900131284402234) (lf 128656686547147)))) (node (node (node (lf 42333143932933) (lf 1071978771065200842) (lf 3359007) (lf 88520081375240)) (node (lf 85837127663781805736230924) (lf 6241869909) (lf 3252619) (lf 15973228654)) (node (lf 7583703081) (lf 1957999) (lf 9297870667660967264284) (lf 115454224252942)) (node (lf 8523341883) (lf 69827377979483) (lf 8043618180232095678508) (lf 1098989367538040882))) (node (node (lf 44531361898505) (lf 133055269994707) (lf 3227955) (lf 10805100558)) (node (lf 1319069) (lf 8523604055) (lf 3408255) (lf 9395339272)) (node (lf 1098981675520925860) (lf 9372026984762097385646) (lf 9297996768450533867548) (lf 945837291111596052)) (node (lf 1515681) (lf 114852675792889672121417788) (lf 9150548926545760272430) (lf 16375513158))) (node (node (lf 46731190542357) (lf 135804250415315) (lf 3342663) (lf 17247387686)) (node (lf 161631833538599) (lf 2105567) (lf 7600842263873569800208) (lf 573448)) (node (lf 16711622837) (lf 139104664576181) (lf 8043591150937750011934) (lf 9002920925262728740900)) (node (lf 1477229061658451976) (lf 1056881) (lf 8855355991966666555450) (lf 1477229061658451976))) (node (node (lf 14429905049) (lf 1794139) (lf 3391829) (lf 111061479538758)) (node (lf 103365905588388) (lf 892965) (lf 7896134288639582126104) (lf 9395650572)) (node (lf 4094124061) (lf 136905775308983) (lf 8043735266125826129950) (lf 573478)) (node (lf 59928551710733) (lf 3482023) (lf 9372080998813587701818) (lf 59928551710733))))))
set_option maxRecDepth 524288 in
private def p13231 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf9430a83d705de071c0e2883900ea01ec03e806500b6162c011838d0c1e012c2a680b5029a068413382c106ee139c155818b105218dc0208630863b0f8c1f083e70c2e0f9430a835906b6182403485ca862b0434336406782ea17f2032c3e307c20f9c30b83e50c2a20e403380650c120d641f083e507ce185403d807d00460e3430783770d690a962468418852f062c04f426f86b61ada114c1c503821e7a0efc13d090506261ff840c827b12f420f411f80b20f941f183e106960e241c5836b04b6051409882350ff604aa07ec3e707c60f8407e811f0c2d01961f283e300ce01941b7411f862a16a207ec3e707c203f208dc3e707c214042ca8601002e18b207ec311063a169a058c4030821029e0e281c101c9028e1f083e70c060f8c3028025861a1a72011c3e707ca0f8c1f083d70bba17642ed80a30ba208a413780230b3a046c1898345092a0ff423081df004a00641f080a709f6028c2e882ef038e071400a804d09c100961f083e70bb2028c2e8822907ca176c1f185dd0046167418983d702360d1424a83fd082a124c1fd8439004a1ab41ad85c70312029c27d8157017209bc0e081bd01fa03140a1805b0105008e1f083e70bb20f8c2ee883d07c20f942ed80a709f6055c05c80a30ba209bc1f385d90162047c01184e10242210441d411f81620f841f285db07c6177409e835b0b8e029c27d815707ce176405185d104de08a40e281bd0206031406881df0b1e119408f80e3080610b209ec3e107ca176c05384fb02ae00941f385d901461744137822907c617741eb86ad072a0c4425385d307fe118c0ef80b187c2029c27d80a30ba2005433c84e0814f128c1f083e50bb6028c2e8826f07c617741eb81c5037a02c409e883900b601a403385c70a6206140a88395014e128408183fb018a111a09ec02509460f841f285db07c617740e081bd06b6171c034814081630f841f385d907c60a942ee40a780320f841f385d907ca176c05185d104de0f8c2ee83d70d2a02c418884e10046174a012c3e107ce17641f185dd07ca176c05185d10d3a0c442e983130b3a0d5c251826f038206f412b8251014e00641038023004a0a5c2708531069a02c41b581550b1e034409e40a787c2193c17381c7037a18f405380970a61128e05181ce854b1674189869c81470f841f385d907c6177441e81cb07c20f9c2ec83e50bb6028c2c781550c5a0f8c2ee83d705d6071c0e085d506b209ac152839509420fec23f869d0626167433c84e1002613ec044805b0495028e1f083e507c60bac17381c7038a07040de884309461ab407381cb0baa0dbc09d8653011213ec02f80a289470f841f285db07c617741ac81cb0ba902c61f183e10bba0aac1f385d90456048405d83e50bb60f5c0e3839509460ff4205848700860b6405580b10ac9210e1f183e10bba072c2ea83e50bb60d641f385d9062616740e281c101ce03441b786a29083102c1fe883f882a0212051c0a30a6120ee00c802309c202ec41d483d8ba60c4434e483b8456011a3f4c12104560d1235bc18507811a560c582ab072a0f0425084b5896a12ca33cc2ef038e0714011804c8baf0d3c3f4441b8806106a14bc68f0d520f8417382df052e1a5414485d6867f1adc0b78678867b0cfc17a833c90730bac0e381c101111246355810b0cd508e611c8479800611e424883f0906f0f9c1f081c5037220dc17a8111067920de1f383e1067e20d60e281b9022120ce14482368c6f18dc04f438f85be0f841c740b183720b7c0584447888e04e2092c12501c920c605f80a289df00c401784ee905f0d3417d482d88b2076232ac27904b1194632882fd0ca90d261f383488b7b0ab415781d089e713cc01684f88af711340d945578af600c401785568af715ec01685bc871f0874110830906750e361c682f7071d123e201848e8cbb0ff4251463785b2107425a84848c6b081c10e448b817e0ad401280a488e712d423f44018802122c16c443b83120aa6154831d01fa080421d848d08e512ee25e84ba839318dc31a81c88cb7196c32e81c88f3f03440734449894a11220c7c0d1031e04fa3bac79d05fa1e7a3b9c77505fa1dca219c49108651fc60f287f101e120ae23484769053062c4114407893e101a413c30b03f5209618182fa87db11641f6846703c90f361ec83cc90470f6c15581b3013e113425a841c892f0f7c1a181b3092e1264228482184a60902258c49f0961207e1038028903b03bc40dc5c5085d206609d80d68fd70d4c3f5445d8902117221bc10901e50fe61fc843687eb10d41f9c00307ea0fca40bc1e90fe203ca3f6c7ed03ad109e1fc8426902b109c0ed83f908bd204e12281d09023097434a480f83b6203622c84af08e911a624f84689017051c0974809840e0742403c12d0ff608da402c48108f5200e1a686a305fa1a72400c10b01dd1ffe1f183e109591ff60ba83ac8ff711ec24084428ff3043c06f44ad8fc20eb209ac13502591016256840480e3094c03847f7892211023fac1e70fe7000c234849f07dd17163ee80da86f30de42e247f1886a1fbe240846c8fdb1f9423347eb87ca0f8413083888fd309441b447e1837206f40ba46b38fc21aca3f3c43501e51f9625784588fc7127c21847e185fa1aaa3efc42f0fbb12bc21147db821603ca3ecc05704711a5e34b810b0cc9) (ReplayFast.packedGroup 6 0xbea0e0c3f10005053601b8034807712042044023852e06f40dc81770c8a008c18a82df05de08840e28111007e099c2d94023838a06e4322811107ce0f840e08303067a053433483250d0600ec0a4820d04d6096c011414d838a06e4322811107ce0f84181833d029a19bc33d87e10426042435c816f03d50c161f7800285d708ec0e7421384260bdc17a83e307c20a541d542678d060854350421385ee0bd41f183e1037a06e43fe81bd037205dc322826706060c540e2811705be0bbc11082f505ce00fc14d85b303f6084a133c305037207040a482eb05be098c32282f705ea0f8c1f081c50222053441b87e1075a099c18e83270212008c0f5816f0cf5099e1f082f705ea0f8c3f083ad037207040a482eb05be098c1f283e105ce0b7c01f829b0be217b42e6826706ea1ae218ec68b063a1ae2193c3270cdd0b0634188110d49084e10982c10d0d0c560848314864f198c12e8664864b0424334421384260854340431d84ba1a6a160c2110d2100e61f383e3007218441d085f284cf0f8c1f08267044e17c41cf85ee855f019c154c30d0071099e1f183e104ce17aa14bc3e105ee0bd41f184ac84df071c1f383e10bc60c8c2f340258072009403342298006116425783ea83d706e40e0814907ce0f8c1f085bb0b7216dc2d5839f0b6a07ac2d88311045103e6257882c80470f941f080f900460dd41b985ac80470f841f280f900460ddc2e0426b902a037a133c60b07421832114c66b0d5e051c33b4227874a0e8c0334201878e1a920efc5990642165a0e4c20b0399071e19383250071055601780310ab1053617782df043a20da08dc55709c9046605b805f02a6021a07ec35d05f503e62d783790b7d038e3ef80ec814708c415782f2813f0f7c1a1408983160efa03fc277059208bc179407985b2077c05740778d42042c334406984b2073a033c67507c60f840de81b902ea05b42ff404d82aa038a025c48d081d010e090822b0085012607c865880830d2c17d403d807a152c2a080950a4100f601e8579011e17e201fc17302da19f201ec091011a162201dc6690d4a051c33a403987ce0f8417381c7037a010401c80a50a9900e601d804107ce0f840e281c1037a06e408185a7007200f407c81c8807b00e41f083e7008206f40e2803b020600f201cc3e107ce00ec01c83fb09660f8c30b818b05560f9430a83d704de0f042e58357009500f607d85a6807700e41fd841d07c60f841f38617055602dc02083e50c2a0bbc0e381c5009a139c01d860900920d6c2e5803d052e006c2d380d100ce180408d8069007d019e02083e107ce0bbc0e281c7009a139c1f18617055602dc01c83fb083a01241f2861506b6172c01e8297003a028c01d81cb0c1100f61f383e10076182417781c5038e010402684e708e210741f1861705560bac0e0805b007a022428081cb014600741138067040101261f383e100720fec01d860905de07140e38041009a139c259841d07c6185c0c582ab07ae0bac0e083bd0782012402d80890a0201742e5803d0396028c00e806781fa188406880130b2900f61f083e7038e0704175805b0112140402e85cb05de0714020804d09ce180408d803d01a2006c2d34049873a0f841f382ef038a071c020804d09ce0f8c30b82ab016e0b9c16f8297003a028c0e58601007e095c129829b0d320a34309403f87c20f9c17781c5038e010402684e705d607040448625002a140201dc3e107ce11fc1f1861705560f9430a835904d6092c1f383e105d6071c0e0805b00be00ea01ec3e107ce0bbc0e281c70082013427383e30c2e062c15580b705d6070404f862100b6005401dc0890a0100e61f183e107ce185c0c580b700820f9430a82ef038e071420980390b9600ec280827302ae0214041805f009a18242738013002a1654300803d018a03442d3801b0232072c0518227055100f60e281c101cd00ee02083e107ce0bbc0e381c500760134273403b87c20f941f386150092183c133848508420f8c30b82ab016e01041eb803d035a053401180770b160b0416c80af007e00ec310403d89420f841f380390b960f9430a80490c1e099c01e844d07c6185c0c580b707ae06f40dc81b310720c741c88377004601dc2c5819d00cd00f61f383e1007901261f083e70072172c22683e30c2e062c05b804107ca18541eb82ef038e071403c807f0b16008c0a681a103660134273803d823a04642ca82290b4d00e6226842108260f8c1f083e70c2e062c05b804107ca18541eb82ef038e07140a8838b0a020e3416782670c1e01e403f858b004606840d9804909ce00f41f383e1035e00e405780790b1500f61f083e707ca18541c682670c1e0b3c209838b0a020544226842107c6185c0c580b700820f5c03c807f0b16008c0d081b3015e00f4310438d87c20f9c1f2861502a20f8c30b835b09420f5c1ca438b82a202dc139805d01050e2624c842a86df0f941f185d6868b129420a407d889e06ca025c1c1037a04fa020c04105de071c0e2804a80cb0f9c1f082ef071e0cf2020c0a707c20f9c27380410a0202e400c85950026047403e83fd08160194023407d80260f841f283e70c2a055c13980b9107d01ee05c8087008e01d620a84a5081501961f083e705de07140e3804b09ce0b7c11282270c0e18d4051404180320f8c1f083e70c2e)) (q (ReplayFast.packedGroup 6 0x2fc01e811f055a0bc40e1831f068e17cc19180a10227070c0db8112808b01140c48398823f02f405f83a50742047a156c0bd017e0e7c076c0ed0aed075610781cf03a207740fe83ed03a90aa602780570e6906ae0d58335022d057e0af8365071508e602a8396845b016411c41f983f208b40fd4277840e07d2113c30b031900a606180bf005218ea109c0c3017e00a20f8c34500f907b60c583bc82b3004c30f40a7855a0b140534085824208ac04f407582ae09cc0428075008902be01681a5015d04960ac812483bf081c0e641db875e0ed41a6838c838b07440fc81cd04f20b1c156822f0049008e1628022837b0a2420a41b983be0ef20c8c2950831008e13b802282ef030c05e80c109fe131401784f482a30a540fc410585a60b5416b83a1033e110205ac26106a608fa052c1630715028e0a8835b017101fe417838c80930d7c0c982fb060e0d6201fc3511049008e01180a28073008c03f402585e6008e01188030092008c18587fe804700fc341869d00720be41f383e10046009419d8105016a0834079842f0fca076c17e86a306960dbc1604025804a1a740de81b902ee1aa40c880a5074201241f381c5037a0c6418b85a10bbe081c0804191861a029601c80a503220d2c17e833e832306440de81b902ee0f9c1f181c50bf60c8c08985b8832300e410980a5814a1a8208fc21f0b0d03b6047853e80730124011803906120bea033c3fd01d900e601c80670d561aa40e281bd037219dc0bb816f0226064201cc0670d5206f40dc867702ee05bc01c40a18b7216ec1cf85b480731aac024802307c60f840e281b9022612442dd85b9073e0bec0f8803880cf008c17d806700920c24350406780460bec35480a100ce0e7c154406780ce1aa4050822700920f9c1f181bd037205dc2fd83210bca07b418785e081430bf405086a307ca06f40dc8177063e0f8c17382df038a0da41228113071e047c14d803f0b69047e1c7831f0046042c34b811f0cbd08ee28285550122154a053c23b0531028605282ae80ef153c2c9802f09b5019612981d08093012407a81c503720444032807701de10bc21a87e50fde1a3c341840d0c8901260508049014e034a050c0a1106a0192050c0a10d41087e2fb808d0a91028617782df038a06e410f8115014109be32e83c08093012434e419184de0642222c1dd04220ec63f681e48403016440341c78762079201cc3e300720c8c0e385b483bf12d41d641c786460e842e141918b660f9c1f085bb064216da052c2010d5102861f383e10142077c2cd40a1838e0f9c1f085a306461692037c0a1014a064403742298452075a192c05502da0c92215c059085511061de84b50af510e61fa80f0886705b43d643fd81ea0ff2218c3f501dd10ae0a3812a83c7013c0f141d984ba07621fbc05307ed108e17e87ce87ff0bf439843d380b20ffc21a844307a5108602a83d287630ec423743ab8fee07020c6c3b5075606341c6415b82b60dd2206c21107ad0c560788315025903a617f840d01d20d543ac84210856108c13f842d83ce10a60fe81d08847108c214845a885711ac214c7f7063a1d5a211c23d04b6073c0ee81d888430bf4128876c81d30bfc07443d787ae075a18ec0550639107e12881ce81d303a43b241b587660e340da8378883b09440e8441986aa090a20ac1e9105608da209c307105d104623c823487630fe407743af87620be41d74233846608d2207c10d01dd103617f874e83ab083c0ea4325828e0c9206fc10901bd0c6e17e875281d303a418d440983ba08ce12281ce83c7002c1f940e983c608cc0744403821203ba1ffc8050fde09ae145805704d50ff607080d284cf07340e881dd048a0764406826687f70fcc221812a87ef001c1cb43f185fa1efa1f7c2fd0f5d0f4e0b683ea87931004260431b8ef21e141e9828b02da0f2423b87e308d203c418d81e687d703c409683e981ea04c406b43d783ca0f560ee81fd039903e607c833887a709743bf43d185fa1e1a1e5c3c308dd0f2614587d8878f0bfc3c240b7816e208a1e2c4ef09e50466136811881130f6c044439587ba0e521c9c3dd07250e461ec83c881770f641e540b987ba0e42023c0bb008d021e05c8086810702e40414085817202121dec3db07790efe1ed83be86830f7c1a0439788960e5a1e1c44b08890b6624482d88783121c16c43ad890a0b621cdc48305b106ce22981b2873311440d9400387d2000a1cbc3f700050ce61f58002816b0f9c01183e10671011605d8044815f02d405740438176010a0c7c3df0fd10196011806482bb05740c740a1817e0282052c0bf01490e3e01187ea868f0f9c1a3438d87c60f121c5c3e507350de61f083d486ef0f941cc437587ca0e5a1b9c3e107a50d761f083d086b30f8c1e14195832a122a1a1c4a508510cf60d982d9091e1152074c0e90eb60bfc3e240e981d20a5e3d582ff0ead03a607482970f9a051c02c833d068612bc21180de868710bc21e80ef019604aa19ec1090e590c9e0d9845708a90a5e0a3876700b20a5c0b68325825e03cc18ac43308810a5e084871481d3051c17f876500b20c9418a82970902109422180df01d2202a14bc05905160a5a192c0590862127c21f831d82da202a18ac16d01e10a5e23d846d04d7079c11b81fd1025099e02c823484270d2c35941eb86aa) (ReplayFast.packedGroup 6 0x8ac090833d0366026c15280828087048405680ab0366012c1528042808b01f400d80c109fa02fc06184e3017a15c405082ed011201140a9814b029e16442e785c9055e06742f9803d04560b0c05280c109fa02fc29c80bd0ae202cc1ab836506c617a410f82a704da06e203ec01b017a15c405080bf03760bc417481c307be0f641ed861d0be600f410f83a9068e0ca403f4045803602c40448045018213f405f85390186138c05e857101420bb40df80b3036615ec15284b5010e164400981190bd201f41c54087803602c404480450142021a058c0bd0ae202fc0d381a1007a06742e74089817e006c29c80bd0ae206ec17481830316172416f821e810f030427e80bf0a7202f42b882ed016606cc2bd82a5096a029403e85e904da017c041407d86ae0d8410f82ab0779011606184e302420abc2f9401b8142030c05e80b3017e0994058808d02fe136400d82cf05aa0b4c136826904e615fc2c08585008a013401e807d010e0224193408785da02f40a9814f0aa2157c1b280a480fb0bb40df80bd098612e41c8837106ea0d5c1b0815c809b0bb40df837b06ed011605e80bf0332067c2b1819d0079006e05e80b1011a030c26c817f04ca02840df80b3017e06ec03e8551002604740a98139007a01142c183df045605540cc8563033a161400d807b008e016c02e840b0abe19741a18395009a0d5c06281428037054c08e8013017a02fc0dd81c30032006c04b823b010e040c20b80c5071201320aac153023a004c0d981f1009605a2022c0c3017a136405982f103860d1c19580e70afa1564112815503361864022413984ca054c06180bd011a136408e801302fe02cc17881c307b2067c0f883270366025c261804b008e0b4411580bb0b060c7c1a3407d817a02c404680c309b2099405080b3017e06ec174813900fa06b40a58157029e158c2c2855f055e160c115819d007a0a141b8837f0b020afc1c884c108020ab416fc36307190a1617681bf06ed067617681bf06fa0dda03ec0b1011a02f405080bf00fa066c0cc819f0ab2158c01e80e70b0606742c38113050a0a1e0df81b702910a161e781b1861a1ac20cec2e103760ba40db8359071a0ea40d88379070a20ba073c2f103860cb41a3407d8162023406180bd09b201f4044c12101cd01f6058808d027202f40bf80a105da02cc19384b900fa157c0448585014a0d5c1b182ad02bb0ef42c340898162023405e80b3027205fc1578583064e12e425581bb05d202241c6835707290226058817f011a028405e80bf055a161c04483bd06b60c4c1ab855f02ba08ea0b4c097008d04e605e83df01cf0abc2c1407d817a02c404682f1038601f41ef83490b0501f6058826500ba05fc059807d068a020a058c265037e030c05e80b3017e06ec17481c301821464267819d016215241c6835702d20d8c1b0852d00e6150c0be814f00c209b430d81f10a460abc2a2812100fa112409c80c501cd07c6009811d03e2021a0b4c2e9037602fc0588549071a02f428c819d04ca0bc40e18547069215140b4816782ce19ca0b4c0bf0186133c090827302ae0f741ab80b302d106c619a882e82d30c9c2558394816302f405f8519033a09940c080b10a8e0edc0ab827302d20ebc1ed80bf0186133c17080b305e2070c0db83490a8a0484115832709560e4c24b8371063e0de20b4c0a10d4d02c61db80a1016202e61d786a681630edc17682e1037e06dc058837906ba0dd4183834d076502c605e80c10171028617080bd036e03041ce80a106ba02c405cc37d06f60202058c0a105d206ec1ce8359017a02fc05880b9012a02441d1851e81730e7417081b706ba0dc41b980c3017e0b5c0b480b90362023c265822b044a14ec1958532817305ac139815705d206ec1ce835901da0f6c1438285018602cc05f82f103861004254834901720eec19e82c1011e132c090853a8583030c05e84d3024215ca0b4c2e903760e741ac80ed02d60b840db8373063e0d741b882c102d10b5e05e80bf0aea023c29e40ed817a02fc07642c1818602fc0d8808f034a132c292822b065a14ea0d8c0c3017a134c11582250ae60cac2b5416b817a02fc06084eb011e13c20b4c1af035a06c41438285017a02cc05f82f1038609cc20084a909360d2405c83b9068215cc047853a81630e7417081b701420dcc18f835d06e20ba40dd8359018602f405982f1038603041a482df02d215c427185f709fa17d42f983db0316055c139812104560b04058841b064e02a4021c043012e020a0b4c0c3017a02cc0b4816b04ca02342c2858709b20b5c2c142df818602cc05f80c10a7215242a384cf09da15140b4816b05af0f6c0ab8273024208ac19382c18956127405c83b906810ab604682ab0b0d099605e80bf018213dc04684ec823f0f740ab827304de0e4a050c2e903760e741ac80c3017a02fc17881c3007a047c15684e30142099409082c684cb02fc29c82e903760e741ac85f70556062c05e85710586069c1ec80b305e2070c132832709860f341b882c1058f0d242f942c18166030427e80c309c60bb40df822b067a09cc1bb85f484cb02f42b882c3034e030427e80c309c60f6417681bf0166052c0ab814f0b9e17d42e482af0be608ac1bb815f06e20dfc2f483cd0bd609941e442af85e2070c1a440a185d206ec1ce8359017a))) (q (q (ReplayFast.packedGroup 6 0x10e14a80430412089a023c1c503ed00fe183803e808b095c0e7404386160542020c19705660d6201ec123022100c6145822c80370974133401986060102008c2ed037e030c05e80b3017e06ec17480c10142006c0088095012213a426382af0a360f7c115804500320c7c018803d0086067c1ac80bb0a3e12fc25d82a1030212d41cd83bd04e60d5c1c5851c8063006418f8045017e006c0088095018602f404884c7055e146c11583df016606ec174804d0062021424d840105420a7c28f851506b20e341d480fc806302fc06180bd098e0cd419985070a2600c43214019817a030417081b70032011c1bc8383070a0202023c01905ea02840dd82e903b61a9a00cc045017e006c0088095018602f404884c7055e146c115812107be030427480a103760ba4024838d0a3e0a840c08019007a0ebc0cf86b106221444023826d04e214540e5850e808f02f406080bf09d20bb4059839b067a12ec0a581570722142c28e837102b5006605f801b0022025405e80910096142417481bb071a147c0c082a1008a030c26382af0a3608ac09083df018213a405082e101660bc40e181b706f20dcc026835107660eb416c830b096a06241df83110626144411d820b01fe006406880470026140a025c011017a006c04a8091017e0ba40dd838d0a3e060415080450186131c157851b045604841ef80c109d20b8405981b7029e012c1bc8371009a0f0419e865d0332028c285819d0a39013605f80bd018213a413482730a2e013428e404b8036004404a80bd017e024417481bb071a147c157851b01420ebc0d84049808a02fc00d8011012a030c05e8091098e0abc28d822b02420f7c06084e9014202cc1ab80490a3e0a840c083bd096e1004136826904e6145428b851d06ca0134284803d029e0412024c045017e006c0088095018602f404884c7055e146c115812107be030427480b303760ba41ac834d00920d8c1b3851d0a2a0bec0ab8273053e0ea4200803d033e059c0d94049808a02fc00d8011012a030c05e8091098e0abc28d812107be030427480a10166070c0db850902fa053c024803d033e0c9c26180bb06460454283404985d206ec1ac834d07520bea022c01b0022025405f80bd01220b840db82b705760ae428b803d0a26017405f801b0022024404a80bd0572144c15d803d03760ba41998045030205f428f850900920e32022c0110036025404880bd017e0aec01e82b90a260cdc283819b063e030427482b70a2e013428e81570186131c157851b0456048405984968023030c05e82f1038600442698061055e006c0b5804b05ae09cc05980bd017e004428682a300be011401e82bb0802126c25481570186134c2b9839505fa063a022c01b02d6012c16b80bd017e004428682a305c202cc0db804500ea0de41b8811e80eb0bc40e18349017a004418f805f003605ac02582d704e602fc28682a301660114200849b0ae60b0404f4045803602f400882e1036e0adc15c856f0ad601d41978333008a0d741c082fa808b0f3c17682e103760ba4131835507660114120407585c206dc02ec37906e60e0c1c0805d06160bea02ec2e105e2086a025c05f017a004400d80bf00ea017402582b7057615bc026803c80bf02f400882f103860f7c02f405d817a004405f850d003605ac17681bf04da09a4138856d0ade159c026803d055e0b0403c83770716057c1bf83610ab61584076818500ba053c0d180b680f302f406184d3017e143400e81cb0ad101d605e80c309a60bc40e180618456017a025c01b017a02fc008850d054602cc20083ad096e11cc025405f869215ca025c01b017a02fc008850d054605ac05082ed037e012c1ab838a809702f405f850d03760ba40f68577071a0d842b6805f0495004600d816b018602f405980bf03760ba4060808f057a132c008803d07b20abc29d822b00960d641c681db06ae0c2c03a82d706c20d8c29a852900e60a7c1368061075a192c239828b049101d605f801b011e0abc29d82bd017a004401e83d90186132c11582e90376012c1c6835706b2076c185816b02ae09cc059868d072a0a0c137404b8022028405c404383760ba418381da802302fc00d808f05e2070c00883490a75004600d80bd01820044021807505ad010e06180bf011e132c292802d04560f7c15e816b016609cc02580430735012e05f81bb05d20a8414f82810a7e14d41c682510c81010e09e80ae8023004400d808f05c202fc0e181b700860de41b9837100f20b5c03d82a10a7e0ea40d5804a80f7006c0b580c3017e023c265822b057a02cc08f4079817a030403ac19d009a0202021c0c3017e023c265822b07be0af40b580b3063e0cc419a83370a6600bc025804305ae013429b826900f1010e1398042809702fc0dd82e905420a7c29f8535008b03f41c64043818602fc265822b02420f7c05984010936027a008c0c3017e006c04784cb012605ac05080bd035e069c05481a5034200f4292852f01ce067429d82d7045601d4009801107e6109406c81130ce20f3c143401b80360bc40e182c70182006c27e80450bea09cc0ab807d017e14e406184e3017a15c40df80b303860484115804b0086060c0c38099013a17242cf807b00261e7c2c8404b818213f406184e3017a15c405481a5034201d42da85cf002604942c840438086) (ReplayFast.packedGroup 6 0x200201cc30b0071008e01180c281bf0bfc3d3404584ae01140e881dd03fa0ec205dc20f005609140ea406980d20d4c17182db053a02ea04dc4791065017604d805c80e7095c03981d080bb017406ec40903b10366208840901f1028e0a383fb07e604c421280d501c2028a034c251083a01a40e74017839e07f40ee8016804f043401340d384aa2022012c30903e6085c01240cb82e204b2046c2f7011a0da40c98358818709441a7823c811f09d4047407d831a01f40da4023883a008c20f40c1858a0b240f940b7852602da05fc2ff0f990136171804c802b051c0b78014817b004c37f40978212171419c402183fe025c00580208177093412f823c804b086401240b981721ea4147879881730a2c14687a280e7065403940b785220092055c0550155017602c805c816b07fc14487f4815301540b6802680fb0b2c03e40a78212206c20140a3828e037204ac13b1032028405b836c811f093c012408d85ee0db2045c253039d02061aa801080ef097411a4001800205bc18a406f88ba1fbc206406d82c20392034c23103c10136037806c80931fcc0f24047861200e610380288067083c0858816806303dc00684308023094c008402f869e0944008c011047d00b60e881cf03fa1112008c0110071008e008802280530044023402580220092013c3f30fcd007e0518304803b09440544011802219ca00ac01d086d004e08483248023038c05e81bb036e03040088013010202e405381ce8027004400981bf018606ec0db8149016a094c00f8015004d007e17882e90391004600980bd018200a413080b50102029412980d9037606fc0a08145017e030c40f81c301ca0354008801f075500a600981bf017a06ec0db80c10292020417580b8803f18ac00380050c65004606c812b025e05940088295003e04cc0b88656803f06fc0dd81c3036e05c432d401380260bb40df81bb05e20ba40e181e101ca025400f813f009a01a200fc0c3017e06ec0e180d3103e040200bc20f0761004e06080bd0026020412d802f0052007c17682f1007e078402281cf01b209143498235005611f400b864d000e08e200bc0330c45004e0178029003e0bb417082f1038606dc016803f022e08840f0804501b2005c34980130c85005e0e181b7022e00c2009c1bf0386039417682f103c20e1c0e78245002e074c31580130cce043c34f4017818602f40bb80770056005c019c2150c5d00c60198642805f0bb417081bf017a06dc06082630292020200fc0490d2602f40608649003e020412d8629000e016417682f1047211f40f08232803f007c0248649005e1a4c02c8145050e198431f8629000e0fcc21287f901321a1200fc0490c921a4c0df81b70cfe00c40a486930092192433f8031028a007c3304031817a0304040825b0c52001c018401f8092192434980590c7e18a400383f3084a1fe400f8684805b00b40144049817e03040368257005f1a4c02c81bf017a02fc0db80c1005e01b402682450262198431f86290092096c0408145029204ac21e87dd0ff21a1401f80288093016417080c3017e0ba411a847d078604b40b2801104fe0a64116881f000a18ea017c6510d2600bc09b8688805f06ec0df814105d20bb412c802f048e1a2201ec3ab025900be05e80bf0a561574047808d040100b6417830b012900a61708048803f00fc065401d8fbe037a00ac68d05c20bc410e81b7007a190c07a80c3017a02fc00a82110cc2100c08484350fde007426884c9003e023c0f3401f85da0bc40fe81e10399007620184350fde042410880bd017e00bc283801f03ce07f400e8028803f09fc05d401581ea007c01681c703ca042423386610fca02f406083c503ae0054313402d805a030405e83c501ea07f4109801d0c72100c084842f0fba056406d402d817a02fc293802d0a25007e07a80c3017a02fc26f84d7099a042433080e703fa084c31c801f039a07740eb845f01160e5a073c08d0fe1025617081bb05d206dc04a40e385da0bc40f040138186030427c84df00261632065c2e105d20a74065409582ea025206cc05501b100ce06180bd00650366027864681a3042406d40cb802206ec0db817a8067155c06584dd00661352065c0c3017a046a05dc1bb036e02e60ba8010816f058c059c12701c902c602b83f2815f042c06d40ad819604b2055c3ab063902a61a78240814b0d3c128823e807302940e740238046081401c81fa814b074401182408147101c0a640a182760352025c05500950246117809080870d54021409b88b6117c3fb84270856026c405409f82da027202ec25d00ba08d423a847d0fba0f0c04d842a813b042c033409b826204a406a80e101b9017612e805d1015019e04d8131025a10f421f87dd0fc6019c06d409b81aa035c07080f501c6036a04cc3090031025614c8010812704340794049836e0ba40dd81790091021621a808481230b9416e8231053607d203fc1c107e601fa044c13b1032035407a80e11039021e08580ef07fa036a042c4430841020e14781e680830db4020836a80ff1fdc21a842080fb06a41bc407b8786108203cc30b03d5017e1f9805e80eb05b43ed406b82de03ca010c0fb0041018607d80f080bf10d4201402b901e08d2013c02700560ad4418405d8ff608d2026c0c1017e01aa025c16d075604d2024c29b0021)) (q (ReplayFast.packedGroup 6 0x20140088728803300a400c402d80561c82014c02f001f00b402d800f0182000c01a8001005211740424029840e077c01481dd006200dc0eb400f806a000c007830b00860a5403c882703f20b341998220801f030402880b3001e05bc03640198dba00643d240418dce00fc372401980321eca01ac0dd00b600ac059403380a201f2010c0d700420352018c1ef0b7a02940e6402d80021d1c17e8748804301040b180968033014c00383f7013611bc12284290089004600580650512018c008401582da01aa001c0030dba000c02a86bf000201fc00586ca8007000c02a806f00070304018806f0006000406883f3010e1e4c01780190069000e03780030002034402f83f3010e00541848099005a1c7438f80910e4500563db870101761ed2001c06f000600bc00080d1072e11bc0108033002a01c40ff80b903cd008637c86fd01221c0a001c069000201bc068839708de11f400186fd04d61bea001c0d1072e01c400184050e8200843cd407188de11f43d3826b0f3900ce3cb87910f2a00cc3c7406f8002030c03f4031800200bc02b8030807b05bc01e83e9087100c6027803080d7015401e4065851201640b7812d062a110c21f87ef0fc612c402281e900d60e9c11181070875004602c8236800300040088025803a1d62000c001004a004402dc3f10f7901360b6809d0f8d00961a682570129004600e800d004a000400e800d00b6004402a801d001a00fc026401180220074006807500ba1cca026c011013e1cba01ac7a50f62031c02b8090804b004c06040238f9601743e140158f321b6c37d87a100ae0362008c05502da003a000c001002a0194011820703fa004402680250262030401a806d815e1f52012c77500aa05b40078024809b019406b819500e1008e0008253039e019411881e10046013201ac0830796032a011c0e70115005600080110179000600080c5004600d2000c00d002a012c05f800100b205bc0564067810e083c22e87ef07ad012614480a90fde201407140358f9a004c0608059006a1f52022c28903cd00d60b7800f0e59008e011800d07fe004e40c80a10026049c036402380460032019c0050169008e0848089015e0fbc0b781090046019a015c1090066109c1fc80db07fa100a011c059084500560728770802704ec039400d8e261d6400987650102003400a805700561dba00ac01301be00340118211008a0aa40248770801b0054006875a802b1d5c06f80350ede00543b84035801202643ad4023807e0022009c7590012004c1848035001a0a543a88023063500d600480130612037c016c34f04a2008c17d80a7011e02dc046827b083d004e0048297002600fc009802d0eba0bf41308034805b024c084802d0ee601bc03540938ea200b418d40138eb6024c06680130edd03363aa80e90ea1024e04980e1005a1dbc00a877281271d44017831a805b094401640498422024a015c21104ba01240154001819e033400080e481d7117c23e807680fb01f43cc402780b2009a00fc215003d02b61f98439088602b2071c0e31065039e13e81e081cb0bfc3ea40bb82e60182052c65503a1024e0de8049848a00b2004c0090ed500d6052875e801300243ab403388be11bc206401784ba02ea004c035006605b402a8017041e0124049800880df01bc21a401784a6005c0e840e18ec600543b0401f800a007a019c03301c21d32019c03502da0a2c0198080806b00d43ad404980920f54114409380de10d4049406180c200141fa40d9800a024612e80d8806b1dac040800d0ee21d5c0b78034807702440f040358e26042c10a8437086a00d43664011869e004201bc20d04ed00d622e803b03ae00d40ee803703be1bc2071c245085902fe05f876481c300743b2407b87f201ea065c055019502f605e80df8ed20bf43b640ab81561e1a06ec7c905fa1f12013c16d004d0346068800700161af2068c6c9000a1bb2064c6eb000a1b1a007c10900cd002600486c3001e1b02004c009000e1c32063c6dd000a1bfa061c005000e1bba059c3ff0e59021e2128435010d025e06a80b301ad017e02f83fd012d03061f787aa817b0bfc18087d2815f0bf43eb40a9888610d405440ab85fa1e12054c16f07d5017602c805c80e701cc40c40a784060742047c20503a102061e3874e80fb014c39e40758e52020438840258e4e0bf4392401d804a007400486c4804b007406680c9014d007607082ff021202a43d5400d801a0d5414a830b0486090413a8023049e0074060802504c201f2006c0af007201d400686cd000a1bc203ac08f001a02c421a80ab00ea02f438c803f0e2d02f6047816d086d02be0068764811f1d5c006c0390019012e17f87aa8063015439f4019807e1eb2006c0310dd20c2c006801903c602c41f9805501be02bc387401981ee003421a88010e42038c397804b00321cc2018c03101860c2c05e87050dfe0d4414a808f0046003c02587088187030c02a804f0f4a1d04057c29506aa2082018c031017a00fc0638707085e02bc3ee80c901a1023e382808f0ddd02f605e870a811f0a54410407781ba01da018c10900ae00c200ec20305620a5400e8191011e0b2c11340e38e4202ac39940c78212031c07b870700ea1bfa070c2ff0e59030e00680c2818f103c21980ea818703dc02f40af8162109421a80af018e) (q (ReplayFast.packedGroup 4 0x1ec075402f80021b3c003802e8083004c1e8402780060004013803f8eee02443be402b80020062013c001007a1c6c013802a807b000c01bc0010f0500d6058808480570e5c23e845f00ee1e3200ac0150efd007e086801e8007000c0154033801e1dea018c00f0e9500be00c8738805b00ac0144011815600bc008402380021e02005c0c90046002a015c02f0155002e00586ba8053015c02787368047001c06440118826004400e801100020032008c08100461e0400880470de9004618180110efe015c014877d0db205b4030878a8053024400286d2804b01640244023802200861e987788033004c055401180221e0a00ac0010049004600080be801f012c0008756800700bc05e80018002000c01c8003000200a400781df01a600ea000c01100021d0c00a802907a600440008744802b00440008740802300443dc8011002a00a4011879a802b004400a80290f360004008803300990056007830308260d2c00c8011001e008409886e1000e005200cc79b00230064008802907a61eea008c01100320144015803f005a001c03f402d80ce1b92015c011003200a4028802b000e028c1e987d08057019c020805d0dc5006601687928023004400c87c100a200f400386de802300640148051005601fc00883d30e55004602880c50152) (ReplayFast.packedGroup 3 0xc00e800080070f1c000c003001a001401180010041000e00180370019001600680010156001c00a800d00021c6c00280130132002c01683f3001202140064009801a000401986f3003e1b3a003c00303be202413c80390075001600a800d000a000c000802b005100160068003000a001c00080350f05001e001800f007d0016002802f00610016003800d0006000400286d100861b62002c001000a00f400480430ded002600080470f0200940088788800f000c0048001004e00bc3c18001000e1b6436b801b002e008c10386d50082002a003c001000e010c00c873a8087)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13231 : (runProg 6 (evenMask 217) (s13231,get4 s13231 0) p13231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h13 h21 h50 h52 h66 h67 h75 h77 h85 h89 h98 h116 h118
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s13231 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1950 u34 34),Z3337,Z5785⟩,⟨(R u75 (R Z561 u73 73) 75),(R u13 Z2302 13),Z3756,(R Z6572 u99 99)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u50 (R u49 Z2531 49) 50),Z5053,(R Z6988 u89 89)⟩,⟨(R u32 Z1523 32),Z3037,Z5298,(R (R (R Z7606 u52 52) u83 83) u116 116)⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z2028 u71 71) u99 99),Z3462,(R Z5956 u68 68)⟩,⟨(R Z719 u77 77),(R u48 Z2351 48),Z3859,(R (R Z6660 u52 52) u116 116)⟩,⟨(R u32 Z1221 32),Z2795,Z5072,(R (R (R (R Z7122 u52 52) u71 71) u89 89) u116 116)⟩,⟨(R u32 Z1578 32),Z3109,Z5460,(R Z7710 u89 89)⟩⟩,⟨⟨Z372,(R (R Z2134 u73 73) u97 97),Z3559,(R Z6142 u71 71)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2408 48),Z3885,(R (R Z6731 u68 68) u71 71)⟩,⟨(R Z1356 u89 89),Z2864,Z5147,(R (R (R Z7242 u52 52) u89 89) u116 116)⟩,⟨(R u96 Z1654 96),Z3184,Z5576,(R (R (R Z7786 u52 52) u99 99) u116 116)⟩⟩,⟨⟨Z475,(R u75 Z2231 75),Z3654,(R (R Z6414 u83 83) u99 99)⟩,⟨Z989,(R u112 Z2476 112),Z4848,(R (R (R Z6857 u52 52) u68 68) u116 116)⟩,⟨(R u96 Z1456 96),Z2984,Z5247,Z7544⟩,⟨(R (R (R Z1869 u68 68) u99 99) u116 116),(R u112 (R u96 Z3300 96) 112),Z5723,(R (R (R Z1869 u68 68) u99 99) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1959,Z3388,Z5849⟩,⟨(R Z617 u68 68),Z2312,Z3761,(R Z6590 u99 99)⟩,⟨(R u21 Z1160 21),(R u113 Z2719 113),Z5060,(R (R Z7024 u52 52) u116 116)⟩,⟨(R u32 Z1534 32),Z3046,Z5306,(R (R (R Z7622 u52 52) u83 83) u116 116)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u48 Z2047 48),Z3510,(R (R Z5994 u68 68) u99 99)⟩,⟨(R u13 Z738 13),(R u48 Z2362 48),Z3863,(R (R Z6672 u52 52) u116 116)⟩,⟨Z1255,Z2818,Z5116,(R (R (R Z7152 u52 52) u71 71) u116 116)⟩,⟨(R u96 Z1602 96),Z3133,Z5508,(R Z7717 u89 89)⟩⟩,⟨⟨(R Z403 u71 71),Z2159,Z3566,(R Z6198 u99 99)⟩,⟨(R u50 Z899 50),(R u112 Z2432 112),Z4754,(R (R Z6753 u68 68) u89 89)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z2892 u116 116) u118 118),Z5185,(R (R Z7280 u52 52) u116 116)⟩,⟨(R u96 Z1658 96),Z3234,Z5603,(R (R Z7805 u52 52) u116 116)⟩⟩,⟨⟨Z501,(R u48 Z2249 48),Z3665,(R (R (R Z6428 u52 52) u83 83) u116 116)⟩,⟨(R u21 Z1044 21),(R u112 Z2480 112),Z4904,(R (R (R Z6895 u52 52) u71 71) u116 116)⟩,⟨(R u13 Z1476 13),(R Z2993 u114 114),Z5259,(R (R (R Z7552 u52 52) u116 116) u118 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z3317,Z5733,(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨Z152,Z1990,Z3399,Z5864⟩,⟨(R u13 Z628 13),Z2326,Z3823,Z6616⟩,⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z2748,Z5064,(R (R (R Z7047 u52 52) u71 71) u116 116)⟩,⟨(R u96 Z1557 96),Z3075,Z5368,(R (R Z7698 u89 89) u99 99)⟩⟩,⟨⟨Z310,(R u112 Z2067 112),Z3521,(R Z6024 u68 68)⟩,⟨(R (R Z774 u71 71) u77 77),(R u112 Z2385 112),Z3869,(R Z6686 u118 118)⟩,⟨Z1307,Z2828,Z5137,(R (R (R Z7160 u52 52) u71 71) u116 116)⟩,⟨(R u32 Z1631 32),Z3155,Z5533,(R (R (R Z7721 u52 52) u89 89) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z2170 98),Z3617,(R Z6214 u118 118)⟩,⟨Z920,(R u48 Z2458 48),Z4770,(R (R Z6811 u68 68) u83 83)⟩,⟨(R u32 Z1426 32),(R u113 Z2930 113),Z5203,(R (R Z7496 u83 83) u118 118)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3260,Z5671,(R (R Z7821 u52 52) u116 116)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u48 Z2260 48),Z3672,(R Z6446 u83 83)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R u112 Z2485 112),Z4926,(R (R Z6953 u52 52) u116 116)⟩,⟨(R u13 Z1485 13),Z2999,Z5263,(R (R Z7556 u52 52) u116 116)⟩,⟨Z1911,Z3323,Z5742,Z1911⟩⟩⟩,⟨⟨⟨Z247,Z2017,Z3437,(R Z5883 u71 71)⟩,⟨(R u13 Z677 13),(R Z2343 u77 77),Z3830,Z6644⟩,⟨(R u32 Z1215 32),(R u50 Z2752 50),Z5068,(R Z7093 u71 71)⟩,⟨(R u32 Z1573 32),(R Z3103 u116 116),Z5427,(R Z7705 u89 89)⟩⟩,⟨⟨Z356,(R (R Z2109 u33 33) u57 57),Z3528,(R Z6050 u83 83)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2403 48),Z3879,Z6712⟩,⟨Z1333,Z2834,Z5143,(R (R (R Z7221 u52 52) u83 83) u116 116)⟩,⟨(R u96 Z1647 96),Z3163,Z5540,(R (R (R Z7770 u52 52) u99 99) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z2185,Z3644,(R (R Z6380 u52 52) u116 116)⟩,⟨(R (R Z957 u3 3) u17 17),(R u48 Z2471 48),Z4779,(R (R Z6816 u68 68) u83 83)⟩,⟨(R u96 Z1444 96),Z2958,Z5230,(R (R (R Z7533 u52 52) u99 99) u116 116)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R u48 (R u32 Z3274 32) 48),Z5704,(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u75 Z545 75),(R u112 Z2279 112),Z3703,(R Z6524 u89 89)⟩,⟨(R u21 Z1102 21),(R u113 Z2515 113),Z4971,(R (R Z6983 u89 89) u99 99)⟩,⟨(R (R Z1515 u77 77) u89 89),Z3018,Z5267,(R (R (R (R Z7582 u52 52) u83 83) u89 89) u116 116)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3328,Z5746,(R (R Z1922 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u98 Z1951 98),Z3339,Z5813⟩,⟨(R Z588 u11 11),(R u13 Z2304 13),Z3758,(R (R (R Z6580 u52 52) u99 99) u116 116)⟩,⟨(R Z1147 u118 118),(R u113 Z2612 113),Z5057,(R Z6990 u89 89)⟩,⟨(R u32 Z1531 32),Z3042,Z5303,(R (R (R Z7612 u52 52) u83 83) u116 116)⟩⟩,⟨⟨Z289,(R u48 Z2032 48),Z3500,(R (R Z5958 u68 68) u71 71)⟩,⟨(R Z720 u77 77),(R u48 Z2352 48),Z3860,(R (R Z6664 u52 52) u116 116)⟩,⟨(R u96 Z1229 96),Z2796,Z5083,(R (R Z7126 u71 71) u89 89)⟩,⟨(R u32 Z1579 32),Z3115,Z5484,(R Z7711 u89 89)⟩⟩,⟨⟨Z377,(R (R Z2135 u73 73) u97 97),Z3560,(R (R (R Z6146 u52 52) u71 71) u116 116)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2411 48),Z3886,(R (R Z6734 u68 68) u71 71)⟩,⟨Z1359,(R Z2865 u52 52),Z5173,(R (R Z7266 u52 52) u116 116)⟩,⟨(R u96 Z1655 96),(R Z3208 u118 118),Z5579,(R (R Z7797 u52 52) u116 116)⟩⟩,⟨⟨Z479,(R Z2236 u99 99),Z3656,(R (R Z6416 u83 83) u99 99)⟩,⟨(R Z1015 u52 52),(R u112 Z2477 112),Z4854,(R (R (R Z6863 u52 52) u68 68) u116 116)⟩,⟨(R u96 Z1457 96),Z2985,Z5253,Z7545⟩,⟨Z1871,(R u112 (R u96 Z3306 96) 112),Z5728,Z1871⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1974 u118 118),Z3394,Z5855⟩,⟨(R u13 Z619 13),(R u13 Z2313 13),Z3762,(R Z6600 u99 99)⟩,⟨(R u21 Z1161 21),(R u113 Z2724 113),Z5061,(R (R Z7025 u52 52) u116 116)⟩,⟨(R u32 Z1535 32),Z3047,Z5309,(R (R Z7625 u83 83) u118 118)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u48 Z2050 48),Z3512,(R (R (R Z6006 u52 52) u68 68) u116 116)⟩,⟨(R u13 Z739 13),(R u48 Z2364 48),Z3864,(R Z6676 u118 118)⟩,⟨(R (R Z1278 u17 17) u57 57),Z2821,Z5120,(R Z7157 u71 71)⟩,⟨(R u96 Z1607 96),Z3152,Z5521,(R (R (R (R Z7718 u52 52) u89 89) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),(R Z2162 u34 34),Z3613,Z6202⟩,⟨(R u50 Z901 50),(R u112 Z2433 112),Z4757,(R (R (R Z6758 u52 52) u68 68) u116 116)⟩,⟨(R u32 Z1419 32),(R u113 Z2921 113),Z5186,(R (R Z7490 u83 83) u89 89)⟩,⟨(R u98 Z1749 98),Z3235,Z5649,(R (R Z7806 u52 52) u116 116)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u48 Z2254 48),Z3666,(R (R Z6432 u83 83) u118 118)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u112 Z2482 112),Z4910,(R Z6904 u83 83)⟩,⟨(R u13 Z1482 13),(R Z2994 u114 114),Z5260,(R (R Z7553 u52 52) u116 116)⟩,⟨Z1899,Z3319,Z5738,Z1899⟩⟩⟩,⟨⟨⟨Z158,Z1993,Z3433,Z5865⟩,⟨(R u13 Z631 13),Z2332,Z3827,(R (R Z6630 u52 52) u116 116)⟩,⟨(R (R Z1196 u83 83) u85 85),Z2749,Z5065,(R (R (R Z7089 u52 52) u71 71) u116 116)⟩,⟨(R u96 Z1558 96),(R Z3077 u52 52),Z5391,(R (R (R (R Z7699 u52 52) u89 89) u99 99) u116 116)⟩⟩,⟨⟨Z320,Z2083,Z3522,Z6034⟩,⟨Z777,(R u112 Z2386 112),Z3874,Z6692⟩,⟨Z1315,Z2830,Z5140,(R (R (R Z7161 u52 52) u71 71) u116 116)⟩,⟨(R u32 Z1642 32),Z3156,Z5534,(R (R (R Z7722 u52 52) u89 89) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z2171 98),Z3618,(R Z6216 u118 118)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u48 Z2461 48),Z4773,(R (R (R (R Z6812 u52 52) u68 68) u83 83) u116 116)⟩,⟨(R u32 Z1430 32),(R u113 Z2933 113),Z5211,(R Z7498 u83 83)⟩,⟨Z1770,Z3261,Z5679,(R (R (R Z7834 u52 52) u116 116) u118 118)⟩⟩,⟨⟨(R Z511 u66 66),(R u48 Z2261 48),Z3677,(R (R (R Z6510 u52 52) u89 89) u116 116)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R u112 Z2487 112),Z4929,(R (R Z6960 u83 83) u89 89)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z3005,Z5264,(R Z7560 u118 118)⟩,⟨(R Z1918 u97 97),Z3325,Z5743,(R Z1918 u97 97)⟩⟩⟩,⟨⟨⟨Z261,(R Z2024 u99 99),Z3439,Z5887⟩,⟨(R u13 Z678 13),(R Z2344 u77 77),Z3831,Z6652⟩,⟨(R u32 Z1216 32),(R u50 Z2753 50),Z5069,(R (R (R (R Z7101 u52 52) u71 71) u83 83) u116 116)⟩,⟨(R u32 Z1574 32),(R Z3104 u116 116),Z5430,(R (R (R Z7706 u52 52) u89 89) u116 116)⟩⟩,⟨⟨Z357,Z2110,Z3533,(R Z6066 u99 99)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2404 48),Z3880,(R (R Z6718 u68 68) u83 83)⟩,⟨Z1353,Z2835,Z5144,(R Z7225 u83 83)⟩,⟨(R u96 Z1650 96),Z3165,Z5541,(R (R (R Z7776 u52 52) u99 99) u116 116)⟩⟩,⟨⟨Z459,Z2189,Z3647,Z6398⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2473 112),Z4793,(R (R Z6831 u68 68) u89 89)⟩,⟨(R u96 Z1446 96),Z2959,Z5236,(R (R Z7540 u52 52) u116 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R u48 (R u32 Z3280 32) 48),Z5706,(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u75 (R u67 Z546 67) 75),(R u112 Z2285 112),Z3704,(R Z6528 u89 89)⟩,⟨(R u21 Z1105 21),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5001,(R Z6984 u89 89)⟩,⟨(R (R Z1516 u77 77) u85 85),Z3031,Z5269,(R (R Z7584 u83 83) u89 89)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3331,Z5748,(R (R Z1923 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u98 Z1955 98),Z3372,Z5816⟩,⟨(R Z590 u11 11),(R u13 Z2305 13),Z3759,(R Z6586 u99 99)⟩,⟨Z1148,(R (R (R Z2626 u83 83) u99 99) u116 116),Z5058,(R (R Z7016 u52 52) u116 116)⟩,⟨(R u32 Z1532 32),Z3043,Z5304,(R (R (R (R Z7618 u52 52) u83 83) u116 116) u118 118)⟩⟩,⟨⟨Z293,(R u48 Z2039 48),Z3505,(R Z5964 u68 68)⟩,⟨(R Z721 u77 77),(R u48 Z2360 48),Z3861,(R (R Z6668 u52 52) u116 116)⟩,⟨(R u96 Z1232 96),Z2797,Z5104,(R (R Z7147 u71 71) u118 118)⟩,⟨(R u32 Z1580 32),Z3121,Z5487,(R (R (R Z7712 u52 52) u89 89) u116 116)⟩⟩,⟨⟨Z378,Z2136,Z3561,(R (R (R Z6148 u52 52) u71 71) u116 116)⟩,⟨Z883,(R u112 Z2428 112),Z4745,(R (R (R (R Z6742 u52 52) u68 68) u71 71) u116 116)⟩,⟨Z1360,(R Z2866 u52 52),Z5183,(R (R Z7272 u52 52) u116 116)⟩,⟨(R u96 Z1656 96),(R Z3210 u118 118),Z5585,(R (R (R Z7803 u52 52) u116 116) u118 118)⟩⟩,⟨⟨Z497,(R u48 Z2243 48),Z3660,(R Z6424 u83 83)⟩,⟨(R (R (R Z1040 u68 68) u83 83) u116 116),(R u112 Z2478 112),Z4860,(R (R (R Z6870 u52 52) u68 68) u116 116)⟩,⟨Z1466,Z2988,Z5257,(R (R Z7546 u52 52) u116 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R u112 (R u96 Z3309 96) 112),Z5730,(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1977,Z3395,Z5856⟩,⟨(R u13 Z621 13),(R u13 Z2314 13),Z3763,(R (R Z6606 u52 52) u116 116)⟩,⟨(R u21 Z1164 21),(R u50 Z2745 50),Z5062,(R Z7039 u71 71)⟩,⟨(R u96 Z1549 96),Z3048,Z5332,(R Z7628 u83 83)⟩⟩,⟨⟨Z308,(R u112 Z2058 112),Z3515,(R (R (R Z6008 u52 52) u68 68) u116 116)⟩,⟨(R u13 Z740 13),(R u112 Z2375 112),Z3866,(R Z6680 u118 118)⟩,⟨(R (R Z1279 u17 17) u57 57),Z2822,Z5122,(R (R (R (R Z7158 u52 52) u71 71) u116 116) u118 118)⟩,⟨(R u32 Z1628 32),Z3153,Z5526,(R (R (R Z7719 u52 52) u89 89) u116 116)⟩⟩,⟨⟨(R Z405 u68 68),Z2165,Z3615,(R (R Z6210 u52 52) u116 116)⟩,⟨(R u50 Z902 50),(R u112 Z2435 112),Z4760,(R (R (R Z6800 u52 52) u68 68) u116 116)⟩,⟨(R u32 Z1420 32),(R u113 Z2924 113),Z5189,(R Z7494 u83 83)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3236,Z5657,(R (R (R Z7818 u52 52) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u48 Z2255 48),Z3668,(R Z6436 u83 83)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R u112 Z2483 112),Z4916,(R Z6906 u89 89)⟩,⟨(R u21 (R u13 Z1483 13) 21),(R Z2996 u114 114),Z5261,(R (R Z7554 u52 52) u116 116)⟩,⟨Z1900,Z3320,Z5740,Z1900⟩⟩⟩,⟨⟨⟨Z159,Z1996,Z3434,Z5870⟩,⟨(R u13 Z634 13),Z2338,Z3828,(R (R Z6632 u52 52) u116 116)⟩,⟨(R (R Z1198 u71 71) u85 85),Z2750,Z5066,(R (R Z7090 u71 71) u118 118)⟩,⟨(R u96 Z1559 96),(R Z3078 u52 52),Z5414,(R (R (R Z7700 u89 89) u99 99) u118 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z2107 u33 33) u57 57),Z3524,Z6046⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2389 112),Z3875,Z6704⟩,⟨Z1316,Z2831,Z5141,Z7208⟩,⟨(R u96 Z1643 96),Z3157,Z5537,(R (R Z7723 u89 89) u118 118)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),(R u98 Z2176 98),Z3619,Z6222⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 Z2466 48),Z4774,(R (R (R Z6813 u68 68) u83 83) u118 118)⟩,⟨(R u32 Z1431 32),(R u113 Z2936 113),Z5217,(R Z7499 u83 83)⟩,⟨(R (R Z1786 u33 33) u51 51),Z3262,Z5692,(R (R (R Z7836 u52 52) u116 116) u118 118)⟩⟩,⟨⟨(R u75 (R u67 Z543 67) 75),(R u112 Z2269 112),Z3699,(R (R (R Z6512 u52 52) u89 89) u116 116)⟩,⟨Z1095,(R u113 Z2511 113),Z4931,(R (R (R Z6965 u52 52) u83 83) u116 116)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z3006,Z5265,Z7565⟩,⟨(R (R Z1919 u69 69) u97 97),Z3326,Z5744,(R (R Z1919 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z2025 u71 71) u99 99),Z3452,Z5951⟩,⟨(R u13 Z679 13),(R Z2345 u77 77),Z3832,(R (R (R Z6656 u52 52) u116 116) u118 118)⟩,⟨(R u32 Z1218 32),Z2754,Z5070,(R (R (R Z7119 u71 71) u89 89) u99 99)⟩,⟨(R u32 Z1575 32),Z3105,Z5453,(R (R Z7707 u89 89) u118 118)⟩⟩,⟨⟨Z359,(R Z2130 u97 97),Z3555,(R (R Z6080 u52 52) u116 116)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2405 48),Z3881,(R (R Z6720 u68 68) u89 89)⟩,⟨(R Z1354 u89 89),Z2837,Z5145,(R Z7240 u89 89)⟩,⟨(R u96 Z1651 96),Z3181,Z5543,(R (R (R (R Z7782 u52 52) u99 99) u116 116) u118 118)⟩⟩,⟨⟨Z471,Z2203,Z3649,Z6400⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2474 112),Z4816,(R (R (R (R Z6833 u52 52) u68 68) u89 89) u116 116)⟩,⟨(R u96 Z1450 96),Z2978,Z5240,(R Z7541 u118 118)⟩,⟨Z1818,(R u48 (R u32 Z3283 32) 48),Z5707,Z1818⟩⟩,⟨⟨(R u75 (R u67 Z547 67) 75),(R u112 Z2286 112),Z3706,(R Z6532 u89 89)⟩,⟨Z1121,(R u50 (R u49 Z2527 49) 50),Z5007,(R Z6985 u89 89)⟩,⟨(R u32 Z1520 32),Z3032,Z5287,(R (R Z7586 u83 83) u89 89)⟩,⟨Z1924,Z3333,Z5749,Z1924⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u98 Z1957 98),Z3385,Z5834⟩,⟨Z591,(R u13 Z2311 13),Z3760,(R Z6588 u99 99)⟩,⟨(R u21 Z1149 21),(R u113 Z2718 113),Z5059,(R (R Z7023 u52 52) u116 116)⟩,⟨(R u32 Z1533 32),Z3045,Z5305,(R (R (R Z7620 u52 52) u83 83) u116 116)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u48 Z2045 48),Z3506,(R (R Z5978 u68 68) u83 83)⟩,⟨Z723,(R u48 Z2361 48),Z3862,(R (R Z6670 u52 52) u116 116)⟩,⟨(R u96 Z1238 96),Z2807,Z5107,(R Z7149 u71 71)⟩,⟨(R u32 Z1582 32),(R (R Z3130 u53 53) u57 57),Z5505,(R (R Z7713 u89 89) u118 118)⟩⟩,⟨⟨Z379,Z2146,Z3564,(R Z6190 u89 89)⟩,⟨(R u50 Z896 50),(R u112 Z2429 112),Z4751,(R (R Z6751 u68 68) u83 83)⟩,⟨Z1375,(R Z2890 u118 118),Z5184,(R (R (R Z7278 u52 52) u116 116) u118 118)⟩,⟨(R u96 Z1657 96),Z3222,Z5597,(R (R Z7804 u52 52) u116 116)⟩⟩,⟨⟨Z498,(R u48 Z2248 48),Z3663,(R (R (R Z6426 u52 52) u83 83) u116 116)⟩,⟨(R (R Z1041 u68 68) u116 116),(R u112 Z2479 112),Z4900,(R (R (R Z6872 u52 52) u68 68) u116 116)⟩,⟨(R u13 Z1472 13),Z2991,Z5258,(R Z7547 u118 118)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R u112 (R u96 Z3310 96) 112),Z5731,(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1989,Z3397,Z5859⟩,⟨(R u13 Z622 13),(R u13 Z2315 13),Z3764,(R (R Z6608 u52 52) u116 116)⟩,⟨Z1167,(R u50 Z2746 50),Z5063,(R (R Z7042 u71 71) u89 89)⟩,⟨(R u96 Z1556 96),Z3050,Z5362,(R (R Z7697 u89 89) u99 99)⟩⟩,⟨⟨Z309,(R u112 Z2061 112),Z3519,(R Z6014 u68 68)⟩,⟨(R Z749 u11 11),(R u112 Z2376 112),Z3868,(R Z6684 u118 118)⟩,⟨(R (R Z1280 u17 17) u57 57),Z2827,Z5127,(R (R (R Z7159 u52 52) u71 71) u116 116)⟩,⟨(R u32 Z1629 32),Z3154,Z5529,(R (R (R Z7720 u52 52) u89 89) u116 116)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R u98 Z2167 98),Z3616,(R (R Z6212 u52 52) u116 116)⟩,⟨(R u50 Z903 50),(R u48 Z2457 48),Z4763,(R (R (R Z6807 u68 68) u83 83) u89 89)⟩,⟨(R u32 Z1425 32),(R u113 Z2927 113),Z5202,(R (R (R Z7495 u52 52) u83 83) u116 116)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3248,Z5658,(R (R Z7820 u52 52) u116 116)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u48 Z2259 48),Z3670,(R Z6444 u83 83)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R u112 Z2484 112),Z4923,(R (R Z6911 u52 52) u116 116)⟩,⟨(R u21 Z1484 21),(R Z2998 u114 114),Z5262,(R (R Z7555 u52 52) u116 116)⟩,⟨Z1905,Z3321,Z5741,Z1905⟩⟩⟩,⟨⟨⟨Z161,Z2006,Z3436,Z5871⟩,⟨(R u13 Z676 13),Z2342,Z3829,Z6640⟩,⟨(R (R Z1199 u71 71) u83 83),(R u50 Z2751 50),Z5067,(R Z7091 u71 71)⟩,⟨(R u96 Z1560 96),Z3101,Z5423,(R (R Z7704 u89 89) u99 99)⟩⟩,⟨⟨Z354,(R (R Z2108 u33 33) u57 57),Z3525,Z6048⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2402 48),Z3878,Z6708⟩,⟨Z1317,Z2833,Z5142,(R Z7220 u83 83)⟩,⟨(R u96 Z1646 96),Z3158,Z5538,(R Z7729 u89 89)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R u98 Z2182 98),Z3620,Z6230⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 Z2467 48),Z4776,(R (R Z6814 u68 68) u83 83)⟩,⟨(R u32 Z1432 32),Z2946,Z5225,(R (R (R Z7516 u52 52) u89 89) u116 116)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3264,Z5701,(R (R Z7841 u52 52) u116 116)⟩⟩,⟨⟨(R u75 Z544 75),(R u112 Z2273 112),Z3701,(R (R Z6516 u89 89) u118 118)⟩,⟨(R u21 Z1101 21),(R u113 Z2512 113),Z4932,(R Z6969 u83 83)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3009,Z5266,(R (R Z7581 u83 83) u89 89)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3327,Z5745,(R (R Z1920 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨Z265,(R Z2027 u71 71),Z3460,(R Z5954 u68 68)⟩,⟨Z697,(R u48 Z2349 48),Z3854,(R (R Z6658 u52 52) u116 116)⟩,⟨(R u32 Z1219 32),Z2787,Z5071,(R (R Z7121 u71 71) u89 89)⟩,⟨(R u32 Z1576 32),Z3108,Z5459,(R Z7709 u89 89)⟩⟩,⟨⟨Z360,(R (R Z2133 u73 73) u97 97),Z3557,(R (R Z6134 u71 71) u99 99)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2407 48),Z3882,(R (R (R Z6725 u52 52) u68 68) u116 116)⟩,⟨(R Z1355 u89 89),Z2838,Z5146,(R Z7241 u89 89)⟩,⟨(R u96 Z1653 96),Z3182,Z5574,(R (R (R Z7784 u52 52) u99 99) u116 116)⟩⟩,⟨⟨Z472,Z2218,Z3651,(R (R Z6408 u83 83) u89 89)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2475 112),Z4818,(R (R (R (R Z6850 u52 52) u68 68) u99 99) u116 116)⟩,⟨(R u96 Z1452 96),Z2979,Z5242,Z7543⟩,⟨(R (R Z1844 u34 34) u52 52),(R u48 (R u32 Z3284 32) 48),Z5721,(R (R Z1844 u34 34) u52 52)⟩⟩,⟨⟨(R u75 Z548 75),Z2295,Z3708,(R Z6570 u99 99)⟩,⟨(R (R Z1143 u85 85) u118 118),(R u50 (R u49 Z2529 49) 50),Z5030,(R (R (R Z6986 u52 52) u89 89) u116 116)⟩,⟨(R u32 Z1522 32),Z3035,Z5293,(R (R (R (R Z7599 u52 52) u83 83) u99 99) u116 116)⟩,⟨Z1934,Z3335,Z5752,Z1934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13231 ok13231)
