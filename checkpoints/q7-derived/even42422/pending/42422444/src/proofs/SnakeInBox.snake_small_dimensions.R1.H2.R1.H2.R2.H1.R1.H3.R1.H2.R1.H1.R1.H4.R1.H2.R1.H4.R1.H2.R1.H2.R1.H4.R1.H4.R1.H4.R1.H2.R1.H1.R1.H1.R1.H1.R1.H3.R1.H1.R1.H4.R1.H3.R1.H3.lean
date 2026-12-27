import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s26886 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 6862945485923151052828) (lf 1138823) (lf 1138823)) (node (lf 105015105872015) (lf 909805195020632078) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 134151559610406) (lf 7583965201) (lf 7583965201)) (lf 2023543)) (node (node (lf 43433863553039) (lf 8043591159733843034158) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 9224470993237368012814) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 127557442535506) (lf 118211661586583) (lf 118211661586583)) (lf 140204511772862)) (node (node (lf 10330573028833030774806) (lf 11006910500) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564861) (lf 1126010965704917012) (lf 1564861) (lf 1564861)) (lf 14832853197) (lf 3547567)) (node (node (lf 3020234789) (lf 7453160222693544607756) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 9076545766473557393434) (lf 1663051) (lf 1663051)) (lf 128108608430249) (lf 3187075))) (node (node (node (lf 1630343) (lf 7896044218846057807900) (lf 1630343) (lf 1630343)) (node (lf 11879686313) (lf 7305604285601620901902) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 8707809066472044118084) (lf 185823505596499) (lf 185823505596499)) (lf 140204310192311)) (node (node (lf 82209907429036952849072140) (lf 10805583892) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341787) (lf 891797393312530452) (lf 4228341787) (lf 4228341787)) (lf 14564384969) (lf 3244303)) (node (node (lf 120409073868939) (lf 945864784204152902) (lf 120409073868939) (lf 120409073868939)) (node (lf 5704851525) (lf 7231817313704694988822) (lf 5704851525) (lf 5704851525)) (lf 14967070927) (lf 3391821)) (node (node (lf 127005875364007) (lf 90169349013516) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 8707809043382299934746) (lf 1679437) (lf 1679437)) (lf 876619) (lf 8043465042451602014224))) (node (node (node (lf 109962438312070) (lf 6715398556030482104350) (lf 109962438312070) (lf 109962438312070)) (node (lf 133053390700690) (lf 107761669537806) (lf 133053390700690) (lf 133053390700690)) (node (lf 64327135043605) (lf 111063962566726) (lf 64327135043605) (lf 64327135043605)) (lf 136905775456441)) (node (node (lf 1946361877) (lf 882794047180668942) (lf 1946361877) (lf 1946361877)) (node (lf 12685107373) (lf 1107975676205760532) (lf 12685107373) (lf 12685107373)) (lf 67626341195803) (lf 3522841)) (node (node (lf 846764701413228684) (lf 1108000967859552338) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127007486189767) (lf 7748515298953851863062) (lf 127007486189767) (lf 127007486189767)) (lf 1827025) (lf 3440993)) (node (node (lf 128105521160359) (lf 9076680866765797359628) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871693) (lf 7748515306650433257508) (lf 130305886871693) (lf 130305886871693)) (lf 62129722695761) (lf 8043618164838932889616))) (node (node (node (lf 5167751181) (lf 8855274911780210950174) (lf 5167751181) (lf 5167751181)) (node (lf 12416639143) (lf 8707809036785230168078) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 8707809069770579001418) (lf 1761367) (lf 1761367)) (lf 140204578660539)) (node (node (lf 1252047979033116695) (lf 1318932) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341855) (lf 1098986069003108372) (lf 8523341855) (lf 8523341855)) (lf 138003407855819) (lf 3457321)) (node (node (lf 122606218043535) (lf 738667307118788620) (lf 122606218043535) (lf 122606218043535)) (node (lf 12101532535098593321028) (lf 9224281846451064619030) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 133056612319426) (lf 3482023)) (node (node (lf 7315365933) (lf 9002956940865608237068) (lf 7315365933) (lf 7315365933)) (node (lf 114912858300615) (lf 7305793449980110340134) (lf 114912858300615) (lf 114912858300615)) (lf 16577880275) (lf 8043744270026546003992)))) (node (node (node (node (lf 1597579) (lf 6862972507520915324956) (lf 1597579) (lf 1597579)) (node (lf 104465417232526) (lf 1098956382188765198) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448465) (lf 7748524331441874059332) (lf 14027448465) (lf 14027448465)) (lf 1684412239320891446)) (node (node (lf 113809185431691) (lf 7896134300734210031662) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639145) (lf 882787994900283412) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 134154512400466) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056889)) (node (node (lf 1269787) (lf 945847192018108454) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 1098993765584617492) (lf 1548465) (lf 1548465)) (lf 1810645) (lf 3227975)) (node (node (lf 11544101029) (lf 9224047653772882788364) (lf 11544101029) (lf 11544101029)) (node (lf 1486246156383649867) (lf 107762474844186) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 136904835670185) (lf 3309947))) (node (node (node (lf 11208417415) (lf 9371783744745506291740) (lf 11208417415) (lf 11208417415)) (node (lf 16174686377) (lf 9224065669270903930894) (lf 16174686377) (lf 16174686377)) (node (lf 8043744303020015894674) (lf 127556503011396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372063017957968232630)) (node (node (lf 97316511015053) (lf 88520081440780) (lf 97316511015053) (lf 97316511015053)) (node (lf 16845873339) (lf 1062934181702746132) (lf 16845873339) (lf 16845873339)) (lf 16711885013) (lf 3457297)) (node (node (lf 8043618172539944263818) (lf 1126008769299300422) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 954875284611965122) (lf 84672461881366) (lf 954875284611965122) (lf 954875284611965122)) (lf 17114587351) (lf 3162451)) (node (node (lf 1035927981128999046) (lf 7453232280287582666764) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 59929625469003) (lf 9224434971037418749978) (lf 59929625469003) (lf 59929625469003)) (lf 137454793089226) (lf 7600761199080276983824))) (node (node (node (lf 13624254603) (lf 8043564129339985739806) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950966136852) (lf 7453376396575170412558) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311307530437) (lf 8707809067571555745862) (lf 119311307530437) (lf 119311307530437)) (lf 1121530463204868280)) (node (node (lf 5704458261) (lf 10805690382) (lf 5704458261) (lf 5704458261)) (node (lf 12685058205) (lf 909818389160312852) (lf 12685058205) (lf 12685058205)) (lf 67626072629275) (lf 3391773)) (node (node (lf 17044242358287) (lf 16510099574) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466157489772093634) (lf 9224254824853300346902) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1810593) (lf 3539297)) (node (node (lf 12416524453) (lf 8707754992490189996044) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629957) (lf 8707755005684329529380) (lf 130306960629957) (lf 130306960629957)) (lf 111225898279994892218925104) (lf 5829873772398985314328))) (node (node (node (lf 112709673787531) (lf 7600977379558972555294) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669479) (lf 9224317870850037137422) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 9224317903835385970762) (lf 47834326425623) (lf 47834326425623)) (lf 16846266589)) (node (node (lf 100615985488007) (lf 10805755926) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325179) (lf 945864778902454292) (lf 17114325179) (lf 17114325179)) (lf 9224371956933029675210) (lf 3244331)) (node (node (lf 8191210140627843104910) (lf 909804095509004300) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512069) (lf 9224434968838395494422) (lf 13490512069) (lf 13490512069)) (lf 16577781959) (lf 3277173)) (node (node (lf 103915460010125) (lf 129751768203276) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 9076680881059448520742) (lf 113813078204559) (lf 113813078204559)) (lf 1990867) (lf 6641539521041959993372)))) (node (node (node (node (lf 303117) (lf 6862999529118679597084) (lf 303117) (lf 303117)) (node (lf 3288703017) (lf 7231799294908138962958) (lf 3288703017) (lf 3288703017)) (node (lf 16174948553) (lf 9224263857341322543172) (lf 16174948553) (lf 16174948553)) (lf 140204444672231)) (node (node (lf 113810124955787) (lf 8043744286519220420662) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622745) (lf 1044917583901540372) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 135255500439656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3318163)) (node (node (lf 50031738740763) (lf 1107976778603741222) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 15838576660) (lf 1450145) (lf 1450145)) (lf 1826911) (lf 3424585)) (node (node (lf 1324087980348211239) (lf 9076491715581447454732) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 129207314784459) (lf 7748524308352129875994) (lf 129207314784459) (lf 129207314784459)) (lf 1117020816129196200) (lf 3441023))) (node (node (node (lf 13490069639) (lf 8855419025868775440412) (lf 13490069639) (lf 13490069639)) (node (lf 16308953269) (lf 7748371179367729233934) (lf 16308953269) (lf 16308953269)) (node (lf 1744981) (lf 135253084520516) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 14026940557) (lf 891801246301208588) (lf 14026940557) (lf 14026940557)) (node (lf 1126004373065261210) (lf 1125984577425457172) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16711884953) (lf 3277079)) (node (node (lf 15944730714125) (lf 1044946175029739594) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 7305649325995941199894) (lf 1630279) (lf 1630279)) (lf 17114587295) (lf 3293523)) (node (node (lf 10920940896786848227364) (lf 9076545758776975998988) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 114912724082885) (lf 7231871364596804927524) (lf 114912724082885) (lf 114912724082885)) (lf 13429734148749316948012) (lf 7526983229984559317008))) (node (node (node (lf 909811796654784651) (lf 7600878300367170224158) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16443220149) (lf 108861181181966) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319301) (lf 129755660517446) (lf 134704470319301) (lf 134704470319301)) (lf 1702429936633856058)) (node (node (lf 5704687637) (lf 107756703195156) (lf 5704687637) (lf 5704687637)) (node (lf 4228341815) (lf 1098969576328445972) (lf 4228341815) (lf 4228341815)) (lf 138003542139083) (lf 3490079)) (node (node (lf 52228882915343) (lf 7453124193896525578252) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466157489704943750) (lf 9076689879462610255894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 999920078052524192) (lf 3260771)) (node (node (lf 1342130966965370924) (lf 7748542315054057996300) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8707854109071898132676) (lf 9224281854147646013476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132506990543024) (lf 6862900447727854010392))) (node (node (node (lf 774704907479523466) (lf 8043735266125826129950) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12282290327) (lf 9076842997451894620174) (lf 12282290327) (lf 12282290327)) (node (lf 135804250415315) (lf 9224416983027188301898) (lf 135804250415315) (lf 135804250415315)) (lf 137455329837244)) (node (node (lf 6715326495144419672198) (lf 891801247240732698) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226783) (lf 1107994367903711252) (lf 12819226783) (lf 12819226783)) (lf 9224362949183415074970) (lf 3391797)) (node (node (lf 270365) (lf 9395404812) (lf 270365) (lf 270365)) (node (lf 15638012103) (lf 7231862351899992031258) (lf 15638012103) (lf 15638012103)) (lf 1908841) (lf 3277175)) (node (node (lf 1062952877965025444) (lf 135249326424076) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8191291231262545068174) (lf 111061815083046) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1675405039931916340) (lf 7526983236581629083676)))) (node (node (node (node (lf 565285) (lf 8043600157037493141532) (lf 565285) (lf 565285)) (node (lf 11879702701) (lf 82472901722126) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 111063828348996) (lf 50033618231379) (lf 50033618231379)) (lf 136905775308983)) (node (node (lf 7600842263877932630150) (lf 8855419042361449857082) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622809) (lf 1125982378402168852) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 9224480052113669275756) (lf 5973385241) (lf 5973385241)) (lf 3514795)) (node (node (lf 120409073885339) (lf 945863684692525124) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663171) (lf 16509747220) (lf 1663171) (lf 1663171)) (lf 6376087583) (lf 3244363)) (node (node (lf 100617059377319) (lf 7305649320498383061004) (lf 100617059377319) (lf 100617059377319)) (node (lf 8043708269824413548682) (lf 9224263834251578359834) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7315742795) (lf 878304192388087836))) (node (node (node (lf 13490266265) (lf 8043537107742221467678) (lf 13490266265) (lf 13490266265)) (node (lf 16308986003) (lf 7453367389375915655182) (lf 16308986003) (lf 16308986003)) (node (lf 64327672045651) (lf 9224480030123436720196) (lf 64327672045651) (lf 64327672045651)) (lf 113643749955258445950812216)) (node (node (lf 14161207443) (lf 1125988426924900364) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 909817289648668692) (lf 4094124061) (lf 4094124061)) (lf 67626206978075) (lf 3408153)) (node (node (lf 51129237069837) (lf 1062964971585765458) (lf 51129237069837) (lf 51129237069837)) (node (lf 179225630408775) (lf 8560036930209727168534) (lf 179225630408775) (lf 179225630408775)) (lf 1056857) (lf 3539285)) (node (node (lf 128104447402149) (lf 8560172032700990390284) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 91270471270436) (lf 130305886871749) (lf 130305886871749)) (lf 16175177901) (lf 6715398548333900709904))) (node (node (node (lf 42333143965709) (lf 7600896314765679738910) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772698647) (lf 7748542316153569624078) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854716114) (lf 137452242026566) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 17114816731)) (node (node (lf 47832447000599) (lf 111061479538708) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 945863679390810132) (lf 4228309023) (lf 4228309023)) (lf 138003676356819) (lf 3260711)) (node (node (lf 87421577519247) (lf 9002650696090946486284) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729796874311) (lf 8707773012386257649686) (lf 57729796874311) (lf 57729796874311)) (lf 1892547) (lf 3178861)) (node (node (lf 1417261) (lf 9076707888363561631756) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 129753378816036) (lf 1695823) (lf 1695823)) (lf 16846332147) (lf 7895990173451506008088))) (node (node (node (lf 918828892453732493) (lf 9371927861033094037534) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135801968320663) (lf 134149948997646) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 135253487173706) (lf 122609976631495) (lf 122609976631495)) (lf 115457138711704186634616894)) (node (node (lf 7896026205551489900678) (lf 882795697723179044) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516145) (lf 1062960569982205972) (lf 516145) (lf 516145)) (lf 6241869853) (lf 3440961)) (node (node (lf 1319069) (lf 5682272791614206427148) (lf 1319069) (lf 1319069)) (node (lf 14564270277) (lf 7305658335394219212826) (lf 14564270277) (lf 14564270277)) (lf 1621357445551554600) (lf 3449251)) (node (node (lf 3288719399) (lf 675618010907705358) (lf 3288719399) (lf 3288719399)) (node (lf 999912930287337614) (lf 9076743931454231822374) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712114357) (lf 8043492070646436053020))))) (node (node (node (node (node (lf 1204359) (lf 8043537106642709839900) (lf 1204359) (lf 1204359)) (node (lf 855780697969049742) (lf 945833992576466958) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 135251071254566) (lf 14027448525) (lf 14027448525)) (lf 69827109511255)) (node (node (lf 43433863667727) (lf 7600878309163263246382) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 693636807732150292) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 9224416987425234813010) (lf 135804116164759) (lf 135804116164759)) (lf 140204511576254)) (node (node (lf 10330573028833030774804) (lf 882796797234806822) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1564857) (lf 1044950569250865172) (lf 1564857) (lf 1564857)) (lf 1810651) (lf 3178821)) (node (node (lf 1315079681447624741) (lf 8559964867118130970636) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 50033081294923) (lf 7305793443383040573466) (lf 50033081294923) (lf 50033081294923)) (lf 136905372803273) (lf 3219847))) (node (node (node (lf 10134610055) (lf 8043618171436002656284) (lf 10134610055) (lf 10134610055)) (node (lf 11879686289) (lf 7748326143371455447054) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 115461874925636) (lf 120410953392339) (lf 120410953392339)) (lf 135805189939383)) (node (node (lf 10035389090458612408334) (lf 134151224172660) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8254906427) (lf 909811792090447892) (lf 8254906427) (lf 8254906427)) (lf 16711885015) (lf 3293455)) (node (node (lf 6862900449933387776138) (lf 13288128545) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5704884293) (lf 7305604289999667413014) (lf 5704884293) (lf 5704884293)) (lf 17114587355) (lf 3457357)) (node (node (lf 819750800968704134) (lf 9224110704167666089996) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 59928820162635) (lf 115459056353306) (lf 59928820162635) (lf 59928820162635)) (lf 16846266603) (lf 5829873768000938803216))) (node (node (node (lf 109962438312080) (lf 6862972508620426952734) (lf 109962438312080) (lf 109962438312080)) (node (lf 1482805) (lf 9002893891570336563214) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 9002920943954426413126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1121531563521933528)) (node (node (lf 29139004497941) (lf 891801246435426318) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 1125990074983677972) (lf 12685107357) (lf 12685107357)) (lf 67626072694859) (lf 3244315)) (node (node (lf 990895282853224602) (lf 1126015366369067090) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023060679) (lf 8707745990788493377558) (lf 127008023060679) (lf 127008023060679)) (lf 1826977) (lf 3473761)) (node (node (lf 15637749927) (lf 9224254819355742208012) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323589) (lf 107763145932836) (lf 130306155323589) (lf 130306155323589)) (lf 62129722695729) (lf 7600977371862391160848))) (node (node (node (lf 42334217805837) (lf 9150422816960100646942) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639127) (lf 115458251046926) (lf 12416639127) (lf 12416639127)) (node (lf 65426915254355) (lf 115462277578826) (lf 65426915254355) (lf 65426915254355)) (lf 9372076526007534436538)) (node (node (lf 100615582834835) (lf 134151224066068) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325111) (lf 1107993268392067092) (lf 12819325111) (lf 12819325111)) (lf 120410684874907) (lf 3522857)) (node (node (lf 7010483411371519295630) (lf 747674506507747340) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912455614661) (lf 115458787917846) (lf 114912455614661) (lf 114912455614661)) (lf 16577798375) (lf 3506545)) (node (node (lf 7315234829) (lf 9076743917160580661260) (lf 7315234829) (lf 7315234829)) (node (lf 114912858300559) (lf 7748515307749944885286) (lf 114912858300559) (lf 114912858300559)) (lf 2023667) (lf 6198817663272125448220)))) (node (node (node (node (lf 1597587) (lf 7527055294175667142684) (lf 1597587) (lf 1597587)) (node (lf 855780697969049742) (lf 1107963581577723918) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 108864805060676) (lf 14027432137) (lf 14027432137)) (lf 1684415537855774774)) (node (node (lf 113809185431687) (lf 8043618184630142189620) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639129) (lf 891795194289242132) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 135254024044626) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056881)) (node (node (lf 32437673631771) (lf 1044926383820439590) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 1108000964973576212) (lf 1548449) (lf 1548449)) (lf 14832803997) (lf 3260743)) (node (node (lf 12080971941) (lf 6051225687487578062860) (lf 12080971941) (lf 12080971941)) (node (lf 1486246157188956235) (lf 9076680874462378754074) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1117024664621465800) (lf 3416479))) (node (node (node (lf 13355901063) (lf 8043699236229295472668) (lf 13355901063) (lf 13355901063)) (node (lf 16174686353) (lf 7231862345302922264590) (lf 16174686353) (lf 16174686353)) (node (lf 8929188018558074372242) (lf 129755526299716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9150697582724241866934)) (node (node (lf 11879456911) (lf 738678858970333196) (lf 11879456911) (lf 11879456911)) (node (lf 12819325083) (lf 10334978068) (lf 12819325083) (lf 12819325083)) (lf 14564368537) (lf 3490065)) (node (node (lf 8043618171440365453450) (lf 945866977925742625) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112163609419970) (lf 9076491721079005593622) (lf 112163609419970) (lf 112163609419970)) (lf 14967038111) (lf 3195219)) (node (node (lf 1035927981531652230) (lf 7748380185467472363532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551710733) (lf 134150754304026) (lf 59928551710733) (lf 59928551710733)) (lf 1941613) (lf 8043483056850111528976))) (node (node (node (lf 10403045515) (lf 6862999530218191224862) (lf 10403045515) (lf 10403045515)) (node (lf 12416622757) (lf 7748524301755060109326) (lf 12416622757) (lf 12416622757)) (node (lf 134704738771155) (lf 115462009143366) (lf 134704738771155) (lf 134704738771155)) (lf 2056315)) (node (node (lf 46732801155093) (lf 88520752545812) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548469) (lf 945847186716147732) (lf 1548469) (lf 1548469)) (lf 121510733439179) (lf 3473693)) (node (node (lf 34636696870935) (lf 16778535034) (lf 34636696870935) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 7453376400973216923670) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1777873) (lf 3162467)) (node (node (lf 15637749925) (lf 108861046964236) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 108862657576996) (lf 121509793800333) (lf 121509793800333)) (lf 132507057856721) (lf 6862891440528599253016))) (node (node (node (lf 112711552835723) (lf 8043699237328807100446) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819292327) (lf 8707908115977032499214) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003799) (lf 8707908148962381332554) (lf 65426781003799) (lf 65426781003799)) (lf 16846266557)) (node (node (lf 118208171532423) (lf 738678859909857306) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 1062958370958917652) (lf 12819292335) (lf 12819292335)) (lf 8191345281055680184474) (lf 3260715)) (node (node (lf 8191210140627843072142) (lf 945832893064839180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027399367) (lf 134150485868566) (lf 14027399367) (lf 14027399367)) (lf 16577781927) (lf 3309941)) (node (node (lf 130304812884133) (lf 9076861010750892507148) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439694991) (lf 9224254833649393369126) (lf 122609439694991) (lf 122609439694991)) (lf 2007157) (lf 6715326497336932417564)))) (node (node (node (node (lf 565261) (lf 8043591149838238384156) (lf 565261) (lf 565261)) (node (lf 3288702993) (lf 7453160223793056235534) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 7748542345840383574084) (lf 14027399313) (lf 14027399313)) (lf 140204444672215)) (node (node (lf 113810124955783) (lf 8043681238323460374586) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622837) (lf 10066509844) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 135255768875116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 1270064576834273307) (lf 1125991177113255974) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 855787295642878112) (lf 1099008059235991572) (lf 855787295642878112) (lf 855787295642878112)) (lf 6376087639) (lf 3490121)) (node (node (lf 161631296618535) (lf 9224065668171392303116) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410282221707) (lf 8560181047596826542106) (lf 120410282221707) (lf 120410282221707)) (lf 1117024664621220008) (lf 3506559))) (node (node (node (lf 11342651537) (lf 9150566931048665137180) (lf 11342651537) (lf 11342651537)) (node (lf 12550840467) (lf 90169483231246) (lf 12550840467) (lf 12550840467)) (node (lf 48933972369477) (lf 137452107808836) (lf 48933972369477) (lf 48933972369477)) (lf 66528440393833)) (node (node (lf 7674638256168252850316) (lf 909815644810723340) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 747687700647411732) (lf 1548349) (lf 1548349)) (lf 1794139) (lf 3293463)) (node (node (lf 33537051025429) (lf 13557309514) (lf 33537051025429) (lf 33537051025429)) (node (lf 47834058006599) (lf 90170020102166) (lf 47834058006599) (lf 47834058006599)) (lf 778329) (lf 3342675)) (node (node (lf 97318121824421) (lf 7305793435686459179020) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323595) (lf 7305658340891777351716) (lf 130306155323595) (lf 130306155323595)) (lf 1639370194860736556) (lf 8043492064049366286352))) (node (node (node (lf 1155085) (lf 8043600158137004769310) (lf 1155085) (lf 1155085)) (node (lf 16443154597) (lf 9002902898769591320590) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771141) (lf 9224434995226674561094) (lf 134704738771141) (lf 134704738771141)) (lf 1702428286225432634)) (node (node (lf 1237015) (lf 107762944606228) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 1107976775717404692) (lf 4228341807) (lf 4228341807)) (lf 121510733373595) (lf 3178789)) (node (node (lf 52231030431771) (lf 8559928838321111941132) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 9224263832052555104278) (lf 1646665) (lf 1646665)) (lf 2900074) (lf 3309923)) (node (node (lf 163834346455084) (lf 8707773006888699510796) (lf 163834346455084) (lf 163834346455084)) (node (lf 8117504253868195217548) (lf 115459727441956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132506722107568) (lf 7600770210677578252312))) (node (node (node (lf 918820095555379338) (lf 8043744273325080887326) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16577388711) (lf 129751902421006) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748119) (lf 129755928952906) (lf 119311441748119) (lf 119311441748119)) (lf 137454792966332)) (node (node (lf 7895918115861830975622) (lf 10335035418) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325167) (lf 1126008766681628692) (lf 17114325167) (lf 17114325167)) (lf 9224371956382669815962) (lf 3350935)) (node (node (lf 270361) (lf 1098955282677137420) (lf 270361) (lf 270361)) (node (lf 128107132035269) (lf 7748371185964799000602) (lf 128107132035269) (lf 128107132035269)) (lf 66528037642313) (lf 3342711)) (node (node (lf 1062952877965025420) (lf 137448349712396) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 936862535504150670) (lf 8707809049979369701414) (lf 936862535504150670) (lf 936862535504150670)) (lf 204517015191604) (lf 7600770212876601507868)))) (node (node (node (node (lf 1171591) (lf 7379535384781250838556) (lf 1171591) (lf 1171591)) (node (lf 11879702697) (lf 9002686725987477143566) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 9002920942854914785348) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204310421719)) (node (node (lf 7600842271574581174410) (lf 9150566947541339553850) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1531963) (lf 738675003700232212) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 135256305746036) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 102815008776339) (lf 1062957275004371012) (lf 102815008776339) (lf 102815008776339)) (node (lf 1728707) (lf 16778215444) (lf 1728707) (lf 1728707)) (lf 8523604047) (lf 3260747)) (node (node (lf 127005338443943) (lf 7453223273088327909388) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634004080183119200394) (lf 7748542322750639390746) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 893035) (lf 981891931620196380))) (node (node (node (lf 92369178460294) (lf 6862963501421172195358) (lf 92369178460294) (lf 92369178460294)) (node (lf 133053390700724) (lf 7748515294555805351950) (lf 133053390700724) (lf 133053390700724)) (node (lf 64327135158341) (lf 7748542346939895201862) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955257345633878072)) (node (node (lf 1269907) (lf 88520215658510) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 945846087204503572) (lf 4094074909) (lf 4094074909)) (lf 52232909905995) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 14093533217) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 179226167279687) (lf 91269531746326) (lf 179226167279687) (lf 179226167279687)) (lf 106390194915959185433296928) (lf 3318163)) (node (node (lf 11879653543) (lf 8707745985290935238668) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 9076545771971115532324) (lf 112713566560397) (lf 112713566560397)) (lf 132507057627309) (lf 7527055287578597376016))) (node (node (node (lf 42334217707533) (lf 7822257243650597011486) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508519) (lf 111060204470286) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070630109380) (lf 9224471024023693590598) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16846250171)) (node (node (lf 47832447049751) (lf 115459526115348) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 1044942872669356052) (lf 8523341879) (lf 8523341879)) (lf 122610245066907) (lf 3309863)) (node (node (lf 105014032031887) (lf 9076437672385918910476) (lf 105014032031887) (lf 105014032031887)) (node (lf 57730333745223) (lf 111060741341206) (lf 57730333745223) (lf 57730333745223)) (lf 1990891) (lf 3244397)) (node (node (lf 7315267629) (lf 9224281840953506480140) (lf 7315267629) (lf 7315267629)) (node (lf 52232104534087) (lf 134151425392676) (lf 52232104534087) (lf 52232104534087)) (lf 16443662547) (lf 8043564126041450856472))) (node (node (node (lf 1171471) (lf 8043618178033072422952) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 135249460641806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 137452510462026) (lf 135804653068499) (lf 135804653068499)) (lf 14093889002893577273406)) (node (node (lf 7896026205551422750854) (lf 909817295487451172) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499769) (lf 13556596756) (lf 499769) (lf 499769)) (lf 6241820701) (lf 3473729)) (node (node (lf 1319065) (lf 6124994649384040972300) (lf 1319065) (lf 1319065)) (node (lf 15638012101) (lf 7748380193164053757978) (lf 15638012101) (lf 15638012101)) (lf 1621361843598065704) (lf 3473785)) (node (node (lf 4228243495) (lf 738668406630416398) (lf 4228243495) (lf 4228243495)) (node (lf 5436465229) (lf 127554489745446) (lf 5436465229) (lf 5436465229)) (lf 136905641074869) (lf 8855148809891132719132))))) (node (node (node (node (node (lf 1597575) (lf 6862963500321660567580) (lf 1597575) (lf 1597575)) (node (lf 104465417232550) (lf 1044913185855012878) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027448521) (lf 137450094542886) (lf 14027448521) (lf 14027448521)) (lf 69827109511223)) (node (node (lf 1216014783430770703) (lf 7896044228741662457902) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639513) (lf 738672804676943892) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 129756465823826) (lf 135804653068487) (lf 135804653068487)) (lf 140204243140798)) (node (node (lf 14563877015) (lf 891803996489564198) (lf 14563877015) (lf 14563877015)) (node (lf 1564849) (lf 1062964968028782612) (lf 1564849) (lf 1564849)) (lf 14832853149) (lf 3293509)) (node (node (lf 99517413531813) (lf 82472767504396) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979623499) (lf 7453367395972985421850) (lf 58829979623499) (lf 58829979623499)) (lf 136905372803241) (lf 3244411))) (node (node (node (lf 11208351879) (lf 8855274910680699322396) (lf 11208351879) (lf 11208351879)) (node (lf 16174686381) (lf 84671925010446) (lf 16174686381) (lf 16174686381)) (node (lf 118211795902611) (lf 9076743947946906239044) (lf 118211795902611) (lf 118211795902611)) (lf 9372063017957968363734)) (node (node (lf 10035389090458612408332) (lf 137449759055994) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8254873627) (lf 945840589646282772) (lf 8254873627) (lf 8254873627)) (lf 14564384921) (lf 3375377)) (node (node (lf 8043492070650799079562) (lf 13288874054) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1459212463857270853) (lf 7453178242589612261398) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 14967070879) (lf 3359055)) (node (node (lf 1035927981531660455) (lf 7231871351402665394188) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928551710789) (lf 9076743924857162055706) (lf 59928551710789) (lf 59928551710789)) (lf 15906726091) (lf 6420169578360718196752))) (node (node (node (lf 9597722763) (lf 7600842271570151194654) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 9076680867865308987406) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 9076707920249398837318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1121531563521802424)) (node (node (lf 46731190542357) (lf 909815644944941070) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548475) (lf 882796790993436692) (lf 1548475) (lf 1548475)) (lf 50033349713947) (lf 3293467)) (node (node (lf 990895282853224588) (lf 15570575464) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127007083520135) (lf 107762206408726) (lf 127007083520135) (lf 127007083520135)) (lf 1810649) (lf 3490145)) (node (node (lf 11879653541) (lf 7453376395475658784780) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 9076680879959936892964) (lf 114912724033677) (lf 114912724033677)) (lf 13577380161132188794928) (lf 7896134284241535614992))) (node (node (node (lf 9887797121271134814221) (lf 9371783745845017919518) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 16577405111) (lf 9002956941965119864846) (lf 16577405111) (lf 16577405111)) (node (lf 65427317907539) (lf 9002956974950468698186) (lf 65427317907539) (lf 65427317907539)) (lf 16846332141)) (node (node (lf 118207768879251) (lf 137449758998548) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325103) (lf 1126007667169984532) (lf 12819325103) (lf 12819325103)) (lf 138003407855771) (lf 3162411)) (node (node (lf 8191075032088930599054) (lf 882782497342128140) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 119310502125765) (lf 127553416003606) (lf 119310502125765) (lf 119310502125765)) (lf 15638257863) (lf 3539313)) (node (node (lf 97318390243469) (lf 9224317869750525509644) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 107763280150566) (lf 114912858267791) (lf 114912858267791)) (lf 16846315731) (lf 6346391615862070296604)))) (node (node (node (node (lf 106662426919046) (lf 7600842270470639566876) (lf 106662426919046) (lf 106662426919046)) (node (lf 104465350049934) (lf 1125977980355641358) (lf 104465350049934) (lf 104465350049934)) (node (lf 16174948557) (lf 9002902928456405270596) (lf 16174948557) (lf 16174948557)) (lf 140204444672243)) (node (node (lf 96217938927759) (lf 8043618185729653817398) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622839) (lf 909809593067159572) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 137453047332946) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3219847)) (node (node (lf 50029859676187) (lf 11141390374) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 1126015363751493652) (lf 1515697) (lf 1515697)) (lf 1810637) (lf 3293511)) (node (node (lf 12081004709) (lf 7748326142271943819276) (lf 12081004709) (lf 12081004709)) (node (lf 1486246157188972619) (lf 9224254827052323602458) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1117024664621465768) (lf 3359103))) (node (node (node (lf 13356032135) (lf 8043735265026314502172) (lf 13356032135) (lf 13356032135)) (node (lf 12550856885) (lf 7305649321597894688782) (lf 12550856885) (lf 12550856885)) (node (lf 8929206032956583854226) (lf 9003074065242245660740) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9372063017957162926262)) (node (node (lf 14026940559) (lf 747686058225090572) (lf 14026940559) (lf 14026940559)) (node (lf 16845889723) (lf 1098962979258581012) (lf 16845889723) (lf 16845889723)) (lf 16711885001) (lf 3522833)) (node (node (lf 8043618172539877081226) (lf 945866983227408458) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 116561655931074) (lf 9224065673668950442006) (lf 116561655931074) (lf 116561655931074)) (lf 17114587343) (lf 3227987)) (node (node (lf 1384489) (lf 8560036924712169029644) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 135250265948186) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722466349) (lf 6346391609265000529936))) (node (node (node (lf 13624270987) (lf 8043591150937750011934) (lf 13624270987) (lf 13624270987)) (node (lf 16443187381) (lf 8560181040999756775438) (lf 16443187381) (lf 16443187381)) (node (lf 121510330785989) (lf 9224317901636362715206) (lf 121510330785989) (lf 121510330785989)) (lf 69827243499579)) (node (node (lf 3557007381) (lf 88521021014036) (lf 3557007381) (lf 3557007381)) (node (lf 12684992669) (lf 1062940778772611092) (lf 12684992669) (lf 12684992669)) (lf 138003542139091) (lf 3490077)) (node (node (lf 52228882915351) (lf 639588114242846732) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486430125394151096454) (lf 8707754997987748134934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1777825) (lf 3195235)) (node (node (lf 8560118009301034123428) (lf 9076689873965052117004) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130305886822541) (lf 9076689887159191650340) (lf 130305886822541) (lf 130305886822541)) (lf 132507057660081) (lf 8043483061248158040088))) (node (node (node (lf 95118293082253) (lf 7896134291938117009438) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819292311) (lf 127552879132686) (lf 12819292311) (lf 12819292311)) (node (lf 65426780905495) (lf 127556905664586) (lf 65426780905495) (lf 65426780905495)) (lf 16443613373)) (node (node (lf 118209782210711) (lf 747686059164614682) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 13288128532) (lf 12819292319) (lf 12819292319)) (lf 9224371956933029675162) (lf 3309867)) (node (node (lf 1318945) (lf 1044912086343385100) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 135249997512726) (lf 128107668906183) (lf 128107668906183)) (lf 15503777959) (lf 3211639)) (node (node (lf 130303739076749) (lf 9224434963340837355532) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439662223) (lf 8560181054193896308774) (lf 122609439662223) (lf 122609439662223)) (lf 204517216788564) (lf 6862900449926877265948)))) (node (node (node (node (lf 303125) (lf 6863008536317934354460) (lf 303125) (lf 303125)) (node (lf 3288670225) (lf 7748308128972945932302) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 8560199085085080240196) (lf 16174948497) (lf 16174948497)) (lf 140204444672183)) (node (node (lf 6420178585566483398790) (lf 8043699252721969889338) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416524441) (lf 1098960780235292692) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 137454792163436) (lf 5973401685) (lf 5973401685)) (lf 3449251)) (node (node (lf 1270064576834289691) (lf 891820489163980868) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1614019) (lf 1108015258624950292) (lf 1614019) (lf 1614019)) (lf 6376087631) (lf 3162443)) (node (node (lf 161631833489447) (lf 6125057699778824273932) (lf 161631833489447) (lf 161631833489447)) (node (lf 120410416439435) (lf 108861986488346) (lf 120410416439435) (lf 120410416439435)) (lf 1925227) (lf 3539327))) (node (node (node (lf 13490135185) (lf 9371927859933582409756) (lf 13490135185) (lf 13490135185)) (node (lf 12550856851) (lf 91268994875406) (lf 12550856851) (lf 12550856851)) (node (lf 64327403610195) (lf 9076897070334237114436) (lf 64327403610195) (lf 64327403610195)) (lf 66528440295513)) (node (node (lf 10403111059) (lf 945844441829752844) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 882795691481792532) (lf 4094124085) (lf 4094124085)) (lf 51133398278219) (lf 3326231)) (node (node (lf 51129237069845) (lf 1098989370558283850) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468220762757857351) (lf 9224110709665224228886) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 761945) (lf 3375445)) (node (node (lf 101716168335525) (lf 7453367388276404027404) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082829) (lf 7453232293481722200100) (lf 114912724082829) (lf 114912724082829)) (lf 15906726061) (lf 6420241635954756255760))) (node (node (node (lf 3020038157) (lf 7379535385880762466334) (lf 3020038157) (lf 3020038157)) (node (lf 1098981675520925860) (lf 9076689875064563744782) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206597) (lf 134153707094086) (lf 134705007206597) (lf 134705007206597)) (lf 17114816755)) (node (node (lf 30238650343447) (lf 107760797122580) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 891820483057057812) (lf 4228341791) (lf 4228341791)) (lf 138003542139035) (lf 3162407)) (node (node (lf 86441664369572614550798350) (lf 8707502790911056789516) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 48933166964805) (lf 7748542320551616135190) (lf 48933166964805) (lf 48933166964805)) (lf 1925351) (lf 3342691)) (node (node (lf 163834346553388) (lf 111060070252556) (lf 163834346553388) (lf 163834346553388)) (node (lf 8707854109071898132620) (lf 9224317882944665042980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1085497268139327664) (lf 8043492068447412797464))) (node (node (node (lf 918828891648401546) (lf 8855419026968287068190) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16577388695) (lf 9003074035555431710734) (lf 16577388695) (lf 16577388695)) (node (lf 135804250415303) (lf 9224434997425697816650) (lf 135804250415303) (lf 135804250415303)) (lf 134156258083004)) (node (node (lf 7896026205551489900690) (lf 10805788698) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17114325151) (lf 945866977925742612) (lf 17114325151) (lf 17114325151)) (lf 6241869909) (lf 3375425)) (node (node (lf 270353) (lf 1107962482066096140) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 90170288537626) (lf 14027399365) (lf 14027399365)) (lf 66528037642281) (lf 3375481)) (node (node (lf 8707709976289488437388) (lf 9224470992137856385036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999913480378728590) (lf 115459861659686) (lf 999913480378728590) (lf 999913480378728590)) (lf 16443662549) (lf 7822131141761518780444)))) (node (node (node (node (lf 1237127) (lf 7527109337371195686940) (lf 1237127) (lf 1237127)) (node (lf 11879702673) (lf 9224047654872394416142) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 9076707919149887209540) (lf 185823237144659) (lf 185823237144659)) (lf 140204310323415)) (node (node (lf 7600842271574581174406) (lf 9371927876426256826426) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094124059) (lf 747682203089190932) (lf 4094124059) (lf 4094124059)) (node (lf 8120901657) (lf 137455329034356) (lf 8120901657) (lf 8120901657)) (lf 3244301)) (node (node (lf 120409073901723) (lf 13154656324) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 1126034055449444372) (lf 1613893) (lf 1613893)) (lf 8523603999) (lf 3293515)) (node (node (lf 127005875314855) (lf 7748371178268217606156) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058123378647646346) (lf 111061009776666) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8255266891) (lf 878304192522305566))) (node (node (node (lf 109961364504710) (lf 8043555122140730982430) (lf 109961364504710) (lf 109961364504710)) (node (lf 133053122248850) (lf 8560172033800502018062) (lf 133053122248850) (lf 133053122248850)) (node (lf 46734814781461) (lf 8560199086184591867974) (lf 46734814781461) (lf 46734814781461)) (lf 136905775554793)) (node (node (lf 14161240211) (lf 738678859104550926) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 1062939679260966932) (lf 4094009373) (lf 4094009373)) (lf 52232909905947) (lf 3473689)) (node (node (lf 85837127663781805736230924) (lf 14094180434) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167328839) (lf 7305793441184017317910) (lf 179226167328839) (lf 179226167328839)) (lf 1827037) (lf 3375457)) (node (node (lf 128104984289447) (lf 107761535320076) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306960629963) (lf 7305793448880598712356) (lf 130306960629963) (lf 130306960629963)) (lf 15906480301) (lf 7600842263873569800208))) (node (node (node (lf 3020136461) (lf 7896044219945569435678) (lf 3020136461) (lf 3020136461)) (node (lf 65425170161703) (lf 9002920913168100835342) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653364932) (lf 9224480031222948347974) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846119099)) (node (node (lf 1252047977422454807) (lf 129753177489428) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228243487) (lf 1062957271447273492) (lf 4228243487) (lf 4228243487)) (lf 138003676356811) (lf 3326247)) (node (node (lf 122606218076303) (lf 9224011624975863758860) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729796874309) (lf 9002920917566147346454) (lf 57729796874309) (lf 57729796874309)) (lf 1925315) (lf 3285391)) (node (node (lf 3020201997) (lf 8560235083095773691916) (lf 3020201997) (lf 3020201997)) (node (lf 43435743043599) (lf 135250937036836) (lf 43435743043599) (lf 43435743043599)) (lf 2007283) (lf 8043591147639215128600))) (node (node (node (lf 25840603766799) (lf 7527055302971760164908) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 137448483930126) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 9224471026222716846154) (lf 122609976631447) (lf 122609976631447)) (lf 14093889002893308837950)) (node (node (lf 10330428900450345598996) (lf 11006148641) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 499761) (lf 1098989367538040852) (lf 499761) (lf 499761)) (lf 6241755165) (lf 3506497)) (node (node (lf 1319057) (lf 7231799293808627335180) (lf 1319057) (lf 1319057)) (node (lf 15638143177) (lf 8560036932408750424090) (lf 15638143177) (lf 15638143177)) (lf 132506789404873) (lf 3506553)) (node (node (lf 3154436111) (lf 882783596853755918) (lf 3154436111) (lf 3154436111)) (node (lf 5436448785) (lf 9076843010646034153510) (lf 5436448785) (lf 5436448785)) (lf 16443416757) (lf 9150296715071022415900))))) (node (node (node (node (node (lf 1204363) (lf 8043555121041219354652) (lf 1204363) (lf 1204363)) (node (lf 96768768655502) (lf 9529622542) (lf 96768768655502) (lf 96768768655502)) (node (lf 16174948559) (lf 7453376426261984362564) (lf 16174948559) (lf 16174948559)) (lf 1684415537923154006)) (node (node (lf 96216999387275) (lf 8043618181331607306286) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639157) (lf 747680004065902612) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 9003074072938827055186) (lf 135804116066455) (lf 135804116066455)) (lf 1056895)) (node (node (lf 972878685320454294) (lf 909818394999078950) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564833) (lf 14093533204) (lf 1564833) (lf 1564833)) (lf 14832804045) (lf 3211591)) (node (node (lf 98967590600869) (lf 9002686724887965515788) (lf 98967590600869) (lf 98967590600869)) (node (lf 12175328519692063703115) (lf 7748515301152875118618) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 132506789159081) (lf 3277179))) (node (node (node (lf 13355835527) (lf 9150422815860589019164) (lf 13355835527) (lf 13355835527)) (node (lf 11879653521) (lf 9002704740385986658318) (lf 11879653521) (lf 11879653521)) (node (lf 8929206034056162730178) (lf 9224317900536851087428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9372063017957968363702)) (node (node (lf 9731956877) (lf 725157614727577612) (lf 9731956877) (lf 9731956877)) (node (lf 12685107355) (lf 1044919782924828692) (lf 12685107355) (lf 12685107355)) (lf 14564368585) (lf 3440913)) (node (node (lf 8043618172539944263826) (lf 13288611910) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 117111747322053) (lf 8707556839604143472662) (lf 117111747322053) (lf 117111747322053)) (lf 14967038159) (lf 3440975)) (node (node (lf 1035923583082487942) (lf 7305658327697637818380) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 42336231399437) (lf 127553684439066) (lf 42336231399437) (lf 42336231399437)) (lf 16846250187) (lf 6862891436130552741904))) (node (node (node (lf 10403029131) (lf 7895990176750040891422) (lf 10403029131) (lf 10403029131)) (node (lf 64324987297813) (lf 9224254820455253835790) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 9224281872839343685702) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1121531562716496056)) (node (node (lf 3556974613) (lf 945844441963970574) (lf 3556974613) (lf 3556974613)) (node (lf 12685058221) (lf 891803990382395412) (lf 12685058221) (lf 12685058221)) (lf 67626072694811) (lf 3326235)) (node (node (lf 1302559) (lf 16375881844) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 9076680872263355498518) (lf 127008023109831) (lf 127008023109831)) (lf 1810641) (lf 3514795)) (node (node (lf 128104984289445) (lf 7748524300655548481548) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323533) (lf 7748524313849688014884) (lf 130306155323533) (lf 130306155323533)) (lf 13577380161131920359472) (lf 8043735258429244735504))) (node (node (node (lf 95117487743115) (lf 8043681222930297585694) (lf 95117487743115) (lf 95117487743115)) (node (lf 101717107859607) (lf 9076743918260092289038) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 9076743951245441122378) (lf 65426781003847) (lf 65426781003847)) (lf 16846332125)) (node (node (lf 118209782161559) (lf 909815645481811990) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 909835981346619412) (lf 12819325087) (lf 12819325087)) (lf 138003407790235) (lf 3195179)) (node (node (lf 8191210140627843104918) (lf 891789696731086860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147973) (lf 129752439291926) (lf 128106595147973) (lf 128106595147973)) (lf 15638257831) (lf 3178869)) (node (node (lf 130304007577765) (lf 127552744914956) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439695047) (lf 9002893904764476096550) (lf 122609439695047) (lf 122609439695047)) (lf 2056435) (lf 6420178592157042720796)))) (node (node (node (node (lf 172045) (lf 8043564128240474112028) (lf 172045) (lf 172045)) (node (lf 7583703087) (lf 5682272792713718054926) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 9076689904751377694788) (lf 14027432081) (lf 14027432081)) (lf 136905775538359)) (node (node (lf 113811198713999) (lf 7896161326730020814902) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 945838390622994452) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 9224435013918372233320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3252619)) (node (node (lf 50031738724379) (lf 1098969579348983846) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 15570108436) (lf 1515681) (lf 1515681)) (lf 14832738461) (lf 3342663)) (node (node (lf 1368103) (lf 84671790792716) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 7453376403172240179226) (lf 120410416455883) (lf 120410416455883)) (lf 1080992019110232232) (lf 3383707))) (node (node (node (lf 11342585991) (lf 8043744272225569259548) (lf 11342585991) (lf 11342585991)) (node (lf 12282405011) (lf 7453223274187839537166) (lf 12282405011) (lf 12282405011)) (node (lf 8929206034056095482002) (lf 134153572876356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9372058511608756486326)) (node (node (lf 11879456909) (lf 882794047046451212) (lf 11879456909) (lf 11879456909)) (node (lf 16845856923) (lf 1107970178647539732) (lf 16845856923) (lf 16845856923)) (lf 14564270233) (lf 3211543)) (node (node (lf 1286173) (lf 945866981079924810) (lf 1286173) (lf 1286173)) (node (lf 116561924366530) (lf 7231862349700968775702) (lf 116561924366530) (lf 116561924366530)) (lf 14966972575) (lf 3277139)) (node (node (lf 57727112241189) (lf 91268860657676) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 137449289236506) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1639371844329750572) (lf 6862900443329807499280))) (node (node (node (lf 13624369291) (lf 6863008537417445982238) (lf 13624369291) (lf 13624369291)) (node (lf 12685058213) (lf 8707754993589701623822) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206611) (lf 127556637229126) (lf 134705007206611) (lf 134705007206611)) (lf 1702429936633856090)) (node (node (lf 5704491029) (lf 91270269943828) (lf 5704491029) (lf 5704491029)) (node (lf 1548461) (lf 11140382740) (lf 1548461) (lf 1548461)) (lf 121510733439131) (lf 3359007)) (node (node (lf 34636696870927) (lf 7231763265011608305676) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486466154191170060422) (lf 108861718052886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1712289) (lf 3228003)) (node (node (lf 3959808045) (lf 9224263826554996965388) (lf 3959808045) (lf 3959808045)) (node (lf 130306960629901) (lf 111061680865316) (lf 130306960629901) (lf 130306960629901)) (lf 132506990739632) (lf 6420178589958019465240))) (node (node (node (lf 112711552868493) (lf 9150512888952648220702) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577454263) (lf 9003056021156922195982) (lf 16577454263) (lf 16577454263)) (node (lf 119311441748167) (lf 9076843030437243453514) (lf 119311441748167) (lf 119311441748167)) (lf 137455329968316)) (node (node (lf 118209782145159) (lf 882794047985975322) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 1098987168514752532) (lf 17114325175) (lf 17114325175)) (lf 9224371956933029609626) (lf 3326251)) (node (node (lf 270367) (lf 1062926485121302540) (lf 270367) (lf 270367)) (node (lf 14564270279) (lf 137449020801046) (lf 14564270279) (lf 14564270279)) (lf 1108013067185733798) (lf 3252619)) (node (node (lf 846773498580074636) (lf 134149814779916) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999913480378728646) (lf 108862791794726) (lf 999913480378728646) (lf 999913480378728646)) (lf 204517216788532) (lf 7379409283991684235292)))) (node (node (node (node (lf 565269) (lf 7896026204447548293148) (lf 565269) (lf 565269)) (node (lf 7583703057) (lf 8559964868217642598414) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 8707773037675025088580) (lf 1728595) (lf 1728595)) (lf 136905775440055)) (node (node (lf 7600770206283894702214) (lf 8043735281518988918842) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622825) (lf 1107967979624251412) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 9224471044914414518380) (lf 5973401625) (lf 5973401625)) (lf 3482023)) (node (node (lf 120407060603027) (lf 909834887673495620) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630403) (lf 16375513108) (lf 1630403) (lf 1630403)) (lf 8523604059) (lf 3195211)) (node (node (lf 161631833538599) (lf 7231862344203410636812) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634058124478226456770) (lf 9076689881661633511450) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 8255283307) (lf 878288799225069596))) (node (node (node (lf 13490266257) (lf 6862945487022662680606) (lf 13490266257) (lf 13490266257)) (node (lf 16308986039) (lf 7305793436785970806798) (lf 16308986039) (lf 16308986039)) (node (lf 51132995625029) (lf 9224471022924181962820) (lf 51132995625029) (lf 51132995625029)) (lf 66528440295481)) (node (node (lf 1237139) (lf 10805673996) (lf 1237139) (lf 1237139)) (node (lf 4094124077) (lf 891802890870751252) (lf 4094124077) (lf 4094124077)) (lf 51133398212635) (lf 3375385)) (node (node (lf 33537051025421) (lf 1107996569813041226) (lf 33537051025421) (lf 33537051025421)) (node (lf 1468220762757857351) (lf 7231871356900223533078) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 761937) (lf 3391829)) (node (node (lf 11342766245) (lf 7748515293456293724172) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849541) (lf 7748380198661611896868) (lf 121509793849541) (lf 121509793849541)) (lf 16175177933) (lf 7600833256674315042832))) (node (node (node (lf 24740957921293) (lf 7527109338470707314718) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 9224263827654508593166) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 135253218738246) (lf 990910679573217476) (lf 990910679573217476)) (lf 17114816747)) (node (node (lf 47830836387863) (lf 108862456250388) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 909834881834975252) (lf 8523341883) (lf 8523341883)) (lf 122610245066955) (lf 3211559)) (node (node (lf 86441664369572614550765582) (lf 78074720927756) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 8560199059796312801302) (lf 57729259987013) (lf 57729259987013)) (lf 1990887) (lf 3211625)) (node (node (lf 163834346553390) (lf 9002920912068589207564) (lf 163834346553390) (lf 163834346553390)) (node (lf 8707854109071898083468) (lf 127554355527716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896691) (lf 7600842268271616311320))) (node (node (node (lf 918828892453707914) (lf 9150566932148176764958) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802505322663) (lf 9224434964440348983310) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 134153975529546) (lf 119311441649815) (lf 119311441649815)) (lf 2089087)) (node (node (lf 7896026202252887867526) (lf 747687708901818404) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9371806279240076607646) (lf 1044946171204288532) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6241869901) (lf 3408193)) (node (node (lf 1319071) (lf 1125976880844013580) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 7231871359099246788634) (lf 128107668906181) (lf 128107668906181)) (lf 66527500509225) (lf 3424633)) (node (node (lf 1433647) (lf 9224479999337111142412) (lf 1433647) (lf 1433647)) (node (lf 999913480378695822) (lf 9002956955159259398182) (lf 999913480378695822) (lf 999913480378695822)) (lf 16712114389) (lf 7895918118056491204636)))) (node (node (node (node (lf 1368199) (lf 7822257242551085383708) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 7231817309306648477710) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 9224281871739832057924) (lf 185823505580115) (lf 185823505580115)) (lf 140204310323383)) (node (node (lf 7600842271574514024582) (lf 88520082333708) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 67624059232283) (lf 882790193923571732) (lf 67624059232283) (lf 67624059232283)) (lf 14564384981) (lf 3293453)) (node (node (lf 120409073868947) (lf 909835987185123398) (lf 120409073868947) (lf 120409073868947)) (node (lf 5167980613) (lf 6125012669280108625942) (lf 5167980613) (lf 5167980613)) (lf 14967070935) (lf 3342667)) (node (node (lf 100617059360903) (lf 8707601870102859120652) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 8560235090792355086362) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1007723) (lf 981891933633462330))) (node (node (node (lf 109962438246534) (lf 9150359766565317345310) (lf 109962438246534) (lf 109962438246534)) (node (lf 133053390684306) (lf 8707745986390446866446) (lf 133053390684306) (lf 133053390684306)) (node (lf 64327135158293) (lf 8707773038774536716358) (lf 64327135158293) (lf 64327135158293)) (lf 136905775456473)) (node (node (lf 1728659) (lf 747686058359308302) (lf 1728659) (lf 1728659)) (node (lf 12685107381) (lf 11006148628) (lf 12685107381) (lf 12685107381)) (lf 52232909840411) (lf 3490073)) (node (node (lf 121506572230797) (lf 14093918290) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 7453367393773962166294) (lf 118211393167559) (lf 118211393167559)) (lf 1827033) (lf 3408225)) (node (node (lf 12416524455) (lf 9002893890470824935436) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 7453367401470543560740) (lf 121509793849485) (lf 121509793849485)) (lf 1080994218401956012) (lf 7896044212248988041232))) (node (node (node (lf 5167620109) (lf 8043618172535514284062) (lf 5167620109) (lf 5167620109)) (node (lf 65424633159703) (lf 9224281842053018107918) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716100) (lf 8560235117180634153034) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 140204578791611)) (node (node (lf 1252047979033067543) (lf 270356) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341871) (lf 13153894420) (lf 8523341871) (lf 8523341871)) (lf 138003676356763) (lf 3424553)) (node (node (lf 105014031999119) (lf 675616911396077580) (lf 105014031999119) (lf 105014031999119)) (node (lf 57730333745221) (lf 9076707893861119770646) (lf 57730333745221) (lf 57730333745221)) (lf 1990851) (lf 3457393)) (node (node (lf 7315234853) (lf 115458116829196) (lf 7315234853) (lf 7315234853)) (node (lf 12322848423588720590862) (lf 137449960325156) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16846348531) (lf 8043618169236979400728))) (node (node (node (lf 43432789811215) (lf 8043618180232095678508) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 9076897040647423164430) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 9224480033421971603530) (lf 135804116164807) (lf 135804116164807)) (lf 140204578889919)) (node (node (lf 84628054252200188107210772) (lf 11007172644) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 1107996566926999572) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14832853205) (lf 3522881)) (node (node (lf 1351717) (lf 7305586270103599759372) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 91269800181786) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789404841) (lf 3539321)) (node (node (lf 97318524477583) (lf 891790796242714638) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 129753513033766) (lf 5436416017) (lf 5436416017)) (lf 1117027414004367540) (lf 9371657643955939688476))))))
set_option maxRecDepth 524288 in
private def p26886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfe6053809487e7012c6ea420d87f215041f94207840e0c141064e018bb6158265dc46919751e262f2856081f700a407d471d8f121c72669ccd3071937fe00e8d9a9bfb0d5c19246a38e761a8a6fdc46d067937e626384209bef00840064df5803e00326f9c6330c1137c6271839e9bdf00ac00647718eba1dc23c3c75d0f0d37b60d6874e9bd732ac68e4de989661082658c3d919751e1665887849bcf131c6ed4de18046378207dc27101f53796374833c9bc711b465d4de1816a056407d4cc5816a33126efc4c708d210826eec4671bb71d442104dd999ee06526ebc0bb197d37560118159013d1d563aa85529ba70a9465a4dd18ab20caa6e7c59b19dd1f0e0fe8ca88f770a9467747b18f761f0c04187b0997313242ce8cde8f1f154c65c83388f1b1a1c35b878f0f1a19ea6e6c171018a0a0408145f58bea15826e5c2230165074665081d09b93102c28085508b8f1a2c2e34dc7882602ca6e2c5fd1b8714243384dc1852617e4322414582f205126dfc22303e536f600e80fa9b77178c05f842e9b73177c2b18d3e81cf039c1458dae9b6f14f42a083d49b6b128429384050aa136ce0118094827705c415c810f027536c60b882bd00ae04f26d7c4a5020d36b600d80ab038a00fa36ec6dd032936ae14181b09b530eec6d3c04900e5369605e8d988d571d1c35540a1842e10040504da3809632fa2ebc5d7113b158c2b045818b02158243cc48101e521960db8188906b0c5c1b4832a8d9b1d1c366482986d201023ffc865106a20a408887fe90cb21e4432810d1139368619383d69a4334842e44879821e042c43c4d9f854a07526cec31706d20cb2370c7610dc11ae60b986b89b3702d46ccc04700191be617f81010df21aee3bc86ba9b2f1be417f4d9582e6040c0528d938d761de435346bf8e8e1afa6c6c04d1b191aa629d86bb0ef21d0234bc6970d511b3e3c786ce8d73040c35c813c8edb1e0c3b64d9180ce0032356c37b06551a6e34d86ac866b0cd4653ccb90aa51a3e2a9829b0d1d1d2e3a585528d93154c65383888d731b243c586b88ebf1a5c3af4d8f805e00326c6c025001936266c483609b1705fc12a4d89863a117a371c69b0dc5361e0e581889b0b06140f84d83816e33f26c0c04f001935fe05d800c9afb01ac0064d7b814e0fda6bcc2170802172234ac6950dbe06c2382c73b0e091b0634d86c09aef179c15780bb04810486025812c823f048408f800c9aeb0abc0914d1399661cb236ec6dd1a260cea6b9c48106a135c601583509adf02f4025800c9adb07646544d6b8a5a15426b4c5850c910d4618b83509acf0b240a1c179028519f629d867d1a9a1cf208bc2c902f2045c0a14d658332082a6b1c17905860b8c1894d618bb215826afc21903e504a62538458824f04a400381269aa70c5420285211ab6354c2a8838f094e0cba6aec5430625356e27f8501065d1bde37b82fe9953154c65481d29ab307f40c94d53880a354c2a84d57885210ac2f284ee9aab0c541964d4f9a9e0bfa6a9c36507e118b62d485608c5318a42ab862c8eef011c03847458d361d2224ac6950eed110e27a8513092a106429d84430e7e1cde3c587368d331a643a2853a9aa30bfc33e8d4f8dea35363c7878c8d5f1e0c35746f18f161bc26a5c1150e5a1b0e3b786c29a930ab41358d478bce09022c4c5890c9135162d185be915722ac1894d4384420b1c0c281ee9a83177c2b0416382ee058a69fc5a30ac1233e46783129a7b143433a4d0b9a161aba69dc5a103a534e61d0807899cb33940ea4d378ada158269ac26b062534ce0d983129a63166c0eb4d2f87ba3022696c17705ce058a695c3150ac11b5e68586d69a531c6439647898e761e22693c0850d421c22686c4691a1a0cea350c76f0d41349605f8aba86930c5c1a4467d8d0e19f2691c78b0d91348617f875f0ec21bea2d7c68b0b5d347e3b787848e63178c2b047258f1e1c92348c41f0e6217cc348876a8eb31e043ac468d83fa1a340e9474f99ee064a3a6c74d0aa51c3636c86b18eba1ac2374c73b0e191a3e3a7868f0dd11a4e36e84210d261cca68ec1fd03ad346e00d80969a330f6466d46ef8d261bba68bc5a1071a33940eb4d158d261b72689c6930e1d3446240802b01f534261ee8d089a1f0cf4686c4210e0f1c1c685c7830e5534262cc8cda8e331dbc38c4d07887633e2682c5e70ac1340e18c83bb065d1b9636986e49a0304c40894cff88c2108267ec01d001933ee39d87308ea31d442a94cf98aa6107c3a8c7510e5f1d743974cf78aa61b5c3c1874c99eb06bc0ca4cf38ea2154a369c7810da533c62cc8cde994f329c38c4cef99560752676c0a70036011404c4ceb8b4233a61d08cde99bb011466e4cdb99b60e32673cce3071933963768ce38e761c72670c3a50715337e66d838a8d1b1b9c34686d703253376013800c99b732c438c4cd9817e003266bc38d19ab0cf4669ccb70e2d334638a87038f021c0a667c045014e0262666c0bf0481332e19383d09993097c0ca4cc7816e3316011800c99871574660c045197f006c0064cbd808a003265dc553067a32e63a68cb78f061c1a374c6e903a932d62a98ca903ad32ce3b786e899631a3c657c74f0aa532b62ae855b090210ba655c55319531ba4653c76f0e9d329600d803d014e0f52651c19719431b9c64fc7830dad) (q (ReplayFast.packedGroup 6 0x387c31c4e83874a302c210838306793a06053803e9cff119c605801715d91a7e2238d331c9a154c67d8ce30e9a32dc73a869f172a119c19b8e7b1cdd39f6129818c9cf70e841c1832f0862106a34fc4471a66154c18a8e4d195e1d4c6598cfb19c61a7c0328e631cdd39e61658d3c9cef0d4c729832c80cb119c231846b08ca01945a74e7599f6338c2628cad1ce3107c691c3a1027710c419740659246249c6cd8cc5139629440f183ab03a607542d8838b071202042e084b5001e019439e8d23027539362a98cfb19c615b47268e6b0ece39c4739cb89002e2aaa738ce4d1cda39be72a8e669cdb0c5c1d583a511be26f2735c46108d60d441ec838d071213141d583a5171226f43b08b449c9b154c67d8e4d1cc6154c2b68ce31cd30e241ec83690699399e6578e658ea616ca731c3a11ca60cba726c56d0e961d0c6578cb30aa6338c3a6874908c211ac1a883d907120eac72f85ad03aa398c72689ef0ec22daa726c46b0ada11841a883d9071216b40ea81d3069e07dc0d38e6303660e84197836506c611547264e6385360e342628e2d165116b60ec85ad1cc306b40c44e4d862e0e0472683f50aa233144744e4d8a8639322d6c3a10b5a0cac1a985789cbf0e8419784311c2538c631985f09a6734cc7188c4e9b9b37342a94e3188ce38c266ac3dd19aa0e2272ec2eb0625396e195832f06a610c419d8e598e0e1072718c74d0aa632dc67d841d086238c4614843d161d34ce223856d1a6639646ab8ba69cb3251472c8e4c9a67179c4a2846108d62d9405b82711c5a03dc6a481a9047a0aa41488d329cb306cc0d382190311395e6148017161d39560ec88649ca710c420e4e51855208fa727c4c519bd39366bb8df104c209ac12783129c9719542b04e4985360752723c3cb065d170e176816a888f007c723874d0aa632dc67d84470b862f2c233841d157e10c421e8bc31c633554715c35306751cd606480de8b87111c2a98cfb19c60c5c2b685c303c6268439a876716ea237e05d8d988e6b0c5c230846b06a22ccc1ec838d098a366c5ba45c38ada111c47f8caf1966154c67d874d0eda074c0fb81ab034e095c14485c30ece18245ba863317b637c4135825103760c4a2e1c46b04e22cca223c74b0da632bc3a98cb30aa633ec671874d0eda1d2432581df0b5e07540e9829b03ee0b4c2e18735088e15542ab874704ae068c0d68183048608ea223c1ab04ae182c30486330c6a006400a841d088e108239ac1f70536119c2358b4f1c62155c71545c38ada06ac0d38257035a060c00c8015056a170c3058609083a10843198635088f12ec25a84470c72353439a45c388c2118c232834f06a20d4c1ec857b0af20e3431b85c30b8212d446f86fe9c8f38ec5eb4b3188ce11ac5984e45802e2ada721c2571aed39063b3838d08c20f641a84e3f898a0d341a783d908c238f61c68d290ecd38ee00a8b0e9c7313143b38e379a5232b271ac3531c670f641a64e3184e206aa717c29b1c5b179c715c0b704e20902714c2711aed389e023831500191de63bc8bfe9c4b18cc708c74d0eda182228dc51b02051de65fd855319c633ec708877916fe13141c5841f07420e94218832f17c9388e16081f29c33385c2d941db8b86076c2d847798e9a1db40848e190ef237c412b82530c1218cc6004e21801e2b3a70fc6990f2538761f9812103ee0a6c0eb4e1b84a637c270cccaf0ea6119c2358bef16761d8470a89ae9c2f07640c64e1583c60eac2d94e138c6617b2708c73b1771383e1ec83889be3179c15780bb047d373667d841c9aaf1d443b34cc58096331219bc33719a30e241a9878d87420caa3c5cd2907151d8618b87608f070da4010803c8f030e2466883248ef335dc5bf476f8bce02dc1204769802a2b1a3b3c4c508411d860158d9a8ebb0f7419e475b8ebe1d023a3c60b084219dc25986628e770054567451b8a361e32389c31b1aad19ee0278df08c7712646e641718d1218ea09ec171027919e634386788c731a1c33d41758d1218e2052c1750149172634585c8820705cc08140ff82e603fa07ec17301f904060b981008b8b1a2c2e246f38e8e1c4a368c7470da11b1e37986c68d6b1bcc35a46c58e761b12359c73b0d651a7e39d869e8e471d8439147118ef21c42390c78b0e411d5e3ae87688ea71dbc3ad469d8ede1a723a4c7830ead1d0e3c087668aa71d4c2a9453b8e9214ea3a0c7430a751cfe3a0853a8e7b1cfc29d46fd8e7a14ea17fc6fd05fd1bee37d82fe9c1b0c5465e415582de0552051c1750145055e0b781569b9705f46e54dc782fa371a6ddc31b1b7536be0bd8dae9c170b046af40a182ea028209dc4f9027535e63458d789ae700ac6b94d5b862a356a195c315065502ce0be80b2828305e40a0439b86320e6a0b5c17702d5059e0bb8166865f0c54197442b863610aa214c31b0851109e18d8426995b16841c54329862a0ca21a7c317069d0d2e18b834a869b0c5c1a6442d863610b2217c31b085d0e5e18c8396873f0c641cf410782f6041a1ccc31907310e7618c839c8e8b02e4656416582ee05920b4c17702d11ab618a86ac81cf05ec07341178a0a045a36fc7790dbd1bfe17f853b0e8a1bfa704c1df1951381e1a983388deb1bd417f470185fe1c0437f4e05804e0d42701c045014e01d2090c0b502b204826eac0a7012d) (ReplayFast.packedGroup 6 0x32bc3a98d09146638342314e0f8886383a67acd1d022202123b0c4431d0a110c67a8eb50056009c3a68c9f0ec13ad67078caf0e321d4c5e188ff1d6e38544d08eb506d237446aa834b07960f1422484790aa13ad61ec83411d69391e226832e9c1f03245e94cf588862ee238ac44d1c8d110e00c81df08861c5467a873b195e32cc3a981d303fa383c00d8a4099eb1cec0ef8caf1966074c0fe874b0da61d3464f85e5003633d400a8a049a130f74684833d09661e362308e348e2b110c0ef80c9195e32cc0e98bf503fa006c53144438192110c38a878d03be1cec657855319661c643a986e903a607dc0fe80111c1e26f45208c0b199e0f6419e838d1bf611842598b45017238d2729c0c30205383e0ef8ed10d591e3661181df195e32cc0e981f70e322fd40fe8a6300220dec4ef878d1c1e333a38ac4431ca61794657874d0e9632cc38c8c9f0da63b1c76784b3195a0e8438a4ecf83be32bc2a987531d9e3b461d085b29d9f1ba476480bf1c6a118419d835306553b2600a8aec8e2b0cac19784a706ea16bc0bd831102fa0c3c0e6803a8b5f133426c8550888716bc22185570aca0d0c657874d0e9632cc3a98c9f0da63aa43c68ec6888716bc22181df01923b3c76485e509021c545f28b4506e2097c657874d069a32cc38c876d07b207540e9838d0712182c05f829b03fa12cc1d58677148226f466186628e2b0d9c1a683d90f1a0e2438a87590b653b266118367069a32bc1ec8ec89d9f394c6578cb30e961b4c3a68c9f195e1c642f28ec71d6f0da475b4ecd8cea0c043424e53995e1d343a585e71966327c3698e529d931c6475a45af8b5e155c2b28caf0e9a1d2c6598753193e1b4c7548eab1d8d16be1a7837106a20f64657874d0e9632cc38c8c9f0da60e3425985af1d77179474045af8bce394a221c4611d7632bc3a98ea908c232bc659874b0da61d3464f87190886155c72985af06960da4763cbe519ea30a271bc451065d16be2ab83d9071a12cc740444388c232bc38c835119661d2c3a186d30e9a327c3a983d9071a12cc1d181df0b5e11840648e37002a110c2f284271c2710c47098b0e8887320449d84431c2538de1ec838d0966032471b8e531d0302fc2174e5381922fd467a8c809c6f17942ec8c889c6b1794217472986e20d32064c0c9002e3b1c55f4703883a1cb439487190e060e2471a83249bcb38dc21040c981923b1c5e14d2987ba3792223c40d0ba105ce20385d0827734a420f40c99d8e03242238e531d9204ec0128bcb02e628ca09dcec901923b1c2238ecd03c6394c09d8bcb1342335451981c306f63a02729c567005a0d9c1be834d08c2394a766c13b1ccd3b2e33b860a9d9303242238ec708c2119c1be8bca9d8f077c0648447195e32cc0e981f71d8b007c761c5670386069a0dec1bd034d3b060928179027e154275fc43f083938f62628e3c8d471a8c3764ebd86f6355209dc0c9088e0e841d5813b07420c54230846708d60df44e58b4f00520cbc6cd8431172a131467c437d805a3a82064c0c906fa3ab275dc5651d670dc41a74ead97863a1600b8abe9c4f097c070437d83be32bc3a985b303be389c6578cb303a607f40fb855319c603242d583a107560e944de8a41008a006c0538099012a01d403983d9059a0e340f884c5061a08845c48eb3007e00ec0ac837d020d389e5dc80c911f9240600a8ac491fb00645f240c981923ab228dc6ef03a511961b1834c842315941b3834c81933a1432582111796119c2a98cfb0842119c3a68cb7067a0f74519855319f61d9c5ba83d9195e32cc3b68c9f0d5e12cc70e8b3304be037c0cb860b0c12065420e8499019207ec141851a84230844742874d0aa6327c67d876708ca009c015876194663a8c599446596ea32bc3a980bb1c4e118e70a89a084233a1447e890108c611ac2328b33005602dc3a68553195e327c6718cb30ea638544d087611c1a2dd451984c503fa3474656874f032e074c14e83a90746084412d4e858aa633ec75d8eb306f63a1275dc1df1d7632bc65981d303fa07dc2a98ce308ce11ac5288b4f1d7a1ab41d0838907160f6426283f317293af66578cb30e961b4c3a68c9f189e179c67a4ebb8042154c6718eb30aca3ae61b38eb7869a0f6475ac78d07113ace6578cb30e961b4c3a68c9f0bce33d471d4eb188621cbc20e4ead9d5a2ee2757c40306553a862b28ea09d5b3ab465787531d5e3aa226ac04b0aae0d8c1b283410132027c0be815d02b6154434284d50cc504ee09d8dcc9d5f154c67d8e629d5b119c65787531d522fbc755c3a110693aa60ef85b29d4f0da41a74ab3802e2aca752c01917c13a8e0fe86d184be065a0b9ccd50742396a0aac74d0aa61abc3b68cfb01be038430586090ece05cc142851d02aa1a1c36882fe8e8f1dc43a34cd787b2335a651c1fd032d097665181d284b7097412d86fe9d430d9c1a74e9f8e9a154c65b8e9d99f61074190833a9d37329c7158e999aaa10c46e64e97994e0cea74ac3a50d91394e1ec8e530aa53a4e6aa832b093e141c2a84e9189461912729cce319f60e241d08e5306511b9637281d29d1f00444d34e8d88623552745cb71002e2a6a744c57703293a1e14d8257048133d60d781df19ea060c0ea825704860a6c11d4e859ca6355270fc1fd03a5181e1ab833a85b71824303868705b6))) (q (q (ReplayFast.packedGroup 6 0xd6e65785530e321ba475a4359819207dc032815502360d64233835b0e5207ec0fc87610d2a154c67d87671ce51e460e5818a8d2b15c4064872908ce05fc32585530e9a1ba464f876d067a0f6c72181950c16182414186390d2a1e42479c7710db11d862338e9a8e53119c0aa8a350e523a7c5f2472988ce0554394851116fd1ca618a873486b707f41ee8cd51d2a0e8472d8be486b307dc5f781fd0e5232bc1ad871906b11ca618a872914a21cd60258d7e8e5338745ca41558ace055238dc2531a6513565bb820f802e2a72032c11b03ee019426a8c4b18463a541ec83dd041e298a26ac11b00ca07dc6258caf0aa61c6437486b31d6a298c26a8bf50ec20f6434f8007016e027c5b1814708da389a34fce0d0d3b277c0078b0689ab032465787190236312c2a986e91d6a298c659831503ee16ac1c084d516c611b46fd833b07b20d4c196832b0a0e333c0db83d5081e00fa26ac0b71c1a277c0f18e2f03a912d60ec81d485b70f741c4406580ca32bc2a982db0e321ba467d835908ce1d9c5d3860717110d665ca863718150b6e03281f70b56154c37486b305b60d643bc81fd06b60cec19e83d9096a012c1f9809f028e0e8c5a2835716c912d6536835714810d6e2a986b31816294474a804b07b20fcc04f8b4f028e0e8a1acc55319f61ba40648e831cdd0cde5208017140d0b6e73f806583ee16ac325869f0ef207f40328e69195e154c3a687190ea61ba467d8e750eda2e545d388f308ce0cec1ac835b066e0f6473d83db199e32b44c784b503c60b6c2b985b080cb16ac34f8779062a32bc2a986e919f6019426a8cfb0d6629446628b4f15da107412f873480cb1d4c38c8cb30d3a119c0328c4e8c6f13146704635946e005c4ff45119c721d9c1d0872b065632dc71544d59cee0cea1d1c46b1c4d0ace233833a823707dc064811b0aca0554159893d17ea07f453182df04223a841b383e507da3a4a159c11b0566159465785530e3233ec73584d507460e2226ac767074a39b45c443a387b21ca2159c565062e3a8475c836708c21c6c758832c82ab06e40d3411b83ee046c0aa8bf503fa298c15982df98463a541ec820f8026083a159c11b02aa2fd40fe8a63195e1d4c38c81f71d560e241ec8e15041f333c4ef4155823624fc640893b03ee03242b681a7035606b40d981b5041e0e940aa8c22841f15b40fb81ab04ae069c0d6874d0eda1d2465787530e32192c656838903b614541ec834d06a20d4c230857b1cce182c31b81e105be056e6a7863882ab1d2c3a1874d0e9232bc659893f127624f41d083a90746397c2d6832f065632240ea84a708aa0d4c1b182d30aa215ec2bc85110c6e18d410786ff056609ac6ae411b862e07dc2d581550ef207f45b5811b09aa39247268caf0e321d4c65683891c2a13140ad4e4d9c9e2892724c3ab074a29044de8b89008a154c0068cfb0ece11ac05b8b4489ab39a475584d49a67063411f81d91c91135665785530e321d4c73a83891c2a056e1ec8ee082ab03247268d328237155c2aa81f903fa07ec18b81f709aa39b40aa804b03ee18046578719195a0e2425983d9013e05740ad86850cc6046c00644d5862e1804755815509aa0cb42188d9b995e154c38c8cfb071210741ec84610695055665787531c2a366c2d9846b04be07840aa44d58682155418b804b09aa003408d809e96d707f40fb8b6b1cc63b741d28e95195e0f6438c8cad098a28940098ee1999e263a76ecb89195e154c38c8cfb1cd61d9a731ceab1cc53b0e129823c9cd3289470ece750aa5384e2628caf0aa61c6467d8e4096d707f40fb8b6b1c263a541ec80170026281c0258099014e25c2709c1f70c0229040258caf0aa632cc38c8cfb1cd639b4210838909660f6470e834d06a2027c2508e1296d72dac731ccaf0e3239a2709c52b09192dae1d0832f086207f418b85530e9633ec3a18e131c66331420e846b16d6397c5b24e3394da397c53c4e1387420cac1b18365065e0eac18b8e6308aa118423583511b3633141f688e90aa1366e4ab8d9b1431146e2078dca88c7072c1b8858e8887146c38f43f993fe0fe44b341c1802a2ba2064c4431c260324012802d005228cc5e58b3307ba378a064c0c9017e384c0e08bcb019238cc2318bc29c670c6c74a83dd1466004c00680451341118e70981c11796118c06441c19c2603242218e85178602fc2b688ff0bca18040e08bd7195e1d343a587190eda1d0c7198431089a11242288edd17b60d8c319834f0be21184121860904ae08f2719c5e5085a3b0c25983631c660e3276fc5090ce90df62408d73069e101476f41c186fa0d9c237834d1dc211342288edd080e163c2c581c10c893b86761840306513b7e1a78e3506da16ba761c5e5085a10ac23785ae9c27110c709801f03be32bc65981d303ee3b0a76ec5af0aa211e471a4e13819200647098ea9802a2b7a709ccaf0e961d0c3a98ea907420cbc00a84511c262c5a76dc663058a19d276cc1c300813b5e16586749dab0a343224ed3817e08fa064c0c91da33adc5e94ecf97823b1e00b8aba9d6f00545834eb587ba1d82744c01919a3005456c476199a20ce2221c4431d0a1d82707c5e51c6a10b423084310c123a2419247618886383c5e185530dd21d842218eb500062f2c684801b14653ad605f84430ec22f2c231c5530dd2) (ReplayFast.packedGroup 6 0x59276ec49f1daf149c2a84eb989c20e7275ac5e7047d3ac6129823a9d57179c11e4ea1808a029c70180731d370b340a14617809a169c1ce460f9daa183c30b8d3e8c33186476a4e83858e0b04769848c8b130a5c2c449278772249a73fc2cf0b7a19ca73dc5dd04a208ea07cc4b1020d03d607a800301f139de1e6832a9cdf1404283842c999f0b2405d81428ed7008c0828e648b6333ec3b545798af2333c2d84e6d87761ab2735c3e9073d39a621f8cf8907b0b8431c482b905621ac085889480cb1664032483b8fca20f4087883a9ccb029c01e4cff88d637321c3ccaf0e3233cc3978cff070d398e1c68cff87b233fc1a84d1988c234641a84e619a3e194a72fc2a503ad32260fb8c888f0b1e143294e5d890210ba68bc4c9054a345a72bc27101e13956262841e8e7f125439f4e51805a06a2727c14703ee027a726c46b1bb5392602784e3073902160a481d70d460212721c049001938e602483bb073538ce0f880709c5f1664364478f87ba1e3a715c4671b990cd630183349baf012c6eb4e27817e10b270bc01b1c193856010834c9c1f006c49f4ded8e861d2a221c5a10885369612b82430479110e22183889aff0d5c3c74d6f829202126b6c43b1b99353e010834e9a670c5c39a4d09804e24fa673cce70dd9338626184209957130c6ed457b8e9a1d242bd4c8983b2074a5cac1b714492dae2d2804907820e6a512c01f034d249e2d2839a92470004059822700811e3627f84ee8e530134006471b859a07ca32cc02d035516b6253849f0691118e2f284e5017a10b2212c56508c505ce2b2817286bf08bc0c3421184e2068a0e7c0b7047d0556235841c80cb073c0aa85650ace03240328caf0ea63854212835d04220d7a212c5530dd20c6c5b589af017e003468480451469055606481cf00ca0844657875302aa0d741afc35f039606240ec85b282ab084406481cf02aa0e940e5818903b2399a1afc31b07560e944de835f148105ce0e5837108c606241a6822502e50d7e05f8cbc86bb07f439442118192073c03285ab07020844657871906ba1ab41d0838b096602fc2f2831b07020034216844d064e0d7c70683d5039602b401f435f82120e040288069039600fa1aec5530dd232bc38c835f06ba2e544c780bf1d6a3834512435d817a24fc5d3835c86bf1d4c70a435d92ae34244e5425b83c633ba0aacbe5037206240aa818a84230c6c1088ea106ce149c196832b084a113420183d51c1a0fd20e7c1cf0c020324032825b195e32cc2f287190b560d740ea81d9031a090c1af838b096602fc08d871b19110d7e3a587430e9a1d246578cb3074a16b438d85ef185d0d760e780c900ca32bc65985550e9a1db42d5829b0bca02fc38d8ed3048224ec12b86770cb21e34305425b8aaa096c18d8caf0aa632cc3a986e91c2a279c05f800d008a29b468e8d0917f615b4627425b853617942d58caf196602fc08d871b1da6090449d81db85de34cc33a41cf9956073c1d280c91cde3a546578719074a0e2c28a83d90ea6076c3a6876d193e154c38280651a9e078c0f080bf096617942168431064a0d4c1ab835d06be33841a68923096e249c5f7825b1c1d353e65783a51cc933861a98357069a272c5d38b94839f32bc6598065063603240e781d703aa07dc0ec81e31a9e24744de80bf19c200345f2804503fa29026a7ccab0e961d0c657871900ca17940648d4f031a06241c58243096606dc05f842d086211447188c0113de07f47068a78839f32ac3a587430e9a1db46578cb300ca1794064829b039e02fc38d8ed3048230bc12182570c6618242f88d5d88c210c421541cf9a9e32bc38c838b0966032465980650b56073c0e981d9031a02fc2f2842d089a114476b41cf995e1d4c0e785b29a9f32ac3a587430e9a1d246578cb300ca03241d083ab0b5a397c19781d308a207dc4f78947017e33847068c0103fa38ca655ccab1cad33860d381ab036a3382699c53d0d0932ae6998cab0192251403285e503a6075c0ec829b0312063414780bf048233843948bfa9a6703244a2806503ee32bc6598d3303aa07640f18189031a279c14780bf1c1a29b40fe8bfb1a9e06aa699c1f7195e32cc064894500ca179418d829b017e34cc120800d04962c3c6a78bfb03fa29b4022800f13cd353e0d38ce18366338269ac32f086217ca670c0bf023634d266ac4e5017a38d2667c1d91cc132262f28edf0859320670b81d48e3702fc38d4c4b844207ca5d3c31b1b4924fe18d8d6e8ef30b1c10c831280cb1de403280c9195e32cc0e981d9174e24fc5fa4ba7819201946578cb31caa074a5b1c017159524ee33185031dad1de6032893b01922e9c3bc4155858e24745f28155035208645b14ba7995e32cc0e981d91b0d2dae4928bef0ace06e45b2c1550312062c0d48219058e2d8e1438e5c8ef316ac3bc8caf1966074c0ec80c9031206dc0644ad183a6076449fcded031124f621d85f28bdf18cc2f747299bda1ca249dcded01921ca66b6818886b315242a7817902fa0f4403942df88762b4208dc5e7049e3942032c0c903ee01940aa835917ea07f4531811b05bd1a562558106823703241ac811b00ca07dc0aa8bf503fa298c62585ab0aa61d343748c9f0eda1a545b1846d04be0cec304819506a618c40d6832b0b260624206869f844a174234ac0b70d3d)) (q (ReplayFast.packedGroup 6 0x1f7c0bc882302fa1f040bb885f0a9a05b417f86bf0dc2224c2c485f7112e13ec24c80c50dfe053407f46e18d7e1aac24d8fa685a305f43e08215042e21ec7ca889883eb3e5c0be817702da05e47cc877b02160ae43d981f50a6614e424c849709361274438887310ce21dc16884950ffe184c36f8701042a085c41c8fa910e91b7e2a68177050209fc41c884d0bf61622309c54d061e1e5433c86010bee191224ac543060e184c34242d182ee05e416882d710a60b4e30a87fe83eb05dc3bd810b02fa1ecc15c8f99061e05b40bc830b05a620e410a828110921ffc7d288750d16100445082d110a6185443b857503ea365405280c30d4e213424a86df02e236ac2f58d8a83eb0a0410a817702f20c2c188805300ae04c441d810303ea1af40bf86e11b552286140821505fe361435588a090933e64140817d02ee042c3d98215057205b42a783110d0e0b5c6c282ff02621aac05284011ca50b4e0bb877b02163e64185854905a60a1413f8877109a20ce2fc86748c2b150c18386150d090b4e3bd810b02ee20cc16982d11092214c0cc8fad86220c1c10248338ef6042c0be81770f66153c1888833042e394e2e8887490671dec08581771ca621347cc816d10660ae46cb86bb0616152433a85fd1f5621c2729c16d0ef6042c41982b91b2e1aec7298f989f5703140814fa98a9e0c442c385d49f4f0ffc7aec103114304c4052483382ee1a2c34488751f2a21da3bdcf9902fa05dc0b68179061615243fc87ab05aa19d43bd85f90bee204c41682b504fe032c24c88a11b0a200c7ca8831042e20ca6c2c21510673d74081477b8a920c2c0bc86750bd605dc3fc82d502fa1eac7cc854f062220cc142849d1f521754418821708023eac7d382b7056a201c4098d85100615d40b8877b04a61a5c0fa80530149361618583111b093e9e0bc817d0f56085c24e82850d1217ac2a1816d060e1c043bf8fa69f5705e40be87ab0622153c7cc8833050a12747d485d51062085c34481770ff20b547cb816d0ffe147414e815a9f5305e441986890a920c2c33986750bb217ac0bb87f905aa05f43d5879b02da153c188857102e217443bf8831042e1c0415b82b5100e204c2eb86630aaa36142c645d78a860c1c32b85d70d093e9e7a486010d093e962a783110ba13e8e05f82410c4236ea7d0c17d02ee1ebc10b88609f3f05dc0bc8863021a209a3e5c17702f205ec3e5810d0fa13e76050813101fd3e6e419810b10ed3e660bb817902f61f5408587cc9f2f1524185864b0ce53e562a783110b0a17527c9c0a30d2e1bea7c8c5e704823ad41778f8f850e09ea7c6c4671d7d3e2e79e85509c670c44185817902fa38ca105c2f3041615ac3424f898a0a050a7c3c5051d353e1605d82a7047d368e2ac8da29f070d5c74b40ed81da14ac0b34f81852617ec3244f7f88a611542a84f7d87720e727bdc34f080a0d427bcc2cf043207ba7bbc5df1eeb168c3314d4b9bf2131c6a54f73873a100c1cf4407880e174a6a7c3691a9d3c5e2808d5508163c5a33dc319017a19ec271855b085d3dc611f828704813dbe1dd83989edb169c76d4ef185c60634778818a9dbb100c2f28e6f0bca38d476e842c9ed711246aa4f69887a107a7b3c2ad04de33327b2c9270a420e72695c5631a5535d605d8d749c0f381c1954d1b84a6062a3e9c17702f61f4c06c886c924305f40bb8d1a91e323c44904f6382fa05dc7b0c02707d2025a7afc353007923c627188f0871f05f40bb8179000601cc1c7809690f305dc0bd80b910f1339665685a119c93d7635d8d969eb715342a1856b0ada12427acc3d9012d3d5e32f86829e37102478d4f55851e0a1c0d4409d83da063204dc09b000202727a9c04b02b2048405a8f51824614140a24e1586e238527a7c03b0082104c6e54f4d850e062a6c9c04100761284209855089270a1424e81011b26028a247c4930a7e123a7a5c4a109110b7603e82dd02ad3d2614281749d3b1ba474e4f478a6205aa7a2c0bf0bd23d1c1208d2d05ce05a423e8f449e8f17a405f82ed1dde05a47a2c525085d3d0e263841e9e830eec6e84f3f835606a411e824105ca086c147825106253cf6253849f069d3cee2b6802d09e213bc290847906a13ce629e854707e907ae0f581e706253cde0f281e906253cd617785290c421a12799c2cb1b8919662b6802d008a080404a82ed0cb13cc602683e907353cbe2b58d409e5b11a420e4f2b84460622794c4091e4f14841fb4f25878207b403a4b65836e007c2b38b649e4719bc33a853d0a061a143314f2185ea14c40b44f1f8a0619ca78ec1b90526062a78dc21d011e02ca196c4ad09520cb278cc6630bb219d278bc51f0aa2128424f832c9e2b0d341a88ef38a3e3bca789c50f02893c4628581448b6316c47184f0f8392062a786c49f09213b860168ee09e1710442e94f09836e3c1e0c482c70315121e24380f69e0b06e40c44f03805a0d42780c6270c5e128c3244eff8a5a1a0a77ec2c300e13bee14a80f09df3007c0df81a29def15b432c4ef589c238d2779c4a11b910466161811902853bc61448eec9ddf0bb4076852b02d53bb611082c106253bae0dc85670b213ba60be817b003e3ba272bc17702f6395a774c1b700753b9e2348d0e9dcb17a42154ee38b7e0b2c2868670843f101c10f85d29dc315b41a64edf8a56) (ReplayFast.packedGroup 6 0x17cc7c880d3092504de0be87c10802085c06c85ab0ebe1712099c0db01b20bec17e82bd026e0aec099887f111616e444c817d0f8210040bd87df01b216ac2a680a51b2a1aac24c849d0ec6225c2f985c90ae23e0239bc21708023482390c17902fa1eac41180db01b2084c10b88070def16e432b46f188021d6c6bc43ad87fa016439e8721075911160bb80db01b2199436780cb021a13e43e585eb0bee17e442d884b0932031413f84448197036c36787cb01b219942f581790bee17e440f881109ea126413f80cb088b239426384450e721b0408146cf81b2199406d817702f2043c08882d90ffe19340bb817b02f21f242fb85f90fea1fa406588e4849305dc0bc80db0ff20b547cc85eb02da0a7c2fb85f9105a204c13f80cb0dee1bc4124465782ee05e4418810b10e918660bb81791006042c41c45858c321534187864702fa05ec2c2861b8b06010a30cc54f062218f42e945f381b617cc44d45f5861e153432285e11b76186466645f382ee05e47cd45d781b605dc0bc888d109e043440a45d58e961d0c2f945c780920e7228ec3cd106914562d18e4a89f7178423f842e897f002c2b044bd82ee217c188830700f601f41048886896f0c6c05f8ccd0ac210bc1388f5a85f3169402483c107390b7605f8ed31b8a10b216cc543060e1a0a168c54f0a920c6418a83d0853b05e40be8da90a9a153c0bd8f630036399401d81cb06fd04d60be8179026905d631e858a82af23ac00a88cc82a7130c66f41398b2e399a09ac04900e1036e0bb8179024e23d206cc17702f2049c47a817702f204d406d8111021e05ec3e48543060e04e40a986850c3a187c07a87f70fd603644744153827215547cb830b0a923c644a541398616152433a813902f204d406d811102fa05dc08787a31f4a1fec20082170d161e5c0bd87c902da0c2c2a486730bb2054c2fc85fd0ffa1fd42b08285093a13d432b86990ffe0b5c14e82fe82a704e40bc813501b604440be8177021e1e8c7d287fb042e1a2c0bd87c91f2e05b43f482b504fe054c3ff82d702b5054e0bc81770a920c2c33985d90f2e195c2b04139826a036c088817902ee043c3cb8543060e144c28b84bf097a14543fb87ff02a61fca06dc17d02ee153c18880db0f5e04e420085d110c104e62a783110ba204d43e581391f3e12740b6817702f2036c3f684f902ea055c3ff851705b1055e09a87cb02723e7c24e828502ea05dc0bc80db0fda13e40be87af02da153c18881570a76174416842d98a760a140be87af05a33e840fac6c10d363d720abc13502ee036c28984bf097a145442e885902ee1e742a1830702a71a14341861d0c36054c2d3856082a7150c2a783ef08fe24b209cc17502ee036c09a817902ae054c09c85130a2e217424a87fe82eb05dc06d879d1f2e05e4185854f0a920c443458687114a21843ff85d50bae19d20a9c17701b604d43e5854d061e126424d885b10aa05d40a985f70c91054e0a98fa102ee21840ab817d0f5e15c405286ab0ec6171a0bac17702fa1ebc0bc87ed0a9e152402980591b42215a0a9c54f0622054a0abc17702fa1ebc2a7831108020ffc430885502a7160c2ea4139826a05dc0bc80db0fda13e40b6853b0d8204d406d87cb02ee05e43f6830b0a9219d42fb85f910b6212c13f8faa81b704d43e5817d02ee05b40bc830b0a92043428c87a701b61ffc3438fa5104a100433986751e3217ac2d381391f3e17dc2fc881f102213d424c80cb0e7a236439b84c5088904e62a4830b0ce6036c78c85a70aaa19d42f5817d02f204d408687a71f4a209420081770ffe1a1c28c87cb0a9e0a1424e815702ea15cc40d815302f204d40868fa5104a14640bb80db0ffe1a1c0be87a708021f2c24e8f9702da1a643c9813882eb05b44988171096e1cfa0abc63102fa05e43d38825080205b42a785490ae2162c0b8877d0d32054e27b84f5103a332c40f40db82f204d4086854f0622036c2e8882481b704d4086817902a620240be87a70a321f2c2a1830b0a920c1c342868305a218047cf849d02ea19d432b85eb03ea3d2430e861f0eea208440a86cf01b60b720a9c153026a146408687cb0a8605e4185854906220c1c34286830c020b447cf849d02ea19d432b85eb03ea3d2430e820b0c3e1dd4410807b102a1b3c06d815682eb04d43e5849d050a05f40bc810d0f4e1004345851902da0c2c2a486990efa05d42f5867485a305e408687cb02ee05ec30a8495102a03d406a88e883eb05e43cc830b0a9213d440f85f50ce9054e0be8179026a04343d387cb02ee0be4170814f02960b643ff88151f4a18544128f9f0802124a09ac1f50a9e0c4409a84fa8273147441e413582f607d43ef82d111361274142883302f2208c0be87c102ee217c0b68217080204d40508133026e365209ac17b0fbe05f43e0817710be03fe0a7814b092502860a98401042e1bfc17f813502721aac35f80a1029203fa0a9c21702a605440a682ff0d561afc7ce42d1906607d40bd87df06161524168827f0ef520ce0fa854f06221a2c27dc5d111310b460fa884910660b440bd87df02f2208c0b6830b0a920bfc35f84fb10f618ec44b85f70ce913ee0fa884910660b440be87c11f2a13ec2008898909305dc42f817905c20b643ff8615111920ce0bc81f510460c2c2a482bb0ef720cc44544fb82f6)))) (q (q (q (ReplayFast.packedGroup 6 0x42c2c486491ad221542b880d710c23e8424d868b1af21d8c370869904fa145c16985d68217032c06d80a1021e04340bb844510c503f605080db019604340bb810f10c620dc22280db0142032c0878177021a05f43d7821510c603642d5854d061e05e432480d701fa029402b8059107616f442b40fd82ee05f43d7830f0a9a192406b857102f61f4410a85490d4e1aac35d87110ec618ec2e4885b10c2160c42a849b1b11035e20083ff10c2160c42a40cb8142036c06c85ab0a9a0c3c0be81790216032c32480d702661f2c3d380fd026e10041ff88250b06206a09bc17d02f21e9c4008215026e028a07ec17d02f21e9c4008215050205dc3f6830f0a9a19242b885ab02da0c2c0a4814f027a20943458d790e6e1d8c3b286bf0dc603f40d8817f048a0954408413d82fa05ec30d413782fa05e43d38801042a0c3c2a686490ae205ec35587630b92186c4124133861e153405080cb0c9215c406d817d02ee05e40bd81110fc604cc30d87fa826705dc0bd817901b6028408887c902fa1e8c10a828101b216ac2008d790ec61d9435586e3014a00440d840d781b60284085830f0a9a032c324857101b216ac06b8589026e05f40bc87cb0f4e2094099881a826f0c3c2a680a1019619242b880db01b216ac0be817702f205ec08887a30f921fec3f78133842e10046bc849b0ec61aac37980a500260d82085c17702f23e7c08887fc81af02842a6830f02f2035c41380cb1ad1035e05080db0a9a0c3c0bb817902221ff43678d688143028439080d681ff05240a886a90201035e0bb817901421fe40bd87cd02fa1eac411879b01b6036406b807b029201f4407820b02160bec15a8813026e17cc24e810101b205e4050879b01ae01ec0bb87f902fa1eac03e880f0416208c08582b5102604dc2f980db056e201c2dc86570ffe04f40a880ff05aa16ac35b86bd1a9a1d7c11885c90aea1862085c17702f2036c06c80a10f36035c03d87f902fa1eac03e880f04161ffc343813d02a2052441182d502f61f342a6830f02da042c2f981330dea365c6a686bb0cf2040430084990c8a17dc416420b8a860c44183820b04931454341423182f20c4418386790c0a359440c413d82f202840bb87f901ae036c0a4882305aa05ec3e6816d06161524325829f0ce20b643ff8687049217cc085c49d050a1be206bc0ff02f2028441180db02ee1fe416a817b0f9a05f43d5816d0616152406b864b053e19c416c87ff0d0e092408540d781fe05e4050882302ee1fe416a817d0f5603642a6830f02da028c355813d01ae17cc32281331b82199440988a5056a0bfa06bc17902fa02843d580ff01461aac41181770ff20b540bd87cd01b215342a1830f02da0c1c344828509260bfc06980d501ae0adc15a8819105e201c409827b091a16d411884b6827b05e40be80a10f5603fc05186a51a9a1aac41181770ff20b540bd87cd01b6180409e85f30926035406b814d103220bc33c86210ffd04f60bc80a1104605dc3fc82d50f3603640b6813304fe0bfc15b82b5100e204c2da81370c1a04f213fc17901421e6c06d80d902ee1a1c45287ff0b46195409ec6110ac104ce0bd817901421f3413e827f103204f4409410b8be60a147c940ff82f20284411817702fa1eac06d80ff01b1028606d80a10572042c1508132821705f40bb80db0142042c3d980d902f21a2c32b85b70b7221ac03c8059113d0ae60be817701b6028408587b301b205e410982170dee20ea099c17701b6028408582b91f3205b40bc830b0a9204cc29984970932127424d887310e217cc43384950dbe1ffc38086130c9617dc338413382ee036c050810b1f3204cc13e828504fe214c2f9884d027b185409bc0d90a9a0c2c2a48dc10bf23ddc338413382fa05dc06d80a102161ecc15c8f9902da1bec17f875f0dc204cc45080db0142042c0bb883910ce03642d5854f0622171432b85870ba504ce0be817701b6028408587b301b205e407fc3fd080220ac2db8656814305ec3ef82bb0be61274344813d026605f43e0817710be036c0b681371132085c20080ff014104de0bb885f0f3e036c06c854302f2153c1888307026e0b843ff85d30d0636e434241718bbe34fa09bc17b0fbe0aec2f9849d027a04dc099817d0f8203640b6854f062205c42b885d282e31a240b8877f0b721c04109887e857704f409b813302fa1f040bd80db01b216ac2a6830f02da212415d88a30c9215c439b88991ad2186a15dc0db109204f4099817d0f8205ec3ef817710be03640b681790cca0b643ff86870b0a226405084990bee225a09ec17b0fbe0a1413f85f3111617e40bd87df050a17cc13e85d70f3e03642a6830b0a92183c338413782f61f7c3cf80d90a9a0c2c2a485eb0ce204dc13e82850bae183c2f9413781b20c2c2a485eb0ce2168c0bd87df0f3e15342a18307026e031444b8459017e17946668e350ac2198c3118684826f05f43e0813710fe084c099817b0fbe036c0b6813d0a7214d424e8db10be61b3442482fe827b05f43e0813710fe015c109817b0fbe04f429b8d94827b05f43e0817b0fbe04dc43f805702661ae209bc5eb026605f43e0817b0fbe036418585490b7216d42de86711132225410b840100b213f409b86cb027a031444b85490a9a11640be87c102f61f7c2f386630bea12dc05f8fa3097a) (ReplayFast.packedGroup 6 0xe7a0d8c3570361117627082bb1dba0e7a22dc0211d65111622e854508b50df62348f82866716641d285530e0a0c941be83331d391026261859d19f1101e1df855088033bcc1cf43ff8b3e166c53b43fd803204f21d6c04909c20aec17c83bf1ed904be09781d900ed0e3e21d843d14110e162d0835c8707166c730410f8052043a1bec5991d290dde2b2837c86c3011c7604335862a3c5a064c59901910436201810c865b0a247a642ff87723d9217ec007071d05d62b1817485f716947be42e18bd23a0216ec3771ed50b660268f6085af02e472e42d580923dba169c0491e490af62f08f668577169c75c42b9816e395a15bc5dd1d610ad62d083888543008441440fd805203f2051c2e9014503b617680ec853f12a47c04281805621e213fc04d1ec509e62b68f028493159470a424585ea3d1a118cee916c9085e18a832c842b02fc77240f9853203e2109c50d1cfd082e2f48ccc83eb17a476941b188760acc2338e5882db12cc230842e82b717741298eb1053632020a8c295020d053e20480b2827b005c4fd4137859e14243394133862e34da088c3b91069043e138810f1eaa042a087c271016e042c12082bf04a90436202832a821702dc11e40c39102203c06187da820313cc29e84f081ff11b419d40fd8ad609e40d540db8bba17fa06cc5030ce1035e10c8202819708a42bf8406818f07b40c440a58aaa0ec419584050735028e33085230d0502862a1830702a101560bb817901b6028c3ff80a100aa044408780d9014a144c3fb80c70f2e145416c40c78a860c1c30e8684814b036c02a82a102ee05e406d80a30ffe032c0508055021e05ec08887c9050a12740be87a30f2e1a2406c85ab0a9a150c0b6854f060e031c06b883b056e029427b84f50fe21fd42db87fb0e6e15c42b987ef0d061a1419385150ad20dfa052c16d014a14ea06bc17902fa05dc3d1816d01ae14ec1fe84010fe216ec3fd40d782ee05e407e40c78196036c0508055021e05dc0bd817902221f24142817d0f461a2406c816d018e20ec06b80fd89ee16f43f840d781b605e40bb80a100aa04440b680cb0d12043c0be87a302f61f2414280c71076028c3ff849d0f2e03642d58543061e0c4418380a50e821d7c2da85b90ff6085c378813d0dfe15c43f182b50d061a143f48655030a15842b581cc818f0adc10987008147015416b80a10a2e193406580db021e05dc0bd817902221f24142817d0f461a2406c816d014613dc3f885b70b7a1fec41d8217056e056a051c0d901b6028402a810f0222029416b85170c9a19dc065817702f605e43e48285093a1a240b6830b0dfa14ec6a686c10cf2180430187f7014605dc0bd81790f9215342a1848d01a60402052c17902fa05dc3d183fd08021fc42db87fa814717a47ba82dc80ab032c34480a101b603640be817702da05e43e5849d050a015433280a3021a13e43d782d90ffe145c063810b014a084c2dc883a818f02840bb817901b6036402a8665014604343ce82d90ffe145c0be87af09f217ac06587cb093a1a242d5816d10aa031c1d083fd00b20eb434c84c9098a0e0c1c2877d1172250c42c8f4900f2176c19a85b50ac20d0449440c78142036c051810d02ee05e406c80550cca0b643ff851709f2032c3e58285093a1a2442b85b7014b05dc0be87af02da21847d08132814705dc0bc80db01b202843f6851902fa1e9c06587cb050a1274344816d0146029441280c7042616e440240c782f205b43e5817d0f4e05dc3f68519014a20940d880fe814b085c20080fe814705e406d80d900aa199405087cb09ea12e440f85fd1022031c47240558196036c05087cb050a127434480d902fa05b40bc80fd0a3204343d380d7104a085c2008055100a03fc27b85bd1039015606c80db014204dc07e810d02f213dc40e84f5103e05f43d380d7104a100410b80cb0f960a1424e85ab0146052408086bd0d2e015405240a382fa05e43d38401042e15342a480a30d561d8c6bc857308be0c9c40d413782fa05e405080db01fa04343d380d7104a100410b851901961f2c142849d0d1205b407f40d782f2028406d80fd021a146406587cb093a1a2406c816d0416035c29d869b0b72201409b817d02f21e9c109805b0149035e05080db01fa04340bc814f100205f43d383ff1036161c06b414f81b2036c050810d041605f40bc87a70a32032c3e58285093a1a240b6814f03e9082e0bc84f7026d07d610a80ff81fe14ec34d80a2836305f40bc87a7029f0ff409bc5b7103903f609b817701fa20dc0be87af0196028406d80d9029e1f2c0bb817d0f5e08540bc87ed0f3a0a1424e85ab0a860c2c2a4830703ea1d943388655027a218406b8d3f02a3158c342413d8aea35e207ec1770f3a03642a7831101fa3e8409b813d0ba503f607e8136829f0ff420088570b6e218209bc0d90616152433885a30bce198a085c3ff021503f6050817702f21fb427c879d02fa1ebc06580db0f960a1424e868901b216ac0b680fd026e15c409e86f110c104f62a183070afe092209bc17702f21fb40be87af0a9e0c4409b85d310c104de0b681338802042e0fa853a81fb05dc3ce80a101b2150c183851310ba1a14341861d0a29035e2a783110ba5032e05080db01b216ac2a6830f02fa05dc0b6817902f6032c08684f9021e1ebc3e8886301fa)) (q (ReplayFast.packedGroup 6 0x15842ee8017103205ba393c0170b4202ec06e8aa90b461c9c558481990322ab208bc2f9078207b408b809c89a716942694733898a1ccc38f8e40903b167c5b74813802e15e2408c2530139201e0fe8a6285eb0bd434247f7844e07322c2c5a11c250a161b7834a82070a1408140e59026116c0e580e50b091f8e2b685aa8fbf167c646479d8b3e168463447958b3e32523a9c59f0b4231d23a4cb1b0b3a2bea269c3e107ce15441de84d307391c9e00184c31a3232aa0b8c00b02e11c962ce84c31a0d1c0e2cf8b1a8dfb167c5b046c196de16745ad46b18b422d6a350c0bb163d037600c80dc8c6f14a434145c999f6172207ac25701e910061a6840106a110ce3ef862481bb005c06e8abe850702dc54b40dd802e037213ec0b7150d03762cd88070d1603742b68acf195e1c6431b8cb30d4215a458c8555000e09f46e68cf908d612cc0b9839f07b20fa450381fd19e909f606e856d159e1d3464f8cf30ee21cbc358856916321a2c403843304fa11ac1d1825f1bf2182c304814b029a037c0ca86390506040e08186c10f2909f6403843b195e1d4c13e832310391aee05d80b716551a2e00b84368b83169c1cf440b8a8e150420584ed0731037606e8e850006005c56785ab9dd220422bcc0b715250f7e05b83de897702dc54c40dd802e037421bc0bb1555037640380dd002e002c40a8b1b054a165c2638383195d10662d38d40880309fc1f484011e61037606e87e3002e1fea1efc0bb16590e1e05b87f682e702dc546416f8bc62aba06ec8071d0a1f8c3ce8017074a16642d5833100061c0c21b8433064205cc65785530e9a0e1c1c286c90ea61acc3a484bb083215e434585c107be1c9c39286bb0dfa05bc06e417382e62c3a40fc0bb15611e7600b879c8fc7201c00187e3103520761298e189037005c57d4819887633fa3f1c599074a1f8a409c1cb06e2204c2c2480189920e2a2ffc0030372200209bc1370bfd199e2ff866708ad20562d38d04902703e42c848119e122e540db88650352062c10c82eb1eaa0c4a0b9c00302e62afa407cbcf01922f72404cf550ef1201e00b8805817e2c1a401c013135520060c5822f03511ffe05d8ba28b13169c2c447898b4e1e223fec0b701762c8a3fdc0b701762a0a3fbc0bb164917262308df8878f0f1c2e447f583be074a227c5510b5e113c21343ed87da0f942a847f1890a0fb41a847ef8a56025a3f6ccf719451fae273839c8fd3131c67c47d18006001c3e84781802625322dac0bb154116262c484dd09a216d2381c70308c20d3c1a8835307b21e023f1c4c5070d16261cf8589073911d623a836f069d1f4679883e904fe1f423efc62b05de3bfa3edc475069d1f4678a839e8f9b02dc5a147cb816e2a223d9c5990f651f262a2854b07a23a823e0c0bf16091eee05f8af48e7f005405f873e883f10fc20f4737802e1cda3d9c3a50ef91ebe2348dda851b0a3432447a7802a2a2234cc0b70d311e7e1ee8cd30eb91e7605d8aa28f3702fc05d8b9a8f3311843ae47978b421d4204fc3d9013d1e4e234876682cb059469682450cc51e2e1ee8e3c86670e942a98cdf1d3a1064199477f86ae180a3bec4c50f161dee21d8e548eeb0064009899a8ecb005c00989688ec70064371475f802e2ae235cc1490d711d6e00b896a8e7f02dc547473d802a25aa39cc52f02cd1b3e05f86ce8e4300443904737932e1bee00886fa8e4300544b2460f8032183a388c43b1e591c1e05b895e8e0302dc54846ff8c061c1c796425b8b36096a37dc00f15691be637c8013001e2a2237cc97d002e257a37bc6f70026003c56e46f793761bd600b896e8de71bcc009800f15c91bce4e1801712ed1bc62cb87848dc7004c00b89608dc310f421d8b128dbf10fc79646cf81762a92355c0bf0d551b365b886cb802a2a7a35fc4a70956399235ecd2706711ae623680e08d6f006455946ab99a22f02354c4e7073d1a9e00a8adc8d4b112c213469b8b36077c3dd469981762c8234bc5970aa51a262cd8c2a8cf313741fb46778e1a0e8a13ec0b71529037606e80e104fa040a330cb33016a2dd232bc1c1178d195600a8ae68c87029c00186428c9b110464346439cca05460a8803e8c7717e401d46218b2e321230ec21d0625186e2cd8c508c27000c00386128c3309cc3154615802e3492309c0a719da025c308c2f102cd183e00b8a848c1b11a46ab4605887e3732301c4690675180609e8a2a87fb0ff4515801513f917e608384af007d17d624f84568be714f42a2848a8baf01c403a850f028517261e785508b8b14843c6413b898a04ec65645b58092101c2a883e1073516261f384068b0b000c1b880408b070a4c324457f82f205f40384575893e117a2b9c5970ba914ee175820a8a7309d46bb4117822e01da29bc3c7016201d229ac54b0921101e1da84068a67007c76c452386d600f228cc65d058a19c228bc39f1ee63b5a133c02904ce3bec0d445158a7a14fc22f45138a8e152c22f450d803e06a20b2c52502c913f600f8ba689f329543198a4c85170a2c08344f7885610bc27f845e89eb0bcc34144f387e2148429382e0897b02fc25e44f1898a0e2a25ec273047912e6138810a896f02fc11e436d80560db423b834e893b0054503449b89fe141c1ce44998952190a24bc25f032a23cc6f94495817227e2249c3d91bd2) (ReplayFast.packedGroup 6 0x232e2a1854909de0d82421c32106220c2c0f881ef079a1ca647c801511a513b618c85430a92158440a85e909d90d662b48730864301ac06b42d186321ca206bc017002622a2035c31d03b20c1c0358b8503da0d641688391172e0a7406b8b9906420c741ac84e3060e0c2c27082b1053a232c00680b91085232e183830b05620074421c017061e05dc1858311060e22ec46788e5119623340fe82a50292210a190c31d06b20a7449c800d003a00845e6801711ba232c46b83210dd924e618e854d02fa153c0bd800301be00f401d8939039603741bf4b99863a07b41ac8361053a0c741cf8b991746037c5e6c01711b52e8e1cf85430a9e003401083f6973315342a485e5111a0b8405f8d8308be00346b08253004208f43118aa286c301542a6854302ee0c2c2a7830706c12376187830b06220c1c46e88bb119e166c70f4b979dd22e121c8c54d0a8605dc185854f060e0e442d3805506c30ac405d8360970b2e5c185831103e20f045c242398a9a150c0bb830b0a9e152418385e70bd213a402a823906c20ac25cbc5490a9e0c741c083d307a207b447fc01911fd110e46483dd08862e3e0fe890c970b006447d4b6599f6338c0018e62890f00ac2434b318bc608f2394c01b0e512cb617482b0965717747614b25852a36ba591c50708b12c7e0da824b03152b2e10b864681b7094c06d4ab5838a3cac021487b8bd202fc173887a956712940834aa385c2223424f8527092119be3378675099a14244464a91892213da547c1a9043606aa542c291096d129625284ab085529de255828a914700a44514a55865e0dfa526c49f0a1215424fdc2cb0ce1270e00e80f0932f142c74d496f85523ad23e8c961171e1f4461d4961929a31342648b90929b13142618b9892970c646c0461d85d618724a1c40f07a524c6171827a90cf105443348f3838a0622430c5dd04a6218238dc2210e3523ae164814491730b2478848a58bba156400580051e7d228e25c82710aae06a2450ca2314b21324534489b9136227e44f84c5098e307a44fcc270992304a44dcb8d170e130c5c24899966211a45e648979f160fda44ac5e9017e10bc2ba888c912709ac0d1488d8bd2389a429c49b10a5222e1258265096d221e129818684cf02fc241826384ea36f2085c261016e00a41338263021503ee05b80fa9103082c7c781f490ff0b7c5f18be7087e2b1216fc87f05be2b2a43fc441087a2fda131c263052203c2091c0bb024621ee17682408e73025439c8098896f17a425b4879804a068a43bc4150ba521d62f182408217155c085486b8bc6179c34041438a16050a108c0290421219e11580b290c7000c2ee8253047a2186778823e90bf176c001884b0855216e2ed842c90b316fc42bc2cf1b8521562ab8555073a10b4217850710a7127c28b45f589fe108c2fa484f89fe127c28f85509097212c6aa484d9ee635ac1cf484b865e3bcc21648498a42154241ec3bb0655024e049812c889f1794227440b880a102a269c04f09a50dde015837690771684639478986321e2240ac319102916ae00f85aa81cb159407245ff8ace17fa291c0210a4511762d3845c875b17941d6429d80920a7219ac335065d20be2b5882e9073167c6cf47538b361d4a3cac59b0f291fc601387f088eb15a423a46fb80261bea41bc59f1cbd12f62f084bc85ff169417f4825803639920a5c04f02950456027811486db15941b6445b8aca116a15cc02905711fae18c80270e511f8e01687e28f0b0c5c66e46a9802e258a20cc31908311a86110868b859e07ca325c4110d3d14362b381c30a1918e621e843b15f9100602683e9004e1002305c3191b1918261f48e0486ab02dc35040df802e037c2bc4117800e045a191c0b7151505be2d08c4081bf005c06f8436829b166c588414b8b4e1faa08ac5a70d51040e05d8b9681bf040c41280de8207005c08a80df0b4e16540b7832315cd037e00c80df002620dc3c2843b087a166c3458b1081bf005c06f88371e5a1cac65b877f161e002c08a85671a09037e41b81150c963cb439586af0eda005c31c86ff06aa2c64567846904be0e8c305860901be05340a581028c73005c796872b196e1dfc08a800b10662c3a081c1030c7120de00b816f15d920ce2b18d4083a318241a986310b21064e0c5818d035a07640e881929063062c0c681b51e6d20be13b8201035520b60f68864904f1034413482b86a6180a414c591104f08a42e8441d88ce1072412c5950f090c863748cfb0c060c8479647af898e1eba411c56b0b55165e2cb8652904316942e848198b420c8a08ac01701760454558859f02de16d43fd878588d220846e64115822a005c3c2846910322c6a410c74d196e0c8430148198b3e379a3c2c0170976167c26383f9854a1e1208ac017016e05bc5798a8b054a131c2cf816f0006001c65786c31966045472f8147029207dc00983f89027167c2d08c46864713141918cf88fa3131c623449788d6125a191c32319bd1c9e1298d1b031a072479b82ad04de0ada0b7c81302de15942b4856d002e03745678b1916222c3c2358019157e004c4b8868b018e06b424b468b92e22afc4088b1682df204c0b780170d16002c39385610bc6179c57d8b1916361f4423582a5140e05246a5472781ba2c442d28afa82df000c2d08e130b4202ec409800b0e4e))) (q (q (ReplayFast.packedGroup 6 0x5ec03f857f116222b445980f5114e008c0f780f280ff02dc18b8dee80af05f40bb8311060e015c15c807f00b2015405080b700ae0a0415c817702f6008c078823703e203bc187817d062200243d6803b039a196c2c0428182ee05e4436405780ae03bc187817d062205ec00e87ad00760dec15c81cc80af03bc02b88bd0032230202bc17b02ee028405b801d01e60c4418382b9040615242a7805307a606742a1805707e20cfc3d641ef89120c6c00640f58b420f740fe8d1d01ea1b9a077c0a1033a063405b805900aa05dc0bd801d045a03c2050c0a10002016402a8307061605dc0bc80b7024a0ac42d3802b0a9e03bc1cf854307ed028602c8055060e0c2c140804f0562169c050839707b205dc0bd80b701e2012411b825701e6118403182b9063215342a1817d0a9e1eb401d8353067e1604244837f111a11440f7884311ad07be36e83391222242c487870b0ee237ca050c05900aa0c1c1858281009e0ac40bb817b016e03c4024823701e6018c18c854d0a86153c05087ad03de12241bf8327111907be0be854f0a9205ec0f787831a7e0f5a050c5a7063215342a185490ac215940508489111a0d147b683b908bd0d162a785490cca11441eb4281816e0c6400640ef82fa05dc1888307009a36cc15c820480b305f40bb8311060e0ae41c68059009a01fe1028db280b3007407783a700b20ae41c684170502138405b85e909c60c1c18582b10482095c03f834481df0e9c02c82b9071a138405b85e909c60c1c18582b1048207d41888203063222fc4768913054a106c0778d8302fa05ec0248393072a00ec4568d4300ad106e0be8177110a217403e87be874f05dc05b817b0f510d1647888c312520a941a2405982f605dc05b87a900b10d16494859f11f501660bd8177016e016412b89c280b302dc0bb817b00b209d44e1408182fa05dc1a24059871a0c6402c80491b05016602c838d06160c440f985a5016e15342a1817702f60074079894b091213b40f787ac80b30c4418382b904060e3418c8059117e22b404083951b05020618c80570726360a02cc0b706220c1c15c8203071a0c64259801d001a0e4c1ca88c900ae1a4c45a405782fa05dc0bc80590f62020443e80571015020603e808110d10e3605b82b90966150c0bb81790a920c44183817b033a13cc27584e91aea35dc000804b008e095c079820308c21e941d384310f6a10c4259838d0f2e106a1c6c38d118d1ed618883070406242445f88ad0b42106c39687190f690e9e25988bb121222b46f283a1074e0cbc48148bb86220c1c10184b3071a231c4538de507420e9c19788c0871b12cc2d08ca30db6338c67d8cad071a0f6402c842111691ed6656838d07b201623d2c92d120e2314349c693194513ce05b82b902ee05ec14084f3123e241c3d280230f691e960bb82b9050213cc48f8907016e05ec46287a508c20074078825719461b6c374833b06a61eb23d2c17702f61e92279c281033a13cc47f8905117622c2482c28111fe003c46b48ff82ee05ec05b84f3004603cc23085a1057212cc0be8fad19ae026a45dc0450afd13ce2d0828102ee067405b82b90966153c188830702f613cc10188bb11fe24143d4879e91ff168414084b302fa05e40fe88ff0e3e32b41d0805900f222c238fc7170e3e327c3778ca31a3a095c14d820a91ff12cc1ee838d01ea1c5a45dc19d0502230c15c88bf016e05dc0bd88bb001e229c2bf80010f6923ee482886f90de3472035c17d02f215fc035807291eb07746774889833a01e23f9c5a107191f9645d801511791ef646c801511f51ee6000803c8f6f0ee419547b5938603cc12b846100fd1eb60be817b0f791ea623087a5803a03ca3d1c3671aa9020e0ce818c80ff05f40bd86dd0075018e0bb817b0f71016e0fe874e80b305f40bb87a900b2016c03187ad01061ed202dc17d02ee05e43d280830f4501660bb817900b601fc02c87e48f531ea402c87f28f5305f40bc87b700c61ea2436c04b02491f16234846d1281110e2a1854f07e205f40bb8311060e0824472886d0f8a01f444441a58372159c0d2419d833a3ba422148e7841206aa428c007000205dc0bd8f8d0dbe24dc47387b984ea03c236ec17d02f606b47af86dc8887110c3dc81d910a21684499485190a223944928b8f000205f40bd81d30dce32dc7af833891cb24941ee89329107387c437cca1194521460be81770a86153c1f78311060e081404d88c89087003c45840f582ee05ec65b8c9f067a065c23080f48fe705dc0bc880d00fa1fca3dec01d0079110e0ce884303da150c2a787b907de24841888307040a07640be81791266110c492890d119222dc1ee81fd101a01643de444388862492421c30b062207cc0be817900e60e842a1854f0f720fbc49081d9124a110c4994841922e005c46c41f18a860c2c2a4830703e11ee60be817b11c2005c3c1891c868b220c3dc807f108107c615884ef00a907be0bb817b06860d1405b80f2833b0c2c18881f103de210c0ce87288fa705240bb87d310a106760be817900e6011418a80471196168c47282390ac2000473b854d061e05dc188817b06d20dec01d81cd0ad6067432389c30cca25142b585430a9e0fc40bb8933119224944a488e911ea251c1ee8633029221ba472c17d02f2001c03948dd99ce074a394c8ff0e51) (ReplayFast.packedGroup 6 0x1bb43628112889f115c22786e10c99115e6108c2d087e2b72227cadd0dc22c12221c219040909e62b682791ef61484078436d8a4213fc224827f01e204d4757426784ce120c050811d05c105f62b2802b1ae60b5c240817d06da14841e38f7b099e03c220dc5250a560b82203c1970e1a03820dfc1bb037e03ba1f8c40307db0dcc19543c78856171421743a78bb611441a243958636179469f439380420c5c6c381cb01ca36441c8c371004200fa1c6c4c319b50dfe2d38400868b0d142154009801221821bbc00910c50d8600488a4868b002442543418012202219fc0090c390ce60048a4c866b0024429432180122132189c0090a2d0c46004885e861f002442a430b8012213a183c009112d0bfe004872685fb002441842b580120f1a14ec00909a50a06004844e84ff00241f642638012162211cc00908b908de0048406846b00247bf420380123cda0f5c00903d507c60048d9283df002419a41cd80123b720cec0091dd90616004877882fb00241bb417b80123a4a0bcc0090b5d05de0048dc882af00246da41358012354a07ac0091ad503c6004855081df002418940e386c60ec419540d78012009c026834b109e0e7a06ac3a31c9e1b42062c50d0a66038c53b40c39aee179c15782571d96198a050c27510e902160c4818b065635542dd858f0b26158c25485fb05261912041c1e704520622040c04d05fd01fe05b826280c7002405c836909020d2c1a7855700c6355416b8e6f08061124424407d8ad61cc203dc5a31e5d018e1a0832a80af179421340558b3620ea004c06300f60154004817902fa36a414083cd01de015c2a6854302f638cc11c8001000e011403e82730fca1e0c01e8491064e10ac22187c5124901f602a807b001205e40be8da905020f34719800701020114000823900fe03bc02b854d0a86153c0bd807d0fca1e0c01e83f1064e10b424588e50fa5020603d8055001205e40be8da905020f340238e3280ff018c02a800902f205f46d48281062a015c2a685430a920c44183817b09d617a405f87831982007c01e8327085612447ad827311cd01f603d815680c701ec02a800902f205f46d48281079a38cc000807b00120c3c0be831102f600ec03181cc80f70154004817902fa36a40ce857f008a232403d8ee9121901ee004807b00aa05f40bc8da9033a15fc3bb8045000203bc2a181770a9e0c44183817b031e080c03e83f503fa01fc47288450fae20340a480c1119901fe004856908fe3a9a03ec311060e0154004817902fa36a40ce857f008a063c10180ef00ae150c187854f04f60fd40fe808104be252203dc00902f205f402a8da9033a15fc04185490a9a094c22c8d5500f60d4c14083a100fa249419c87090e161c6439782b511b224b4428893480fb00240bc817d00aa36a40ce857f008a020c2a4854d04a611646aa807b11ca232203dc369001101ae21886fe80ab238400788b68013002406b80550642153c2a4806b026a0f5a035c00901ae0f0407840098a9e15340be854901ae0f4c0bd805500d6000401e8047000e08e4190800907a2232c2d1807f06fe150c39488111a7e117c1a187130a92153c06b83d3008e01541d080171082233447188db0b421df202ac0d70a9e152402a83d3033a15fc0c2804500f6230202ac1ef00fa12cc02a829b01ae03bc0bb817900920f041b08391123638cc1cf859b07b235d44778ee9053a240c46081fd010901f607a88af00fa24640be817901aa230406188ef0142031206ac0f5115e01142bf819d11a6005414e88f8818703bc0a4807b91a601ec0bb817906220c1c0bd801511f23ba4101890303fa1f9c06087ce80fb03d4457807d01aa030c0ce818581de05f40bc87770afe23bc02281f081ab152403e88af082e150c275817d02f203160ce87768187105c061407d915e0c6402480d5118201f411b800c80fb22bc17e841700fa030e0bc81770ff205ec3ea854d0a92234c22b80c510e101f60bd817d000600ec17e84170a9a05e42a488d308ae01f43d087ab018a1f1a03ec0490afe035446082fd02f20c44183817b00fa005447c8ee9030a080c06140d585fa015418c841701de015c2a6854302ee05ec13f8915091611a43f0887301aa224411a8cc085fb0c6418588c105fa3302185c0490afe076406b83c1123608dc719859b02fa05ec774803b12060ae60d6868c846f01ec024857f03b2035c1e0891b082e03bc02b854d0a8605dc188830702f638cc2cd8ee90042240c1018915091607f42348883108e03543ec40d782fa05e406b82370572369c45742b981ae03d211bc0d7050207ba06bc23701ae0a060be8179111108de009817d02f2369c00b88a883e3052446041ef81ea22ba078c0f1002603d600788d281e3035c45740a1817a0282004c0090afd03be02b88e8814305dc0bc80a0810705e40be8da901050286271804f024901fe0be817b007a160401d406382fa05ec1bd803c80b306bc0c1405781de02843de82b901de0c3c1858311060e015c47b8015119d015e0778063016e016402a817702f600040788057008a1f9412b829b0b4221ba02bc05701de0c3c1858311060e22ac00a88a880c70ae402b80a1033a02dc02c8055053605ec03f827500c6121c011857f114e22c445680f5116501fe15c80570142067405b805900aa0a6c2a6854302ee)) (q (ReplayFast.packedGroup 6 0x1ce2351c1fd0fe21a8c6b74437802a10da454c01515911f6e1b287da914f005457f48a586d238fa194c3cb0651226600a8aea912f167c2d08c1e912300543e54889801e2692442c99700e521f6262841e90ef005457142e78006001c053884905ce025243acadb001e26e2413c01515c91fbe5b285528c23000c00383510fde18422c5c591104e162a426ca4103fa2f92421c4cb01e120a627482408233141408c426983fe09a43da427989fe3cf413c4823847e1c4c5984729805a15b41a6cd4f06d21194394834c88cb0434232433b86ae37f46ae833a860f02e41834405809210121f8c0bd07e11b162f486c482a716740a940d787d2035a3fac0d3113117ce2f9818c8fe3166c3fa45518bce1542326c0bd0c9905f605c817c84f300b413c41238556048a398c31910991b7601286dc8b0f17942c34267816e099a031c02100c514c600f8822858b0b1442145018a021cc228cc5030a31028605b80a085eb14c417a46678ad21fc223ac02108e917662ec86668c7b18ac2948626845339dc1e681ed018e02741148d450be73ccc197440d80060d9e2b2836682eb0cac2b1840d02ea18f42a088288a5720bc18544a38c5e189c2f9882f0a56128c078487381be2b7a39bc0150e6d21c62d088dc90db1b8c5e1420586120812435c375065521a60328bf290c70dd41e1832a90c305e471a44df89be03c242fc2e503092176280851f01e11256508801709291fe61bc8d55095600f2277c0bf04ea028424180a3814613ba25ec4bd04e615ac3fc44ef896e17a41708215101218bc2b1829e84ef147c248854509dd09a613b826901dd0936126825101dd216e23185fd1be121562d384e1072d12261dc87b7094e0cba1f0c47f07ce0f842b480f1091212a41a780030cb5115e41c82a508ad214e3568ebd06f6361c3c881cb00de2146021884f85221a52426c049018e045c6c782d2909703bc10181c5030d1ade35b89011761212600d8045014e1ce2209c4130655069e016856d034d02160e5837b01090fc6271804f1c920e642ad83e707c210b421785fb093e142c078436786ce0fc2308c0970c220262343c007074d08ae11588768cfb1a1c33e45f7994e03fa24cc5f70931211e00c8b449087197478f4415882a08ac2e848418176002241dc0b9005217a413888318ff208f2417c5410a96122a406c1570655202e2d3839687cb0f94013836306951b861d880f0880b169c71c883d1a06101437048098416028c31447f989d2082a11ac45110b50206040804d046a0f8c49347e786ae03fa31bc62b0c4e0ba431b44e9951e06ac7aa84e88473013411c47e588f21f8622680f08fb337b471847d780e63e1c03a47d584e635da206cd5502ea103411a47d384be37623e7c3e307350fc61a7834d07e21ca23e3c60306a63a34796438d8b3a0e32011c0231c191f1620788348f7f141c07847bd8b3a0f741c647739e0e07ca35ac23d047e0a6c12b886e81c337cc07086b50ee5067e2ab81a90316069c0cf81888f6b15ac012882f151e03ba3d5c025105d1a061ab86808e3b32b438e85968d0316843c74619840603bc0d9818885e702fc004421981de080c0cdc1c70311066610c8199033606220ccc21905e621ac58f81990d0618dc340853f0c323c1473e86488333066417987ab04321ed20ccc2f3163e21ac10c8199049e03bc3dac21b03111ec651f8a4500ca28e21afcba5174201945cd4199847608fc0cc835e8f5b003c56a421985e62c7c10c80ef03d6080c705818510d608ec0cc8f068f570aa40778b1f04091ea61258184818b070c06247a5809a39aa3d1c56908fe10bc21587a186a23dec29084ff1e7a03c23cbc55b0ad20d44317852d05d23d5a257c5e108fe13da1e9c4af0956152c2a28d5507a51df607781eb059606323bcc2e50339098e02482628e63148420180f0895b12b432247298a4e05ea1b6c45b1d7a20d4124849f0a0e149c1f880f086930d9c2b2847f0bc20d3c1a480030f460db42174727809208e2389c2e3031a062c144819c864f0c9c750470d932e20f401b8da88e170eec41a46e18b4e08d419384dd0739153665b882a818b159c512801f062a0dec75e86ad018a00fc2078df5010e01a42a646dd83fe068a362cab309560a2c5424693879a1ab233dc0dd0f09196e2f0842d0856132c23880f08c9b138c1dd83b1076e013c22480f1058614be295852f0cf50b0e096812505863c4a310c2f916d614841e087b7021a0cbc2538d5b01e115ee319857a8683010434a8d54833f067c0d083408c3b15b472845fb824a12c409545f18c4232322e2c3dd1c5d16ee6f685f08b5f16747c145899a5e28ea2c3c4e10859160616a83bb07b2381a19ac2e1066a22320b4c39b072e013c0b4445d8b4e11722bfc0e90b851546156866305de09022a7c00100ed153610e80b28a9314841fa45439ef216fa299c4a101e100260048b2a8a2f0a5c07742298452161c78541698a4a05a20e7c1cf04f512c6173816a859b011470182cd00e50a6625882990c8913ce2798bc903c62662279c1df03ba2722276c5e108f610ba274c2bf05ca03ba1a0c2eb0681134e49382fb026a1eda268c44901e110a609a839c8567329c1594197832e328469d431188a20c42183c30f1ee6120401583e907ce10a424d8306891312b4243c40501e11176268839c88af) (ReplayFast.packedGroup 6 0x100a140c55709c21a142d3839f1ee60d1c1f382808d0b11bc35244038d0a0c0469e40578806124402b485d9cde2172547c9cb001e2bb2542c4e105c2223424f85a707721f3c2434a778042230a42ac5871dea179427085a709f611e442a473d80221cf2526c01d1185215628488548e8f243c12046d999c61fca368c25f0da21d1c36c4a25944a288a3a3c5570aaa1cbc3a347f7817e00840318d9d06d21124362815105420a243fb48f9817223e2512ccc11319270e00c8b8881eb0a3479c80f49373191476a8293047926de2348caa933300a405b84649063009470643658fb22e4a194cd290aa500f641d803c829f11ac670403d805a02fc418827906ca0c541b48cd905163b8401e8041044e0224194814e932f2abc5538e25155906f601281ff037925be2618e4c9293179c69f4947803e12f2274c0b70bce00a413884e91c59148e05885229283250467c4945898610244a0c43119d20cba229cd5508a6190a487c2571bb1221e008898e890b12143ae4867804e0d9a417c63f11b904161bd81048c6f178c31b82408f432dd400a8aaa89df11fc2f084fb085600843d04483890613ba31ec0190d9913d60a98d2308110d36010834c89170c5469f448589661184170447784860bea0bdcb1f03d6221a07ec56b0c4e18ac31e84f501fa20bc245817a843b352410e44658bc609cc28d4425887638aa09cc139074234d21a7c56906d200841a74105921e041446e43d58ad2000c1a7c34f08ca12140bd43938a960f52048c01d06d2367441a88dd08ee1fe4255891500d22ad40798091029d0e460e58249072610941c8808910cd0b8e3c88ebd109e072c356837b010a214c6db84d1081e010a162c253165607d417182c50cba19b415840a385c2028c10544ef89de0b8249ccb1f126f06dc00f886510be068a0d2c1a510be3c1249ac25506060c3477c808704111a1e18d8cd88cbf02fc15f820b0a03189c32f8b2c86230c6c343831119b110ce18884331c6e0d942808350906317a441849338a2a1e32389c4b70e2607d2489ccb31a2a232247fc59919e50de61bc88fe90f3003c54d486b9536003c4c547bf90d61f82043c0251c1a1b740df8df501de21e4148808689d313a411e44518956129c01e43218bca0f5c1ea84510892169c1908f6c8807100c3df41bb815e007c0dd803a82a3054401e45338a3e14ca3d4c49d1465189600a8b1c820f152c083433d9ea204b206ac46b0006001c65b86af193e0cf41ec80d4851b1894146862e8a7714ec3d448b7858e0fa402684230731196e2f0865b09ae10b2102c2e5040a0ac2406c4110f6d104e024844d116e203448984130fad2036226880c916f138c406c2e1101a0b5242cc5a510b10f8e1f188b6925b22ec70642cf8b7e0b3c06c45cf8f6e173a1f8c04f09c639241cc874507e109e62f480bf04f124a605c8d10924f129c2508214924b012426949218a7a14fc22c491f889a210c078839d0f9e001c21742c7858e3cc248ecb5f16ae18cc5ae491b80560d3c2ab854905ad134628384d080af05e402b491985c2085426d84d0922f009c1a5491580420d2a489c449108524463d282c78aaa18220f9c2c703e504c609884568bb731341528b90886711442ed842687c315a42f083e10865243e00e80408fc3127c3f0490d88f211bc1de890d06c60caa486c47908de0ef43f2832e92170884711430b817a0c2a1f8c3e907e12426250849f1aa9241e00d8375015a00f2194c46f090211e41b4832901e202c45928782920b0f141954329889a0ca2346c1df0d1921567668eda890f0ef42268855090e0caa42ec3f710a91b8612f8406877b0edc370429d809e0ef42d2804f053a0e6a1dec5a5077a0ecc42e8312920715941ca490185162a1408347cf8a3e149c1cb45b1809a1f3a123c46b048e10fc2d88ebe91ff0dd407843c98792391a1f6c3c307d923ee22085d491f31794078817908fa10ba47bc0bf068923c616b84810aae35c213cc56d085609e421748ef9a2a23b637788c88617013c271830e83df0c2c0f748e9854a37aa15fc241057e08f2421c4d71085239e1de83b301e1239607883d70a3e0e5a471c00f15c51d6e00b8b8a8dcb1b94007801315b11b963ad89b68337066c07742fb8b36077c3728182836706cc0da80ee859b029c1664081809a0ee424482fb065e356c04084588b670e942d945b78b6e39e2470cb0b00ca2c1246ecd5516460caa28bc2210a2d236e384872d0f8d101e0a481fd080d236605f82388307077c0c144a98952085213cc02d04f1235e2ce875491a7135c26584d10429233e013873480b706bc02d48cd802a259a126c4a509ed087612688c0810f0004020803b010e08746e3466f817e19bc165896e9197166c3a648c99a3a3a1c65148c788ce379a36ec1bb0db9231644680bd03ea22e40954829804a13a228dc829047900ce01989c280df01bc28d428985120a3c25b448b8942122a39cc3050e71230e18c8e42918325bc755826101dd18562f38241047e0b2c14380ee885318545e18555000e029445f883d077638e445d8428917f2afc00789a0917b003c4ce48bb800e340c41e8e390937126c25388b787d603c245ac0171581185606f8614916711c421348b18b4a1582457c0df17850d961b2846f069d22b615286f0820733fc08148ab996620e45804739844e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54008801904ba06bc0ca86d50da601640ec81fd03060e7c1b3817d00ae2be44b480471cee0f34332832f00ee129c09f8458873f0d9c56b425d80ae05c43d0825d1aee095c1cf425d9aee095c00a801100322bdc21781fd15f2166c0ef825c885f306434989d4884f19943358254816b0c5405a43a3862a33f21cfc5a10fd905f642d8df11aee0a1c12a866b0cdd05c60be80bf02fa015c2968171002a281c00a8b07002a131428e857882e3127400a8b07002a05f4005839f035e15e40a4842715da2c642ef85690ac205c42ca868d16210e7e02b817d073e14b400a80190e020524217846b0746342c3b3442f873e313c614834f1921109e33b8cc8873f05f405f817d00ae0e7c24e80b7002a2bec5838015098a1474549439f82fa006400a8ec9081a2b7a0bec17d093908e622488f88303005450040e188da097c070417d82fa0e7c02b80150bca2bec0c0823909661ba43cc842e82fb3b2402b839f02fa063c3fb80150032015c56d842715ad0d9e2d0874e82fb00842f2836702fa240c12483d9002a006454486a315b918062cc89408baf1b5c664439f873e127209dc6ad1d7a0e84218813a873f0e7c75b45c391761d3a1cfc39f0aca13140c0c3dd03fa06022b2c0570a5b005457d418190e21fcc0c08717193e356228ec3dd1dcd134636c82388853140c33a43bd80420dc42b28e3e873f0ef41cf44278b42016a1dec3bd00ae109c28e8055085214b42b484d08a5b31442968c4e8a3b1684214814b00b6313a214c01900b630a2213c427003230640a58c40877b004400c851d077a10a42cc84c5003207f43f881df0dda21c467183d909e20e8412486ad1815147602b8c4106da139e00c8c1889a30084452439f8bce0e7c26284d10032168411c8ce3195a0e8402d8c4f106a30a2268c01100320ef421481fd03be21c41ec80c90492315a214cc2b06da31421dec10d13961a4c605439f80ae0e7c1de842780aa109c34681af18d9109e02d8c6a877b004400c8c4113aa147460c439f8bce004400c839f077a015446543bd987e0db460b439f821a27143498c06864302bc2eb42bb862e37da11cc5a11191073649d823e8297177c2b4848a821b0c5c3004057821a015c09ec4e10b4e012419a41158bca13842d3800705760e7c19083b7084e055c6aa405780ae22fa086c11500ae04f4086809316e5045609e8057022a169c3b58ece822b04f44668057827a015c08a814b09ce073431e805709ce04540a581cd027a1cf202bc429009a2a6c2d38319031e170c27085e504720aec1cf8f730f4a0fac3c48019077a02e4419805705ba1b321dec56f0d96134445983bc8b8710a454d813d0b4e00645c3801110aa2632214c5c308521c9c54d80bd00920aec1dd89c2875b1e24024840705020eb22e1c13d153610a42e1814b0c7b0eec74445c38b4e00643b58b868a5b06bc346442981d22a6c44341cd817a073209ec13d012603a409e436f863237fa09ec52d06de169c21485c3027a21545b8413d8a5a0c6409e85c38a5a169c3b5836f1d1610a629685a70b8621542144135826a20f2214c52d0852170e1b7863c8a5b170c049852d06de21aa2e1c52d06de170c074898a8b8703a4296836f10f114b629685c3012702ec2738115009a0c6415780930e6914b62e180e9809e139c08a85a7017603a429640b5816a33f22e1c36f110d14b605d85e7055e170c29686628b8735dc15785c3025903a627383191aee0abc00680e9025918062b2894886df105c086417786de05da2e3c99f001e2af224dc669025110a62d3876a8833118448a44078ad21062086c5e7021a2a6c2d3842905a104f606f8cc0821b2a6c2d3892d021a267454d813c821b126c496840715360cc42d38bc3077638e42e3810d0cf1101e300849b125a2a6c5e980df149a2a6c2f380df03fa1acc2348149080e095c120829b17ae0d5c3bf86bd0e120f646598b6b1a622f62359ca9b166518064968a9b0b4e1dac30085a7125a1dac54d8bc3093624b454d8ec70b4e2a6c2f38429149a169c54d8319066220cc5998bdd0fea1b8224dc92d1536169c24d8a2d14621acc4cecaa714551ace06f8a76893724b454d849b178e1acc3858bc08d67005c6928a7689372a6c55b8ac114ee02dc24d870b102a1b6c59785690d662672560c5a7154e2ef2489ccaf12261d5255bc0df002e29dc54d8ab68937169c05b881509362ef459785691d462f12553c49b102926760a483a3178923b62cd81e30f8510a621484be9197232c3aa8c9f11d92336466899c925b2a6c45f48cd801e2afa464c6db0dda232242ac049077638e408685c710aa24b222ec5a70776171c26e804908ba233254dc3b10092169c0848a9b077638e408685c70fae2a9c045892c954f0ec42d3876b1537005400c8ade8763004400a8970864317941d885070772138454d8007064108d627080bf150a08d43374a9b89c208d477a87e10a5314a47b646b984be1ae2473c2990b25100e1f4853f14ee0dbc20148bb83021f0a3f8c1fd0fe116c61dd85b1117523361bc883c90ab022c3eb476b877638e42e3813506551b4600888cc8d573d2c02146a588d61b42052c0a509373d041dd8e39026a171a052c0491e82340c71c80a509351a1600c86aa88071dac30943e79dea215423c846f11cd0eb627085a704c60eb417c85c70a7e) (ReplayFast.packedGroup 6 0xfc4271803d08de11e414e82370bf6143c189855b085a22e438d434789c23bd41f3834710150a0601a83ad0b4e00f418b8d610502001c2c386650bfa13560c586a1031900d601e803500c617a405f8713068a213c03444ad801e2bea22fc9d3001e2be21c8c9a9001e2b221c5c4410bd900d601a881b183106061c885550e7d047e2cf8c7a81eb1f8c01ec11f094e00d401e8181145d00f608f84a7006a2f3c08f84a7023e00f407a8035114d00f601a811f007a018c5ad805904be0e2a01ec11f006a129c22f803d1769117e08f845f094f038c48688d305c1117e01a88a9023e00f62b6803c886700444d743fd822a3bd20b5c5e91e8a21ec29784e305ae05aa08fc11f017e00841e3c8c30e6d0cd6271804f06690e2e63d859f0fd90d8e00a8b00867f12b42c6428b802227ca0a8c8c30dc5047e01a811f006a139a08fc75f177d00d608f803502a1089e007801315b62b14307825f0efd047e05f8227001217a41c0828b023e0b8410a84f709b6144c49383f51229047e2378479023e140c07841f1867e090208fc381017e089c004803506c6129c237890108f20c5c14580210de616743f185e90a8e144c0f8888d035a047c3a3827886c7089c01a80bf02360a2c23184e519aa0abc6bb8f11067f3bbc093428b870200d401080510d0d089e01a873684132a6400a8b3483770d8c4824035817e00d40318d9d0d8a01a201ac021174e3d1405f85e90702089c0dd848105ae093449480f301f608541e384b30012095c35b84ff122a16841fe80350e3e220c35a838b03b2359c69c41bb844e00845d380bf0d7a06ec072800904120a2a150c25f1c490a2e1c082cb08c20a2c15042cb85c224cc10a42a1968a005c549428b866e168414584d51712005c557825f132d0a2e13c86e11862005c58c4279959e005c5f24209804202fc2f4856d04f2146c58f81b7172a09ac0738203030e00ec127833e8377089c0108ba7017e1af43d0843306a216840dd86b704be0ff4756886f003200541528ae48377008405f86bd0bd215b413c851b08de11e41358261051606ec0778e830a4617a405f827908f200842b6851b04d6089c5d38209034e190405f85e907023cec73785051e7201e401b8ee0844f00845d380bf05420b2c22f8009044e223417085750a26140a165c6b700b23ab2113c0210702089c2a5846f124e15241a542279202089a150c0bf004217a42b682790a3613a46a4846f04c20a2c0dd82ca844f148c0bc415180c600841b48d9d089205443e2806301660c34113869505411c064de8643801e2b7a307c8e3138113be4448ac486a3183c1a844338e02006445a43518f4e2cba1a4cbb10022269207ac5e108fe15a41a4843309de000c3218f7b01ea0d4239bc7370ec61bec4b247f18fe21fd64a7800f13f91fc600b87808fcb2fa400989b08d53004c354470190ee2f122d6c0111381117e7a280bf0bca1204015806305ae03cc10a84cd058a103e252845e80d30c5c0108369106a1e0c006840f00d2248a253c0bf0bd21204015821509ee144c2538701069512be2d684ae8e37062c38d818c849b02fc2f484810056093407947db91de235a3ddc59d17bd1e8e130826b05971b4c16580ee8f33031c04e824f03651dfe5708e2515c51cfe2f484e519aa0abc6bb8f350cc50e462f4817d1a7e0e4239cc3a119710e4670d866e81cb039418b802107220032162c0bf058914062ad8500890f112424347178892247a380c4811235133e29e84ce8db30ee442c46158aa2185210dc21b0e711a162f18822860f0c1c47845038a7a140a0bfc17f0d0914ee29d81f48daf11243f245cf9e16173a369cd4911811b2e40482e08d8b02fc36246bd8bc21e8a232c56b08c91a4e18d8e008c8715a43ed452b884614aa074c59d1001024e04980e88acb15ac4cc405982fe0162267c0bf099e159444645038a06190619c888c8acb142c2fd4451808e02f429e813f099e17ea21bc2571a8d0f962288089069507362f381cc82bb05741bc40d58006035212ec78512e9016612e8059002a20120c1c019002200540c14239808a331a0d7c5e505ae133424083e50471016612e843700b219042b28469098a190a02cc6410aca097402c8693002a06bc359887315da0d3c58c46b388d6332436b876680b3016471d46418aca097432080150ff61a8e2d08e1c8d1b0d4c41246438b42376a2e1c0a70c750d9e1b38c06877b012c2e140d58d7e190a02cc05904ba035439f80d3000602fc1de8011002a25ac0538ebd06f6114432143bd84ba1a1406ac0d504ba0ef434686a308b210da351c25d002a15e21dec25d0d460ef22dac0150b691a8e2068ec8877b097406a83bd0d2702ec3d043bd8b42005406f83bd15a91a3612e867781be3aa2191c0150645190606f889081ab097433b80d500b2015c00a86ad1d7a141c1bd817315fe034c2ef85630916162c3208695120e329206ac25d00ae107412e8677081a016402b8c411d7a10c406a467981be306220ec0150f75035620e872b01aa00540b9467780ae139a31ec01918250b261578df1009605647a982c91ae9170e18a8cbe88b311a4288442f968601945a3439f88ce11a45a343678f0a26d212ec0150022006402c818392e2385c56f417586f605d20b8c01113a901de0fe85c280b3127402b81710f4237c46bb82570486)) (q (ReplayFast.packedGroup 6 0x1a425588dc8267179c0994481862e01f223fc3e91dc209cc01b861c805b00b46994479803e230a22dc0bb07790f2e05d894a872b04a4197409f808a027a06bc369069a3674071855501ad0e2647784d10e1e12120a8c01f02a10d1e2b3883a85b7159c1ca420d8bca38d421686650a1215d20fec88d1e1a0b820aec0250979025e04b8eac828b051c7ac4097812e02fc04b8145179e168418a833102ba2ccc1a387a105b62ee445f8cc1041a28cc7a2820707ba05240fe884485b72ccc18a82db07ba28cc66088be868f17a42d08e0f14660f7416d891317710b6e00f84bd1bc62f720aec097028a103c5e78bb90bd2168418a88bf19820d1a04bc145179e16845e9845b08f22ccc23480970a222dd204bc003000e11a446d8e5b0e3222fc1d083cb07120b6c1ec8a33014e3a640ae809688f32f4c0a28bcf0b42116c0698e1d0cc111be234878a88b72f4c0a28bcf0b42116c70e8b7488b70ef4519844b8b420d6a220c47b1231103e18885e9062a12e413882bf12690f9e23d80f086fb159c4a44313804a24fa0a2c313028a166c5ec8621117d01ae41e8d0306a601aa189c33107020c4c73688be82eb158c1bd86ad02ea20bc2c54145828a0f9c1be8761081d104e003808109a5103e5ea8abb0b4e205405288bc86fb0f9c1be814517a6231c5ba43e787ce2f742b5881517bd0f9e1be8bdd0ad609cc1d68003035607dc1f344019966236a1f3cdd316e90eb600f846486fb0c6402780bb1be905161e78145075a08d41be43ad8bd20eb41f343f1877238da1f3c5c716ea32bc659883903c626820a2c0bf009e0c2c2718343079e20ec44682e1118a133c32682a7028a0e6429385fa86270c4c5e743e388922182189c3131772015c1d1c59f17bd0dae2638e688677154c3748705067503860a480e086272f3c1b58bb900ae0c4c5e58b7517be0e8c02b8bdf054a01346f58a3287470c646c187af16650df6561800f13450dae5dc831317ae2f2c1b58bc306ae3e0c1be8caf056611845998cb317ba028413a829b1bc23474519436b8176013c16883a309a628cc5998bd908d223b46e689a10862340a189cbcf06262ee45e98bcb09c60b8423080bd07c60f9c5eb85e907e22f0c1b5860687e33e0c51543e7809e138c1708461111a19341f2ccb107310f8e1a180bd0636330439b434389c62234170849f009e1134326834286270c4c5e743e1817e17a448943cf8776104c681431397a60c4c5dc43ad8b4a0ee44318717065d0c4e02b831314662dd44748bde86e315bc2b0436b8dd22322189c313017e17a400d8347922628ca1a1c3e307310c4e026868685af003c4c742c78b420da4010832b1aaa10c41d08d9a858b0e144ae429d8ad21fba0eac1dd03a909fe21e840884bb005c567424d90062f8a124cab9001e266a10dc21b1369089e4eb800f15f9086e0078ad682d7228466f40f5800e029c0f6809d1c0601c41e78d66811f116c1b88249011e1432031c599190900f6008897c806b089c01e848105c208540b580350172018c3c280f50f1a058410d824c844f00f42408035004e0fa44888313058d086e1798736835f0064009899482d705ac01a803d017212042f2842b035e009c18b8343001905ae01a803d017212042f2842b1c6a1334013844b11f209fc1b5834a807b00d4013803d017e1af201ec035004e00f46ce8369089a1124362827f120e1b5c1a5403d806a009c05f8317197a00f4307801700260972056c7850b5900f614e8227006a009c05f8317007a32f407280ad1a120bcc3f5816b08c21d9401a8027017e0c5c65e85e90b420b14009898312be261c10d84411b4a1f62162c25f0026005c4b68e2512e50a76113803d0fc600d401380bf062e32f43544227807a0394113416b806a0b8410a82cb099622dc289816b07ad089e113829d006a02fc01e80ad1a120bcc3f582c518362cfc60a80e708c20a82162c2e1058a0b2a113c381053a00d401380bf062e00f465e8d0905e602b41658461044e16845a48b2112fa2a2426482a5195e1b0c6804227804e0c5c65e85a1031e089c4de40ad806a009c34382f3017e17a416b871304962acc0568215068713dc49383e4815b1c4c1258555017e046c01a80270d0e11bc1a18dad0f7203bc056830782f2154216bc31705e617a469f866e853b00f43f18035004e02fc18b8cbd09dd027e65a8cdb03ee027a10dc9831c4a261a0d3c02703fe086c0d3416b82d600d2073c59f1865023e0e18ec501ce023a0b5c04d0b4a05aa01ec0bf00790a163dd8bce82d700d401383e902d50a062d0859f18fd05ae1cd87a50766210c2378284823f168408f41098b4a100207acd09006903ce084856d014e184432c83d9109207dc68b408f811e010a01ec0350f0a1cda01ac03d006a17a405f84a702d603d4240802b060e03ca07ac0f5006a129c739803509c60a7417040f5806a05ac25380bf0bd200f408480f5090200ac079c2d701e6085416284cb081d03d601a84a7066e02fc01a8a7701ea26140078a9281eb00d42538281068e03d401e80bf14ee1bcc17985e90b3e0a9413c86b510de090c12f8c31163223ec64d4347850200d425380bf007a15a423f84fb042a0bcc26583e1095d0a0605f80350f120a041a343138696135c0bb430789c6013c3a2830682c73c840b182ed0c5d0a7601a804f017a) (ReplayFast.packedGroup 6 0x218c3db84890772199424d8a5482070f74194816d19b502962aa80a481ef03dc46140ff862a37d207bc0071c720eec09a839c81d3159c349403d803200f2064c0351795030e6608170815b31fc6238c710fce2d82046c25701fd01ee01a809e805b00b404685a3026601ea046c025018602340568bd302fe1192056c0c3019203a421e80ac81d300b403d808d01920c5c79785df0faa09cc0848ef70c3a08ec0fb81ad08ed032606188af015b0094232808d818602b404680c900323082064c08d015a030c016807b0ada0dfc012863d0032019461240ad805a01ec2b6837f00aa009407480ad0176384c3d040ad815a01ec04680c3003200443c289ba815b02b406f808d018603a401680c910ed02b603d808d018603a401680c9003202b2074c08d005a01ec2b6837f09ce030e394807a811b01ec016856d06fe203c5ec40818aa600546718cfb02062b9a03dc07b01d101f608580d480f700b404f80f7011a002c03e807b06fa315c05d80c308d6051c04087a102de19942a98cfb0ece30f457382471885051e06f8c0a818702dc5a7407d811a02ec00580f7013e00b42f38025018615ac139807d021206a40d5823b035a07dc12182fb1131030e04f80f7018612ba098c4c50c01042e22a8326818703dc30d808d01be02ec04f802d0aa633ec191846b02aa108421884b301861e843b38c408187001c30b85c107d6302c6aa83b706f1023607b809f021600b433285a3004a1194305808d169e030c008801902bd030e0b7846b0aa61d3467d876d084212cc06187a1098a004462189c51ada20c41b3410b81ee186c0128465013e00b43058553026233ec3d0808d021619543b3846b18ad04c601680f7004a11943058e290216027c30d85530e9a33ec3b6802508ca12bc012846b084212cc098410b96962d440648b4c81ef051c04f80f7005a037c05d80b702161e840b080fd168a1834273416181761e84005837d00f602dc0b081d5034d05863b0812f8b4214b2085c4130ced04262b5802504e606ac0d482a90a020a5c13440f7828e037c05d809f005a009407b81090f420154085855319f621dc3d5856b04e606a40d581bf03ee0aa47048e7b089e3cb43e6410b816e0094097810b04e606ac0fb8e0901e638745ac412f8ad6042e0798e1d16bd042600580070b4e01f409781d1021103de05d80b708ce03dc3d080550aa633ec085876709cd042e2a98cfb195e1c64079810316b503de05b802d0b4e037c00380f70d1207441a840f78b4e16c41d8408d9a92179c71684b9055209c401284650dba06fc07781a30522042c07b8161011a1aaa0eac5a118f1069e2a986e919f62db423486031e5a1e4c1a984311aaa0d820c1c1f7037e08420a3c183013d04c639a855d018504be2cd8c92821f00545884109802a0a0a081c4f1098a39c207ec5a1183103ce23485531b9a1ba4081402d81e600b47448bd281e71ca401680e99d6e043a047c4c901d20e84097402d81fa15b40168007059a042405b81a701e6199c3d5848104e6178c34185a90c3a189c14b8131011e3c02098c7ab04e6187414b866d01dd03ce01680df01fa051c084811f059a1e8444d8025016e07545e1856d0cf21ccc07986ef0261075661c8e4d16910426166814701fa15b4016800702120fa43048ee10942102c05b861108fe123429e851f03a90b3605d802c83ab0e6405383d6828f1ca407ec02d01fa19dc04f40fd805a02ec07e814703aa1f44409894083ab03f4620814783aa13d40ea802d017603f45ce84c7013e001c01282cd02e60a942348d4b1dce00440a383d91baa25a2166c015013d075601680fd03aa02ec08f8e1d175d07561b18bd0820710c44158d5481fb00b404f80fd03aa1cdc05d800702060b3417c83c1014e1f5a166c0df054a08260ef86a68207037c36640fd805a02041048795059a13342d883bb1a0615542ad80fd0862040c2638f430e5a1b0c659812e8207040c3fe44cd859a124e368809e859b00b404082090f2a0b342d883bb1a0620f42aa855b06a603f4249412f800e0a9441c812f0225124e21886ff0fd238ac35d42cd8762027a104c09f09a200b4104849281fb009413980fd03520a5c16687b4841320f41a98d03086202dc37f820889270a2c04f41df83be373a21ec0df0d4d09fe7a18d131071075606f882682630a940ea89bc821f025c5e3409f812e2f2a016ced1013e1fac01687a1021e00942b6811f1c262bea087c015021d00b6016809e821f027c2b6802507462f7c55f87eb179e130c01687a1054a1ccc3638d010f0a268204fc4cf099a195c30584cd1796027c08787a10fa22bb40988c4104fe272c4188c0a82bf27344188c0e821f027c30584cd10262f2c087815f15e22b9c4b78a8a82bf204c0af84c3087a393413f83bd181d10f613f8b3d1062124a0afcc45169633fc21e8c07106200444e2409f8c1613344098bcb004a311c5798c5d09a61f447348c5b0bba39345a9827104820afc14d82b10022057c04f89ce89a731740878b5319fe10f41de8c1089a3005457944cf804a1192266c183012d0d866378f831839043e01282710e6a368c2af8361021d04c60ee8130897b077c4f54493802225fa0e8c46919e632ec397849281ff11b40e880fe837b159c0de433f867e163a257c01515e1129e0968d630249050e0a1888c890b))) (q (q (ReplayFast.packedGroup 6 0x145424f840f03ad0dc62d48370881f09bc161c6490c6d05e613780fb8d1e090205ac2f3017e17a41a287150e261124127824b016a10a40bc85510aaa03ea0bcc71509b205e41bc8904816b02fc18d840f0e26093c1258429017e0c6c660841904521d4c2f4834505e610f4210874d06ba110c5378c9f14fe011c05a8a1b0bee332412f846d0585110e1798753084232bc1ae8a27150229d452e838389920a941c144218ea61c4c12185e9017e0d1421885d4883308a43a987130496093c2f480bf068a0c6c20c8cc1084210a421ec26f018a11ec3df83c50fc110a6077820311e5108638982430bd202fc1a2843105e600d42108c5b18861f6c529442186ba13e42dd4419817e0c6c207cd870d5a0b8c00e8d7c88170aac12043fd87fa26fc00b897287fb004c0078ae087e3003c4ef43eb938e003c57443e787ce259c00b89b287cf004c3d643cb83961dcc6c341778b4e0fa43d28f31096613740bb8419084100fe042803e878f072c6c387911e0e0e246df82910bf10eee07380df0fbd0ede0e58d870f220dec3568ebd00de214204ac01b009602540ac863a875b12b44ea403f8396361c1bd8f071b7e00fa0bac08502e90eae00789f287531d2400780ca858b0b144ed43a785ea28021cbcafb05a2281a08ac115074e057e2f28a85022a057c2c342f5870a281a178c38514110b66261841e8133009c1f482d901320bc422141278cc60bd409340cb8b3e032a1c4c1891e0e36fc01d42a98552168404586fc85030a040458c9886ff201c3a74349874a1c72169c2a5099233920a7c5d7029d045e1f3886081170d2408b88c316d6022c169437d8036019218fc3dd0d920c7c3c7436791de28e21b1c35d14b10d86101818886b70eac278435183d606221a4cb6b05a63ca417c4341873e1082194c4290cc50c9e426874e861712d40c4419b83d6066a14cc5910532010a17dc35b01e6287215cca4f19822722151c23d126208fa14fc35d1495092650b825f14e1087e0e5837b00360d0210aca5f1c3a28a2104cb910fa2115a082c1cb020907f60d6818b0312090c0ec813883bf06340c581d90571052605d814883bb006c2e140c5818a12da0b8c1710491075e01a81fc835f06bc1a441cd876222fa0d5c5990b65060e01a8aa283030c6c0c0417f80361afa0b4cbb7005b00b401e4087862a021a0b1c69719c6167c2cb8cf10fe6193c15183a907b619f20a8c43f081101ee0a8807b17a5054604b8bcb02a22f3c756870b117d05461638eac82930abc0e641339dbe058a068c6330bde03442f64103806a04ca07bc59d020503262d083dd017e17a41c4403d829203dc01e80c917a5052601e8096825b168423740f7882e03da08fc59d136d04762618e6881ef00f404b8bcb01ee047418b801f0176366401e886c823b00f45e9856d003e03dc01e8b75023a16145e7411d807a2f0c06f815081f7122c33a40f7807a025c3948bca807b00f424e40c5842a0a7c365403d83560314096803d01f620ec13880f70616082c230811f055609c4105829b017e17a415f811d0eba1c24659818303ad04761a380bf18da3a5c1ab840f183103ee062803d02fa04b40d580bf075a20742f480bf02d202fc01a84e3009e07f4551841b02fe0e6207bc27104160b8408e80fa807b03147a2812d035617a405f803d0f4205240d5803d018a3d1409681dd1c5a03dc32e80fb0bd2087a0eec5e9017e1ac40b4c10316b500f6062812d017e00f40b4802901ee0f1a0b4c5e916de2ca415281df16ce0c8c423403d8bd202fc2c387271dea08d40b4803c8293077407d846101ee006460c8c330b3a05220eecb5b0d82040a096c0c5128e04b20a4c4c90f3d04b60d5812d018a00542f480bf02da2bea096c01901a6031405f803502920cd402784e30b4a22340fe8aa30732106c326812d053608220a4c0c51e8a05240ee8b89079e221a0eec0bf03ba039c61982a511ea11e44de41dd879e0ec20a4c0d3017e00d427085870e4e169c11a82fb15460e5c16d86650b7a12646188b89185226f461781490c66077441f432387e216941dc832f10b2203438b42fb817e00d427085870e4e169c77a823503fa2a8c24f853d0a82239210fc169111906ae06280351d9105a628484b90bfa15d207bc0bf081d031600c8ea9043e031400a81ab140d032e2d089da818b0054583821f002a004407b83b90f6e0cbc1a984310dfe249420980c50a12261406582fb0bba04a207bc0f70aca05340798a9281ef007c1e5832301ee05a423c80b701e61d8454b41698eaa1bbc3b0899102d227da07bc59501ee06a2191c01f0b4e03dc0d3876113e10bee79984b8859b168463142c38aee3842154c59f0b362da20b4c2a5107223d425e411f823e38a435840cb84e224941dc85a50bce122c6a48e2d1d5605a432e8211072e032c6a185be843f087c7644283928a2bca10fc7291d5105a601480f70772150c406821f072e1edc0b48d5b0a6603ea139c0f30af106ae00a81aa84d316844ea41ab8356091e2d08afa83570d6c57d413390c604ca0d4c59f0b3627b20d3c59b13d105fe0278479058505b62d0810280c7018c2cd8c6082c316842cd8c1682bf113427083fd0a52121a0a3c3ab0b8902f605e894a826b166c2cf8ba882672a141f887b709120ee452a85090ce21b6418485ce8217166c2cf8c968213) (ReplayFast.packedGroup 6 0xbc05f83451e2201cc2718343009e02f417081f1024a106c07584b080e71c4c12585e9006201d401780bf068a3c4422680ad00e500ce01880bf0bd200cc1a2844d0192138c027864d05c20cac0ab8398819300cc389824b0bd200c403a802f017e0d14788844d019202b6431891901c203ec05640c9806601ce2f48031005e00d418d818f019201cc1b840fb855601b2070c31b198a1c4c12585e9017e0d14224844d084611f40f880f105560f0c0f585f2819317a405f834504ce1b142f480750e26092c07d80ef017e0d142268ab506ea11041bc40ad817e17a401a852b118a01be02581f0806701bc2f48031017e17ac056802f075200c401780bf0bd2383c01940ad866a138c027859505c222542308e6f07c901d61278f84806300c40178035151d00c6018802f05ae2aaa018c2f300622c5c01782f3023100c601880750bd200d40c780ad091602bc2b780838e26092c12785e9017e0d14224844d057a03bc0f580831a8a0f0c08b40af8b461c4c125824f0bd202fc1a2844907da0c1c0cd40ad806201d4056802f015e045457d80bf005e17a41a284310e26090c0578115048e092c12780c9161e281c3ec8b19057a120c0778ab3026902b60178031015a01d2057c00f015e00bc08a810b01c2275209ac1c500360e22070c02f0e26092c12782430bd202fc1a284310192279c4ab87d9003627c415e80e0821716842cd845e815f00bc056c11500e501d6179802f021601d408585e9006202fc1a282f3015e04fc017813512e602b45894135821617a401880bf068a0bcc057813f005e003c0d4891305a22562085c5e9006202fc1a282f3015e04fc09a810a827f0c6c2d286d90f6e1584041857d1e1504d62f48031017e0d142188713048615cc0578b110bd202fc1a284310e26090c2b9802f001e06a4168891312a9048e00e83b68233003c4f740af815e042e085800f1635038624180e0821700bc4f940e1956603bc0e28388815f17a405f80af001e03843a48913072d03862ce8031018b32bc65c8cb3016b0e8441c81d90be502be01789d50b3e13241fc40ad854a096a03acb1d001e27d2039c03f003a0b8a037c02f05e60ff2036c0ef03d623ca018c02f0062004c00b89708067244c3f840318c8626f4017c2f3017e17a401988c300920f3c01784e3112a1c4c1df813f0496153c0918202805f00cc05f803501161c9c179831b19822934018802f00de01b4105825707c205e2036c03505e602fc019872701160f3c5268031005e01b4461406f8552167c2cd810b07fe04d41408c5301c2323a036c1d702320a6c25980bf0636330402985e9006a1e5403781d90a9e0e840368caf1226347c0bc82490676295c2cb82b880df1e54677406d831e1062017c049111600bc10581f504de093c101832101dd00be4458031079e012405f872705e600bc03682031dfa0ac2036c049017e0c0403681430cb60ed4039402f911600c41e78049017e230c39382f3016200bc32d806d04060ac4127818680db02fc2f4826f05d2031478085f5061d00c605f8a4d063633041e7804905e617a401a87910396361c12581e5156600c40eb84d7081e152c493804300de01b41fb839a80db155403640318f22093c10c81431b0e07940e580bf06360f3c02488c305e617a42b1889d04de197c31f84f708f608dc03980b1006201b6410858e80670bcc05f85e9006a0c6c05a8cc10066011c6cc8dff08a2225425984e509b602bc2078927094a01b415380c7013a07b40d681c5039200bc12780ef00ea0aac1d0820b04ae065436d8d150dd2338c65682b5015a167c3aa42b5912e3762153c5e9006602fc17980b5063637fc6608451112a136c057840f124e129403680350a9613940c7875307a20ad444082a702320b0c12584b70d6a095c0bc42b58ea602fc2f480350556082c12b891302f30d24528406d808e1e440e58d870496010c101806d024502be179831b1bfe02fc6608451112a222c07d8203015e07d41278428815f0a9c08c80ef015e1dda07dc0bf0bd209bc2054033863602d417985e9006a063c0bc80fb018e02740f681cb038a072412780ef028600cc2b78d3e80f328f452185ef148900ce05f831b19823d14165827708fa11cc1368033056a01e2161c20301de02bc03c40fb858603ea1a4c349143211b453d434994f629e47128a6c85870bcc33740fb817e0c6c66080b505e617a401a82cb0ea6118407d83830886244c52b8a21054a0d2207dc2f3016a05e413b8753017e17a43c88d8704960764101826d01f505e605a82f31116120c21082cb02f211c423d80c7013a07b415a81cb049e10a40a182c300f215541158ee28843222c05f842082f310f42f4888b017e0c6c66080350ea605e422a8429049e07d435a829b069111563a980bf0bd200d413782410536244c1a4ca57149e288452484c9069105e605a82f302f21d4c21e80bf06363304165846108870f8400b8a0d140a16bc50041798ea617a444580bf1b0e07640bc8202887b222c05f831b198202d41c1842182360af4214438382c217a405f891302c2291c51c8a3f143e0e0c6574419909a32d210cc713049608620a1cf8902850c2e3aa8dd90dde06b4185427783ae00d413b82ca83af223428a81d6881f00d454842c3859602fc01a8303081e09dc13784710585103e18180bf111a)) (q (ReplayFast.packedGroup 6 0xd7450040cd802e032e02f8053006e01bc0198897183600bc56b8e691136032602380bb0575017e029803700de017c06f8785002e0bc400b80df0f0a1684392835d1419017e029803700de00cc02f8ae50986168418b8caf1a3e008446f8a9f054a194a02fcc2f0b420c5c017802111be226c734405380a61d9402f4061898e2e7202fc0530066086a029c06f0066014c00b806107f9014e037803301922b7a01bc06f0066017c02980370c72032c5738afd16021d24679872f0e223d0c5468b9d1d3e38ac2308aff06ba09d46f08a008197005c01bc03300de017c0298c070066306c56b802f087e225c73487551c56373444f889b183a118423483870bc62cfc01b836680a7014c00b8b170e4a2c6a029c0cb15aa23544688ae515c2014c06684350872130c2d0855319e6054c1c68cfb0f0e0fec1ed8ce10e82119c3918163075d03362048ae48197032c6068c370b421d540a9838d0f7a1bbc1d083d91486380c6448cec819710fc06584091821032e21f802f0b4205447158cf91b9a30e444f889b08c211a42f186991692244c13a8de1148d017e037803300be1d94019806f0436017e02f801700c2004c4b940618e4a004c4bb405f81922b544b28ae50b4232bc2a987bd02a60e346598cfb13fa0f6426185a100be0184670845703a611a454f81f707e62a22064c3fd087e1024379406f806600bc0378b0680ff092c787406f802e00bc611405d806600e601786e4806f056403f4033806600bc01c805d1082094c0c681d9006e01bc5ce8ae7188e1f44056c27f019e115a01bc253031a01bc68d81c90396094c0c681d90012001c42085dd005e2584547822903d2212c09b8acb04de0adc14d8ce507420cac19780371109017601780ad00ba03160dd80c180420da46ce88dd124205fc24f83f5069502b601c8033062a00bc40980ad15ce310c1ae8e691492375c3e840ad8506251462d8e6906ba253422d8a56807300cc01780390012177468d884104a602dc0c681d9015a08a409b80f9018a030461d40c5852e10341b483d5159503060808ae9189a258410480bd818203343ee40ad84a6063401783eb00df084c41a4039862a02b401c8239016e00bc3ce8033053e00ac048800c807300bc3ce8033007230ec6328af506c633cc433875718be03441a78c66807302b4114802f0f3a00cc18a803906ba01bc05e8369106a36741d080d502d502f66268c4912c2176c37840ad805e02f4019802f0f3a00e40858aa515d22c342648ce9106900e601780bb077a0a7c1b484851b3900ce01982290ea600e405685dd04a606340ef8137018a346c14b8253031a07a428b8841001202dc4298acb04de0adc0ad82e519660b9c46d8a12818b00cc1148753015a094c0ef80391a36094c2ee8229031a04dc14b81e90a2e002405b884110a60314565811f04de0adc0ad82e50dda0b9c73a8a0e818b346c12985dd0452063409b829703d2145c00480b71082214c565826f056e0b941738a7c815b00e401982290ea60c5405680c9018a31f4302846906ba2d8411c8a5e81930c541ae80f3140208e454640c5862a031411c83151bfe2e74263835d1cd22972062c0f316b502b64a28315070a02b46ff8239042902b618a8e1d01e60bec1ef8cc0807300e401982290ea6346c12985dd0452063409b829703d2145c00480b7108200bc4298acb04de0adc14d877900e7064c1738806807300cc1148753062a00bc01c892f18d224ac63083630eaa32bc11c86ef1a3e2d5470b879b054a20dc41c830b0de219440fc81fb03c2097c12c84c11aa100e601c802f070a01cc64687550aa61b1c3778ce3011e1ffa039c229062a00bc037c053144a33044508a69115a298201cc02f01760e14114831500723304534403981760e1418a802f007233046ff8a1480730e1405d8315005e00e40d68189031607641218cc114ca298447f8757027100e605d8315005e33046ec825704be299c2f1868500ea090412582ab085100ce02e8253031a0764420800900662e7401c8073160201bc0b9407380ba002405b8253031a07640198841173a00e400789db130201be2008838807300bc05e403380ba094c0c681d9108200bc0808009016e00e4019807300de2ac422c84ba80df047c261806f150501ce4bb811f0e0d00ce01c8253031a076400480b71082003c0198979131220e473a86ec8073094c0c681d9108200bc01c896b161a2a94264806f85a6017c22b403984a606340ec8d1b108200bc00789e5131a1324169845707420304066832b00721f7202ec315005e01bc05e807300361cd45ce8227015a25a45808749098e0a9465780c90d86017408940ad801e032c1b589da80e701bc03989690e9202b2039c06f001e032c03940bd817a2742037c0c500de03ac2d08e1d0b42251455840eb823216843a880ea80df031405d83bd05ea0e142d0800f00de0b12062c5a1062a00bc1c280fb161a280c00d8735018a2a9207dc31501f6006c39a802f0217003c2d089e5018a263207dc02f070a298a075c87d05b22eba070c105007e006c1db40c9995e003c45540bd801e2bd2056c35d001e2802039c35d12a101be08e8958806711a408f8511132500c67888f13065d00be2f4802f006201d4019804f817e17a4157846309ca33544628f1100dd00ce0198035005e0f9c2f4803100ea) (ReplayFast.packedGroup 6 0x89419f403780ba00cc2f3802f031e158c07287910396361c03f8037060a09bc33f80d700fa07cc25181dd040e03ea01bc05d006e361a03ec2ad04de351a02ec05d00fa02f4056807d0066017412985e7005e063c03f8d1b031a06b40ec80a504060ab415b8257190a065436a87590356318a03ec07d02c202b402e82530066386c1bb85e7005e063c03f8d1b031a077c05280b30f6101f602e8009016e094c0c5818d015a00cc70d85e7031e031402a81df00fe2b2c05280db00fa296a062c05d001202dc129818b035a063405680331c36179c0c785a103be01fc56580a501b601f450c87d314f502ce3e486470bb102b6019805d0117094c0c6818b05fe1a82038cd7703b6052202ec0330bce063c02e808b00fe06340c58055035a029410182ad00e10296625890b0602073c11d408b8066017402a80630bce01fc0c6818b035a0674038c90f047500de03f8203006d018e2f382ad04de08ea02ec0330486093c125806300ba10a4045805501ae01c404ccc7918ee2bec2a98cfb087e16ec0aa891c80e300cc127824b00ba10a402a80a50116018c121803301ae00bc04c83850aa633ec0388021018a02b4032844f1caa2aa2056ca0b162a19ec57140718aa633ec0388aaf15e21e4c54b4099806600bc04c8021018a154c67d80ad00ca113c72a8155164d02b6056875a8133154c0598cfb01322eac73a84c501c502ce059855281af0ab4136876e81333e3404c40b399f62eb473a80ad898a21f47b48c34814b00cc125824f00ba10a41828063017635dc023826d05da0bbc15d84a7029212cc2ca8cc3014a0d7452d40a5814a0e141d340a5802e25040524071815a2a84038877b15dd02b623387671555026621f887d06c9017602e805500c60eb404c855319c62aac588835b12e1026600789ef0aa610fc67d8e55131d017602a80630496093c12180330bce063c05d8d77055e02b402e891314b60b24025827b05da0cf202ec0331aee095c017805d01322c64576874d193e119c15981951c2215dc587405d9aee095c05d83170042017446780d700ca1fb453580b314e9035e2f389130f62004c4ad409981ae026400789ca81af003c4f840ad855e35dc05d85e70a7209bc07781c511e6357c6df80950c76000419e8eef048a15fc0a4853f0aaa0a3204cc7611c5610fc1fe4063849600cc12780370852022c017806318c600bc019835d015a0262059c44f0fb102b6642837d14c502660178c8a81170ab42f3826f0cfe3c042aa893a80e3154c67d8e1d0ece2b542338ae280df201c0cb405f843e0eda02ec369106a367446e8507072500ce02e805f102200cc2ee8253031a04dc68d829703d202cc3ca851700de002406f80b71082063c3c880ad0c8e09bc15b829b040a064c173884c80bf00cc045806f00ba017c017818f01ae02dc05d80df07760d745208049014e0fa4309809900e214f4667818c81af00cc0458a7700b9022e019806f00ba017c02483190116360c3ca80d701f202ec06f8ad50f962a7c3d78ae481f3330407c811519e60d7439789ff071e3cb208ac35d13f9035e02e803301161e5402483191b0601bc02f81150176037c679872f01ae2d146058ddf1711045600b803300de017402f80e7063233040248d83014b33cc1ae872f1422290c36f8a3680bf02941a6805e81f708cc11782f680bb01bc07d811500ba21cc004405d822a03ec037805d0011045607d8253006600bc0c6818b00120884209868a81f701bc019802f01f6014c08f802f006603ec02986f3006601bc07d8115005e014c08c4115805e014c08a40fb80de00cc07d811d023f1c0c066c0cd10e60b4208ec0fb0de601bc07d8033022a04662cf811786ba1fc208ac2d100bb037c02e40fb81f62c6c07d806f0066167c1ae8a070b3e0b44089c273151d03ee03780fb0065042e1dc832f10ae17ca07dc3ab01f6003c2cf810186ba255a07dc59f0632013466385530dd233ec0078a8f0f8e261207cc35d13f103ae18c88b081c73da420f83411819035e62c8c33193a1c445b740cd86ba281a065c395065501ce10b858280df00cc017806f006e20442f8881104a617740c6813703d202cc0178d1b052e094c0c681e90a2e0ddc46180b710821e44323826f056e0a6c17280728167151433940ad8e1a340a037c06f005e005c583406f806600bc01b806f0e16308a037c037006600bc611805f805e340c41e89210252151c6ad850b05aa35ec6d440538042038c1b480d71b3a23743fc84ab156a02ca01bc02f160e00bc1f84033806600bc01b805300be01bc05e8af480df00cc01b8053002e017e129802f18262b5c60f8841031a226c5ce81d90159014e01b803300a6017c03780bd81be0022037c05f005e2c3401c881100de0e94582406f84a600240c686cf03b20b4a02fc5a104a600bc56c8ae5098621040c68a9f03b20a9441c86eb0f0e194a029c017006e094c2ee8033005e014c02e88110012346c420818d001602dc0d6889b03b2017c0378b8d16921acc61c85690c5901be2d080ad0d32053c14e8b8a80bf002405b82530bba0634408813701f207644208c33015a2e0c34c851d1a1a1a3450f405d801e26f2029c033005e309c01b82530bba017440880091082063405b8101170e226c0ec813708ae03e405e4037819600dc029806f01be1e1402f80cd0e92)))) (q (q (q (ReplayFast.packedGroup 6 0x32bc00a86c319661c640478b0c80c70054367404580c63aa4031804480c3130c0304063862a3304020405f851e164a022c0010089012e02c80478002027a022c0971779010e00d8041008a1a1a020c001039900e64398b06806f35fc1ee8a068067072c3c8837b00be0a4c1488593082a010a00ec31b10a6361c356801d017235f2000c033006e199401b80010e6201040398033006e01fc2f385a30e02037c08d806d055a154411f84b304860ff421d8690805f01fc05b80d7023601b2000c03700fe00bc02084450066063c023810d0f22072c6c3824f018e07ac03180d7091e00040a0804b045e00e406f83e70df2183c1cf825f102e223c0678ade8097063c0198037008e072c06380630002043403f8d8703d6035c15681e70082168c2f3802f0c2a12cc33485b909d614fc4dc859306a6012c1f38d0d0df1012e01b80470396031c039400180fe361c0f580d703ce072c06380bb009602cc00085b90c763d3c6e388e6808f00dc020804700f2031c0d6807d00de03d406f809880df011c019803700fe01e404e824f00da035c020818f012a01f415680c7038a06b412181ed0b4600bc30a8d470966095c175866909d6150428f85210ba633b46a2806f074224541a98099032a1b6c3828ce3064a32b431c4099831e03f4193407d806600dc03f809d049e01b406381c5035a07b401782cd00fa03d41bf407d855a168c30a8d470966095c175866909d6150429085d319da351440383a103221b6c671807c812b01fc04e824f00da035c2d185e700a619fc07a820702ca03ea03cc041008e00dc019802f00f201cc04a80b701be03f41fe86f910ea183c23582a0812b0104019803700e601fc2d1811b00da154425980a501fa0ff47348ade80f301fc2d185e701160ab4137867f0cc619a4275853f0a3e1924314406f805e065436d86d519f61d0c0378079127a005c5568aef14122bf40968a9480df065436d8ce300de005c57a8ae916061a04501406f982616243f94047806e01fc02080330b46179c05d80751aee37c4036825704860c142a884b3012a026406381ed008e06b429b85d31a8a0e8403781950db61b546718743195a24f463b4099806600dc05d8053012a168c03f85e700ea01b42a884b30082063c0258099014b0ff400982691a0d026607e811680f301e4071838515ad025601980bb006e168c03f85e700ea01b42a884b3060a35dc12b802f00e6031c0f68047035a14dc0ca85d30db6351467183a100fb32b46314073805e0104372406f81fa3762031c5a30bce22740058073023601f40cd405d8176012a020c033006e00bc02083b90cd2032a020c0630066179c01b848b005e063c02e808500fe15bc41a8d9d06d22c8c2558ab50efa035c2de818d048600841b48041035a01bc0ea85a118da1ac424b8c7680df0b1c04c404b855e046c7a9804b0165017603180330bce00dc245802f031e08a416680850ade20d46ce84310b7a0634121805d001e01ba02ec05d13c5022e03f866b00d901ce125832d0479018e0198037062a179c2d1889d00fe218c0298063049e01cc117823300da19fc7bb81ef0c51018e0c6806303d5014e03f811b00fa01b201bc033006e169c18c80531ac2094c04985e7031e022c2038095001202dc68d818d015a037c34481df00fe0294131820308060ab44268a450d4a2842056c053006600dc0458095001200bc64280dd1845022e01b803300a6094c2d383191ac2063c04587910add022e019808b00a50256129840509a9014e02980c5012a014c05680370066179c05e80cd01be0b4453b89130f010336679872f006600dc0bb8114817b02540568053006e00cc0c780170eaa33cc377872f02ee213456840ad80a602b405e4095805e025458340c58d12005c0a640bd806e053401780cd160d02b604a803700a60c6400b800f0d12302c61789bd0c0a01242348d83168902560178053002e308a029c03700660e04017845d00a602540a680ad162225c40f187c302260e5a056c02f160d025604a80370066117400781a7005e00cc22e80530632272c08080f3009a360c4c24095805e00dc019845d0d3901be5848b030fb22c2a02ec9dd0fb2278201bc05d00de00dc02e805501ca0254056855319f631e463b8afb1f1a3102056c02f00ba01fc02f80330f22093c04a80e500aa00dc056801d01ae10a41f386f700ca0ccc61840ad805e017403f805f00661e441278095015a15540e58055006e179c0c780bd03ba10a4156893b05de351c00180df085e21343528c3080bf041402f409580ba361c0ec8055012a1a3c05040958066025401781750ac61e44127807f0396179c0c780bd03ba10a41038133055a09bc33f82f6817b0f1c00d8116812b1e44127807f1b0e072c05d8d77055e14e403e8429030a0f1c6df809500020cf42bf853d0a4a23ac09540b3823635dc6f882af067a092c176827a8163179c7914071845e09bc101818c806f017401b806f84a61e4201bc02f00ba00cc01b80e50f22072c6c3807f049e0764056855500e2318c0378003016e18ec1af88e100be0f1c05388071a761b9c00b86af184a28ec5a086b9181101be02e803700fe02b42ac8d8703b21e44127802f00de0384372406f80fe00cc0178cc1085201bc1568436815b361c0e580ad067e0f2c34f864b01620a62056c1c70312) (ReplayFast.packedGroup 6 0x8405b8003166e0d54385813117e1000e069802100060d3c1b48c0308d6042a001c0d301be008405d800b00062ddc56288fd176201fc07280d917d20d6423a807101820adc17f81070f2e2fac2e486ec818315a42f1802101a6037c5628c010c92030431540d988d6021408080fd180210c4659810701b6095c318811681a7008406980bf17e9034e05f80a7805a06dc05f802d000606240c581d9045e034a049c431020501b679980d9111901760b480351765015e012803c809f003c09b404d862600f2022c01317c100ce053804517e100c605d8033006235240c08099005900ce6f88d77050e109c05d811b1be235dc14380331a92012e0f580568067386c0008033009630042598acf020a2fd2025c5a31be235dc14380bb0cca1544335806d04a900ce05d885b09ca0132018c0bb006205f408d8229009d00c66f88d77050e168c15785e709161994335804b012602ec12a8229027e00c402e83c3024e04bc1e98069006615ba025c14b0096179c24582af1aee187c7bb84b301262fc43328ceb027f032c284832e827311a4080413780262b1204fcacf062200d400a800f013e26bc114866e826b3c742c6412b854a04aa099c829007904be6ad84de808b112c51a4007800e011201cc007007104b60038cee806f001c01b412b800e23d2094c0070849049600381d0823f001c6ee411d800e17da08cc0070675045e0038e10822b001c47d4113800e1f62088c0070af504360038cb48217001c74c4109800e341a083c00702b504160038e688207001c67c4101800e373207fc00719e503f60038cae81e7001c07940c188c202160608ebe8067021401940fb800e33fa07cccc101f2000418d8095062a09e207cc0f90043001c01040f98636025418a86b681eb001c18f40958ab20252073c54b0c8a3baa071cb1f04d63cac07740e1803e06dc0cf8b1f016e09c44518937048103762ff800881ab2cac0db826b02f5034e0d180cf83ee001c65440cd800e1d32063c0070ec10316003874a8187001c2a940c1800e1d4205ece910952191205cc0070172008451a40b9807a1c4c1278b1f017209c413581b306c2029205cc03d0e2624e410540b385e600f2056c713163e029443281b70422217c29d40a5963e06dc00f80a510c90196121871280a302b40598a7b015a00f419b80510172255c1148a73003e019205cc00f140d01ce118803c80a3014405680bf1a910146056803d036e01cc5008073015a00f405f8181163e005c51c836100a203fa059c531007901ce01a8073046a18d2039c235016602e439387f5015a01cc05980b90e4e3bd423080bd0026254a05ec0071f0502e611a80b9092902ce05680b3017e02b401e80d3006a169c11a87270b0e3bd424f84910a1215043e783d70b7a2192059c2350b4e17942b58693097e179401a84e10b0e3bd4276851310ba15d2058c5a70ed6057a056ca35014f000402c807a81332c7c04c835080fb02e447c847300f902061488295031501ce2b3878880af06cc0c4405597ea037c5f2404d8bca0134289842c809b17942168e350a2a0ce2003c007009a000402b80590b422f3a026c007009a00040978284809b1e54003800100f6167c02680550c420a2a02ac59f104d013600080a6800f02043ca8073009a00f404080550b2a06dc18c8b1f0a62346c05680071a92046c058818b045a24da056c1b71a36007c0cf800d1e12062c117823303460664194404d8102015418c8073009a009446c802d036e2c7c3058d831e0e06240c5822f03ba357c0d1408180aa01cc040802d007a236402a8073010200b403b80e7014f00641d140a58c763d3c0838dca810301540398b1f010202942d5808f0aae346c0c5826b021624dc120820b077502960db80728103165402a808100e5026633581b281032c7c398801f036e2194047802f1126352431d80070b7a3c6c1cd40558b420154039808102de00d42b680958b5600b2047cb1f03d62192040c081036e031c1d64081866200b401e809f063602fc061407d8bca0f8c2154079801e2b3203bc3b90d5a040a039c07300ee2f92039c0730b362ffc2d08bf10b3e301408883b90d5a042203bc59b17fe16845f88019002601ec39889ae80e716845f8859b17fe167c6028a8509c22f9417c86a880870164021406f934e018e0078ac680b726c40078ad2808f006403d40418b3e0082013c39d1e4e0e6a010c06300320114031802100823aa40138369069a1c2c6e883a100b201dc00a8a0d02a62802013c317004e383411c836901aa3672010c04500c6016401a806f008e308c010831711be00d41b4836d069a1c2c5cf8c831ba21ce462f404780de00d46118021062e237c02c803506d20d343858dd1078a030403988070eaa016c377804680e7330411c845280df00d439e4063800201ea030c00117b5011601c8019007201140008e44808f288c41b8a68808b00e400c80438002025a01cc001007201ec03b80010f5100e602380450086018400a803880c3018420980630b6a016400a8af30d362baa031c063002a09ca031c06100c601642098015161a1a6c3e0406180c2070404085b480c301bc02c800100e601e405d8003000e00540b881731602029c2348061054a343c0a28d4a80f3016470e807381762e7400a80b70176207c4db8a8280df1074031873d00b2)) (q (ReplayFast.packedGroup 6 0x845fd801901c2009c27e802700120c744a38029029209da014cb1f01f203ec30c40278026279c005c5e90026002c0138029023200841c8894713b20d5c08e898101c21dd2014c013004e042c01089af015a00f2013c019004a0304013802901a6005c01b402780760096000825c8017004c001801900022ffc001831b001602e401286f4801717a400189e9028a052463940038006002c06a802706221cda013c00300160304059400b80060c4400481548007008400189470016009c5f882f90996011a013c00b005e17a4025400b8006251c01089af000600844a38e208007000c005805700060732005c00b0007000c010802f0bd2009c114803317e2012e0a280de8067050401e4027804e00845f28027000600cc05c831b004900ce01785e9028a3062001c027004201dc001803300ba2f92019c0771379000e013800f0bd2000c1918ade804f009c017803300ae0062019c055004f009c2b885e9006a00cc2b780eb00b100ce416804c804f01440138059068e0c74017806f00da004404b8033009501be013807300b101b60668cb701fe1dc40178051004e01642b38347130a27c428681c301190166010802f0bd2000c6028bf101ee004c0b180b8804f17a418d85a50ac2159c013805580260152013c0030b4a00d402483c101b60304013405180a2004c02c89e700bb1cc4026405980260144010802f17fa26b40618b6b0dd20f640988dfb167101466368021005e17a4001801300a230144d680f701bd014601780190006014402bc08f015a06dc00f8201112500be010802e809b030401e4047800627ec28c81f4805f00bc0238003009a0354028c799013a0c04036404d863600bc02b8047020a00f2023c02f009a011c09a81f5000612dc13582b105820632026c035009a093c249404d806a013418883e6809b000c036404b800609da023c04d006717a401982ab01c900ce2f48075163e012a017c035158e105c017801500b900be01a8ac700de08a400b8158800700bc1e4866b000600cc13280a308f611c443180f08067011c03d802f0cd6000c038830d022e01640288033018210ca01cc31d006a105c01c805c80e301f403885e5005e122c335800305260a2401a856f06f6164a03ec02f0622011c041866b00060a1c043803c80e31794023866b00060a1c05b829b0512022c038807c81171794017848b062200d42b7857d0b6e0caa03ec0570345014602c80a6800700bc1888047010600c42f2848b04aa03bc0fa84b700a2188c0768003007a12e40d0807d0a4e02ac04d407d806a01f43f088f680fb150429a4051805e0c4428c8eba800700bc188804704aa020c07783c90b46179405e800300fa0f0c2e685bf044201441b9859280a3014401740838bca0c0418180f901ae0af412a8002808f011c057802e808f011c017809900a3179424580350add011e041802f808e02a42f28001006a014c179802f01161c4c0eb80f9048613846008bf1002604040608051021a0514563410d808e022c07c800101521c4c12182f3022a3002080c11512c502a60548047013303e404c40a9808e02060008be4808f1bec03d80590102011c4d2813d17e200d45f085e5012205140284081807a057407c803d05b6020418480a9037e0432054c8d90bca08ac11180a91a8a04044a1410d806203e401e808103fe08440ab88d90bca00d404d81830a420fbc2a5866502950206097813f041614640a1403b836e007c0cf831b020e2194033803b010204320b5c1ff040203ba037c03500dd059e02c862482cb05145f28a350026058e06089ae82330e9408c416197e223646024025804a04120afc4310225056e00086a882b300d40108be082af106c0b3415580421ada09ac0350925037e06080b880bf037c09a805e81cb09ac0724037806e2bea073c4110ba1036606c81b90ace0cfc32580e70d3d036606c8f1d0c963baa048c0c1035d013e02789ae80d313d4602402b9b3a01a403f8694801b0c5c015800d001202420a9c6a316f105461888278829f03044d8400380060a8a0a6c0031bed035600180d480a7000c029414b8006103a07bc00301ed05260018478828b000c0b64119800604620a1c003041905060018830827f000c3d14069800601a209bc003057504d600189b88263000c526412f80060872093c00314ed008e0018022810f000c04341238006146a048c0030121046e00182be822f000c369400980060022086c0031565042e00182d0820f000c6fa4105800632f2081c0030c1504060018e6e81f7000c08d40f980063522006c00300190396001824081bf000c11e40db8766172c1678f7281b306d42b3813481a7000c46140c1800603e2052c0e1014900ce5428032817f000459d40bb80022fc204ac31b012902de0018f7080e7000c07c8072807f00fc00d8122814f00d43b4407183ee043200cc019012d016e0638ad2800702fc05380bb0042000c5bf400b80b601aa001c02100062fbc010800b159d01ae0108ace8017008405b8b3b0016016e00780548017002c069806b01a611a4005802117e213146f2876707421cac2a6832a80ab00844d7400380aa008406980df000613ba02ac003004202dc02a897b001e09f202ac00301a600841a78d9d086203ec02d40038042000c0058835079a2ffa005c021017e0152001c0d301be) (ReplayFast.packedGroup 5 0x304061801d0fca116c73a8b80803b002460080c319f6119c0d88f8d0ece2b1422d8a9c8037042c010800b17e2001c060801b08b6054a00cc00b00320304003802102162fc400e845b007e1a8c5be401d80420064060800700361f942338009180204a40428ac4803701144d340198006001c010810b005a2fc400c8bb317da3a9422d813b0f4100660018011821600840168bf1000e006422d87a1098a047c001802d177600440a74019800600b40108090802b002460040078042042c00180c1000e0934005c003001600b2003c0030182006c00385e7002a00fc005856f17f22fc42458868802b000c0168bf4800f000c22d80c1000e03f4659800b17e22dec60280b51971002e03f801b036e0384784863b02d6038c0d14007800600b40b48b7f135604ac60240038016009410584b70006159c00c4003800e00540018043013d000e00180270b5217a4012811b096e002c00383111a561ab41bd82dd0052095400e803e80530c34223805e800f009c2f48015000e05945f84027800e000c5ff81511802009c01284b70486082c14d85e90ae61bc421884b31c4d009e0a88381180a058409e80b1009d001e01a8006804b00840138015004a1cec04b40258052002c01f80248053002c00e80258002009c0128be4804f002c0018947004e00f40de8033022e00a401780e88067251c130826b0016009c01e81bd01de0944014c94704c202f40058027007a06f42b38003038600a200ac015128e002c00a8003006a009c0398ec509e6033a017c1030b5100a619f80e70b21009e00580030372037406c8188803304cc12581a4801700d4005802117de002c00c8311006a00a40138c54805300d40058c4e804f0064013803500161c4c12189470bd223dc218811318ad009e01080350016006401387690071009e01a800b003200cc2494019804e00640058035128e00a46278c57018a1d0c026800918aa2bb4319838a8053002c01a8c0a804f002c01a83e68033002c00ac03500422fba005c00b0622006400a8c0100c201040b340158006002c00c80c50e86009c00a809700022fec03280291806178447b84310ae6027c602402982be00046aa88f706a6179408881fd1809005600c801500d5009e5ff8001021e025a00cc00b00320c4401385e9128e1c4c47b82430862003c5878b1702262c62013c00b003217a438988f7048610c401389e702820f3c536844b18d9009e4a38311004e05041e780b9089631dc0898c78804f27c408989ee8033002c04b80330761002e0058c290032009c04b803d01821c82013c019128e30c407f8757001230bc0688ade803300845f2400b8016))) (q (q (ReplayFast.packedGroup 4 0x78c03c400f80f60004003800b025a0a6c0508b3a801b000c03d800100162fd2004c003002201ec00480ca800f01ec00380050022000c18a88351b3a0da40a6800d001201fc34a8b2300561e0c4848089122d001e0088097000600040058bf50002002c02d800100160cc40038a35018e112c05d80f3001e006c09889b08017000c005802c80233ab4008800b81c22c7c00f81b7012a002c00c8106802300440408eac80233ab40088015003a02ec0008c050b4e0004009801712c601240938131000a049405f40159d5a00440018025003a00046028015055e386c600887f004e001400b80130192258a013c017021203d409c84b3146a048454340158002005400b8a9d0f662b32012c01d000230140188819041d0046756801d1d5a009c05d8001018633ec0128f4302b6012400b8a9d06de04dc0088a86804b000c75680010049009e0018001003a1024012c00905bd0076001800116c5006e06186e912f6160468184b30125004609c80059d9201ec00280010022002c4d340118002018c002800b80160292002c011163e001400f81b7020e038400cc63b00ce2192002c5590abe001400c826b0245006658f82fd049e1862008c00117dd001e0018021000e00b40088bb301823a3a008c0030022001e00c80070042042c0058bf10036) (ReplayFast.packedGroup 2 0x4003805300d10026008800f00120012007c01100f6002c00680030176000422580f3146a008c59d4009869e001a001c011000e0d3c0088003001e0ee419785090011000e001807b000200440058005026202fc41e8d0306a610c437f8bf4801f01ec000800b000a26bc03d80010022002c00680f3001e)) (q (ReplayFast.packedGroup 1 0x28d422d800d00f60044005800301761a8c0094009801201ec0058003017600045ff8147135d004e03d800b00022dfa007c011001a01ec00580030176) (ReplayFast.packedGroup 0 0x42002c39d800700220d3c002807b0022002c000800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26886 : (runProg 6 (evenMask 217) (s26886,get4 s26886 0) p26886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26886 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5077,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1191,(R Z7045 u74 74),Z1191,Z1191⟩,⟨(R u48 Z2050 48),(R (R Z7627 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2999⟩,⟨⟨Z310,Z5516,Z310,Z310⟩,⟨(R u32 Z1430 32),Z7171,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,(R (R Z7819 u55 55) u119 119),Z2230,Z2230⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R Z590 u4 4),(R (R Z6387 u55 55) u119 119),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1643 96),(R Z7271 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2376 112),Z3620⟩,⟨⟨(R u2 Z895 2),Z6924,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1871,Z7421,Z1871,Z1871⟩,Z2664,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5142,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1238 96),Z7073,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7749,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3044⟩,⟨⟨Z377,(R Z5887 u74 74),Z377,Z377⟩,⟨(R u21 Z1480 21),(R Z7193 u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2273 112),Z3385⟩,⟨⟨Z664,Z6574,Z664,Z664⟩,⟨(R u2 Z1727 2),Z7297,(R u2 Z1727 2),(R u2 Z1727 2)⟩,(R u112 Z2429 112),Z3672⟩,⟨⟨Z980,(R (R Z6955 u55 55) u119 119),Z980,Z980⟩,⟨Z1924,Z7469,Z1924,Z1924⟩,(R u49 (R u21 Z2700 21) 49),Z4746⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z5223,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R (R Z7133 u55 55) u119 119),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2156,(R (R Z7772 u55 55) u119 119),Z2156,Z2156⟩,Z3087⟩,⟨⟨(R u2 Z470 2),Z6130,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1547 96),(R Z7213 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2311,Z3439⟩,⟨⟨(R Z718 u74 74),Z6646,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1797,Z7355,Z1797,Z1797⟩,(R u112 Z2474 112),Z3760⟩,⟨⟨Z1024,Z6999,Z1024,Z1024⟩,⟨Z1960,Z7524,Z1960,Z1960⟩,Z2852,Z4854⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5264,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u89 Z1388 89),Z7153,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2189,Z7798,Z2189,Z2189⟩,Z3147⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z6218 u55 55) u74 74) u119 119),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R Z7254 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2338,Z3512⟩,⟨⟨Z768,(R Z6903 u74 74),Z768,Z768⟩,⟨(R Z1844 u4 4),Z7376,(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3830⟩,⟨⟨(R u21 Z1104 21),Z7019,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2004,Z7588,Z2004,Z2004⟩,(R u113 Z2933 113),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z7050 u74 74),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2065 112),Z7734,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z330,Z5560,Z330,Z330⟩,⟨(R u96 Z1444 96),(R Z7178 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R (R Z7827 u55 55) u119 119),Z2236,Z2236⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z618,Z6422,Z618,Z618⟩,⟨(R u96 Z1649 96),(R Z7275 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u126 (R u112 Z2386 112) 126),Z3645⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6931,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7449 u55 55) u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2674,Z3871⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5147,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1245 96),Z7081,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2131,(R (R Z7755 u55 55) u119 119),Z2131,Z2131⟩,Z3048⟩,⟨⟨Z382,(R Z6034 u74 74),Z382,Z382⟩,⟨(R u89 Z1499 89),(R Z7197 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2280 112),Z3395⟩,⟨⟨Z668,Z6598,Z668,Z668⟩,⟨(R Z1759 u114 114),(R (R Z7303 u55 55) u119 119),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u112 Z2433 112),Z3697⟩,⟨⟨(R Z986 u81 81),Z6963,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1932,Z7482,Z1932,Z1932⟩,(R (R Z2731 u85 85) u119 119),Z4760⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5230,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1330 u25 25),Z7137,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2164,Z7777,Z2164,Z2164⟩,(R Z3104 u128 128)⟩,⟨⟨(R u2 Z474 2),(R (R Z6154 u55 55) u119 119),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1557 96),(R Z7219 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2315,Z3452⟩,⟨⟨Z735,(R (R Z6694 u55 55) u119 119),Z735,Z735⟩,⟨Z1812,Z7361,Z1812,Z1812⟩,(R u112 Z2480 112),Z3764⟩,⟨⟨(R u68 Z1029 68),Z7004,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1967,Z7534,Z1967,Z1967⟩,Z2866,Z4904⟩⟩,⟨⟨⟨Z277,Z5277,Z277,Z277⟩,⟨Z1395,Z7157,Z1395,Z1395⟩,⟨Z2204,Z7802,Z2204,Z2204⟩,(R u126 Z3192 126)⟩,⟨⟨Z555,(R (R Z6278 u55 55) u119 119),Z555,Z555⟩,⟨(R u96 Z1602 96),(R Z7258 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2342,Z3521⟩,⟨⟨Z774,(R Z6909 u74 74),Z774,Z774⟩,⟨(R u68 Z1848 68),Z7391,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u113 Z2615 113),Z3847⟩,⟨⟨Z1138,(R (R Z7027 u55 55) u119 119),Z1138,Z1138⟩,⟨Z2016,Z7595,Z2016,Z2016⟩,(R u113 (R u89 Z2939 89) 113),Z5060⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5116,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1212 32),Z7058,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2073 112),Z7740,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3030⟩,⟨⟨Z341,Z5693,Z341,Z341⟩,⟨(R u96 Z1451 96),(R Z7182 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,(R (R Z7838 u55 55) u119 119),Z2240,Z2240⟩,Z3326⟩,⟨⟨Z634,Z6442,Z634,Z634⟩,⟨(R u96 Z1655 96),(R (R (R Z7283 u55 55) u74 74) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2401,Z3654⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6944,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1905,Z7454,Z1905,Z1905⟩,(R Z2678 u114 114),Z3883⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5183,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u89 Z1284 89),Z7088,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2136,(R (R Z7764 u55 55) u119 119),Z2136,Z2136⟩,Z3052⟩,⟨⟨(R u68 Z392 68),Z6066,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1516 u85 85),(R Z7201 u74 74),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2287 112),Z3427⟩,⟨⟨Z676,Z6606,Z676,Z676⟩,⟨Z1765,Z7311,Z1765,Z1765⟩,(R u112 Z2437 112),Z3704⟩,⟨⟨(R Z1015 u4 4),Z6969,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1951,Z7491,Z1951,Z1951⟩,(R Z2757 u50 50),Z4775⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5250,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u89 Z1340 89),(R (R Z7141 u55 55) u119 119),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2170,(R (R Z7787 u55 55) u119 119),Z2170,Z2170⟩,(R (R Z3127 u57 57) u62 62)⟩,⟨⟨(R u2 Z479 2),(R Z6193 u74 74),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1573 32),(R Z7224 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2329,Z3465⟩,⟨⟨Z739,Z6893,Z739,Z739⟩,⟨Z1817,Z7368,Z1817,Z1817⟩,(R (R u112 Z2487 112) u128 128),Z3771⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z7009,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1971,Z7545,Z1971,Z1971⟩,(R (R Z2890 u119 119) u128 128),Z4926⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5293,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1400 89),Z7161,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2218,Z7807,Z2218,Z2218⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z559,Z6314,Z559,Z559⟩,⟨(R u96 Z1606 96),(R Z7263 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2346,Z3564⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1854 68),Z7401,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2628,Z3855⟩,⟨⟨(R Z1143 u85 85),(R (R Z7032 u55 55) u119 119),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2025,(R (R Z7608 u55 55) u119 119),Z2025,Z2025⟩,(R (R Z2970 u50 50) u57 57),Z5064⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5133,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1229 96),(R (R Z7064 u55 55) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,(R (R Z7744 u55 55) u119 119),Z2084,Z2084⟩,Z3035⟩,⟨⟨Z349,Z5743,Z349,Z349⟩,⟨(R u96 Z1458 96),(R Z7187 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z7848,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3337⟩,⟨⟨Z654,Z6542,Z654,Z654⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u48 Z2405 48),Z3665⟩,⟨⟨Z967,Z6950,Z967,Z967⟩,⟨Z1919,Z7460,Z1919,Z1919⟩,(R u49 Z2687 49),Z4148⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5203,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u89 Z1299 89),Z7129,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2142,Z7768,Z2142,Z2142⟩,Z3075⟩,⟨⟨(R u65 Z447 65),Z6098,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1522 32),(R Z7207 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2305,Z3433⟩,⟨⟨Z680,Z6634,Z680,Z680⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7326,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u48 Z2466 48),Z3715⟩,⟨⟨Z1019,Z6995,Z1019,Z1019⟩,⟨Z1956,(R (R Z7497 u55 55) u119 119),Z1956,Z1956⟩,(R u126 Z2775 126),Z4814⟩⟩,⟨⟨⟨Z262,Z5260,Z262,Z262⟩,⟨Z1368,Z7145,Z1368,Z1368⟩,⟨(R Z2185 u74 74),(R (R Z7793 u55 55) u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u126 Z3134 126)⟩,⟨⟨Z522,(R Z6202 u74 74),Z522,Z522⟩,⟨(R u32 Z1578 32),(R Z7250 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2333,Z3503⟩,⟨⟨Z761,Z6898,Z761,Z761⟩,⟨Z1824,Z7372,Z1824,Z1824⟩,(R u113 Z2513 113),Z3810⟩,⟨⟨Z1095,Z7014,Z1095,Z1095⟩,⟨Z1977,(R (R Z7557 u55 55) u119 119),Z1977,Z1977⟩,(R u113 Z2924 113),Z4973⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5306,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1406,(R (R Z7167 u55 55) u119 119),Z1406,Z1406⟩,⟨Z2226,(R (R Z7813 u55 55) u119 119),Z2226,Z2226⟩,Z3234⟩,⟨⟨Z563,Z6362,Z563,Z563⟩,⟨(R u32 Z1629 32),(R Z7267 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2352 48),Z3616⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6917,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u68 Z1859 68),Z7414,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R Z2651 u50 50) u51 51),Z3861⟩,⟨⟨(R u21 Z1149 21),(R Z7037 u74 74),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2029 u119 119),Z7616,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u126 Z2985 126),Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5083,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1195 u85 85),(R Z7046 u74 74),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2058 112),(R (R Z7628 u55 55) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3005⟩,⟨⟨Z320,Z5524,Z320,Z320⟩,⟨(R u32 Z1431 32),(R Z7173 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,Z7822,Z2231,Z2231⟩,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨(R Z591 u4 4),Z6410,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1644 96),(R Z7272 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u126 (R u112 Z2377 112) 126),Z3632⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6926,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1873,Z7444,Z1873,Z1873⟩,Z2671,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5143,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1241 96),Z7075,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R (R Z7750 u55 55) u119 119),Z2110,Z2110⟩,Z3045⟩,⟨⟨(R Z378 u4 4),Z5943,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u21 Z1481 21),(R Z7194 u74 74),(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u112 Z2274 112),Z3388⟩,⟨⟨Z665,(R (R Z6585 u55 55) u119 119),Z665,Z665⟩,⟨(R u2 Z1730 2),Z7298,(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R u112 Z2430 112),Z3675⟩,⟨⟨(R Z983 u81 81),Z6958,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1927,(R (R Z7470 u55 55) u119 119),Z1927,Z1927⟩,(R u113 Z2712 113),Z4751⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5224,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1307,Z7134,Z1307,Z1307⟩,⟨Z2158,Z7773,Z2158,Z2158⟩,(R Z3099 u128 128)⟩,⟨⟨Z471,Z6134,Z471,Z471⟩,⟨(R u96 Z1548 96),(R Z7214 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2312,Z3445⟩,⟨⟨(R Z720 u74 74),Z6650,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1799,Z7357,Z1799,Z1799⟩,(R u112 Z2476 112),Z3761⟩,⟨⟨(R u68 Z1025 68),Z7000,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1962,(R (R Z7527 u55 55) u119 119),Z1962,Z1962⟩,Z2853,Z4868⟩⟩,⟨⟨⟨Z267,Z5265,Z267,Z267⟩,⟨(R u89 Z1389 89),(R (R Z7154 u55 55) u119 119),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2192,(R (R Z7799 u55 55) u119 119),Z2192,Z2192⟩,Z3157⟩,⟨⟨Z541,(R Z6222 u74 74),Z541,Z541⟩,⟨(R u96 Z1599 96),(R Z7255 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2339,Z3515⟩,⟨⟨Z771,(R Z6904 u74 74),Z771,Z771⟩,⟨Z1845,(R (R Z7379 u55 55) u119 119),Z1845,Z1845⟩,(R u113 Z2603 113),Z3831⟩,⟨⟨(R u21 Z1105 21),Z7020,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2007,Z7590,Z2007,Z2007⟩,(R u113 (R u89 Z2934 89) 113),Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5106,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1199 u119 119),(R Z7051 u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2067 112),(R (R Z7737 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z333,Z5603,Z333,Z333⟩,⟨(R u96 Z1445 96),(R Z7179 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,(R (R Z7828 u55 55) u119 119),Z2237,Z2237⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z621,Z6426,Z621,Z621⟩,⟨(R u96 Z1650 96),(R Z7276 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2387 112),Z3647⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6932,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7451,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z2675 u114 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5160,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1247 96),Z7085,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2133,(R (R Z7759 u55 55) u119 119),Z2133,Z2133⟩,Z3049⟩,⟨⟨(R u68 Z385 68),Z6046,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u89 Z1504 89),(R (R (R Z7198 u55 55) u74 74) u119 119),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2281 112),Z3397⟩,⟨⟨Z669,Z6601,Z669,Z669⟩,⟨(R (R Z1761 u66 66) u114 114),Z7305,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u112 Z2434 112),Z3699⟩,⟨⟨(R Z988 u81 81),Z6964,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1934,(R (R Z7483 u55 55) u119 119),Z1934,Z1934⟩,Z2734,Z4763⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5236,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1335 89),Z7138,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2165,(R (R Z7778 u55 55) u119 119),Z2165,Z2165⟩,Z3105⟩,⟨⟨Z475,(R Z6170 u74 74),Z475,Z475⟩,⟨(R u126 (R u96 Z1558 96) 126),(R Z7220 u74 74),(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,Z2326,Z3455⟩,⟨⟨Z736,(R (R Z6698 u55 55) u119 119),Z736,Z736⟩,⟨Z1813,Z7362,Z1813,Z1813⟩,(R u112 Z2481 112),Z3765⟩,⟨⟨(R u68 Z1031 68),(R (R Z7005 u55 55) u119 119),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1968,(R (R Z7535 u55 55) u119 119),Z1968,Z1968⟩,Z2878,Z4910⟩⟩,⟨⟨⟨Z283,Z5280,Z283,Z283⟩,⟨(R u89 Z1397 89),Z7158,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2205,Z7803,Z2205,Z2205⟩,(R u126 Z3193 126)⟩,⟨⟨Z556,Z6294,Z556,Z556⟩,⟨(R u96 Z1603 96),(R Z7260 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2343,Z3522⟩,⟨⟨Z775,(R Z6910 u74 74),Z775,Z775⟩,⟨(R u68 Z1851 68),(R (R Z7392 u55 55) u119 119),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u113 Z2616 113),Z3848⟩,⟨⟨Z1139,Z7029,Z1139,Z1139⟩,⟨Z2018,Z7596,Z2018,Z2018⟩,Z2946,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5122,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1215 32),Z7060,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),Z7741,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3031⟩,⟨⟨Z344,Z5712,Z344,Z344⟩,⟨(R u96 Z1452 96),(R (R (R Z7184 u55 55) u74 74) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,(R (R Z7844 u55 55) u119 119),Z2241,Z2241⟩,Z3328⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6446,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7284 u74 74),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u48 Z2402 48),Z3658⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6945,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1906,Z7455,Z1906,Z1906⟩,(R Z2680 u114 114),Z3885⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5184,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u89 Z1286 89),(R (R Z7091 u55 55) u119 119),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2138,(R (R Z7765 u55 55) u119 119),Z2138,Z2138⟩,Z3054⟩,⟨⟨Z403,Z6070,Z403,Z403⟩,⟨Z1519,(R Z7202 u74 74),Z1519,Z1519⟩,Z2295,Z3428⟩,⟨⟨Z677,(R (R Z6614 u55 55) u119 119),Z677,Z677⟩,⟨Z1770,(R (R Z7316 u55 55) u119 119),Z1770,Z1770⟩,(R u48 Z2457 48),Z3706⟩,⟨⟨Z1016,Z6992,Z1016,Z1016⟩,⟨Z1953,Z7492,Z1953,Z1953⟩,(R (R Z2759 u50 50) u62 62),Z4779⟩⟩,⟨⟨⟨Z247,Z5253,Z247,Z247⟩,⟨(R u89 Z1342 89),Z7142,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2176,Z7790,Z2176,Z2176⟩,(R (R Z3130 u57 57) u62 62)⟩,⟨⟨Z512,(R Z6194 u74 74),Z512,Z512⟩,⟨(R u32 Z1574 32),(R Z7225 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2330,Z3488⟩,⟨⟨Z740,Z6895,Z740,Z740⟩,⟨Z1818,Z7369,Z1818,Z1818⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3773⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z7011,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1972,(R (R Z7548 u55 55) u119 119),Z1972,Z1972⟩,(R (R Z2891 u119 119) u128 128),Z4929⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5298,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 Z1401 89),(R (R Z7163 u55 55) u119 119),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2219,(R (R Z7808 u55 55) u119 119),Z2219,Z2219⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨Z560,(R (R Z6333 u55 55) u119 119),Z560,Z560⟩,⟨(R u96 Z1607 96),(R Z7264 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2347,Z3613⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6914 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1856,Z7404,Z1856,Z1856⟩,Z2645,Z3857⟩,⟨⟨(R Z1145 u85 85),(R (R Z7033 u55 55) u119 119),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2026 u119 119),Z7613,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R (R (R Z2971 u50 50) u57 57) u62 62),Z5065⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5138,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1232 96),Z7065,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7745,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3037⟩,⟨⟨Z350,Z5744,Z350,Z350⟩,⟨Z1466,(R Z7188 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R (R Z7849 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3339⟩,⟨⟨Z656,Z6550,Z656,Z656⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u48 Z2409 48),Z3666⟩,⟨⟨Z969,Z6951,Z969,Z969⟩,⟨Z1920,Z7461,Z1920,Z1920⟩,(R u49 (R u21 Z2688 21) 49),Z4172⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z5211,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z7130,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2144,Z7769,Z2144,Z2144⟩,Z3078⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z6102 u74 74),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1531 32),(R Z7208 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2306,Z3434⟩,⟨⟨Z694,(R (R Z6637 u55 55) u119 119),Z694,Z694⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7328 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u48 Z2471 48),Z3756⟩,⟨⟨(R u68 Z1021 68),Z6996,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1957,Z7499,Z1957,Z1957⟩,Z2776,Z4817⟩⟩,⟨⟨⟨Z263,Z5261,Z263,Z263⟩,⟨Z1369,(R (R Z7148 u55 55) u119 119),Z1369,Z1369⟩,⟨(R Z2186 u74 74),Z7795,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u126 Z3140 126)⟩,⟨⟨Z531,(R Z6206 u74 74),Z531,Z531⟩,⟨(R u32 Z1579 32),(R Z7251 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2334,Z3505⟩,⟨⟨Z764,Z6899,Z764,Z764⟩,⟨Z1826,(R (R Z7373 u55 55) u119 119),Z1826,Z1826⟩,(R u113 Z2515 113),Z3813⟩,⟨⟨(R u21 Z1099 21),Z7015,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1988,(R (R Z7561 u55 55) u119 119),Z1988,Z1988⟩,(R u113 Z2927 113),Z4974⟩⟩,⟨⟨⟨Z300,Z5368,Z300,Z300⟩,⟨Z1411,(R (R Z7168 u55 55) u119 119),Z1411,Z1411⟩,⟨Z2227,(R (R Z7814 u55 55) u119 119),Z2227,Z2227⟩,(R Z3235 u55 55)⟩,⟨⟨Z564,Z6370,Z564,Z564⟩,⟨(R u32 Z1632 32),(R (R (R Z7268 u55 55) u74 74) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u48 Z2361 48),Z3617⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6919,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u68 Z1860 68),Z7416,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z2652 u50 50) u51 51),Z3862⟩,⟨⟨(R u21 Z1159 21),(R Z7039 u74 74),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2032 48),(R (R Z7619 u55 55) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2988,Z5069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5091,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z7047 u74 74),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2061 112),(R (R Z7629 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3006⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5536,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),(R Z7174 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,(R (R Z7823 u55 55) u119 119),Z2232,Z2232⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R u68 Z600 68),Z6414,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1645 96),(R Z7273 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2378 112),Z3639⟩,⟨⟨Z920,(R (R Z6928 u55 55) u119 119),Z920,Z920⟩,⟨Z1879,Z7445,Z1879,Z1879⟩,Z2672,Z3869⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5144,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1242 96),(R (R Z7078 u55 55) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2113,Z7752,Z2113,Z2113⟩,Z3046⟩,⟨⟨(R Z379 u4 4),Z5951,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u21 Z1486 21),(R Z7195 u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2275 112),Z3392⟩,⟨⟨Z666,(R (R Z6586 u55 55) u119 119),Z666,Z666⟩,⟨(R (R Z1733 u33 33) u50 50),Z7299,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2431 112),Z3680⟩,⟨⟨(R Z984 u81 81),Z6961,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1930,Z7472,Z1930,Z1930⟩,(R u113 Z2713 113),Z4754⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5227,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1324,Z7135,Z1324,Z1324⟩,⟨Z2159,Z7774,Z2159,Z2159⟩,(R Z3101 u128 128)⟩,⟨⟨Z472,Z6138,Z472,Z472⟩,⟨(R u126 (R u96 Z1549 96) 126),(R Z7217 u74 74),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,Z2313,Z3447⟩,⟨⟨(R Z723 u74 74),(R (R Z6658 u55 55) u119 119),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1801,(R (R Z7358 u55 55) u119 119),Z1801,Z1801⟩,(R u112 Z2477 112),Z3762⟩,⟨⟨(R u68 Z1027 68),Z7001,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1963,Z7529,Z1963,Z1963⟩,(R Z2864 u55 55),Z4877⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5267,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u89 Z1390 89),Z7155,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2201,Z7800,Z2201,Z2201⟩,(R u126 Z3189 126)⟩,⟨⟨Z542,(R Z6230 u74 74),Z542,Z542⟩,⟨(R u96 Z1600 96),(R Z7256 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2340,Z3517⟩,⟨⟨Z772,(R Z6907 u74 74),Z772,Z772⟩,⟨Z1846,(R (R Z7384 u55 55) u119 119),Z1846,Z1846⟩,(R u113 Z2604 113),Z3832⟩,⟨⟨Z1133,Z7021,Z1133,Z1133⟩,⟨Z2010,(R (R Z7593 u55 55) u119 119),Z2010,Z2010⟩,(R u113 Z2936 113),Z5058⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5107,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z7052 u74 74),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2070 112),Z7738,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3026⟩,⟨⟨Z334,Z5658,Z334,Z334⟩,⟨(R u96 Z1446 96),(R Z7180 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,(R (R Z7829 u55 55) u119 119),Z2238,Z2238⟩,Z3320⟩,⟨⟨Z622,(R (R Z6434 u55 55) u119 119),Z622,Z622⟩,⟨(R u96 Z1652 96),(R Z7277 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u126 (R u112 Z2388 112) 126),Z3649⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6939,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7452,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R Z2676 u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5173,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u89 Z1281 89),Z7086,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2134,Z7760,Z2134,Z2134⟩,Z3050⟩,⟨⟨(R u68 Z386 68),Z6050,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u89 Z1505 89),(R Z7199 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2285 112),Z3399⟩,⟨⟨Z670,Z6602,Z670,Z670⟩,⟨(R (R Z1762 u66 66) u114 114),Z7306,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u112 Z2435 112),Z3701⟩,⟨⟨Z989,Z6965,Z989,Z989⟩,⟨Z1948,(R (R Z7484 u55 55) u119 119),Z1948,Z1948⟩,Z2750,Z4769⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5242,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1337 89),Z7139,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2167,Z7781,Z2167,Z2167⟩,Z3121⟩,⟨⟨(R u2 Z476 2),(R Z6174 u74 74),(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1559 96),(R Z7222 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2327,Z3456⟩,⟨⟨Z737,(R Z6884 u74 74),Z737,Z737⟩,⟨Z1814,Z7365,Z1814,Z1814⟩,(R u112 Z2483 112),Z3767⟩,⟨⟨Z1037,Z7007,Z1037,Z1037⟩,⟨Z1969,Z7537,Z1969,Z1969⟩,Z2882,Z4916⟩⟩,⟨⟨⟨Z287,Z5286,Z287,Z287⟩,⟨(R u89 Z1398 89),(R (R Z7159 u55 55) u119 119),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2209,(R (R Z7804 u55 55) u119 119),Z2209,Z2209⟩,(R u126 Z3202 126)⟩,⟨⟨Z557,Z6298,Z557,Z557⟩,⟨(R u96 Z1604 96),(R (R (R Z7261 u55 55) u74 74) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2344,Z3524⟩,⟨⟨Z777,(R Z6911 u74 74),Z777,Z777⟩,⟨Z1852,(R (R Z7393 u55 55) u119 119),Z1852,Z1852⟩,(R u113 Z2617 113),Z3852⟩,⟨⟨Z1140,Z7030,Z1140,Z1140⟩,⟨Z2021,Z7599,Z2021,Z2021⟩,(R (R (R Z2967 u50 50) u57 57) u62 62),Z5062⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5127,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1218 32),Z7061,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z7742,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3032⟩,⟨⟨Z347,Z5720,Z347,Z347⟩,⟨(R u96 Z1456 96),(R Z7185 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R (R Z7845 u55 55) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3333⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6534,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7285 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2403 48),Z3661⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6946,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1912,(R (R Z7457 u55 55) u119 119),Z1912,Z1912⟩,Z2681,Z3886⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5186,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u89 Z1292 89),(R (R Z7103 u55 55) u119 119),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2139,Z7766,Z2139,Z2139⟩,Z3060⟩,⟨⟨(R u65 Z443 65),Z6074,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1520 32),(R Z7205 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2300,Z3430⟩,⟨⟨Z678,Z6618,Z678,Z678⟩,⟨(R (R Z1786 u33 33) u51 51),Z7319,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u48 Z2461 48),Z3707⟩,⟨⟨Z1017,Z6993,Z1017,Z1017⟩,⟨Z1954,Z7493,Z1954,Z1954⟩,(R u126 Z2769 126),Z4799⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5258,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R Z1359 u74 74),Z7143,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2179,(R (R Z7791 u55 55) u119 119),Z2179,Z2179⟩,(R u126 Z3132 126)⟩,⟨⟨Z518,(R Z6195 u74 74),Z518,Z518⟩,⟨(R u32 Z1575 32),(R Z7248 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2331,Z3498⟩,⟨⟨Z748,Z6896,Z748,Z748⟩,⟨Z1820,Z7370,Z1820,Z1820⟩,(R u113 Z2511 113),Z3774⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z7012 u55 55) u119 119),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1974,Z7551,Z1974,Z1974⟩,(R Z2892 u128 128),Z4932⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5303,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1402 89),Z7164,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2223,Z7811,Z2223,Z2223⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z561,(R (R Z6334 u55 55) u119 119),Z561,Z561⟩,⟨(R u96 Z1608 96),(R Z7265 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2349 48),Z3614⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6915 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1857 68),(R (R Z7407 u55 55) u119 119),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2646,Z3858⟩,⟨⟨Z1147,Z7035,Z1147,Z1147⟩,⟨(R Z2027 u119 119),(R (R Z7614 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u126 Z2978 126),Z5066⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5139,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1235 96),Z7067,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7746,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3042⟩,⟨⟨Z351,Z5746,Z351,Z351⟩,⟨(R u21 Z1474 21),(R Z7189 u74 74),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2261 48),(R (R Z7850 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3375⟩,⟨⟨Z660,(R (R Z6554 u55 55) u119 119),Z660,Z660⟩,⟨Z1712,(R Z7291 u74 74),Z1712,Z1712⟩,(R u48 Z2411 48),Z3668⟩,⟨⟨Z971,Z6952,Z971,Z971⟩,⟨Z1922,(R (R Z7464 u55 55) u119 119),Z1922,Z1922⟩,(R u49 Z2698 49),Z4212⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z5217,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z7131,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2145,Z7770,Z2145,Z2145⟩,Z3080⟩,⟨⟨(R u65 Z450 65),Z6114,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1533 32),(R Z7210 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2308,Z3436⟩,⟨⟨Z697,(R (R Z6638 u55 55) u119 119),Z697,Z697⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7353,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u112 Z2472 112),Z3758⟩,⟨⟨Z1022,(R (R Z6997 u55 55) u119 119),Z1022,Z1022⟩,⟨Z1958,Z7522,Z1958,Z1958⟩,(R u126 Z2780 126),Z4818⟩⟩,⟨⟨⟨(R u2 Z264 2),Z5262,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨Z1378,Z7149,Z1378,Z1378⟩,⟨(R Z2187 u74 74),Z7796,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u126 Z3141 126)⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6214 u74 74),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R Z7252 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2335,Z3506⟩,⟨⟨Z765,Z6900,Z765,Z765⟩,⟨Z1830,Z7374,Z1830,Z1830⟩,(R u113 Z2516 113),Z3823⟩,⟨⟨(R u21 Z1101 21),Z7016,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1990,(R (R Z7562 u55 55) u119 119),Z1990,Z1990⟩,(R u113 (R u89 Z2928 89) 113),Z4986⟩⟩,⟨⟨⟨Z308,Z5422,Z308,Z308⟩,⟨(R u32 Z1419 32),(R (R Z7169 u55 55) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,Z7816,Z2228,Z2228⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z586 u4 4),(R (R Z6385 u55 55) u119 119),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1633 32),(R Z7269 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u48 Z2363 48),Z3618⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6922,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u68 Z1864 68),Z7417,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2660,Z3863⟩,⟨⟨(R u21 Z1160 21),(R Z7043 u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2045 48),Z7621,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u126 Z2991 126),Z5070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5097,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R (R Z7049 u55 55) u74 74) u119 119),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2064 112),Z7733,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z329,Z5537,Z329,Z329⟩,⟨(R u96 Z1440 96),(R Z7175 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z7824,Z2235,Z2235⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z614 u74 74),Z6418,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1646 96),(R (R (R Z7274 u55 55) u74 74) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2385 112),Z3644⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6929,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1892 u33 33),Z7446,(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2673,Z3870⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5145,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1244 96),Z7079,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2130,Z7753,Z2130,Z2130⟩,Z3047⟩,⟨⟨(R u68 Z380 68),Z6030,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u89 Z1498 89),(R Z7196 u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2279 112),Z3394⟩,⟨⟨Z667,(R (R Z6587 u55 55) u119 119),Z667,Z667⟩,⟨Z1749,Z7302,Z1749,Z1749⟩,(R u112 Z2432 112),Z3683⟩,⟨⟨(R Z985 u81 81),Z6962,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1931,(R (R Z7475 u55 55) u119 119),Z1931,Z1931⟩,(R u113 Z2724 113),Z4757⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5229,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1327,Z7136,Z1327,Z1327⟩,⟨Z2162,Z7775,Z2162,Z2162⟩,(R Z3103 u128 128)⟩,⟨⟨(R u2 Z473 2),Z6142,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1556 96),(R Z7218 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2314,Z3449⟩,⟨⟨Z724,(R (R Z6690 u55 55) u119 119),Z724,Z724⟩,⟨Z1808,Z7360,Z1808,Z1808⟩,(R u112 Z2478 112),Z3763⟩,⟨⟨Z1028,Z7002,Z1028,Z1028⟩,⟨Z1966,Z7532,Z1966,Z1966⟩,(R Z2865 u55 55),Z4884⟩⟩,⟨⟨⟨Z276,Z5272,Z276,Z276⟩,⟨Z1394,Z7156,Z1394,Z1394⟩,⟨Z2203,Z7801,Z2203,Z2203⟩,(R u126 Z3190 126)⟩,⟨⟨Z548,Z6262,Z548,Z548⟩,⟨(R u96 Z1601 96),(R Z7257 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2341,Z3519⟩,⟨⟨Z773,(R Z6908 u74 74),Z773,Z773⟩,⟨Z1847,(R (R Z7388 u55 55) u119 119),Z1847,Z1847⟩,(R u113 Z2605 113),Z3842⟩,⟨⟨Z1134,(R (R Z7023 u55 55) u119 119),Z1134,Z1134⟩,⟨Z2014,Z7594,Z2014,Z2014⟩,(R u113 (R u89 Z2937 89) 113),Z5059⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5110,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1210 32),Z7053,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),Z7739,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3029⟩,⟨⟨Z336,Z5687,Z336,Z336⟩,⟨(R u96 Z1450 96),(R Z7181 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,Z7836,Z2239,Z2239⟩,Z3322⟩,⟨⟨Z628,Z6438,Z628,Z628⟩,⟨(R u96 Z1653 96),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2389 112),Z3651⟩,⟨⟨Z936,(R (R Z6942 u55 55) u119 119),Z936,Z936⟩,⟨Z1899,Z7453,Z1899,Z1899⟩,(R Z2677 u114 114),Z3881⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5178,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u89 Z1283 89),Z7087,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2135,(R (R Z7763 u55 55) u119 119),Z2135,Z2135⟩,Z3051⟩,⟨⟨(R u68 Z391 68),Z6062,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u89 Z1511 89),(R Z7200 u74 74),(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u112 Z2286 112),Z3424⟩,⟨⟨Z671,Z6603,Z671,Z671⟩,⟨(R (R Z1763 u66 66) u114 114),Z7310,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u112 Z2436 112),Z3703⟩,⟨⟨Z993,(R (R Z6967 u55 55) u119 119),Z993,Z993⟩,⟨Z1950,(R (R Z7485 u55 55) u119 119),Z1950,Z1950⟩,(R (R Z2756 u50 50) u62 62),Z4773⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5247,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1338 89),Z7140,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2168,(R (R Z7783 u55 55) u119 119),Z2168,Z2168⟩,(R (R Z3126 u57 57) u62 62)⟩,⟨⟨(R u2 Z477 2),(R Z6182 u74 74),(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u126 (R u96 Z1560 96) 126),(R (R (R Z7223 u55 55) u74 74) u119 119),(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,Z2328,Z3460⟩,⟨⟨Z738,Z6891,Z738,Z738⟩,⟨Z1815,(R (R Z7366 u55 55) u119 119),Z1815,Z1815⟩,(R u112 Z2485 112),Z3769⟩,⟨⟨(R u21 Z1044 21),Z7008,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1970,(R (R Z7542 u55 55) u119 119),Z1970,Z1970⟩,(R (R Z2888 u119 119) u128 128),Z4923⟩⟩,⟨⟨⟨Z289,Z5289,Z289,Z289⟩,⟨(R u89 Z1399 89),Z7160,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2217,Z7806,Z2217,Z2217⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨Z558,Z6310,Z558,Z558⟩,⟨(R u96 Z1605 96),(R Z7262 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2345,Z3525⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6912 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u68 Z1853 68),(R (R Z7394 u55 55) u119 119),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2626 u119 119),Z3854⟩,⟨⟨(R Z1142 u85 85),(R (R Z7031 u55 55) u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2024 u119 119),(R (R Z7601 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R (R (R Z2968 u50 50) u57 57) u62 62),Z5063⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5132,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1221 32),Z7062,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z7743,Z2083,Z2083⟩,Z3034⟩,⟨⟨Z348,Z5733,Z348,Z348⟩,⟨(R u96 Z1457 96),(R Z7186 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z7847,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3335⟩,⟨⟨Z651,Z6538,Z651,Z651⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7287 u55 55) u74 74) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u48 Z2404 48),Z3663⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6949,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1918,Z7459,Z1918,Z1918⟩,(R u49 Z2686 49),Z4124⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5197,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u89 Z1293 89),Z7128,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2141,Z7767,Z2141,Z2141⟩,Z3061⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R (R Z6086 u55 55) u119 119),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1521 32),(R Z7206 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2304,Z3432⟩,⟨⟨Z679,Z6622,Z679,Z679⟩,⟨(R (R Z1787 u3 3) u33 33),Z7322,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u48 Z2462 48),Z3708⟩,⟨⟨(R u68 Z1018 68),Z6994,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1955,Z7494,Z1955,Z1955⟩,(R u126 Z2774 126),Z4805⟩⟩,⟨⟨⟨Z261,Z5259,Z261,Z261⟩,⟨Z1360,Z7144,Z1360,Z1360⟩,⟨(R Z2184 u74 74),(R (R Z7792 u55 55) u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u126 Z3133 126)⟩,⟨⟨Z519,(R Z6198 u74 74),Z519,Z519⟩,⟨(R u32 Z1576 32),(R Z7249 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2332,Z3500⟩,⟨⟨Z749,(R (R Z6897 u55 55) u119 119),Z749,Z749⟩,⟨Z1821,Z7371,Z1821,Z1821⟩,(R u113 Z2512 113),Z3794⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z7013,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1976,(R (R Z7553 u55 55) u119 119),Z1976,Z1976⟩,(R u113 Z2921 113),Z4971⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5304,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1404,Z7166,Z1404,Z1404⟩,⟨Z2224,(R (R Z7812 u55 55) u119 119),Z2224,Z2224⟩,Z3211⟩,⟨⟨Z562,Z6350,Z562,Z562⟩,⟨Z1624,(R Z7266 u74 74),Z1624,Z1624⟩,(R u48 Z2350 48),Z3615⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6916 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1858,Z7413,Z1858,Z1858⟩,Z2648,Z3860⟩,⟨⟨Z1148,Z7036,Z1148,Z1148⟩,⟨(R Z2028 u119 119),Z7615,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u126 Z2984 126),Z5067⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5141,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1236 96),Z7072,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7747,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3043⟩,⟨⟨Z352,Z5879,Z352,Z352⟩,⟨Z1476,(R Z7192 u74 74),Z1476,Z1476⟩,(R u112 Z2269 112),Z3378⟩,⟨⟨Z663,Z6570,Z663,Z663⟩,⟨(R u2 Z1725 2),Z7294,(R u2 Z1725 2),(R u2 Z1725 2)⟩,(R u112 Z2428 112),Z3670⟩,⟨⟨Z979,Z6954,Z979,Z979⟩,⟨Z1923,Z7468,Z1923,Z1923⟩,(R u49 (R u21 Z2699 21) 49),Z4536⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z5219,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z7132,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2146,Z7771,Z2146,Z2146⟩,Z3086⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z6118,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1546 96),(R (R (R Z7211 u55 55) u74 74) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2310,Z3437⟩,⟨⟨Z706,(R (R Z6639 u55 55) u119 119),Z706,Z706⟩,⟨Z1796,Z7354,Z1796,Z1796⟩,(R u112 Z2473 112),Z3759⟩,⟨⟨(R u68 Z1023 68),Z6998,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1959,Z7523,Z1959,Z1959⟩,(R Z2783 u114 114),Z4853⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5263,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1380,Z7151,Z1380,Z1380⟩,⟨(R Z2188 u74 74),Z7797,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3146⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z6217 u55 55) u74 74) u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R (R (R Z7253 u55 55) u74 74) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2337,Z3510⟩,⟨⟨Z767,(R Z6901 u74 74),Z767,Z767⟩,⟨Z1832,Z7375,Z1832,Z1832⟩,(R u113 Z2518 113),Z3829⟩,⟨⟨(R u21 Z1102 21),(R (R Z7018 u55 55) u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2002 u55 55),(R (R Z7563 u55 55) u119 119),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u113 Z2930 113),Z5007⟩⟩,⟨⟨⟨Z309,Z5459,Z309,Z309⟩,⟨(R u32 Z1425 32),Z7170,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,Z7817,Z2229,Z2229⟩,Z3250⟩,⟨⟨Z588,(R (R Z6386 u55 55) u119 119),Z588,Z588⟩,⟨(R u32 Z1642 32),(R Z7270 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2375 112),Z3619⟩,⟨⟨Z883,Z6923,Z883,Z883⟩,⟨Z1865,(R (R Z7419 u55 55) u119 119),Z1865,Z1865⟩,Z2661,Z3864⟩,⟨⟨Z1180,(R Z7044 u74 74),Z1180,Z1180⟩,⟨(R u48 Z2048 48),(R (R Z7623 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2996 u114 114),Z5072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26886 ok26886)
