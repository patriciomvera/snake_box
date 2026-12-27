import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s41455 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3195245) (lf 9076897053841562697766) (lf 1204357)) (node (lf 11879686285) (lf 9298276001523035996206) (lf 11879686285) (lf 11879686285)) (node (lf 61028331806795) (lf 1125988427864424474) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153054011328954544) (lf 1107963581578461198) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10035389090458612408332) (lf 9372026932528314974224) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 93091568025198314593222676) (lf 9150566947541339553850) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716114) (lf 141303753916484) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950943320) (lf 9224281845351552991252) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 50031738724379) (lf 7527109337371195686940) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751533025091610) (lf 9372081028500401651824) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029609626) (lf 945832893064855564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 1107996566926999574) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 9150566932148176764958) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 1157509776561881108) (lf 1548465) (lf 1548465)) (node (lf 16443580645) (lf 78072707727374) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 7453232293481722200100) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11342651537) (lf 3309941) (lf 8560235103986494619698) (lf 11342651537)) (node (lf 3288703017) (lf 8855392017465150701620) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 1157560355171254308) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 1125981278890541076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190542357) (lf 6715425574329711493144) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 8855365009061525962828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650899) (lf 1157559258746617938) (lf 16577650899) (lf 16577650899)) (node (lf 68727731871803) (lf 747682203089190934) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 837756402579759250) (lf 8855419025868775440412) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9224227824150620029082) (lf 747686058225090572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 747674508521160716) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 1126035154961088534) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499013) (lf 8855355982071061905448) (lf 99517413499013) (lf 99517413499013)) (node (lf 14362984648) (lf 1098966829697499156) (lf 14362984648) (lf 14362984648)) (node (lf 128108474212521) (lf 738668408778031118) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178821) (lf 1107975676206022692) (lf 3178821) (lf 3178821)))) (node (node (node (lf 95117487743109) (lf 3277179) (lf 1108000964973576260) (lf 95117487743109)) (node (lf 32439284441139) (lf 8043699250522946633782) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211795902611) (lf 141298385141798) (lf 118211795902611) (lf 118211795902611)) (node (lf 134705544077493) (lf 9002749779680795328532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 9372026936926361485336) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 9298239989218691383372) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384921) (lf 1126035157578367094) (lf 14564384921) (lf 14564384921)) (node (lf 8389615677) (lf 90167335747606) (lf 8389615677) (lf 8389615677))) (node (node (lf 86322065875085) (lf 7527082316872943042590) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091061) (lf 141296773808142) (lf 16980091061) (lf 16980091061)) (node (lf 14967070879) (lf 945832893065232396) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 747682207921127450) (lf 3211543) (lf 3211543))) (node (node (lf 1384489) (lf 7822230229749414133804) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 141301337702422) (lf 1663051) (lf 1663051)) (node (lf 8389533803) (lf 9224119712466432475150) (lf 8389533803) (lf 8389533803)) (node (lf 3293521) (lf 1125990074984284196) (lf 3293521) (lf 3293521)))) (node (node (node (lf 5301739535) (lf 7822104113566684741648) (lf 9003056054142271029322) (lf 5301739535)) (node (lf 1089971177462849682) (lf 9150666024534118629430) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327672045651) (lf 1044932980890206258) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204444672243) (lf 801722104914788372) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47832447000599) (lf 6862963500321660567580) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 8855419057754612645974) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 5682263784414951669772) (lf 121510733439179) (lf 121510733439179)) (node (lf 69826975227999) (lf 1044932977064558614) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 34636696838159) (lf 8855274911780210950174) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 1044913185855119374) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 666610814739972110) (lf 1827025) (lf 1827025)) (node (lf 3490077) (lf 909811794506760218) (lf 3490077) (lf 3490077))) (node (node (lf 15637749927) (lf 9298140892434703007788) (lf 15637749927) (lf 15637749927)) (node (lf 5167996941) (lf 801729254693158938) (lf 5167996941) (lf 5167996941)) (node (lf 62129856700463) (lf 7748542316153569624078) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408225) (lf 7748542329347709157414) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1351813) (lf 3162479) (lf 945853783786160178) (lf 1351813)) (node (lf 846773498580074636) (lf 7896026217641687826484) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 1157522971775352868) (lf 14966972619) (lf 14966972619)) (node (lf 16443662515) (lf 9224480000436622770190) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026940557) (lf 6862891440528599253016) (lf 14026940557) (lf 14026940557)) (node (lf 134702859460787) (lf 9372026955618059157562) (lf 134702859460787) (lf 134702859460787)) (node (lf 1098999269653364884) (lf 1157552661139882058) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955257345633878072) (lf 9224317874148572020756) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1270064576834273307) (lf 8855274910680699322396) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001394393267) (lf 17247535137) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869901) (lf 1125976880844029964) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 1098993765584617494) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 9298239963929923944478) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 1157516373631746068) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 6051225688587089690638) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 9002758795676143108132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92369178460292) (lf 3277175) (lf 9224317890641246437426) (lf 92369178460292)) (node (lf 7583703057) (lf 8855419039062914973748) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1157522971909570598) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 7453178241490100633620) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1243039678521868309) (lf 7527091320773662916632) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 31339772796967) (lf 8855392030659290234956) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401673) (lf 141302814326888) (lf 5973401673) (lf 5973401673)) (node (lf 13946297033705294348346) (lf 945840589646282774) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 981886983952621714) (lf 9298239962830412316700) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389107771) (lf 141296639967244) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 747674511339733004) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 7453223280784909303834) (lf 3326221) (lf 3326221))) (node (node (lf 1026915284316102788) (lf 9298113868637915480104) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 88521021014038) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 738668411596603406) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293509) (lf 909817292064899108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112711552868493) (lf 3391869) (lf 1108013059601662020) (lf 112711552868493)) (node (lf 168229171806259) (lf 9150512902146787754038) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410953375891) (lf 1157559255793827878) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150688575524852891828) (lf 747678906567671828) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117110136283269) (lf 6715326497336932417564) (lf 117110136283269) (lf 117110136283269)) (node (lf 855785096552530086) (lf 9372081008709192351820) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564270233) (lf 6051171644292049518604) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245789) (lf 801731996492808214) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572181645) (lf 6863008537417445982238) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341815) (lf 747686058359308302) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 8560199054298754662412) (lf 17114587343) (lf 17114587343)) (node (lf 3424537) (lf 7453286331179692605466) (lf 3424537) (lf 3424537))) (node (node (lf 57727649128485) (lf 9371783753541599313964) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486246157188956235) (lf 17247879190) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7181279277) (lf 8560090969007209201678) (lf 7181279277) (lf 7181279277)) (node (lf 3277139) (lf 7748434242956652068902) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9961593105864873607183) (lf 7822122127965194256400) (lf 9076897073632771997770) (lf 9961593105864873607183)) (node (lf 31339638579237) (lf 9372080996614564446262) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1098976176418750514) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775308983) (lf 909808493555908628) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5838921751) (lf 6715425576528734748700) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 9298239994716249522262) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 666609715228344332) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634616894) (lf 1125997771565187094) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798350) (lf 8043681222930297585694) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 78073983516686) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 666610817558544398) (lf 1810641) (lf 1810641)) (node (lf 3260709) (lf 8560235090792355086362) (lf 3260709) (lf 3260709))) (node (node (lf 8560118009301034123428) (lf 9298276000423524368428) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6241755205) (lf 909815645750247450) (lf 6241755205) (lf 6241755205)) (node (lf 13503521126143666798638) (lf 9076707889463073259534) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3514795) (lf 9076707902657212792870) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 188431) (lf 3309935) (lf 1107983372787417138) (lf 188431)) (node (lf 11879702695) (lf 8043618184630142189620) (lf 11879702695) (lf 11879702695)) (node (lf 5436465225) (lf 945846092506480676) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 801722100888027156) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 6862900447727854010392) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8855355999663247949896) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317907539) (lf 1157560357721391178) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641107641) (lf 9224416953340374351892) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120407194837147) (lf 7822338307344378200092) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 141303753916449) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 738667309266403340) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 1099005860212703254) (lf 3285391) (lf 3285391))) (node (node (lf 160532187643941) (lf 7527082322370501181480) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105505) (lf 141297176838164) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 7453178238191565750286) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 7453286336677250744356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438312080) (lf 3424633) (lf 945866977925742660) (lf 109962438312080)) (node (lf 16174686383) (lf 9372062981116543303732) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 1157536166049300518) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028069) (lf 9076491719979493965844) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516071190675) (lf 8043699234030272217112) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 8855401037858544992332) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 1157562558757945448) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513306) (lf 1107970178647539734) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 51129237069845) (lf 8043537107742221467678) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 1157552656979132428) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 801717704049704972) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 9002749782979330211866) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 9371927866530652176424) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477237858288345156) (lf 141298384551958) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 1117020815994978472) (lf 6567788565847425204238) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3490121) (lf 8560235096289913225252) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552966797) (lf 3506557) (lf 137447141654596) (lf 112711552966797)) (node (lf 102816485367955) (lf 9371900852629469298742) (lf 102816485367955) (lf 102816485367955)) (node (lf 981902380739747986) (lf 97867339956274) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827109511255) (lf 747678909386244116) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7822230218758660702340) (lf 7822131141761518780444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974287311014) (lf 9298276019115222040654) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626341195859) (lf 7453124193896525578252) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513900345000124) (lf 1044926379994693654) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615939724) (lf 9297978755151535980574) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309023) (lf 88520216051726) (lf 4228309023) (lf 4228309023)) (node (lf 761945) (lf 8560235083095773691916) (lf 761945) (lf 761945)) (node (lf 3162395) (lf 9076599809669085937690) (lf 3162395) (lf 3162395))) (node (node (lf 10920940896786848227364) (lf 8043699245025388494892) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13826097355) (lf 141303753916438) (lf 13826097355) (lf 13826097355)) (node (lf 8389238829) (lf 9224173755661961019406) (lf 8389238829) (lf 8389238829)) (node (lf 3424597) (lf 9076599816266155704358) (lf 3424597) (lf 3424597)))) (node (node (node (lf 95668115996815) (lf 7526983229984559317008) (lf 1098993765584846930) (lf 95668115996815)) (node (lf 29140480991253) (lf 8043708259921224646714) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 111061479538756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050661371822294) (lf 1098959680724041748) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10330573028833030774806) (lf 8855247889082935050268) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 9150666044325327929434) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 666609718046916620) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118619838) (lf 7382532118) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 999887088878043278) (lf 9298077834343338311710) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 516145) (lf 1107974028549603342) (lf 516145) (lf 516145)) (node (lf 2105561) (lf 693632409685639182) (lf 2105561) (lf 2105561)) (node (lf 3326247) (lf 9224317877447106904090) (lf 3326247) (lf 3326247))) (node (node (lf 1425580) (lf 9297996778346138517550) (lf 1425580) (lf 1425580)) (node (lf 121509793849485) (lf 1044923634571608090) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211025) (lf 9002956941965119864846) (lf 7584211025) (lf 7584211025)) (node (lf 3228003) (lf 9002956955159259398182) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 13490069637) (lf 3506545) (lf 909824988646293554) (lf 13490069637)) (node (lf 12819226767) (lf 9150503893848021368884) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 90170758905892) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 1044916484389912596) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 8855148807692109463576) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 8855419050058031251528) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856315822102) (lf 1157552661676752978) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 9445854496202495295672) (lf 9076897043945958047764) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008776339) (lf 9298077833243826683932) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824091) (lf 88520081457164) (lf 12550824091) (lf 12550824091)) (node (lf 14832853205) (lf 9002749775282748817420) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 135247849963542) (lf 3449251) (lf 3449251))) (node (node (lf 125905692598437) (lf 9297996775047603634216) (lf 125905692598437) (lf 125905692598437)) (node (lf 178125984563269) (lf 1044923634168954900) (lf 178125984563269) (lf 178125984563269)) (node (lf 1621361843598065704) (lf 9002704740385986658318) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473729) (lf 945846087204765732) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217805837) (lf 3539321) (lf 1107996566926999620) (lf 42334217805837)) (node (lf 11879653521) (lf 9371783759039157452854) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 1044926383820439590) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 7453223277486374420500) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283283) (lf 9298113859841822457880) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 9150566957436944203852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 137449758998638) (lf 8120901657) (lf 8120901657)) (node (lf 1144052310303523002) (lf 90164517175318) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 85837127537679366701088780) (lf 9371720695450234617886) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 1157562552583929868) (lf 12685107357) (lf 12685107357)) (node (lf 8523603999) (lf 801717706868277260) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 747682205102555162) (lf 3178773) (lf 3178773))) (node (node (lf 100067236446375) (lf 9372080988917983051816) (lf 100067236446375) (lf 100067236446375)) (node (lf 15638143177) (lf 17247535126) (lf 15638143177) (lf 15638143177)) (node (lf 876619) (lf 8560036925811680657422) (lf 876619) (lf 876619)) (node (lf 3244363) (lf 9224317882944665042980) (lf 3244363) (lf 3244363)))) (node (node (node (lf 918828892453732493) (lf 3408255) (lf 9002956974950468698186) (lf 918828892453732493)) (node (lf 133602945163411) (lf 8855419040162426601526) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 909824989921361970) (lf 1744981) (lf 1744981)) (node (lf 1684415537923154006) (lf 801722102096216084) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 30238650343447) (lf 9150296715071022415900) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 9298239993616737894484) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694811) (lf 9002650696090946486284) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 1125991174495322134) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882915351) (lf 7600896314765679738910) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 909805198712061966) (lf 8523341855) (lf 8523341855)) (node (lf 729121) (lf 5682263785514463297550) (lf 729121) (lf 729121)) (node (lf 3326235) (lf 1098962979258925082) (lf 3326235) (lf 3326235))) (node (node (lf 128104447402149) (lf 8043735273822407524396) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448843) (lf 738678859909857306) (lf 5436448843) (lf 5436448843)) (node (lf 1639378441197944876) (lf 78072708104206) (lf 1639378441197944876) (lf 1639378441197944876)) (node (lf 3359067) (lf 91266847637542) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187857) (lf 8043618164838932889616) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 8855401027962940342330) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206611) (lf 10805428292) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050111280234678) (lf 8560199058696801173524) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 972878685320454292) (lf 7896026204447548293148) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16711622809) (lf 9372063002007264231514) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 747674506507763724) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 945866977925742614) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 8855392005370522796062) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 1157562552718147598) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 78069889155086) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522857) (lf 9076897047244492931098) (lf 3522857) (lf 3522857))) (node (node (lf 3288703013) (lf 9371864819434403758126) (lf 3288703013) (lf 3288703013)) (node (lf 990906280989769868) (lf 1098966830100152346) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 111225898279995991730552880) (lf 9003056021156922195982) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178857) (lf 9076843010646034153510) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 1196164) (lf 3244397) (lf 9224471006431507546150) (lf 1196164)) (node (lf 12684992677) (lf 9372080992216517935150) (lf 12684992677) (lf 12684992677)) (node (lf 61028197556239) (lf 1157562553523453978) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577896691) (lf 1125977980356378638) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 9298275985030361579536) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 9298140900131284402234) (lf 101716973740197) (lf 101716973740197)) (node (lf 990910679573217428) (lf 141304022384708) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 113643749955258445950943288) (lf 8560235087493820203028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 50031738740763) (lf 7822257242551085383708) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104750433446281242) (lf 9372081032898448162936) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9224362949183415074970) (lf 1044912086343401484) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105599) (lf 1126010965704917014) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 9298140884738121613342) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 738678859507204116) (lf 1548449) (lf 1548449)) (node (lf 15638241445) (lf 1098956382188781582) (lf 15638241445) (lf 15638241445)) (node (lf 3309875) (lf 7748380198661611896868) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13490135185) (lf 3342709) (lf 945853785665323058) (lf 13490135185)) (node (lf 3288702993) (lf 9150539922645040398388) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 1125990077601628196) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 6051225691885624573972) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 46732801155093) (lf 7527082313574408159256) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 9298086866831360507980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577716439) (lf 1157560358258262098) (lf 16577716439) (lf 16577716439)) (node (lf 69827243499579) (lf 801725399422943254) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981871590655615122) (lf 9150566931048665137180) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094124085) (lf 801729253753634828) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 7453232280287582666764) (lf 16980353237) (lf 16980353237)) (node (lf 3178765) (lf 6125057707475405668378) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 9150503887250951602216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1687752) (lf 1157559254585868308) (lf 1687752) (lf 1687752)) (node (lf 136905372803273) (lf 7453223274187839537166) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 1125990074983940132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112709673787525) (lf 3309947) (lf 1126015363751493700) (lf 112709673787525)) (node (lf 1378133375436881971) (lf 8855355989767643299894) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133605361361107) (lf 1098969576328445985) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 9076536755975767752724) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99516339626117) (lf 9372080980121890029592) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322675) (lf 9372026965513663807564) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368585) (lf 1157562559697469558) (lf 14564368585) (lf 14564368585)) (node (lf 8389566557) (lf 1098968476816801814) (lf 8389566557) (lf 8389566557))) (node (node (lf 121506572230805) (lf 7822230222052832739358) (lf 121506572230805) (lf 121506572230805)) (node (lf 12684992669) (lf 725164211931660302) (lf 12684992669) (lf 12684992669)) (node (lf 14967038159) (lf 76973196476428) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 9002758790178584969242) (lf 3277079) (lf 3277079))) (node (node (lf 26940786663461) (lf 8855247897879028072492) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 127554154201110) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584178221) (lf 801718803561332750) (lf 7584178221) (lf 7584178221)) (node (lf 3162451) (lf 9224480012531250675748) (lf 3162451) (lf 3162451)))) (node (node (node (lf 25840603766799) (lf 5829873768000938803216) (lf 9224416983027188301898) (lf 25840603766799)) (node (lf 1089973376486105234) (lf 9372026953419035902006) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327135158341) (lf 1157552659529269298) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775538391) (lf 9002812830075578630164) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3691241495) (lf 7527046286976412385308) (lf 3691241495) (lf 3691241495)) (node (lf 8120639529) (lf 9298140915524447191126) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 6051198665889813790732) (lf 138003542139091) (lf 138003542139091)) (node (lf 69826975227967) (lf 97863917256726) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 52228882882575) (lf 9150422816960100646942) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 1044923633766301710) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 7453151216593801478158) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 9002920919765170602010) (lf 3359007) (lf 3359007))) (node (node (lf 11879653541) (lf 9371927868729675431980) (lf 11879653541) (lf 11879653541)) (node (lf 5436448837) (lf 1157522971104264218) (lf 5436448837) (lf 5436448837)) (node (lf 69826438094895) (lf 8560199055398266290190) (lf 69826438094895) (lf 69826438094895)) (node (lf 3440993) (lf 8560199068592405823526) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 10000375941) (lf 3211631) (lf 1044932977064706098) (lf 10000375941)) (node (lf 1433647) (lf 8043600170231632674868) (lf 1433647) (lf 1433647)) (node (lf 13893197967) (lf 90170758561828) (lf 13893197967) (lf 13893197967)) (node (lf 16846348531) (lf 693635708220522516) (lf 16846348531) (lf 16846348531))) (node (node (lf 14027202705) (lf 7526974227183351070744) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 9298276008120105762874) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854716052) (lf 111061479833674) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905775554793) (lf 1044916484793237524) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1270064576834289691) (lf 9150422815860589019164) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107355) (lf 141300800765985) (lf 12685107355) (lf 12685107355)) (node (lf 8389369947) (lf 6125012663782550487052) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 1108000964973576214) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 9372026940224896368670) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 801729254290505748) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 6125012664882062114830) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506485) (lf 9076545771971115532324) (lf 3506485) (lf 3506485)))) (node (node (node (lf 109961364504708) (lf 3309943) (lf 9003056040948131495986) (lf 109961364504708)) (node (lf 11879702701) (lf 9298140896832749518900) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 91270270189606) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 8559982885914686996500) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1243039680132481045) (lf 9371765728147973521432) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 31339772796951) (lf 9150539935839179931724) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901719) (lf 1157559260223012968) (lf 8120901719) (lf 8120901719)) (node (lf 13946306040904549089338) (lf 1044919782924828694) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1286173) (lf 9372026939125384740892) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 1157536164304470028) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 9002758782482003574796) (lf 16980353181) (lf 16980353181)) (node (lf 3326223) (lf 7748371185964799000602) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682362613892) (lf 8855419032465845207080) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729796874309) (lf 90170758299670) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621449416) (lf 9002749776382260445198) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3342661) (lf 9002920925262728740900) (lf 3342661) (lf 3342661)))) (node (node (node (lf 95118293049477) (lf 3416479) (lf 1126027458379579460) (lf 95118293049477)) (node (lf 102816619602099) (lf 8043735279319965663286) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605092909203) (lf 1157560355305472038) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298262528114529304756) (lf 7453232284685629177876) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6641530511650192507012) (lf 6862900449926877265948) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 8855419053356566134862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711884953) (lf 6124958620587021942796) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 91264028819478) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6936696433977169445004) (lf 7527091324072197799966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228341807) (lf 801718802353233934) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 909804097925365772) (lf 14966972575) (lf 14966972575)) (node (lf 3473689) (lf 8560090975604278968346) (lf 3473689) (lf 3473689))) (node (node (lf 57728185999397) (lf 7527172396562072010796) (lf 57728185999397) (lf 57728185999397)) (node (lf 1486246157188972619) (lf 134151224066070) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8389533773) (lf 801718806379905038) (lf 8389533773) (lf 8389533773)) (node (lf 3293523) (lf 8560090982201348735014) (lf 3293523) (lf 3293523)))) (node (node (node (lf 113810124972175) (lf 8043483056850111528976) (lf 9224471026222716846154) (lf 113810124972175)) (node (lf 64325255864371) (lf 8043681238323460374586) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 1157559256599134258) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310421719) (lf 945837291111743508) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777044239291973655) (lf 7527082315773431414812) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12416639129) (lf 9372026971011221946454) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 7453151215494289850380) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186097745982) (lf 111055641018390) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 105014032031887) (lf 7822338308443889827870) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 141296774529038) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 9002677718788222386190) (lf 2105565) (lf 2105565)) (node (lf 3309861) (lf 945840591525789722) (lf 3309861) (lf 3309861))) (node (node (lf 12550791341) (lf 9372062976718496792620) (lf 12550791341) (lf 12550791341)) (node (lf 51132458639373) (lf 1157536165243994138) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503584176538449985582) (lf 9224281842053018107918) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539297) (lf 9224281855247157641254) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 319503) (lf 3342703) (lf 1125997771565334578) (lf 319503)) (node (lf 11879702671) (lf 9297996781644673400884) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 1157540563961659428) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 81368424038420) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 7526983234382605828120) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 9150503904843137646664) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470487) (lf 1126010968322555978) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812360920) (lf 1098959680724385812) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102814874558611) (lf 7896125283639350624284) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001528610995) (lf 141304022384673) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369933) (lf 7453223273088327909388) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 1108013059601661974) (lf 3318163) (lf 3318163))) (node (node (lf 160532187676709) (lf 7822230227550390878248) (lf 160532187676709) (lf 160532187676709)) (node (lf 9445588753034933305504) (lf 909815645347594260) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098120) (lf 7748326143371455447054) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3375425) (lf 7748434241857140441124) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155085) (lf 3449251) (lf 1044946171204288580) (lf 1155085)) (node (lf 11879686313) (lf 9372080995515052818484) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 945847192018108454) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 6125057704176870785044) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108257235091) (lf 8855355973274968883224) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258023) (lf 9298122895628379537484) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 134151224066158) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513274) (lf 1125984577425457174) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 33537051025421) (lf 6862963501421172195358) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 141296640311308) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 7453286323483111211020) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 9076536759274302636058) (lf 3457297) (lf 3457297))) (node (node (lf 3691323431) (lf 9298239969427482083368) (lf 3691323431) (lf 3691323431)) (node (lf 1477237858288402505) (lf 97867339808790) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1117024664621220008) (lf 747675608032788494) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539273) (lf 945846089083928612) (lf 3539273) (lf 3539273)))) (node (node (node (lf 774704907479523460) (lf 3539325) (lf 1126034055449444420) (lf 774704907479523460)) (node (lf 133602810945683) (lf 8855401025763917086774) (lf 133602810945683) (lf 133602810945683)) (node (lf 1089988771796639890) (lf 141299190104114) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827109511223) (lf 9002758786880050085908) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7822230220957683957892) (lf 7895918118056491204636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161190) (lf 9372081009808703979598) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909905947) (lf 7748272099076415275020) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153060609606779068) (lf 91266847391766) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8117414157133615890572) (lf 9371765731446508404766) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341879) (lf 141296774184974) (lf 8523341879) (lf 8523341879)) (node (lf 761937) (lf 945832894944395276) (lf 761937) (lf 761937)) (node (lf 3244315) (lf 9224173762259030786074) (lf 3244315) (lf 3244315))) (node (node (lf 97318121824421) (lf 9150503889449974857772) (lf 97318121824421) (lf 97318121824421)) (node (lf 14631403723) (lf 137447141023766) (lf 14631403723) (lf 14631403723)) (node (lf 1639378441600843852) (lf 909805195021025294) (lf 1639378441600843852) (lf 1639378441600843852)) (node (lf 3473749) (lf 909818389160558630) (lf 3473749) (lf 3473749)))) (node (node (node (lf 113260302041231) (lf 8043492064049366286352) (lf 1108000964973805650) (lf 113260302041231)) (node (lf 64324987412517) (lf 8043735281518988918842) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 141300800766020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822262) (lf 1107966880113000468) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10330573028833030774804) (lf 9297969746852769595420) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16711622837) (lf 9298239996915272777818) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 9002677717688710758412) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 134148203773974) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581619609754) (lf 9371864810638310735902) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788214909369626001440) (lf 1157560353694859278) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 738668406630432782) (lf 1777825) (lf 1777825)) (node (lf 3424553) (lf 9224416956638909235226) (lf 3424553) (lf 3424553))) (node (node (lf 1523884) (lf 9371783754641110941742) (lf 1523884) (lf 1523884)) (node (lf 120960239378634) (lf 1157552657918656538) (lf 120960239378634) (lf 120960239378634)) (node (lf 7584210993) (lf 9076743918260092289038) (lf 7584210993) (lf 7584210993)) (node (lf 3260771) (lf 9076743931454231822374) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 11342651525) (lf 3539313) (lf 9002920932959310135346) (lf 11342651525)) (node (lf 105015105872015) (lf 9298077846437966217268) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 141298250924068) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 81371242610708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 945853788618653843) (lf 7527028270378879615000) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 6936804533563976614036) (lf 9298239987019668127816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384979) (lf 115459526344786) (lf 14564384979) (lf 14564384979)) (node (lf 2056315) (lf 9224470996535902896148) (lf 2056315) (lf 2056315))) (node (node (lf 120407194820755) (lf 9371864809538799108124) (lf 120407194820755) (lf 120407194820755)) (node (lf 16845856947) (lf 141296639590412) (lf 16845856947) (lf 16845856947)) (node (lf 14832853197) (lf 9076536751577721241612) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 137447141654550) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 9371783751342576058408) (lf 99517145063557) (lf 99517145063557)) (node (lf 178126521434181) (lf 1157552657516003348) (lf 178126521434181) (lf 178126521434181)) (node (lf 132506789388489) (lf 9076491716680959082510) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506497) (lf 1044925280483311652) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1207006483456327693) (lf 3187075) (lf 1126010965704917060) (lf 1207006483456327693)) (node (lf 16174686377) (lf 9371846809433940754486) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 1044926381672955942) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664461525) (lf 7748371182666264117268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339658901) (lf 8855419023669752184856) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 9298140910026889052236) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 141304022384750) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 909817289648668694) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 8043564129339985739806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 666610812391161870) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 9002812825677532119052) (lf 14967070935) (lf 14967070935)) (node (lf 3277077) (lf 7453232287984164061210) (lf 3277077) (lf 3277077))) (node (node (lf 11678318759) (lf 8855220876281263800364) (lf 11678318759) (lf 11678318759)) (node (lf 1777865) (lf 111061479538710) (lf 1777865) (lf 1777865)) (node (lf 8255299691) (lf 747675610851360782) (lf 8255299691) (lf 8255299691)) (node (lf 3260747) (lf 1044925280886259748) (lf 3260747) (lf 3260747)))) (node (node (node (lf 918828892453707908) (lf 3506559) (lf 9076743951245441122378) (lf 918828892453707908)) (node (lf 133603213598867) (lf 9150566945342316298294) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369477) (lf 1157536166854606898) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684415537923153974) (lf 7453286327881157722132) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 47830836387863) (lf 9297870667660967264284) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639543) (lf 9372026969911710318676) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 9076437672385918910476) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243728991) (lf 97861098684438) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 34636696870927) (lf 7822257243650597011486) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 1157536164438687758) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 6051198666989325418510) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 1125984577425801242) (lf 3375389) (lf 3375389))) (node (node (lf 11879653543) (lf 8855392013067104190508) (lf 11879653543) (lf 11879653543)) (node (lf 5167996997) (lf 1157515274522755098) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574827) (lf 1098956382189158414) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391835) (lf 1098969576328691750) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10035244966473436872716) (lf 9371864802941729341456) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 64325524299813) (lf 9298122885732774887482) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330785941) (lf 17247879236) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 909808495971876884) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 8043600157037493141532) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9372081016405773746266) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 801717702841516044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 1044946171204288534) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 9371900839435329765406) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 88520618328084) (lf 1564833) (lf 1564833)) (node (lf 2900074) (lf 909805195020648462) (lf 2900074) (lf 2900074)) (node (lf 3359023) (lf 9224470999834437779482) (lf 3359023) (lf 3359023))) (node (node (lf 4094009381) (lf 9298113871936450363438) (lf 4094009381) (lf 4094009381)) (node (lf 120960038027404) (lf 1157559254988521498) (lf 120960038027404) (lf 120960038027404)) (node (lf 140753663492304) (lf 9076842997451894620174) (lf 140753663492304) (lf 140753663492304)) (node (lf 3211625) (lf 9224416963235979001894) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 1155205) (lf 3309933) (lf 9224480013630762303526) (lf 1155205)) (node (lf 11611185293) (lf 7379517383576880857140) (lf 11611185293) (lf 11611185293)) (node (lf 14027448523) (lf 747687708901818404) (lf 14027448523) (lf 14027448523)) (node (lf 16846332147) (lf 9076897040647423164430) (lf 16846332147) (lf 16846332147))) (node (node (lf 11879456911) (lf 9372080975723843518480) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025331) (lf 9371927876426256826426) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 945866983227408458) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445950812216) (lf 945837292990906388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270046982769180699) (lf 7896044218846057807900) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107379) (lf 88520619204628) (lf 12685107379) (lf 12685107379)) (node (lf 9224371956382669815962) (lf 76973196099596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 1044950569250865174) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 9371927861033094037534) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 1157515274120101908) (lf 2105533) (lf 2105533)) (node (lf 16443547813) (lf 1107963581577740302) (lf 16443547813) (lf 16443547813)) (node (lf 3326259) (lf 8560036937906308562980) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13490266257) (lf 3211639) (lf 9002956961756329164850) (lf 13490266257)) (node (lf 3288670225) (lf 9298113875234985246772) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 1157562554194542628) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768820) (lf 6125012668180596998164) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 46732801187861) (lf 7822230218754297856024) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 7896161338824648720460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621101266) (lf 1157562557281550418) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946306041455445885018) (lf 84666958954518) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 981886983952629915) (lf 9298140883638609985564) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124077) (lf 1157522970164740108) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 7748380185467472363532) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 6567779565245240213530) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565637) (lf 9298077839840896450600) (lf 125905692565637) (lf 125905692565637)) (node (lf 1753288) (lf 1157560354097512468) (lf 1753288) (lf 1753288)) (node (lf 136905372803241) (lf 7748371179367729233934) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227973) (lf 7748542328248197529636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 95118293082253) (lf 3342715) (lf 127550731649092) (lf 95118293082253)) (node (lf 168228903354419) (lf 9150503894947532996662) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410819158163) (lf 1098969579348983846) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513076) (lf 9224110708565712601108) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117108525670533) (lf 6346391615862070296604) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 9298276018015710412876) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885013) (lf 5460875833932270125068) (lf 16711885013) (lf 16711885013)) (node (lf 8389566525) (lf 1107975676205760534) (lf 8389566525) (lf 8389566525))) (node (node (lf 121506572230797) (lf 8043591150937750011934) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091053) (lf 1157509776159227918) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 1125976880844406796) (lf 17114587351) (lf 17114587351)) (node (lf 3375385) (lf 9076545766473557393434) (lf 3375385) (lf 3375385))) (node (node (lf 31338833174565) (lf 9371765739143089799212) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519692063703115) (lf 141302814277654) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8389484621) (lf 7453286324582622838798) (lf 8389484621) (lf 8389484621)) (node (lf 3195219) (lf 801731997700866086) (lf 3195219) (lf 3195219)))) (node (node (node (lf 43432789811215) (lf 6641530507245635469328) (lf 1098989367538335818) (lf 43432789811215)) (node (lf 1089973376620322962) (lf 9298276005921082507318) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 46734814781461) (lf 97867340300338) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672215) (lf 9076599806370551054356) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5838725143) (lf 8043555121041219354652) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 9371927891819419615318) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439131) (lf 6124985642184786214924) (lf 121510733439131) (lf 121510733439131)) (node (lf 69826438225983) (lf 1098976173398310934) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 52231030431767) (lf 9297996769550045495326) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819292319) (lf 1157552657113350158) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 7748299121773691174926) (lf 1826977) (lf 1826977)) (node (lf 3178789) (lf 9076707896060143026202) (lf 3178789) (lf 3178789))) (node (node (lf 12416524453) (lf 9150666019036560490540) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 88521021358106) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541573198) (lf 909805197436993550) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3473761) (lf 909818391576526886) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 11074117765) (lf 3244399) (lf 97863917404210) (lf 11074117765)) (node (lf 61026049777679) (lf 9371765743541136310324) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972559) (lf 141298250580004) (lf 14966972559) (lf 14966972559)) (node (lf 16577880275) (lf 738671705165316116) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252850316) (lf 8043483061248158040088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322573477) (lf 9372062984415078187066) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 141300801060938) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 9003056024455457079316) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 87421711769747) (lf 9297996768450533867548) (lf 87421711769747) (lf 87421711769747)) (node (lf 16845873339) (lf 141302814277665) (lf 16845873339) (lf 16845873339)) (node (lf 6241869853) (lf 6125057699778824273932) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 1126015363751493654) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 9298275992726942973982) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 1157522970701611028) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 6567734522651896659982) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 9224119724561060380708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109962438246532) (lf 3375481) (lf 1098976173398802482) (lf 109962438246532)) (node (lf 11879702697) (lf 9298239976024551850036) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 141298384797734) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576181) (lf 693635713857699860) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1243039680132513813) (lf 8043618169236979400728) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 34638307680295) (lf 9298113888429124780108) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401625) (lf 1157560359734657128) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 84669777526806) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 15944730714125) (lf 9372080982320913285148) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 945844441829752844) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 9076545758776975998988) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 8560027925209495666714) (lf 3375377) (lf 3375377))) (node (node (lf 1026919682631049348) (lf 9150566937645734903848) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57730333745221) (lf 141298250317846) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621449384) (lf 9076536752677232869390) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424585) (lf 9076707901557701165092) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112710479093893) (lf 3441021) (lf 134148204118084) (lf 112710479093893)) (node (lf 100617462112403) (lf 8855392018564662329398) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605361344659) (lf 1125991177113255974) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040562678857908) (lf 7748380189865518874644) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7822122132367603810436) (lf 7379409283991684235292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974287311026) (lf 9298239990318203011150) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1794139) (lf 6567680478356856487948) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 909818389160312854) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117288054694580748428) (lf 7896026205547059920926) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228341791) (lf 801729253887852558) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 9002920912068589207564) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 801725403449671706) (lf 3490073) (lf 3490073))) (node (node (lf 10920724719606218145828) (lf 7822338316140471222316) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 120410416455883) (lf 141303619682326) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389533741) (lf 9002812826777043746830) (lf 8389533741) (lf 8389533741)) (node (lf 3342675) (lf 801732000519438374) (lf 3342675) (lf 3342675)))) (node (node (node (lf 113811198713999) (lf 6346391609265000529936) (lf 9224480033421971603530) (lf 113811198713999)) (node (lf 33538661834789) (lf 8043699252721969889338) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 1157560356110778418) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805995245751) (lf 1044916484390289428) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1253401) (lf 7822230220953321111580) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 9298276023513268551766) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356819) (lf 7748299120674179547148) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711701987074490430) (lf 115454224400406) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122606218076303) (lf 8043699237328807100446) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 1098966829294845966) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 9076464695083194810382) (lf 1810593) (lf 1810593)) (node (lf 3326245) (lf 9002956948562189631514) (lf 3326245) (lf 3326245))) (node (node (lf 12483674284) (lf 9372080991117006307372) (lf 12483674284) (lf 12483674284)) (node (lf 5167947789) (lf 945844442769276954) (lf 5167947789) (lf 5167947789)) (node (lf 1974385) (lf 8560235084195285319694) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 8560235097389424853030) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 319511) (lf 3457393) (lf 7748542335944778924082) (lf 319511)) (node (lf 12819226791) (lf 7822338320538517733428) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 1044925284308811812) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 909808493555531796) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 7822131139562495524888) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 9298077857433082495048) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 1157562556744679498) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 1107966880113344532) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407060603027) (lf 8043699236229295472668) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325083) (lf 137449759055994) (lf 12819325083) (lf 12819325083)) (node (lf 6241755165) (lf 7748371178268217606156) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 1126027458379579414) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 9371765736944066543656) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 1157536164841340948) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361844068098088) (lf 8559982882616152113166) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408193) (lf 801730901007810596) (lf 3408193) (lf 3408193)))) (node (node (node (lf 24740957921293) (lf 3473785) (lf 111058056986692) (lf 24740957921293)) (node (lf 11879686289) (lf 8043618185729653817398) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 1157540564095877158) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 6567779561946705330196) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 9298077831044803428376) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258007) (lf 9371909871923351961676) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 141303619682414) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663316666) (lf 747687700647411734) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 51129237069837) (lf 7527046288075924013086) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 1157559254048997388) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 7748434228663000907788) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 9224110711864247484442) (lf 3490065) (lf 3490065))) (node (node (lf 1324087980348211239) (lf 9372026945722454507560) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 15638077641) (lf 141299189956630) (lf 15638077641) (lf 15638077641)) (node (lf 909419) (lf 7453232281387094294542) (lf 909419) (lf 909419)) (node (lf 3162443) (lf 9002956954059747770404) (lf 3162443) (lf 3162443)))) (node (node (node (lf 918820095555379332) (lf 3359103) (lf 8560235117180634153034) (lf 918820095555379332)) (node (lf 102816619585683) (lf 9298122883533751631926) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970819895442) (lf 909824986230177825) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 66528440148023) (lf 9076545763175022510100) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7822230220957885309060) (lf 8043492070646436053020) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 9298140914424935563348) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 8559928838321111941132) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609204125884) (lf 1098969576328445974) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 17044242358287) (lf 7379535385880762466334) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 909805195020738574) (lf 4228243487) (lf 4228243487)) (node (lf 729169) (lf 9224317869750525509644) (lf 729169) (lf 729169)) (node (lf 3277083) (lf 909811792090791962) (lf 3277083) (lf 3277083))) (node (node (lf 101716168335525) (lf 9298077842039919706156) (lf 101716168335525) (lf 101716168335525)) (node (lf 14631420107) (lf 137449758998550) (lf 14631420107) (lf 14631420107)) (node (lf 1639378441600843820) (lf 945833992576860174) (lf 1639378441600843820) (lf 1639378441600843820)) (node (lf 3490135) (lf 945847186716393510) (lf 3490135) (lf 3490135)))) (node (node (node (lf 113261375783055) (lf 7822230214356251344912) (lf 1126015363751723090) (lf 113261375783055)) (node (lf 64324987412501) (lf 8855392020763685584954) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 141301337702468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117028513516011702) (lf 1125981278890917908) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12416393365) (lf 6863008536317934354460) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 9372026973210245202010) (lf 12416524441) (lf 12416524441)) (node (lf 120410684874907) (lf 9224038646573628030988) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061709118423230) (lf 135247849619478) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8191210140627843104910) (lf 9371873817837565493278) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564861) (lf 1125977980355747854) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 747675606019391502) (lf 2105553) (lf 2105553)) (node (lf 3457321) (lf 1098962979259269146) (lf 3457321) (lf 3457321))) (node (node (lf 1523886) (lf 8855355985369596788782) (lf 1523886) (lf 1523886)) (node (lf 990906280989769868) (lf 88521021702170) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856913489) (lf 9224317870850037137422) (lf 62129856913489) (lf 62129856913489)) (node (lf 3309923) (lf 9224317884044176670758) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 13490135173) (lf 3178869) (lf 9076707909254282559538) (lf 13490135173)) (node (lf 855780697969049742) (lf 9371864822732938641460) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 1098968479837356068) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 1098959680723664916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 7527046284777389129752) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 9372026963314640552008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577667287) (lf 141301337931858) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979483) (lf 9224480003735157653524) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073901723) (lf 8043735265026314502172) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001260109979) (lf 725164211797442572) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353243) (lf 9224110704167666089996) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 1108019656671526934) (lf 3514795) (lf 3514795))) (node (node (lf 125906229469349) (lf 8043681228427855724584) (lf 125906229469349) (lf 125906229469349)) (node (lf 178126521466949) (lf 88520619048980) (lf 178126521466949) (lf 178126521466949)) (node (lf 136904835899593) (lf 6125057700878335901710) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522881) (lf 90167336009764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1207006484530069517) (lf 3219847) (lf 115456103563332) (lf 1207006484530069517)) (node (lf 16174686353) (lf 7822338321638029361206) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 1157552658723962918) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664461493) (lf 8560027921910960783380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525703317) (lf 9298140881439586730008) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669491) (lf 9371927886321861476428) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384969) (lf 1157560360539963508) (lf 14564384969) (lf 14564384969)) (node (lf 8389615733) (lf 945846087204503574) (lf 8389615733) (lf 8389615733))) (node (node (lf 85837127663781805736280076) (lf 6715425577628246376478) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 725160913396727822) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 9224173754562449391628) (lf 14967070927) (lf 14967070927)) (node (lf 3293461) (lf 7748380193164053757978) (lf 3293461) (lf 3293461))) (node (node (lf 12215189671) (lf 9297942734051098345516) (lf 12215189671) (lf 12215189671)) (node (lf 1908937) (lf 141300800765974) (lf 1908937) (lf 1908937)) (node (lf 7449960523) (lf 9002758783581515202574) (lf 7449960523) (lf 7449960523)) (node (lf 3293515) (lf 9076843009546522525732) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1171471) (lf 3539327) (lf 9224317903835385970762) (lf 1171471)) (node (lf 837769598330101906) (lf 9298140897932261146678) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 64327403610195) (lf 945853789087875122) (lf 64327403610195) (lf 64327403610195)) (node (lf 1684412239320891446) (lf 7748434233061047418900) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 3691192343) (lf 9371657643955939688476) (lf 3691192343) (lf 3691192343)) (node (lf 3825639449) (lf 9298276022413756923988) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 9224011624975863758860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243663455) (lf 909824986230177814) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 52228882915343) (lf 7896044219945569435678) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 945844441963970574) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 6124985643284297842702) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 7748542322750639390746) (lf 3391773) (lf 3391773))) (node (node (lf 12416524455) (lf 9298113870836938735660) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 747686059164614682) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 1107963581578117134) (lf 69826572574799) (lf 69826572574799)) (node (lf 3318163) (lf 1107976775717650470) (lf 3318163) (lf 3318163)))) (node (node (node (lf 82209907429036952849072140) (lf 9371873810140984098832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 9371909862027747311674) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 134151224066116) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393833) (lf 9002920916466635718676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673631771) (lf 8855256896282189807644) (lf 32437673631771) (lf 32437673631771)) (node (lf 67623924949019) (lf 9298276037806919712880) (lf 67623924949019) (lf 67623924949019)) (node (lf 8191345281055680184474) (lf 76970377527308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 111058056986646) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 8043744273325080887326) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 141297176461332) (lf 2105535) (lf 2105535)) (node (lf 1990885) (lf 945833992576483342) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 6567788577942053109796) (lf 3162419) (lf 3162419))) (node (node (lf 3020201997) (lf 9298239972726016966702) (lf 3020201997) (lf 3020201997)) (node (lf 120960239378572) (lf 1107974029354909722) (lf 120960239378572) (lf 120960239378572)) (node (lf 140753663492272) (lf 9224416950041839468558) (lf 140753663492272) (lf 140753663492272)) (node (lf 3309929) (lf 1098969576329035814) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 1220741) (lf 3342701) (lf 909824986230325298) (lf 1220741)) (node (lf 12684992653) (lf 7822239241346715402292) (lf 12684992653) (lf 12684992653)) (node (lf 14027448463) (lf 801730904430362660) (lf 14027448463) (lf 14027448463)) (node (lf 16443662547) (lf 9224470993237368012814) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026940559) (lf 5829873772398985314328) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995749) (lf 9298239979323086733370) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098997070630109332) (lf 1157540566511796298) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643749955258445145505848) (lf 9076743921558627172372) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1270064574955225115) (lf 8043618171436002656284) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 103916399648923) (lf 88521021857818) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869909) (lf 1107962482066112524) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 115456103563286) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 9150666011339979096094) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 747686058761961492) (lf 1515697) (lf 1515697)) (node (lf 134155989721252) (lf 1125977980355657742) (lf 134155989721252) (lf 134155989721252)) (node (lf 3391797) (lf 747687705479266340) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13490266265) (lf 3252619) (lf 9076743938051301589042) (lf 13490266265)) (node (lf 7583703081) (lf 9371900851529957670964) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 801732003941990438) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 6567734525950431543316) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243022086335823893) (lf 9297969744653746339864) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1499191) (lf 8043735291414593568844) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 127554154250344) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445884986) (lf 909811792090447894) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 981886983818403986) (lf 9371927859933582409756) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124061) (lf 88520081833996) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 8560036924712169029644) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 738675005847797786) (lf 3293453) (lf 3293453))) (node (node (lf 810742502202318980) (lf 9371864816135868874792) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1753294) (lf 1157562553120800788) (lf 1753294) (lf 1753294)) (node (lf 132506789159081) (lf 8560027918612425900046) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260741) (lf 8560199067492894195748) (lf 3260741) (lf 3260741)))) (node (node (node (lf 112710479126669) (lf 3375485) (lf 1099005860212703300) (lf 112710479126669)) (node (lf 168229171789875) (lf 9371864823832450269238) (lf 168229171789875) (lf 168229171789875)) (node (lf 133605361377491) (lf 1098969577201500198) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618382004) (lf 6567788569145960087572) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136348821) (lf 6641539521041959993372) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 9372062994310682837068) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 639588114377064460) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 1125990074983677974) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730843) (lf 8855247890182446678046) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091037) (lf 738678859104550926) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 7748542315054057996300) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 9224119719063502241818) (lf 3408153) (lf 3408153))) (node (node (lf 57727112241189) (lf 8043618180232095678508) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246156383649867) (lf 10805428246) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8389484589) (lf 7748434229762512535566) (lf 8389484589) (lf 8389484589)) (node (lf 3227987) (lf 7453286337776762372134) (lf 3227987) (lf 3227987)))) (node (node (node (lf 3154370575) (lf 6862891436130552741904) (lf 1126010965705211978) (lf 3154370575)) (node (lf 1482805) (lf 9372062982216054931510) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 141299190448178) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672183) (lf 9224173758960495902740) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 9371720694350722990108) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 9150666042126304673878) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139083) (lf 6567707499954620760076) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634747966) (lf 1107983372787269654) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550798358) (lf 9371783745845017919518) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 88520216395790) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 8559955861018387841038) (lf 1810649) (lf 1810649)) (node (lf 3227941) (lf 9224281848650087874586) (lf 3227941) (lf 3227941))) (node (node (lf 15637749925) (lf 9372026947921477763116) (lf 15637749925) (lf 15637749925)) (node (lf 5436448781) (lf 141297579491354) (lf 5436448781) (lf 5436448781)) (node (lf 13503584177088541573166) (lf 9002920913168100835342) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3490145) (lf 9002920926362240368678) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 11074183301) (lf 3285391) (lf 1098976173398458418) (lf 11074183301)) (node (lf 11142328850567662002214) (lf 7822257255745224917044) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 999913480378728590) (lf 1157536165915082788) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16577880243) (lf 747678904554274836) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 8855139800492854706200) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 9372080998813587701818) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587159) (lf 1157559258209747018) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 9076843000750429503508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102815008792731) (lf 9371783744745506291740) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325107) (lf 141303619682337) (lf 12819325107) (lf 12819325107)) (node (lf 8389369941) (lf 6567779557548658819084) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 127550731649046) (lf 3252619) (lf 3252619))) (node (node (lf 160531650773029) (lf 9372080983420424912926) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105521) (lf 88520618704916) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 693632412504244238) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 801730898189238308) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109962438312068) (lf 3408249) (lf 1125997771565678642) (lf 109962438312068)) (node (lf 11879702673) (lf 9372026952319524274228) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 909818394999078950) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 9002704743684521541652) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86321931657363) (lf 7822338305145354944536) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307680279) (lf 9371900864724097204300) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385289) (lf 1126027460996972648) (lf 5973385289) (lf 5973385289)) (node (lf 138005018534075) (lf 1098962979258581014) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 33537051025429) (lf 6862945487022662680606) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 1157540562351046668) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 9224119711366920847372) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 738675008666370074) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 9298140890235679752232) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593321028) (lf 91270269943830) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1080992018976014504) (lf 9224110705267177717774) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457353) (lf 9224281854147646013476) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552835717) (lf 3473789) (lf 135247849963588) (lf 112711552835717)) (node (lf 133602945179827) (lf 9150539923744552026166) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970954121427) (lf 1157562554328760358) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2023543) (lf 8560036929110215540756) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957885309074) (lf 7526983236581629083676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107986675685277862) (lf 9372026966613175435342) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 67626206978123) (lf 639588117464072204) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975676) (lf 945847186716147734) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8117414157133615939732) (lf 8043600158137004769310) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341883) (lf 1157522970298957838) (lf 8523341883) (lf 8523341883)) (node (lf 778329) (lf 9224281840953506480140) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 9002812833374113513498) (lf 3522841) (lf 3522841))) (node (node (lf 10920940896786848227366) (lf 7896125292435443646508) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 119860593524939) (lf 135250735710230) (lf 119860593524939) (lf 119860593524939)) (node (lf 7583932461) (lf 9076599803072016171022) (lf 7583932461) (lf 7583932461)) (node (lf 3391829) (lf 9002812839971183280166) (lf 3391829) (lf 3391829)))) (node (node (node (lf 113811198828687) (lf 6862900443329807499280) (lf 1044950569653698642) (lf 113811198828687)) (node (lf 64325524299827) (lf 9371864826031473524794) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 1157562555134066738) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 81371242987540) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107210772) (lf 8043591149838238384156) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622761) (lf 9372081014206750490710) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 8559955859918876213260) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153061709118619870) (lf 127550328700950) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 855771900802187406) (lf 8855355976573503766558) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 516153) (lf 1157559254183215118) (lf 516153) (lf 516153)) (node (lf 1777873) (lf 9224038647673139658766) (lf 1777873) (lf 1777873)) (node (lf 3211559) (lf 9076743924857162055706) (lf 3211559) (lf 3211559))) (node (node (lf 12483674284) (lf 8043618181331607306286) (lf 12483674284) (lf 12483674284)) (node (lf 114912724082829) (lf 1157540563290570778) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211049) (lf 945833994456023054) (lf 7584211049) (lf 7584211049)) (node (lf 3195235) (lf 945847188595556390) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 11342585989) (lf 3482023) (lf 8560199075189475590194) (lf 11342585989)) (node (lf 11745419407) (lf 8855355988668131672116) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 1157552658589745188) (lf 7583965261) (lf 7583965261)) (node (lf 9224480056519836713138) (lf 945837291111366676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 8043492068447412797464) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 9371864833728054919240) (lf 103915996881045) (lf 103915996881045)) (node (lf 65427317907479) (lf 1044950573076250706) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302006923448) (lf 1125981278891261972) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120409073885339) (lf 8855355975473992138780) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845889723) (lf 725157614727577612) (lf 16845889723) (lf 16845889723)) (node (lf 8389369885) (lf 738667312084975628) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 134148204118038) (lf 3416479) (lf 3416479))) (node (node (lf 95119098552453) (lf 8043618178033072422952) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459212463857270853) (lf 1157540562887917588) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621357445551554600) (lf 693632415322816526) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440961) (lf 909817289648930852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42333143965709) (lf 3506553) (lf 1098989367538040900) (lf 42333143965709)) (node (lf 16174686381) (lf 9297996782744185028662) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 1044926379994693665) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641205941) (lf 738671707312914452) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117108525670547) (lf 9371864807339775852568) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 8855419052257054507084) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 141303753916526) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048782010) (lf 801730896981164054) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 85835946946058649289785356) (lf 8043555122140730982430) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107373) (lf 1157560353560641548) (lf 12685107373) (lf 12685107373)) (node (lf 8523604047) (lf 8560090967907697573900) (lf 8523604047) (lf 8523604047)) (node (lf 3522833) (lf 6567788572444494970906) (lf 3522833) (lf 3522833))) (node (node (lf 100617059377319) (lf 9298275998224501112872) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712329) (lf 10805084182) (lf 1712329) (lf 1712329)) (node (lf 1007723) (lf 7748380186566983991310) (lf 1007723) (lf 1007723)) (node (lf 3195211) (lf 9076743930354720194596) (lf 3195211) (lf 3195211)))) (node (node (node (lf 918828891648401540) (lf 3383707) (lf 945866979804856394) (lf 918828891648401540)) (node (lf 133603213631667) (lf 9371909859828724056118) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113170) (lf 909824992068845618) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69826975031351) (lf 9224119715764967358484) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080579607) (lf 8855148809891132719132) (lf 2080579607) (lf 2080579607)) (node (lf 3825655861) (lf 9150666041026793046100) (lf 3825655861) (lf 3825655861)) (node (lf 50033349713947) (lf 639588120282644492) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 1107976775717404694) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870935) (lf 7527109338470707314718) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 909815644944941070) (lf 8523341871) (lf 8523341871)) (node (lf 1056857) (lf 666610811652964366) (lf 1056857) (lf 1056857)) (node (lf 3293467) (lf 945840589646626842) (lf 3293467) (lf 3293467))) (node (node (lf 11342766245) (lf 9371864818334892130348) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 141304022384662) (lf 1679437) (lf 1679437)) (node (lf 1639371844128178220) (lf 1044913185855406094) (lf 1639371844128178220) (lf 1639371844128178220)) (node (lf 3539287) (lf 1044926379994939430) (lf 3539287) (lf 3539287)))) (node (node (node (lf 113261375897743) (lf 9371765723749927010320) (lf 113261375897743) (lf 113261375897743)) (node (lf 31339638464533) (lf 8043744288718243676218) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 141302814277700) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050661371592886) (lf 7748542319452104507412) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14563877013) (lf 7527091322972686172188) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 9298276025712291807322) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 738667307118805004) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153061708849987774) (lf 137447141310486) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 999903581619609742) (lf 8043735266125826129950) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564857) (lf 1125988427059118094) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 801718802353143822) (lf 1712289) (lf 1712289)) (node (lf 3506473) (lf 1125984577426145306) (lf 3506473) (lf 3506473))) (node (node (lf 1417261) (lf 9298077843139431333934) (lf 1417261) (lf 1417261)) (node (lf 114362968260748) (lf 141297579835418) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856913457) (lf 1044913186258354190) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342691) (lf 1044926380397887526) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 13490266245) (lf 3277173) (lf 9224281861844227407922) (lf 13490266245)) (node (lf 7583703087) (lf 7896161325630509187124) (lf 7583703087) (lf 7583703087)) (node (lf 101553901283135817486237712) (lf 1157559255659610148) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66528305913909) (lf 1107966880112623636) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004497941) (lf 7527055291976643887128) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 9372081006510169096264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038163) (lf 1098993768604794962) (lf 14967038163) (lf 14967038163)) (node (lf 69827377979451) (lf 738675003700232214) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073868947) (lf 8855401011470265925660) (lf 120409073868947) (lf 120409073868947)) (node (lf 16845856923) (lf 1157509776025010188) (lf 16845856923) (lf 16845856923)) (node (lf 14832853149) (lf 6567788564747913576460) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 1126034055449444374) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130181) (lf 7822338313941447966760) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430101705) (lf 141297177182228) (lf 14430101705) (lf 14430101705)) (node (lf 136904835899561) (lf 6567779558648170446862) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 1098968476817063972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1207006484530167821) (lf 3244411) (lf 1098993765584617540) (lf 1207006484530167821)) (node (lf 1466419) (lf 7896125297933001785398) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 91270270533670) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 738671710131486740) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108257235077) (lf 9298239960631389061144) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 9150666036628746534988) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 1157562559563251828) (lf 16711885015) (lf 16711885015)) (node (lf 8389615709) (lf 1044925280483049494) (lf 8389615709) (lf 8389615709))) (node (node (lf 85837127663781805736230924) (lf 6862999530218191224862) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 88520215674894) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 909804095509397516) (lf 17114587355) (lf 17114587355)) (node (lf 3326229) (lf 8560036932408750424090) (lf 3326229) (lf 3326229))) (node (node (lf 12215238823) (lf 7527082324569524437036) (lf 12215238823) (lf 12215238823)) (node (lf 15638077641) (lf 115459526115350) (lf 15638077641) (lf 15638077641)) (node (lf 8255266891) (lf 9076545759876487626766) (lf 8255266891) (lf 8255266891)) (node (lf 3342667) (lf 1098968476817408036) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2080514063) (lf 7526956208386795044880) (lf 1044946171607187530) (lf 2080514063)) (node (lf 1089973376620331187) (lf 9371927874227233570870) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 51132995625029) (lf 1157540564901183538) (lf 51132995625029) (lf 51132995625029)) (node (lf 1684415537855774774) (lf 8560090972305744085012) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 5838675991) (lf 8043537106642709839900) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 9372081013107238862932) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357895706) (lf 666609712141336588) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243663423) (lf 945853783786012694) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 52231030431771) (lf 8043618172535514284062) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 1157540562485264398) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 6567707501054132387854) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 8560199061995336056858) (lf 3440925) (lf 3440925))) (node (node (lf 128105521160359) (lf 8855419034664868462636) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241755211) (lf 1157516374034399258) (lf 6241755211) (lf 6241755211)) (node (lf 69826572574767) (lf 1125977980356034574) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375457) (lf 1125991174495567910) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10035389090458612408334) (lf 9150666003643397701648) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 93091568025198314593337364) (lf 8855419042361449857082) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 141303619682372) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528440393817) (lf 9076707892761608142868) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50029859676187) (lf 9371765730346996776988) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751533025091634) (lf 9372063014101892137072) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675162) (lf 909804095509020684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 1098989367538040854) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 8855419026968287068190) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 725164212334313492) (lf 1548473) (lf 1548473)) (node (lf 1982692) (lf 1044913185855029262) (lf 1982692) (lf 1982692)) (node (lf 3195187) (lf 747687702660694052) (lf 3195187) (lf 3195187))) (node (node (lf 11879686309) (lf 9372026949020989390894) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 1157560354500165658) (lf 1695823) (lf 1695823)) (node (lf 140753663295664) (lf 1098956382189502478) (lf 140753663295664) (lf 140753663295664)) (node (lf 3178861) (lf 1125991174495911974) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p41455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1404e848b029e186447f8689025a20c42e685cb0e322714523873107fa012443b91c38452470620e8080a37f136c64351bd905e46ee4258848a373186c258850f0d12456e239915b105d46d68da839ca36f15ec88187eca36b1eac8868192a3671dac3b6c7dd0f511c563b68715073946c6303857ea35f1c7c3a751ad80a2465a8d5cba50cfa2e6a8d4c6a11805469e28b813ea34b025400151a3a27220ba8d0cc7f233f0e648cec57b0f42466e41d87eca333001c00151978ad60e441c28153011e05428cac31904b9464e86e8208a3230e141be8a490641463e309831d012a099284ec5850c12427255cc7090e0e2ae42e58af0a1370f7484d518d82aa257a8c5c0970005462613e819294bf457c09f4a398caa194447f8a390202297a8c3c37d0ac605d28c2c1130005460e2ad86e910aa1f7a8c0c33f030a02d408a814ea2f3061428f9178a2ff1e1c140517d8b0606aa8bdc6050afd45e629e85789653130c2424b27964e2ca41c951778ac615941c951758c160b32300c7090c0145ce5c28b83072545c604780ca8f2b1e541b9516f8bde17a28b6c45108a618442805159a2b20dca8b5c6030ce545a63078262a2cf182c33851658e3e1faa8b1c1b70591458638c8830a2bf156c3ae884b0fc145760c2852900a205428adc84b0f9d1f9e38e87e70ab545663c9885590ae21523a0c83d0e81455e7dc84d71f5d45564258786a2a7042c8a8c7c70ea7209c3a94c0b981a302c1c9514f86260b043098264a29b16a434c4c23984630941c9514b8c1615fa8a4c195067a0a720b7c18302dd2e265c38b890725451e29386d4a28b184c2bf51438f721f1a421c7570fba210a8a0c333227544fe42b878ea27b0c6c0fa46ed8df61bb289dc6fd0a2e0dcc09f87952273212c3ae51378f8e44d6413883ea267081402951318b0a15fa897c60f0afd44b60488002a2571f2c314871310411ffe41d87fea2531c2c3ff85d2a24f0a640d649ff8fde15ea3a1c80f0e8526ee38289bb13ed27e638487050e06280c4ff85cb13f144962b585630132025427f51238aea15ac0019121800a0ff288fc3ff13f91c5638a87aaa20b1c1438191048ee31c543b8511d80262d7a88dc5b9214544663028642a1bb003c0014a4f8c2215fa3dcc8270f712926382870314921ad435882fb0c0a182c3088613149e43746358c5f18a6118c84a87ed0fe61c2c38887a10f9210ec21c910b091a445e1e983d7072e44561d483a4a1bb0bec2da90dca2271e8441d877ca2230adc5da510b98b6135c5f1510982e6254a841c5cd1389293e0d7837d07160b2c6338cb7056609243c187130f96327465a87070e0615c42b5848118f6118c21c8a4f0ca22942524c7050e0613348418a49221615f4359831b2211443e23190e6a21b1c543b651098afa317c63391090b0216146318c090b6a071c38387050af61fb43f9870b0e221d943e481910876099c22c8646a213442462f510b9492420c266857f0c0a184c62f8c67221331ac6298463087643ae87587c8a20f0f5c1ce51058c260c6c35951038e161d940c9510188c643fe21d90fd873a43ee84487c2a1f3032487bc0b900051ce641d8738a1eb04b408450f3891a10f2878c24721c610ea877c7dd0f95432e865857aa1db1884873c57b0876432e3f9909f901e1f22524d0830ad6158c27e909f0c0a182c35790cb194232740d7837d071e2924205821d03e9292665182b3035e08fc1be838b05960e8c524867d077a3262524c7090e0e1c0c5338a610bba2922865c56b0ac613f426690cb196a06bc1be838f0b6a15ec3f9871103ea1f2410e843d091a436e20583a6a19715ac2b184fd21b606bc11f837d07160b2c26690cb0e221e9c0d7838f06fa439c0fa821d08160e8c1e883a907ae0e6463d50e7899a43ac865c7070e0a1e043e48245219610ea84fd0830ad6158c27e84cd0e0e1c1438186b305f6427c15382b30ce632dc65190e721d71c44874c7f32129439e38387050f021f24123843b04ce116432390dea13f427c85150e5887a0924871c7cb0fba1e0a84fd09f0b6a3272870c1c70321427e12487830e261f2c21e848d0b6a0e9c205909ea1bf32f42318c80a1ab00545e05083835e1c14381861109e61acc17d831b21a6435484190dd802a43645e850db8566430a841d0830b7a00545e450d98566428e2bd90a30491435663390d518b5435e1ff83a6a1ab16f426690910b7a0f241ed8c52a1a71c1c381838b06fa43461648672a19f0f84866c12d11ed432e30f862114c943260518ba2a18f15c42b5800f0915431609680aca1870ac45e850c18126000a85fc2b3049142f638890bb8fe615ea85cc193216f1df485ac83b0ec942ce85790b1a14615ea857c273048d1c8e41d8722a15b16e484950aba0f21ee2854c275214f15ec852c24721471fcc850c80f0f01427e0098b6aa13b1c1c382828d0c8927f684883ca93771c2438289fd1375426e1e49099a1160e623dec7dd0f79425e3f890958b6a15ea849c3c921231c3c3dc508f87b642361e4839d21171ed4844c83b0f41421e3838703094219c2842c08300e927f638487050b9e17444fe5083802a2ef24dec1c1036926ee4de85cb137542060fe83e1025a00fa83fc00500051c3e387907d8fe215ea83dc5cf0ba22bca83cc8270fe11dbe41e876ea0ef0e3c1c581b703d1) (ReplayFast.packedGroup 6 0x2b1c3848ac30606269c2c68b0d044e0b8c1c2838f0f02474c10480330e0a2b242b1839106fa000443d878f013a023c5f98bc502e625cc0ab91411236011405780288f1f1c1c3818ac70e122b0c18189a70b1a318c3c08c1707160e145cd829b0f1d21ee00087070e062b1c3848ac30606269c2c6878123a60e141c782090ad6158c1c8837d012202540a78bf3178a05cc537805486071e048e98385071e08243818707158e1c24561856307220df4002800306062a5c2c5887b17e6297c631809114a22f140b9802b14df25cc041815516c9297e43d87070e062b1c3848ac323a61e041c7838b06062a5c2c58b0d083212d41c28209000a000c019870515921be42b1839106fa08fc537829b0162027405c80b500562abc48d8bc502e6020c288833314be25cc0b18b6494df1e041c2838f23a6082401991090e0e1c0c563870915860c0c54b858b19562c3460b84b5000a000c3828ac90df22874326832d05be09c43448b9b105e02dc38b891b0eba469a43dc7810e0e1c0c56387091586474c1c7838b06062a5c2c58c17070a08240028003011e02545cd829b18c61e3e1388a1c86070e141c78781041200143818003006644243838ac70e0a2b243848ac30df215ac1c8838b06fa0094013887b00aa22dc0c08229083a020425c82e50e5a1cc439087190f1e1d2441880f30d0a0274327814f01f602548c2811505360b345378abd143a02f419482410d420c0a3c0c7030e0a2b243848ac313ae08143c051d58e0e1c142b8856b0c8a19343038482a38f0264001515590661d7a3c0c18b0e0e1c0c563870515921c24561856b07220e143c0858b0b1a2a5c4d3802510f6471c0c091d3032a287419691d502a6455448d51d78bde2e7a8aac2df004e22dc25c809f01e60a048aa8746a3ab1c1c3818ac705be1c14564832d0e122b0c2c689a70b162a5c04e82810f0e1c5c3a38027116e12e407951d38e061c24561870513ae2b228e3c7030e0e2b1c3848ac30f0216344d387051592187450e819513af17344eb50bd8b061c2438381d90b59429615980bc8f031c1c3c085830e12079c2d647818e0e1c0c563870515921c2456185cd13ae1e042c281a31956187450e47818e061c245618705159217043838ac7238e32ac30e86bd0c3632c485286110c26182c64c8c63195a42f43c087c9048a195421c50a58e0a1c0c35982fb063615ec8528c62a38f1c0c3848ac30e0a2b242e08707238e190c22c8c7723a346741ce51cf8fda15ea8e3c6190e061c14564818b0e0e2b1c30286071962471c3608a1d0c9a116416f8c990df215c42b5848318ee02741ce82810f421e1c38587170f8620bc21c84ab0d11471e3038c990e060a645cd862f155e119463b50ab8af642ac1e351c1873245fe8d9818ea2131c1c3818ac70e0a2b241c583850c32187430d8a1d155e0a9404e80c70182246c45b817d0a2e0ccc09f84b905ca420e0798a678eba212c3a348158e36205252bca6f0d422af2523c00d054928ee1c7838500060684506c005041127ae38487070b5a009c2d549958e121c1c6558c1f11ff079c2d948ab8e121c1c382870316062bfc4f585cb00922b1a43bc7070e0619ca3ccc8170f5d1936326857d0c8d1cbe006800282cb002400140bd8e121c143818a6914c6420c381870914c61c1453491c70e061c1c53380bd11560b940bf8995147612d43848a63083227140198051009223fc43b822923821cbc39887330e2e1c6438d875d0e921e643f2816501e127162ba856b07f91de638f8778817b2714381870914c61c1c53389951476162c25a870514d21be41c7838514ae4424528809d018202f450688ff065a0b7c3448a47105e082438b818b22fd44264e287030e0e299c3828a690c3a28340608a5094af1c0c3848a630e0a420c5344a4780661c0c3848a630e0e299c4ca8a3b0b1612d43828a6914ae172c43b8049148d29462b88391071603e24e2c70314a215ac2ba87030e0a29a43848a63132a28ec2e58a4707fa00cc3838a670b1615c41c8838b0b9a2714024804f00a221dc47f910905ca0b7c4558a0d000602c407c51cd8126472e0058002a393013c0014a578e0a1c0c53483330a2e1c24531841d045206043838a670df20e4452b51098e0a1c0c53483330a2e1c24531841d045206043838a670df20e4430d84b114af1a2441788310e2e1c643ae87310fc604f403e855b01f6057402e918712a52656381870914c61c1453491c70e061c24531870714ce295c2c68995004a21dc01388ab239647242ba856b22120ff28e2d19700054426381870914c610743838a67097205fc3828a690066020439787310e661c5c38c871b0eba1d243cc87e501e2059447f805121050596382870314d21be42b1839106fa145c199855b027a0dcc0b280fb2211295e381870714ce1c24531870514d215d42b8856b0b9a172c4e28a47239e47341fe80330092014443b88ff030208a428b833323821cbc38b875d027a04fc04e91c5090612ac52b84412245473e38187072396299a8e6c7030e0e299c52884b10e0a29a430d86f90d1220c438c87310e12298c2e58a470b9a27142ba856b23920ff48e0c033009221dc0c091c0a3970b8c1728995004e22aa8e4c227045226540128876a38f172c52351c581f61c0c3838a670e12298c3828a690df215d42b8856b0722)) (q (ReplayFast.packedGroup 6 0x144c04f8095029e24aa51cd15500f61c0c38488c11682001400191ed23e21c1c57f87050ae215ac1c8838f07160e141be864d23be19142c081e9090600a422280970882026486980830d62053c1908aeb05922d1451c8b72a3bf1c2438185710ac60e2c1be86030c0e0b4425291dea3e7038457551f18e121c0c2b1839107160e141be829b23df093404a80bd02e603644c551ed8e121c0c2b1839107160df4047809102e60b244c591eb81b202f28f4c48b054a2af656d8abd145d2d0603d87030e124554460856307220e2c1be805d02ee262c06c8155017a0b2483f87090e0615ac1c88385049a024404a8a2f029e2e0404f892a80f72ec403d8013168101ee38187070e122bfc8aa88c105ca12e40bf8033071e0e2c02e8005010603c4440802900561d241de871903d21cc4102807b0446279a8f3c099053d47960bf80f3010247863a488330e6105860bf8831106e1c6438e87310f2e1d3403e837302c203ba8efcaeb01c202f28d3c5750ad60fcc09c515f8e0a1c0c3848b010e0e2bfc30d861d15b60304517478d90ae1e328aac0050066000c1c8838b0ae203e404e87050e061c24580870715fe1be42b5856306fa023c04980b3016202bc0b98adb145e1934495898b0a1e186c1968b0f11562fec3b080ff0e3a2bd442884ff0d361b1a861c17d01fe14cc5add15f0279297e172868501e620dc4fcc7e90e99246e047800291570ccc09f477b8126114a3a2c2df0d11144e6358c4907160df45e682c914bd0d5638d8732841f215c3b1413992361c14383864d051e0a640038619013a0c0c381856307220e3c1c2837d0d0607dc0018209011e4324058803300aa05cc4558b5b02f60d542e5820f118624b456f84b305ca03cc28a874922aa04e21aac7090e0a1c0c5808adb1256230428984b106660b9410fc0f314ce04fa107c17b06061a0c38287030df2172c461892d15be12cc17280f301fa1d143a68a8f0e421c748c881eb0ef620dc4fc8689043e0d542f7820e96b71c243828703131e172c4c54ac78efe209641e8824923746e448d847d08b2001c18187070e0a1c0c1c783850d0607dc56391a70006082404790c9017202cc02a8645010622ac2c091df0ce219cc24682a7218606ec01781eb073e1acc1e891e116b616e41ed8c8317ce0bf48514b5b86fa158c1c881730e121c0c5ad8c89191a2fac5de81550bde262a8f0cc5307b6316a861c2a706061a0c0fb85750ac60e2c1be81c1004a458c1d190c303ea103c17d83d3099a478421b90e50f8630248f1c70b0eca063a8f0c37d0ac60e440b987090e0632645e08bef16be162c0aa898aa3bf15c42b1838b06fa0b3425281bd004a0e92563c303123646e4341847d000e15d42b88563071e0e1430186050c5e477c001820921922b1c02a84a50782020c8d951df83ae2ad28eec7070e0a1c0c30186710ce6191424682a704ce476e21c91d9a1c609128e9c2b5017946e6003912c9237001c896847d0606450405e91b90c0615c42b1891aa373450405e847d060615c42b188771237129448d51b3881e0e9a8d3c7070e0a0a648bfc5850c8945061c5837d059144261c7838500aa082248dc7130e121c1c381891a8f03314c3c08c80958f15ac2b180070006023c27f83d3158e316a861c7090e0a1c0c54f85cb15391e0615a8bb88d071c2438287030d061e045804ac78ad6158c1c5837d0006023c27f82cd07a602f464882b517792ad62c281aa92e732041ed8c9092371e3c2e58aff0f531954575478f8e0e1c143818b030caa2bba3c0c5cf13d91a0e38487030d051c4e63690c318951a0e2e585d113cd0c0e3c780030f0202743d487130c3221ec01983030b121c1c3818ac70e0a2b2437c85710ac60e441be808f012605cc4b9817b2192246c28b8333027e1d7438b882f0d121a0c255864f094a2ad2864c7070e0a02dc05a864c8f031e3c382800306061c4c2c087070ae215ac3c0860901322abe24186428f030c0c38985810f0228761c2838b0536475245bc38b06fa0b323d4c7810e061e3c3838ac707160e1417282df05b622dc50e80bd000602c4126829a8e271e3c389912d0f521e04381870515921c1c56385710ad60e2c1c282a514a2121450e88b7155e2af630e90c88f531c4c3c791c68e271c243818ac30e0a2b242e683030b121e043838ac70df20e2c1c2829d143a187416f8c1f18d609c488481c10e2610cc8dc8c7f22fe0e72389c7070e062b1c3828ac90f020e2c1c2829d143a187460f8c6b04e22e8c58782df065a21ec01983030b121be42b8856b0ac632843898ab509561a2441787170eba21242408aaf0a1e10d409f86c7157a246c34d814109fd1c4e24687070e062b1c3828ac90f020e2c1c2829d143a1874650910903822c3c60f82df065a1c2456185cd0606162437c85710ad631fc2408aaf031e12c428787650ed61a243858713105e20c43e187a90e2e1c6421e839910921f8c20c86c709a2156a884c7030f020e2c1c2829d143a1c1c56387051592187438483030b660ea45618c7f07321e8438587ed0b8215ea54bc39d14df46cc0c84a5f856202f24ebc21703751e3e3c087030e0a2b243848ac3071e0e14002878e8e3f1c7c39b49a78c3a027c5d1487b871e1e04381870515921c2456183850f1f08244eb43038f020e3c1c291d30412001400187070e06) (q (ReplayFast.packedGroup 6 0x212425284118e2e193c417868487cb1c14381870916020ccc28b817d00f61c1c57f86f90c3612c43638849109a214438b87190e3a1d1c3f087d10ec2156c23a88ab07ca21ec1e68acf082610444408a9d004a008c4da88c105c603ca05fc7030e120df42b18167072205cc4c580fd151205f43828b010e0e2bfc37c85710716002405f8adb0c3612c400380f9118203640508a5f23d202f4327864d04960b3205fc7030e120df42b1839102e6262c03d85750ae215ac38680bf1182036c575843f0f931204388c3fd02711c36381870906fa158c1c88173131615c42b5838b01f2230406d8aeb087e120a0e6c7090e0615c41c8838b04aa024405e80f901b223020b3c1cd0e061c2403d8385071e059c10489e703fa2eb20b3c07b0aea15ac1fe81670e2e1f3c00487090e061c14580870715fe15c42b5838b070a1c3430c861d145e1c4404e8485238e0a7a388c7030e121c14580870715fe1c3430e8a2f02ce1c5c3e7800921ee2df2386c1670e2e1f3c424875d0e0a1c0c3848b010666145c37c86c70e1a1a6c38287030e122c04199851702fa01ec1c2837d027a2cd407d909d064228e4592470d8e0a1c0c3848b0106060ccc0b387171092145c37c86c70b6e116400483e1000615ec3f787f30e1a1c4440587c9177a0f441e983ff099a11142f2843b19391f3e18187050e061c24580870715fe2b6c30d84b116821f3c3ae851702fa22ac1f6847496831c2438180a11681468e1fc91558d060c0a5a0c8c107220e2c04e857101f12af630e82df0501059e381870902fa1c1c57f874702ce230425c82e501e1059e381870902ce28bc2b88391071603e43c3c0b12331059e38187070e122bfc3a38167118215c41c8838b01f21c14381870916021c1c57f861d04ce2f34003864d04ff02cc00141cd80f62c6a0b3c2df02fa12e404f80ee80f71c14381870916021c1c57f803322aa23040bf84b905ca0734517807b23e601ec00287030e12468c4c59155118205fc2b58391070a1e1c0a780fb230a09fc0018a89108e04541a6872115ea1d8c29981668f0f01ec38287030e122c043838aff039a28bc30e8005000643245e6427f8e0a1c0c3848b010e0e2bfc0e68a2f0c3a0cb400286f9230a000c544811515ea142c35086c680f71c14381870916021c1c57f81cd145e187400291a31316455446082e5097200cc37c838b06fa036405e807b059a193c342882f0e2e1d743c3892b04fe0504001809715791e1e0bf8517013e22aa13fc7030e0e1c2457f915511820b9425c86f90e0a2c040e68a2f0c3a468c4c580d9017a0e2c1be807b059a193c342882f0e2e21243c3832d000a15ac1c88385029e027413f8003219202dc5fd8adb0a1e1b1c34d82fd168101ee384870322aa23048d1898b01b62bac002807b0ae2158c90091c709491ea607f91a8839b1c0c38491ff000a455446081cd00f648048f5909d0006026412691f10f5202f28f5c1cd000a1c0c38491a3131645544609205000609348f58bcca40b07348ff80050e061c243828b010e0e2bfc2b8856b0c362b6c8e38484a4072fcc33e8bfea35746ac5d152018e0e1c0c162860f0ce547fe0e691fd800a44b23bac74b0e37205c3ba4299800a47f20e6c299000a01ec1c58385037a073430c871b053616148fec2050351087e0bf821e8e371c0c383870915fe455446084b902fe1be41c5837d013a48020e6c7030e120a644da807b035e1c1c57f915511820b9425c817f07160e1414f829d013a062c079874b040a1c6c4f387750442073214cc38b053201ec1c281d705390a668fe809d0382099c38187092346262c3838aff22aa230425c817f0df20e2c1be8619053204e41eb91ff01b202f4900c2cd0c9e297a8ffc7030e0e1c2457f82e5097205fc3828b010df203bc5da8bad17721d1c3a68a970e2e1c740c8850f0f9e20dc3b284730d0a1c2c219864f0efa1ea412251fd80f60e2c1c281d7053545ae383870322d51ea638187070e122bfc2b8856317a212943d451fb8c0e190a8fcc8330e9147a638287030e122c043838aff0ae215ac1c5838523d1468e8d1907f23db158c1c8837d012a05ca8d1c38b06fa47b48d182cca3ef307c5d1827118d5468e8d1907e957b1c1c38285710ad62af4241864ca3471c0c384837d0ac60e440b991f501f6193c3838aff22aa230417284b902fe00cc3828b010df2434c04b892b157a145c1998619027a468c34251f58016246a8f6c7030e124554460870723da19cc301860d157a002c001808f23bd2af638287030e122c043838aff0ae215ac1c58385053e121455e51ed817a47b483f51f39256145c04f88ab14ce03ba8f7c79706e547b638187070e122bfc2b8856307220df48f6865515d6129404b8172a3db1c0c3849155118215c42b191df012e2f4425291f2a3bf158c1c8837d02e5434e2b58391070a04340a74b4186422a2251cc2fd151101ee00287030e124554460856307220e2c1c2837d00f6000c8f68a3916822d148f7829e968b1c2438387050e0615c42b1838b06fa161484e91df0592190c05e80e115d6110443b84a4968347b438487070e0a1c0c5178b410b0a477c3224b418e0a1c0c3848b010e0e2bfc30e856b07220e145a04a398e061c248aa88c100f6001400191ed0e0a2c043838aff0ad60e441c291f1145e187451c8b419746) (ReplayFast.packedGroup 6 0x4504246875d026e2fbc5e080ff02aa2bec38b8b5e8ebb1c14381837d0ac60e440b9807b0b9a263c2b58be3176a03fc0aa8afb169e1c5e27e83cd0d03085c03b41378c9e0cbc0be86190df21fb409b875d0e2e20bc3a385890b021a0425891dc8fdb03fc07e90e48fa3271409c478f853619320e6c1cd0eb51c3638287030f1e1c3457747cf8c06477422c864288e7023c86e41cd88e60e3c1c281cd0f93023c8c947a98fd21d823c4c1a123a9073623981cd213a1c844e283030012000c04b87890f43180c2bf478980f61c1438185710ac60e441c5837d094a03e416685cb017a1e3c57788c30e1b03845e846838c1215fa239c38506fa11cc38683210c121a0c3adc9c522a91c364e286050d064552239c56b070a0e440a887050e061c4438691df07ce300c239892d124e1a8448743e787ce249c487810311b911ce388870d08e607d40f9807b0e0615d42b58391071e0e141be83f9041214bc8c3821d217a1d1c1f3c3e712ce03fc542474797ee17bc5f944738ad60e141c8815100f61c14381830307a61d6c2e5874708e51d6e03d87050e06172c496474795f604045474721871e0e1438cc58504111c4638287030c0a1aca386c56b0ac613fc303868303e51c2e5988bf3025a2e6a341d131039914be20583d4892f1c1438189ed1272278c3d489c888270e2c07c802a882301ec3838703151a16344cd43e7820203f44c243e58bde01ea0e6c38f070a082205fcc3d195a0acc631407b870a01ec2b583910e061c2405f892b02a6001c8e241678e0e1c1406180c50c9902fe05f807b0aea15ac24b852f02fa1c1438187091602145c19981cd15b60f941f3813d082223043838aff09720b94209809f145e059c03d857507220e3c1c28037007222044f3808d041200240ca800313ae2d12297c7050e061c2458085170666073456d83e5082223043838aff09720b94209809d0ae215ac245449787f221ea1f3c3e70e061c243828b010a2e0ccc0e68adb07ca1044460870715fe12e41728413013a15c42b58619091511d618c84f70d690f9e3b0871d10a21d7438b882f0fc21c0c38481cd15b6104446087051602145c19983e50e0e2bfc25c82e50826027c51780bf00f61be42ba856b071e0e2c1c2837d0d121a1436385b70af60fe43f683030e161a0c3d08209032a26d42c8839b164e01ec05f87090e06073456d83e50ad615d41fc830308e60e141c7868304120024327870715fe104446084b902ce1c14580851702fa1be42b8856307ce000c2ad8097092e1294575447397d60f8458f441187ca02fc38287030e122c04199851702fa01ec3838aff0aea15c42b58391071e0e2c1c280f901820274517813b0ebe1c643c48abd031608248d143e5817e01ec38487030aea15c42b5856307220e2c1be80fb02e6262c07f8af507ca230407c915f234e2cd463f8c8f07ea0f7418141cd817e1c14381870916020ccc28b870715fe1be42b8856b0ac60e441c5837d0c3612c420880fb02e6262c07f8af50a0213f434d84330d8e213438c87d108e6027405081cc88231c0c383870915fe12c43828b010c3602fc199851702fa01ec2ba85710ad60e441c58411118203e404e813b0ebe1c643e8847507ea0c0c09c83ed166902fe38287030e122c0419985170e0e2bfc2b88391071602fc07d852f15b6104446080f90c5f023c8cc4411896205f417280a1082114be05f87090e0614bc57a84f500f615d42b8856b0f92120a297c7030e12158c1c8837d0c5e14bc2998acf1316102c0bb462f899a02fc09587050e061c24580862f1512049c35080950e2118be26680bf063202fc07d812b00f6158c1c8838f070a0df41ea862f0e1a023c091817700de464c0f8470d8e121c0c2b88391071603e438688c08c5f1c24381857107220e2c1c2809d01f2230404f80a1145e2b6c14d829f0b0a18bc2bf4711817e03ec1e087050e061c2458083330a2e05f43838aff0df20e2c1c284df0fb21c843ad884702761b1c04e86190c3a0a7c51741cd81f2230205fc1670e121c14381856307220e2c1be8173131602fc57a80ff039a230406c80bd0e1a027c517871118061ad4358824b22e91c4638287030e122c041c2837d0d361a84544824b06411c3638187070e122bfc17284b90e0a2c041998517082705f4208d08302750736381870906fa158c1c88173131603fc03d85750ae215ac1c58410817f1c0c384807b0aea15c42b58391071602fc0e688c1082303e48af871117f5073605f87030e120df42b18167072205cc4c5870516021c1c57f85710ad6036c06c8aeb017a07342088adb087e13fc252866d0d65104617284b90666145c0be87070e0a1be41c5837d08b2186c0508bfb02762e04326828f0eba104416641cd82ce1c0c384837d0ac60e440b9898b01b2036c3838aff097202fc266870516020ccc28b817d05f60f9456d861b01422fec09d8b810c9a0a3c3af8be30e3243943e88472817f073405f800287cb1c0c384837d0ac6059c1c8817313161c14580870715fe1be42b8856b09720b9406d8aeb087e129427f864f0d360f9430c848087cb0ccc28b86c7237a1a120e6c7030e120df42b18167072205cc4c580fd151205643828b010666145c3838aff0df215c41c281cd06421a6c279809b013a0f9456d80b9016628bc460861d05be12e406d86c715d6)))) (q (q (ReplayFast.packedGroup 6 0x158c1be80c1017605dc5e28adf125a263c0b185110ab509fe03d87050e061c1c5818a9f0b1601e400e8733000e0274586801b1956106425a83b30f5e205c3a582df0c3e03cc56f827f11851cce00d8cab182e1c14381838b070a1d7203cc07b0e0a1c0c54f84190e0e2c0c25a858b07661ec43f48837003a006c37c838b070a01e4152875b0e8a28ca03cc7070e1216ac2be83a50b6601e40b0c093233101e62b8856307160df42528877000e078489682c8809312042318ade803b007404e818b0e0a1c0c3838b0300f601e41138049004a008c4dc88c30b1a0b8c386817f09721dd4079404980f20124113801d001e027438287030e0e2c0c03d888502c216344dc802711860b9425c91e500661c1438185750ad647141fe892d006e2b22386c2e303a1058603c83bd16ca007438287030722158c1be8177178a263c0aa847317e501e60c5801b0e0a1c0c3838b0300f62a7c2c5899500f21c143818a9f003a003c386807b0e0a1c0c3838b030b16006c2b8856b18ee12040b08ade8e1b0074209c00f2181058603d87050e061c1c581858b08c6430464c40798e121c1c47f401d8316006c38287030e0e2c0c03d8709003a221403c8a9f0b16265447f816080f3006c38287030e0e2c0c03d83bd004a05844dc858d1955007600d87050e061c1c581807b072215c42b58385003a054c4968079077a122c0b08adf19562e8c59a80a50b1a00d451989b9032a27b203cc391001201e42b88412803b01ec20e822903021c143818707160600cc04087370e661e7c40b87eb0f661d2c00e8a9f0b1612d41d9401d80361c143818707160601ec37c83910ae215ac2b1837d077a122c56f84b10e1a05845b78cab18fe163423689b90ab6009c46182e5003a03c20b0c7050e061c1c581801b0ae215ac2458adf0e1a0e2c1c2846702c2187c63a8c77146619f414f8c810c2a421a386cba3172246ac2318b970aab183484345538f3e1eca20bc3910ac60df40bb421f80361c14381870716060e2c1c291ab17460a945c29201146609cc5c6404980361c143818707160601ec1c885750ae215ac1c785550aa6107420b88851592023401280230092011c01989b9118627b449682e3065e087c050870c8ebb2e6c152827d1465089e03d87050e06089c11489b9004a22120b0c01b0e0a1c0c2b8856b08de05823adc01b0e0a1c0c3838b030ae215ac1c58385054a122c519861f15bd1cd6164860f0ce11c3604e816189162b7a09bc7e90e6902e6114841d00f900760bb8163131d006e09b858902c202e430c87050e061c1c58187090df20e442b5838500361c343ae8153125a1d8446182e509721a2441888330e6200740be807b0e0a1c0c1c78385110a00a4114841d03ce1d6a3b0c13702c227aa3aec13702c21c14381875d13d6230a3aec033026e162430c87050e061c1c581807b0df205fc17284b90d1220c441987310eba470c442475d8e0e04dc38681610e12007601285ac803704dc2c481610172186438287030e0e2c0c03d87090df20e442b58385000200148ea8153125a05f400e8a9f0b66106425a801b002e230c44282e504521a2441888330e62020401a8a3b13d900763828703070a02e42b58391000a054c496817d001204dc2c486190e0e2c0c03d86f9071e007400c88c3110a0b9425c8229083a1a2441888330e621d6e0408035041227b2386c707026e058438485aa826f0e1405c856b072204dc0a9814f02c21c1438187070ae20014001809721a602544c787170c062aba09bc7030e0a1c34519892d01721c1c581807b0ae215ac3ad82e5097204dc2c5858d153e26e400f8025039a22140198229083a47940508adf0906000c1c583850132014c222c195053504de38287030eb624b405c83910ac60df45cd813701422b7c0e680050006025c222817317e62bec07f898e8eb71c1438180b90e430e442b8838b0e4104de38287030ae215ac241813715bd1c8607c88c28e1b058405c826723a9058605c87050e061c1c1c8857107160df42be870d0e4200143ad80030132110407c867111860b340b0475b8e4200143ae47218e421d6a3aec70d070a02e41c585850e0a1c1c32691c705351c362c0858501721c143818707160601ec2b8856b07160e142418adf0c9a0a6c09b858b0b1a2a7c4dc8027004a230c442801f045201ec20e87050e061c1c58182e5096202e41c8856b070a073401991e5014224b48d2814e826f2e6c63b8465193102e605c81368c8f29a433b870c82c31c3453440b981721f4209cc08f064102e609c809d0c321c143818707160601ec1c8856306fa00cc005804900a222144968229083a47d40018093012205cc4c787170c0602e456f8647096202c446182e523c902e604880930e2e193c03d841d0452027438287030e0e2c0c37c80b9016628cc46182df065612e40b086848e3b180c24bc5810afd04fe2c29126826f18640e691f50016027401987050e061be42b5856307220e141be80032192024c0488173026e27b4473833302fa145c09f87610e3a2144363869b064213fc24b413786fa158c1c8817300f61c1438185cd125a263c38b8603026d1c5e38287030e0e2c0c2b8856307160df425282cd15de02f432a80e717a104de382870306fa158c1c8817300f617344c78707160604e404e81cd006615ac3398671054e) (q (ReplayFast.packedGroup 6 0x1c1420c472183121c8210fc189043d04fe007813e8173060405c5083801a44ca83cc705228d2f9e1779148829f06140a7408d831202320a6c1850299052e0c2814a82a306140a84177830605da0b9c18302e517fe38485fe8bfb1c242fe45fb8e1217ea07cc18701f11b5638286d48d331c1c34c46f78e061bda34bc7070d2d1a5638386948d271c1c3494171830605c20bac18302e91bd638186f48de71c0c37946f18e061bc2377c7030ddd1b4e38286d28da31c1436846cf8e0a1b3a00ec18700392e6e28f9180970b0d0c8ae483f8752164a3cbc1cf06e61e5c3b9c8330ee51e761b9855b22ca1e723c9c79306e51e7e1b9879f0f391fc600a8ebc8f97020c02b47b18af6428c3fa87f10fba209c3e5883f0f6210f25c0c08300e12d1626a83cb1683450c21e480d8af641e44064b3197ae00445bc4b258e0a32ec60d8c7b196a2e7c35e846f04fa289257fc3db21592be62de83c6901716ec4054a999532310257ac6d919292bbe8518c5e95d712344264ae583c206ea3b2c765031d2b8e17e8adf8b6e428a56dc31903e920c638387030ce60a9c4184ad38b7a27f21f2c6d907c92b3e00b8002959347241044abd842e06fa54fc31909fd2a265448a48906315ec3fa90a30fba1d8c4184163863e1c143818162953b1af465540bf80f617bc05f4a9998ce0acc65b4a8d8c422bb2544c7050e060c7c52d86b48e571e44395497580222f42440c881189d21f64ba806310f92a161c88575071e00140464a7d8cfa197253dc4f507a929a62ba856b14bf08141fe4a5d8e0a1c0c27986b09053203c4144841901e210252dc4f91491294e30e91f6947332dc63382b5179128de27c86b0933b1c1c4ce49ad8b1a32c24cec8c1135a162c4ce4a338b6a42a2517c271236d280e02082088ecb15ec8cd876493db27b48df8bee93db136426a8bea93631c1c381807b15f216344d849eb8ad6158c28089e7812e13ea3bac7750ec61c1405e87750d3e29724f1c37d07160b2c1c28cbb188232dc6338c8d0566278c64e809706422fdc17e877493c702f4383870509aa297452d869f0ca243924e4c7090e0a01ec579869f14fd26e61ed8c76936b16ec35e90950d5244d43f847ed8e0a1c0c3f6876314fa1a7453d49ab904e20324cdc5bb0db2243a4cac6d90d55262e2e583028ebb324436c91548e9b15ac2b185010e121c14646874d0eba1cda3f7c7ef212924ae1d481c10b65249e26d89fc923716fc26d83ca8fdb1c1438187ed14ed243e355870f8e1e20fa47fc2fb2145239e3f987c491bb136442648c38b6a1f42460c7090e0e2a645788591135522ae6208c6705622f22440cc6f05622f5a417c7090e0e2b9c3298a528e2720bc5d88713056a30a23d7c7090e0e1c143d7487b8d5644dc21e47f78fee32b243bc65321452136865843c90931f74418c7cb087920be38982b32221205e15890a290171b642f547f799522f1463186d923a51fce41e880a817f0e2c1be82cb017e02f23f6cae30d3e2b923e8c7f70af51ec632b86aa8f5f2bf44d9859115351dd638280bd146a1a7451b47638d461a8400d476187b62f9a3aec3e116651d6e4e3869f13c11d3e1f08b388bc7178c2f0807a8e9b2fdc26d8cba8e93136c3a2c5bf21251cde55d8ab70b9a2742399c17d01420b84079455381e60ecc2a9874e8c5718ac31d857e8e5b03141a180d48e4308d404647178b7a17a41e386478f7a204229fc53f0ded17e62f3858d0cb5144e09484570a8e05da20cc3470da509fe214851b0af1089e38085f8843f10bc04641538e0a0bcc31a869481ab06140a940cf8c1e030604c84568167035400080ce803b0bac00e40798b4616940164027801e45f2010c607012611f422a401d898203e200dc7030e0a009c4618a510e061c1401388c3003a006c3838b030722158c1be80070f0e000c51980b30122023c56f81730c3e144c10b81bb004201c2013c01d00ba1c143818707160601ec37c83910ac60df40bf82e50972009c079874d0e921fa441988370e6201e40038003012602440478173131e1c5c32786870b16163454f89b9044e0094442841d00fd01e600d80791746000c004875a804f006c3828703072215c42b58385013a122c0608153004d0306002801d00ba1c14381807b072215ac1c280830006221406081810452107403f892d0e5a053c8c290d3022a215c07d8a8f131e2bec3b1834d0a6605a20b1c60b0d65030600d87050e0615c42b5848b15be01e4050872080f31c14381801b0ae215ac2458adf0e0e2c0c1c5838517462e4430f84631466479c5cb4049842e07d2013cadf014224b200ec01b004e2dbc00e875b000e012400d802716de0074860875a8093009c5a9801b16de1c1438185710ad601245af402780f20ef403c801d00361c143818707160601ec2b8856b071e0e2c1c280c1054a1ccc519858d137207a4013821f0916230c0518ade818301e400e87050e061c1c581807b0722158c1be80c10b1a26e40128027110a230c0bb898f00c601945018ad320ee0e7c32340c18e0a1c0c1c8856306fa001c0bb8bc5131e055448d8bf280f3007438287030e0e2c0c03d8a9f0832162c25a83b30f5e205c3a58079161a1ccc04e80c111860b9407940c18e061c1413f8a33003a01ec3838b03153e162c03c8733161a106425a83b30f5a20cc3f186f90722) (ReplayFast.packedGroup 6 0x16344cc49af8e0a272457b858d135e1a7c4cb4af78e0e1c1457b869f1501480e9018bfaa63b2034405531b8ae2158c04c84a4a63316fc85553178c420e5a98ac1f7236d4c4e33e865894bb184452e53118eda4ada967d0bb0af642843b6839d08c6304c9678c5ea61f16ec2bd530d88c64742985c3a7088e0f52984c40b2601476621c827323b14c1e0e0930583ee063a981c3a9233d4c065b5801117914bfe59986d9166d4bf60088bd6a5f70f5c1cc52f987ae467a42bc857256d4bde24692f588c6479a979d0e518a54bc62b8856b087e1202977c1c1038e06ec61a52e9a1de1db497452eda4aa0e6a975c463086d4ba6231839b25cf495421b52e58b7a4b8e1ee90aaa5c3047c00152dfa3761f0296ec45925b746741cd52d9a5a2197a5decbbd002a30c286ad0d518694b5e26a843ca5ab135442652d38cb64b4641490baa16342c412252cf84e6090a530c67d14c142963018609259e429464052cf8c0a180c64186d919014296616838b06fa0b2c8528c52a59b0c7c0fa52cb98d62f341588c48a59332642318caaa58f4b14650846517454b16231846f172d4b0e33692b4a583307c635915f17454afe1de85aaa57b328c36c8ca4a36701c425291b2a5772e9c36c8ba4a57332c436c8caca56f176c2bd52b58ae2158c1c5837d059a185425252b393fe1fac2cc52b18d3a27f2869c1c7038206ec62040af800a020c0158055000601c405790d2a55f02bc07c52ad821a05ca388ccab0e2232c24e7c70915621c1455985cd139d4aae1768696a5530aec953c1df03794a9611885fea547130c25d83a0a54317bc91a85d696a72d445a98578a53f194c2ca529d8c2213dc04b8454a53719f42ca5299802a3c128c3c20b230d4a5e1b182cca52b1ee41e35293978a2f0c1c952918e521efa947c0911c994a3636391bb0f294a2e24a8438a4870f6c921528988b2133422a5287854e06f292cc58303ce0ef492c81a9074608dc9155285802a3f328f9c1f723e54a0e0088ecaa5030ad4124527f867a08ac1c9527d9fde00547835247874612f42524bef891a1962597c6b90d6614749234b2d965e2cb41c94bed97de2fb41c9527b8cfa166293cc2b3036949de2318628a4eb0acc12246258cfa1892939c3e107b634c2938c4631ca549be1f083db1a4149b611b85fe82d705ac168526b8d8a142c3ce515983b206ea375d1590dd549a63dc83c8a4cf0a34130526589ae41f42bd87b921de4602931d0d7101d0a4e1498ab4a4c3422484e525f88b2133421d525d9ca6023c7a1525b88de427292cc58303ce0ef42d75257887249561d4848d0749494e1e385cf0bd1494604c8264a49f45341e5524d9d7200446d044ed8c221154229849b09d914fe35b86b306ce14fa925c6b90d620cec36a5249800a00ba923c3410da94916176869485a7026413142cf85a60ddc16752438792133422a84590739490615a90a2a47f005475c523d87b648c291dc09308f6115291cc09f01e513b627184ed0af148de35b86d506ea1bda91ac7ff239d48ce3088456a46315ec917c76d241e45961ff9164a45b42241cc522b884a17fa914c2670c99489e1e59225a28610ea911c5ef0b2d48862338438a43f181424b521d84e24284123517589ae45d290dc2b52415486639487aaa1330e9c1d283ff0752426290bc0131b5148561de83a2a427215c4155211877a0e92907c3db215548362d785ab05ee12fc34a508ba1160f1a905c2730489482636b86b2a40f0bec1538264a40b020c01651ff87b60f1c1ff83a30752209a8f9c1c1035147c615381c1037947ae0eb81a6a3d319f431351e790ae15ea8efc1d70379477635d85d8a3b7075c0dd51d385d20b328e4c1d7035147161ed91c389ae424a8dfc3ff215546f613a8244a3570a5c0d651a983a606ea8d3d089072d468e1338648a33700446d5519387b611941ce5187854e06fa8c0c80f0796435e24690d6a2fb135c1d183a507fe12348bac3cb2286203a8b2c3a307520e628b1c3450da9457e13890b8a2bb119c13a91daa2ab0ea48a6c3ff0745452630286c90d6d451e232883ca28309cc85cd0b90489426684c83c6a2771e943fa85d8a267070410581baa24f099c0fb81aca22319f487bc9ff104a1972861c7e710b543061d483a2a13b0f6c1ce50958c260c74843c09504c5215e87784389097450c1e4483da1fa10e241dc605226120ce1f083c6905f00446dc482787b60e6240fc4d7079520761338192901f135c21e4513812e144a2a9c4b70aa5200e28690c28ff705f489d473389661cca3f4c82f00f51e262c287888fbb0ba48b147d58e0e4532344c6ff0d111a1e37f8686827b05f409e413b82fa04ea374c6fb0dd11bae37d86ea8dcf1bec37346858dfe1a12040c181010101f60c0807c81e705fc07940ef82fe03ba078c17f01e11b1e37e86c68f231fa43ea47858f221e123acc7910eb11cfe3c8873e8e531e44394441f8fba107a3abc7dd0ead1cf63ee873c8e4f1f7439347ad90661eb23edc84b0fb51f6642b87d88ff3203c40f4755901e1d5239dc80f0e751fd641388028e4b209c39247eb907a1fea3f2c83b10391f8e41d87f88af71fd42bd455b8fd6156a3f0c7e50ab51f7e3f1855a8f831f842ad479b8fbe156a20fc7c1083d0dce3cd837282d305ec0b4407f830201fa396c04b0e5914fe381853e8833))) (q (ReplayFast.packedGroup 6 0x1a0426685b50722259c6528cc32176427c21e849517ad1a0626685b5072215f438387030ce21234340884d194925d61d4919f19051a0638387030afa19cc338848d099a0e4438286b312ce0bec882856306fa05cc153838b059225d43408a3721ca00445af4a3780222d3a340c40b0d0125d65e090e51769259e2be87050e0628da43dc6d910f524e624a884c872343dc5ad8a5d0aaa102c5b292fd16b6102c1c88a5d21ee15545b2856306fa05dc38189750db201ec00d85cb0b9a1af45b98303179a2fec1e68155130a24e43b18a6912cd25d65ad840b14ba43dc2aa897516c90e461c8851296e7155487b858114ba2d6c2058b650db201ec2f7801117892d965bc8b730db201ec00d85ef0d7a2d942c08b6e8a2713d41e943918aea15ac2be8b5b079a025c1fe83910ac60df40bb8513024601348c250f7a6122d6a5f7d08907392fae34e896694d30e3c1c2837d064229a404c8ac896b729741c2837d14f62d6c19083d10132448a5adc3a716b600241ea844900052d6e1d3838f070a0f540f983d108922b22584c3fd07a52b8601485a1005529e62dc90aa94eb32dc2aa8c9c94b31db41cd431d8e121c1454885cd152905a630987050e0615ac2b1831c81770ea405d8169086e32542dc91be93d331ac9748c528ec3082c93c416982d21d8410783a907460ffc4ced20f18f505a63b0820f149e05a41d4914d0e121c1c2f7856b0ac641f44ff89ab0fd645bc2ca820b03824b340dd8a4909fa2f7c61a84d715e11d861078169075232342f7914d074a12342bf860b20fa27fc64889ab0fd620948b785950cba082c0e081b1037630c2223c2b521ed05a6107876102d213342c5807b088e02ec10783a9192a0e8c1ff84372155111e38287030afe1ad488286050c160bec18f84471492312a3b0c3a907461d844ccc1bf123f15d42b18217081d1d861d483a5258615fa36dc2732161111e33e8653214631aa222c00903ae00ba221c00923910b6e8fa848282d3083c0b480bb05b610de64a83db19050b6e21b83db0afe181430582db18fd10de2bf86050c16323c16dc67d12e5083e2dc85b5191905a684985750ad60fcc05d8c950b160ea438487070e0a2adc85d909f18e60e942468169190e18442aa843f0c86266464841698e0e1c1421b92eb08b2446464740bb8e121c1c38285750ad6158c34d89e900f616dc0b4869d0d7a02ec10783f3156e13ec16d909323f6323a16dc7090aea15ac1f991cf2112158c55b84fb00f61c1c381845908864c843388ab10ca20e74640420f8e121c1c2ba856b07e62afa05dc1690d7a27a403d869d0d361c2438380bb15e215ac2b184fb0afe1c2438384430c0e083c56b40bb82d21af44f4807b0d3a1a6c2b58563070a0df405d80fb0a022724190857f0c1e18244b986d9196902ee4f481690d7a16dc03d87070e0a02ec29b86db12e611141ed82db17de323a222c07b256231ca16dc9e902d2174403d80bb0db625cc19786bd0b6e1c1c38285710ad60f6c64791b70aaa180c607864308e6120a05dc169065e111425a84150d7e1be43e080bb22720b6a222cb0907b62c2a197c76117d50b6e2b5869b0ac60ea44f4807b02d21a7435f86c105b613ec35e87070e0a0cbc1ed8c8f0c0e190c99083a4865f15ac2b184fb00f61c2438387050e0631cc63f83e10c0e190c09e93210ce2247c328897285b71c24490813d07da0f8463940bb82d21afc25a86f9082a1f9c2c885d10d7a27a403d869d0d360ea438485710ad6158c05d82db09f625cc32884a515c10b6e0b485d113d201ec34e87090ad6025c16d811713be25cc329865114b22b8495a84550e5a000a16dc1690d7a27a403d869d0d3e1a6c38487070e0a27244b9865114f2111c990864314ea083e1ca8c7e817720dc34d856b0ac6193c34282e505b60b7c05d855509f502ee384838b070a26744e489df1176296451480bb049611120b4c5b713d201ec34d83a90e121c1c38286f90ad6158c57e84b5266a13ec57987630a6227b48e78a8701f61ffc2e985d5082a14241078929021e05a44c4420f82fa0cbc01c8b5a82d31be42ba856302f60d643cd820f02d2017498f53378e121c142b1807b0e0e2bf42b889730ca2129457453358e0a1c1c38489e915fa16dc2aa857f0c0e473c3ff85d312e619f464783db18fd4cce5798763150d4cbe002918a97df099c301864493d327a41d4858b265e17bc35e85cb0b7e4ccc65b89ff0af620943de83a30b7e0ffc1e2869d17de0e928dfd1bf07454cce3d08cb48cb31b6432c532f93d2162c38387050aea15ac99785cf26630fcc562532f8b7e17bc55c9235a46a176255cc3db18f528ee3f291ce93d3162c2c783a90e0e1c142ba856b0b6e31cc1f983a514762b142e783ed13d22cac3e8910d031e08146074a3b8d361c1c38285cd0d7a172c4e98c8f06061a7455c89eb264228ec326532d8c161292995cc2d1492320a994cc49149232fa4dbc3a90e0e1c143d7858f0b1626da993c27d03214c963b28c0ea6474b1c63f92c5a58a31d42338b9082c715542b5856309f6058c27e53218ad6158c21f84faa63f103c1d14af7997a30848a08c6c951746741cb49b188c64b6a18ec6b30d620c7427e49998cfa323a208c99908221d8c4d849af800215ac1c2837d230a0c84048814e93331c243838705135e1d8c34e8a871516) (q (ReplayFast.packedGroup 6 0xb8c36c86e325420cc4110928c8d0331fc2c7c459151510463848707157e15c42b5867d0722186c24091cf0aaa42241cb8c8087231c243838abf0c362aa218ec7090e0e1c1456089a50b1a2b1209cc139196e0c7465d87070e0615f4338848d022e32342dc92d514e90c76381857d022e1c140b186b0827304e46548117191a16e438487070e0a15d42b58c7b07e60f6c18e8585196a19f456289a3157e473c2e6858f2112274c1cb81a30c42286218ec117191a31ec1ed85750ad60fcc09c8ca90b721c2438387051836161c8e790b5211242741cc8459136e193413391b7032217342c88abe85b70c744e5413998f61c2438385b30752045c64683db07321db42dc857a822f0b6c4fd8681125632ec2db87090e0e045c2c085b318f632d41d489b0822f0b6c4958cbb0b6e473c85d90b5213e0b6c6548139183627ec340892b1976045c0fb87070e0a161c0c7819321a6099c0f5864d24be104209cc9fb05b624ac65d8681072215c42b585850b06120409c49fb85b6045c0cc8c1b038224ac65d85b7135307dc3b2492b822e07dc16d857d0e0a1c0c35886b314b6441417d81eb1882319c0df82a7037609240e081990efa478c60d41398e121c1c3828c7b196a32a423186bd15b22b742c689a8822f0b6c1c8856b0ac607cc63d892b027227ec1eb83ed07a20f4c599840b09fe2a1408b805893f704e40038a9c827324ac16d8c7b03e60e141be8003135e27ec54e809102712a7634082db125632ec2db8c7b173e11948e849fb87ae0fb402d8b3292570b6c0f8857d0e0a1c0c3588a5b1882085c98048318b1e063a340c391193a0b6e1c885b50d020b6c0fb883112561af42e88b3713f631d2495c83105b607dc340869b0b6a0e442be87070e06006c95e8673054e2a746508a9f0bde173c64c858318ea07cc49582fb259d2a7e3408b3105b607dc2da85d307ae1c3c54f4a9d8e0e1c0c2be86810d360e44418801b257a19cc3388b3105b607dc2da86190b02161459b85ef0ba60f5c0f883d120ee0e7c3d7483185b607dc34085b5106217bc54e907d0fea44d42e98b5b87ae2a7e0f983d305f613343544a9d8d0220c42f7807b0db20b6c0fb85b50ba2213464089fba0fa473c4d59089073207c41d489e984160e8c4ddc3ff22dd21362f7807b0d3a16d453448318d020b6c2be87070e0621342c085831062173435e85d100f631fc60f86d90d3a1a7c0fe8cbd166a19c4339848d054e451c8728ba323fa31aa418c68100361b642b5884d0b0215c41c8848105b616d43848705106232f4640846315b2473c2e78bee906316d4340857d0e061c1c338848d106221342c089bb18d62f349008015153926ee2be85b50d021c0c3838671091a20c449592f518a524ae16d81f70d021a6c1c8856b0ac6480449581f3153e0f52495c2db03ee24ac2b585810ae20e4424087050aea0e3c1be840b043a27ec4dd92c523fa0ff2495c20b03e1213616d81f70d0216d40f9884d00361b64656857d0e061c1c338848d05f620c483e8c63226a0c6435484d917e521362da857d0e0e1c0c2e6807b0db21a744958cac85b71a044268a3713d21a041c8884d00f617bc00d86bd166e28dc181857d0e061c1c16d8671091a16d42ba856b0b0231fc1fe91471746002c418912d18d52cde64c8581194121361c88681109a2cc42da8b37193217bc2eb85d507ae1af4650858518260f441ff907d239e26ac85a85e9031e082c9774b3787221a044268b310d3616d42b8856b0ac60e3c1c5838506fa16042c1848118ea328460986bd0bb2473c1eb83ed216a0f4c5969189032613fc5cb82670283002c0a0808f01a52cc63fa909695d71fd42eb4a9d987a1604624484d85b6213434085b514d21a7491a4a698afa1c0c383892b95d619c2426c57d0e061c1c16d8671091a16d41eb83d3099a2132424c849256d0b6e340839112560f5c1e9869b125628dc95e86d90b6a1c2438285710ad6158c26684ff05b632f435e8c810902118c56c92e9256d0b6e38387050ae215ac2c28c8118420fb48db8b3704ce0b6c3264a3780f6172c00d492b8b6a1c24383881d0db2006c35e89e90b02160c63f8c1f239e42d4844818f12560e624f4c07b0bde16d43838705107e161463b8c17239e42d48448193073a259e13384590c9920fe03d801b0bde2a7240ec5b5239e4a843ff8cad0bb2160435e8cbc8d031a041ea840b0e061c142be86b116611a062da83910afa1a0441f89e912ce02546618a37184a473c18c81f3216a098c0fb881c946f329438487070ae215ac2c285831906120465f8cb108c617bc33e8ad693d320fc1c8856b0ac6441427f483f8d0213341c8857d0e0a1c0c2b58563146e13fc3598a5b05f616d48e787d10af61f8c3c290ef107e29a45ad89e918bd2d6e2c190a3054e2d6c21e843b091a2d9499481bd0b420e925b2d0af08c630325adcca1215e304a534c5b50af643bc3e88785239e1f8c53490a3048e0a9c5ad8ca3186a326465081bd0bde2d7e0e0929a96b716d438487070e0a10f421d8b5b0bde01ec32b8cbd21da187c57e4b5b995632b48768657003529a66368c5f18c631ac21e85ef0cfa123488a8592907f16045348c6d18be318c21e85ef091a01ec1d28651107d29a62da87070e0a428c12382a704ce193422c843b194630d464c81bd0bde070494f807a946f) (ReplayFast.packedGroup 6 0x15ac1f9819f03321c2438387050ae20e3c1c5838506fa17bc3d783db07c224ac5938a2d15fa187c001805b15b202dc24547af8e121c1c3828ac1157e187450b44cf8e121c141c7838b070a0df46418b270d7a0f8456043af8aea045c2b583f30e121c1465a8c7f0bde0f6c03d8ac1074626841ff89e4863b045c1d1891f03e1072626b843a82d3318c90092b88273045c384870702720ebc2f784cf02d216cc4dc8c8882d30ebc26781390bde05a41ed83bd18ed05a61d483af099e173c09c81690bde072418e81170b6a15f43838705181e32242c08c73191e276c2bd87d10eda44341cd81932312118c30f8b95190e2b441cf877a899f04e41d785ef022e16d43848707099e32242d9930318e5133e09c816900360ebc2ef85ef0be6072418e81170afa1c1c38287030df215d42b184cf10922a8c4fb89a5158a103c1cf806f05c619c455989710ca212ac29a817b06b23084343882d107221543cf86e903f62072267c169022e1c1c38285750ad64cc438487070b6605a408b87050aea15ac26783f31529133e09c83af0bde2c340b4801b0be207242da86f9096a0ecc3cc907d13461ee465883c50dba133c3f043af82d2072408b857d0e121c1c38287030aea15ac57e8acd13660b8c42b864f0ce20e7c2d98a9b0f5e12d46448687106a1e641d783f315810ebe20a83db075d215e2ba81170e0a1c240b481c9159a1c1c57e801b063a04e42b588570b020fcc56089730db2194421b8ae913ea0e7c1ed87af18ed215e384870510922b0438287070e122bf400d81170b0e25cc2d98651073e2ba22f1c5e30d61212608b86218aea15ac1f94169863a1c243838169136e161a0b4c1690aea045c2b583f30272160431085ef0b960c0c424884d93464ae2424c1390c4217bc2c085cb0aea045c2b583f3060618642be87070e0a1c0c338855502c6123459b86b119621a7442446218c4205a40e4898b0271188603d858102d215d408b856b07e6072409c85b50e121c1c31092b9109a045c2da86d90d3a25cc42b462180f616042ba81170ad60fcc38485630aaa13ec3108c7719620f6c34e8ab68c4315ac08b85630aaa13ec2be87030e0e19c403d857507e616d438486210d3a213664184371395188638488c1159505a608b81390c4215540b48c87192a1af46478581109a3222460c39f1181188609c8117192218842c08c890bde01ec57a89f58b021c0c382857d0d6604e408b8c89039216d483e89ab22de082c0dd8c31063e2922310c139022e0c746078c730b6a1c24383862082d31c0c382857d0d660bec35884cd022e1c1c33886730aaa12341538c8702d2439462d49e5931632fa4d0c5b50db21a7465e855514d232824c5c7030e0a15f435884cd15a5178e08b857d0e0a1c0c2b58563089227ac27e811f0d65072609c81170e121c142ba856b07e6072418185e30bba2b020e4c575022e15ac1f981390392100c1ff831d0ae2158c1c7838b070a0df41ed83e116a62c9c00280030106015c03992ad2211178e09c8575022e15ac1f9898b063a27940e484030bc60ffc2da8709071e0e2c1c2837d134227d41d183a913f628648cf8c0a943315d42b585710ac6071c8ce839916a6085c61649fba33e31da4f2c7090e0e26de1de85b28a6f45843ef41c982720ffc18e81170e121c145858c0f136e006c2ee853713660e8c1d48c7303920ef464449db822e31cc09c85b525b9072638487050aea045c2b583f315820f8c1f4870715fa0b8c2da85890392161c4ed84590c820e6c51687a5031a1fd42ea49db8c321c14383870915fa006c37c8ad90c9a12c413387e70ab620dc34286e3236e07ec3cf49b78272045c2ba856b07e626dc4c5c5dd131526de08b831d181e31cc09c85b50e121c1c4db8621991e161c2d983a9233e17443e891cf221a42240c98621073526de09c811718e615d42b583f307fe16d438487070b0232244db85d11397268455f8591233d26de08b8c73063a303c09c85b50e0e1c148e791b72112099c326845921820e6a4d8c46307351966968865887234284122431d822e160c2c28139072232242f7831d0d0332246478c730e121c1c38285710ad62bf433e8c910aaa321c240840188c62b6218ec11718e616d42ba856b07e616146478583191217bc18e83ed165615f438487070e0a1c0c2e886bd192a1ac434081170b0632242c28c8f0afa1c2438387030cfa187430d8c910ce24bc451081a313b50c763848707063a2afc4d0861b0b222a2a1c8c575022e15ac1f985830b0a04e42be87090e0e1c143818401195631dc1ed8303082232b436c8cb10d62268c5608abf072219449788ab093471c0c382857d0d6213342da85dd10af42441e244118afa1c0c3838671091a15d408b856b07e60c0c2c18c770b0a1c242b88555090232649648857155110062c281170e121c1c382856b0ac617bc20083db18fe24ac57e867d12e615542088c75190613ec26a8af292570e2c1c7837d07b60e141f08b270b0a31fc08b87090e0e174435e8437082225cc33e8681840a2792208c7030e0a15f435982fb0d62133408b87070ce219cc2aa848d054e31d40b492f2880317bc03d8575022e15ac1f985850b6a15f438487070e061be418e8abf13420b8c2c88a9108222c3c3408aa90962143c4958cbd0d0a19c441b839f154214dc20087e69257))))) (q (q (q (ReplayFast.packedGroup 6 0x22fc36388510f5204f446082670536441410783e105c630940fe81930ed61db41ce8c82918302bc8ea820f07c20b8c65f8c1f212a07f48fb89be917f1c241c583850c32187415288bf1386174450b48bf8b9617344df48578a2e04ac07d82e3071e0e1404e8473027608243d488510d8e186c0cf90f9000e45c20cfc5750ad60fe41078709022e067c4e6484d8a2e04ac2b1837d02e603ec1718033027a1ea442886c70c32186c30e91f51099058e0b18a20909b1c242b8856b07160e14310884d0006003424582a5142a172c510484d8ac60df40bb800101060152424c5750ad60fcc1814835892a45d2416c0af0afd11d6382870308e916660e08598903b1fac412859923e21972312c4d50d7d163e05787090e0e4afa181ca370605133e3848705027227444f085cb13bd04e60fb87090e0a41ec09c42e38e0e1c2405792bf05c5107e3d283ff25290b8e1718555083e02bc05d820f0b7e1c1c38284cf0c4a320465e83db0c0e163c3214625883e0f9426782e3083e02bc05d820f0b7e1c1c3828cb50c0e190c63d845907b62a2a267c6bd00360b8c2aa841f041e16fc26785ef0db241f43fa89730ba5133e171841f015e02ec219820f0b7e1a6c2b5856314ea19f44ff90bb0fd61fe42cc86250c46070413384590f9e319c04c8615099e098a3e7c267015e09d41398b9f18361e3e00781aa883f0b8c2aa8cad083e32ac35e801b0db232a220fc2e3015e46c2171c2e31932083c26a85bf13721afa171c2e3083d1afe83e87b92176427c3c783c4883f107c35f8c9c8e8b02bc38387050f9d1afe10785bf217641f484f87b9087a12341d383ff15720f1220fc20f09aa3272171c745041e16fc38487050ae20e2c17184d50ec627b42f791f500f62e5c34e8a8721760c6400290a118be461407c8929048e027c45f42e38e8a15ac34d856309f6083c2df87090e0a001417185ef000601ec4e48af3257a0bec35e8ca122d60a9c12a8aee85c702bc05d87450ad61a6c2b184fb000a083c2df87090e0e1c1437c85ef00f627245788af30db21b7436f86c10d7a1afc4ff90bb0af6439c3f5909f0962000c2cb89af05c610f44908685091a05f441b8839074e1f9c3cf83ff07b2089420f4745903a083c08b8744903b15d42b583f9041e1c24382838f07160e141be84d519322cb41f083030d3a2b04406c5ef19391f2e1ed8c748f5f43bc1e5878f87fe43cc1d3475d891a447c1d3468185620912107cc730d02303c646875d191202bc05d820f0af6473c3b687e30732488c1f681c105322caa340c75d191202bc05d820f0e0e1c143408c8f0f1e15ec3b683990736174422c9229236d1e3e3408c8f191a1d7464485ef015e02ec10792db0e0a1c1c38485750ad60fcc56080af08b2190c3038603266d1a06646875d191217bc05780bb041e18642bd91cf0eda1f8c1cd85930c361a023aecc73177a42f460780af0e121c1c2d583a90b5a070410787050fa215ec886876d031e06441cc839b04ce173c2e884590c9a2bf430f8c8e8e6b1c1c381838b06fa1cd433b474d901a45ba026c5750ad601341fc4737950603f449245e38ad60e140a891cb029d162e04a8128899f0c64280845485b720b455f419f8b9a2aa20b1c5cd138104e638487050e6d045e1c7838b070a0df41f083db164d02be08b857d0e0e1c0c1c5837d027202bc2d088490b1616140cc819f033a00940eb805702c6133c0f9800305f60c6497085e3059219c438989e3017a16d43ae92b921460b6c63544cf82c602bc42481390b16067c012819900ae045c3a684cf103a2caa267c11702c602bc42481390b1606640cf85a1004a015c3a685b50ad6158c280819d0b0a1e3c2678705195631dc5f986bd07b6136c55d44cf8e120b6c63f8bfb0bde0f6c26d8ab685b70b6c2f783db099d0b6e18182db0f5d1e3e65f874f0f9632c20b1c1390b16075c08b857d0e0a1c0c35886b3220a0c7c0b182fb232230c461487132235178e38387030ae2158c1c5837d012e025486884a48b1702bc09c838b071e168400f81e90b16178c3c7475d8eba32522f1c1170afa1c14381838506fa07c40f98003123e025c04c83a70bc60c823c7c0af071604e41c785a10b1607a408b857d0e0e1c0c2b8856303e2247c0db83a70ce612922c5c139015e16842c3838b004a007c42487070e0a15c42b5838500064424864814f23160254241878e815f04e40e08117015e083c2c581f703324c922c5c1170aea15ac1f98117015e083c64681390382162c595881d181e07f43b2481d822e16142c1819d18e6323c64483ed0f9717bc3d7458b822e15d42b183a3081e104600287ca815f02bc2c185b9027207041c7838b070a0df41d183ff082207c4105858b103a302c8e789ff20fa42d43f987b924a6063a40ec3db237d162e2dc899c882315d408b8563015e160c1d1840f0ad60fcc1c2838f041215c41c58083000a442400192af00550c7685a819085b7177485540af82720e3c1c582db0b0a07a42ba81170ad60fcc18e8139022e15d42b1931f070a0e3c104838b03d2085c05743afa116427216dc139022e15d42b5858707e6067416d8ca9195631dc1ed83030f5e104442642db8272161c0ce8575022e15ac1f98199075e207463d83db0f5e20b42c582da905b1c1c3828ac50b9a274a40ec3af0272161c0ce8575022e) (ReplayFast.packedGroup 6 0xe9c1ff820f0b7229240868bde809b011c2ba856b07f2000c025884905c6083c1c5837d0e9e2ce44f5804d1806044409d84d7194a1554049809919860b345d38653219904ee48a896d01fa29b2088c0af070a0df4190825b0afd0136023800313d6012c171804d012e02540478125194a31bc5d382fb02221e0c1238249250218741538cc322d632fa08cc09709ee048a087c117041d02de4628937020224ca023c04700961c14381810f02321ad40019185016e0bec10785b9015e15ac1c28113029e02d404890c9035a2f8c5fd90b317b504662b58563070a000c08a814f012613f2087c0fb016e03ec2f180fb149215ac1c2814f041e16e405785710ac6024c2bf860b03e212941d383ff123e043661a8835189502de2b5838502a2053c05787050e0615d42b885630006011404984fd0d6a15fc0f5860b2365011e171820f0ad6158c1c280471806053c0a88501021a01440018093219202dc6528cbf09ae10dc6418463154d04362b58563008e14041c2814f05c6300c086800305c6083c0578705012602d404890c9194a06b46378cbf09ae30941398a2a821b04342b58563008e14041c2814f05c6300c10785cd0006024c86480b7194a32fc26b861b13b104362b58563008e14041c2814f05c6300c171820f0e121c140868af30006135c0498ca4821b0b8c10787090006024c05a90c9194a32fc26b861d1451011e026810d0b9a17440fb804b0006023c2b8838b01f2465c384810f008e25bc06b88b2821f15d42b583f300ad0436171804d000602546378097194a023c5d3812b015e0e3c1c5838506fa0434611810f02221e0c12282670c3a475465f411185c6083c3b691931905043e17182a723be2202086c27122be064c3b5873d01ba029a062c2e3086d013642482e300061c142b8856b07160e140478097012a2e9c6528c6f009a1d1465f829f090a09d42338a24809b329438285710ac60e2c1be84a519860b3424a865314a9012e38287030ac60df40b9804b0232043408781110d6a000c171856b070a013421b819f0189046e041802a8233046c025856306fa05cc17187050aea15c42b5838b07e604ec001808f012e046407c8ba7090610dc45a80a1155904ee2ba856b07e6012c2b1837d02e6083c2dc82e30e0a15c41c5813b086e320c0cf80f9174e22d4050839d0f4a001400487f5167230940fe85d8833f0b8c382800b08e61ea459c8c2503fa275209dc56306fa05cc09d87a902cf0c7c0f9413b8ae20e2c07c85750ad60fcc025856306fa05cc382813b116a00240578705071e0e2c1c2837d02ce45cc0cd909523aa286c5c682731745066e05787070e0a15c42b5838b070a0a9414d860508ea2aba0b3c7050ae215ac1c58385013e028450d8aad053611d4241413b841e001408b411b8096158c1be817305c6083c38285750ad60fcc48c8437022e046483f404b8ac60df40b9884905c6046c1968331066604ec025800302ce1884171820f015e066c0cf8437024e238c47587a903420c6450e419b815e1c1c38285710ad60e2c1c286050c8a190c064848308ea0a6c0068789022e238a08dc56306fa05cc42482e3041e02bc38387050ae215ac1c58385023604ec00186210096059c26e86050c8a190c06484830aaa11d4166829b001a066c08b81bd0e2623da26ec619033e03ec17187090ae215ac21b8c83122e24542e685310a16238c36388470fb2137421987a9174e120c23289108f530e3c1c2800b0f91067e17180af0e0e1c142b5856309f615543038cc3086e190c32893211225059e001856b070a059c062c00501a9012e2b1837d02e61c14381804b018a043c08886b4818b012c2b1837d05c604ec0b980030c42031422c861b253a067c9638c7e833f083c1c78385001611cc08b8209166a307c0fe88e2818b083c384838f070a03140cf800b022e082448b85cd11c5067e10780c507160e140cf82a50c3a42548fb419f841e1c241c58385018a0a9447885cb11d5031600690c7022e2442025c2e3041e16e405787090e0e32fc30d804b0aaa330c33e8cb10b560ea496d8c8280970b8c65f861d0c36158c1be81730276000c2b5838f070a13ec3d48783109a049c02680c50096002c2398209033d012e2b5838501aa003402588be818b15c42b580c50909213617182fb048e0c6463747a985c6083c3b6909d190504ee2b1837d02e60e2c1c291ed011e043404b8119194a31bc3d48745053e04ea3d4cc6f194a15c42b1838b06fa0b342528cc3056a125447c413b8ae215ac2428cbf0c361874476411b8ac60df40b985710716046c31780f88237145c2b1837d02e603ec171820f015e1c2438385750ad60e3c1c2884d07f2046c30d86c710a21ea409d813d014202941f088b31146173444e8209032a068400185ad113604644d6411b8ac60df40b9884d10ae15d42b583f9041e02bc2b8811b23aa045c2458a15134e22ba460c61d1429046e460856306fa05cc42688570aea15ac1fc820f0b720b8c1c583851252046c0d08003231647b408c8ca5053e31bc3a28cc3125712548f3492985c62ce408c81648237002410783e10ac60df40b982e30ae20e2c1c28003231647b408c8ca5053e31bc3a284a5198612544e741198e0a1c0c08d81190d6923062b1837d02e6213442b85750ad60fe428b80fb05c60e3c1c583850412)) (q (ReplayFast.packedGroup 6 0x25c14f8cbd18da2e941908bff0d7a09d417e8a128663105c416804d0e0a0e2c1be835716d6327430a809706622f2451c82cd17ee1af40aa895086af013405787090e0e0f9436c807b003628dc2e686bd066232642d685ab217a07041d48c13238231d2198c82d009a0e2c1c2837d0c0e1854226809718d62f341668321056a1dd2197c4950fd9013e2ba856b009e0ff2171c9f113e61a744f742db8c5210ec8778820841f16dc85341a187ae48d20cdca6f073504e62cb91f30bad01ae38387050872259c122404d8b1e32c4023804d07ae0f442058b7907fe32ec2da80af0afe1f4483e8785135645bc105820d03ea313c17d81bf054e095c1248c6e809b32ec2da80af0e121c1c0268cb112ea16aa026c04d17ae32ec2f780af0afe1c24383838b06fa155430a8607198631bc1668cbf056a2982026c047197616d4652907d0af64a844d590ef03ee07c4105916f07fe012e1ea83a7099a43ca023c2e3008e2f5c310804d0096083c05787070e0a15c42b5856300d6002c0068483033613f409c81a1223215c42b58483264632845fd84d7154d06862b8856b09061c1c382838b070a186496282a5155a230455541398e0a1c0c2b58563033613f435a804b00d6003400582e3041e02bc1ed832f0f964cac60684d7099e04e40f59105037e287462982a7228231fa0cdc04b00d615c42b5800b0906003410780af0e121c140cd909523aa4c8c08783db172231fc62982751442172c512410f8e0e1c145568aab14a62852035c04b071e0e1403580e780120822035c10f0606083c057806b01ce07f42bf81f3063e1abc26782db03422f6c26b8c1285b71c2438382da834302bc2bf8605220a07cc18f91910c16083c0d084d717be42f490140e786061c1c4e980e70343083c2dc80af220a15fc0f98c5f0c160bec43b8ca281cf1c1c4e98303041e16e405791050afe07cc30582fb063e1abc26784d7221621dc5ff406b871e0e2c1c2837d165a083c057857f03e60c7c3578b1f09ae133a025c003008e083c2ba856b00d60fe458d804b07c2025c047804716fa2f0418187070ae215ac2418bb9228e11942468aab01ce19445e8419f804a014a03ec46721cd01ae02380af0ae215ac1c5838506fa44145da804b231647d45e08b7d0afe02ec966860b0c0a0e9c48f82cd179a121414f871308ce09d4503404b808e44141c5837d149202ec5d883a701ce0b344cc40478e0e1c14023806b00fa012c05d8aec809701f4035804b008e1c2438385cb01762b9a062c53906b2460a03ec0c5009501ae02582e3086e012c0358495041e01343e5406b891a012c171806b091e01f42aa897280fb32940738ca280d70b8c246819f074e012c51b8535041e0f7c1f083d9008e1c1c38286f90aea158c3f387e110b60d54374837106b20d5c207805d00fa01ac2e58a0100da220a035c7090e0e261c035887e833f2c4c0738b10822f327424a8cb681cf1c1c38191668097188402540bb815e15c42b1804d265a15fa025c04b008e0b8c38487070aea15ac1f98c8306062afc05d83a907321db495b8cba81770b8c05787090e0e16ac54980bb1961012e02380af0e0e15c42b1838b06fa4414026857f0c160b342528a45074e26643894047808e039c02585550c1e1c0c3838671091a44141718cbf190610dc652811188c620f2073c04700960b8c05787090e0e44146618cbf0cfa4afc65840c98a720d643ce404b815e1c1c38286090c861164882820f0b720b8c641843723a1011e023884905c615d42b8856b0ac60e2c1be811100960fcc06486030c0a12941668cc3086e067a064c0af0e0e1c142b8856b0c86191406484828097012c023811101ce02bc8a540e785c6083c38487050aea15c42b5856307160e1465f8ca509f60fcc2408c83086e118c5568aa9154e18742e684d7142a273460187a9053d012e1be838b059a0444023804b1092083c2dc85750ad60fcc07383db022e25cc3e58c7f0016194496291e681cf15ac2b884810ac612940cf8ca321be25ac55280e71479067e3288653147d044610785b905c602bc38487070aaa20b43088607198632fc33e857b19621db42d583a9190610dc1cc410d84ea42c206dc9ff0fd6488a023c04b10920b8c05787070e0a15d42b5838b06fa000c02385552316024c04c82cd009a330c60186510ca610dc06d810d0c8611041f98a3e821b0b8c637820f174e16e41c58385197e0a7c13a90a9215a040c49e40db813231bc0498ba707160e14303844b197e0a7c13a8a08809b02bc5274047815e036c8a580db00060134023804b041e16e417189eb194a04348fa8095024a2e9c63782fb0e8a42a465f410d80060b8c1078c0309ae043487987070e060e141be83a70ce21cd433b8259123e0c840fa410d841e16e417187c70f7210dc1e440db8006083c2dc82e30ae2158c1c5837d094a0e9c1ff80db059a02548828c03194a20d466140db8ac615c425283a707fe212410785b905c61c1406d8ca5198612543298a550fd2172c85540db8ac615c425283a71332013442480af0e0a0e2c1c291050afe1c4c302810d23ea0c7c14f81f303ee081457b865114aa294c504404d8096083c05785750ae215ac2b1838b06fa0fe4001804d220a15fc308860b094a0b341d389990e26043404780f9022e22a44a580db147d04362b18571094a) (q (ReplayFast.packedGroup 6 0x58c30b838b00360df4165810f009a16dc3838705196e2a6462080bd21b21f442bd869f0f0a43bc532865100d5058e087801b105a180c0b18cb51156006c620804d0b6e428c4ff87d105f61dbc3c281f5048a082c4de87ce82c720b4301810f003601342db81630d7a163c41f869f2596428a0b1c0af0e121c1c95f804d0b6e011c0b18cab0bde473c83e87ff226a05a20b1c01b009a16dc023838f06fa473c3ff816303ee17641eb83d307a2133420589b5043a0bec0fa41638036011c026838f06fa07cc0f882fb043a26d420584cd07a9043e073804d0b6e20b402380af0e121c1c633810f0c0631ac35e907d0fea44d40b185ab18c617bc0b4c5d50ba607dc5ad416398d6319c21987090e0a15c42b583bd18c6120462985ef0801043e633801b01ce10cc02685b7105a02bc38487070c2e31b436c8a37017e16ac8e783a9245a4292073c04701ce102c416930b00364352073c01b008e0e3c1c2837d043a07c40fa832101ce043c2898115809e000a087c01b223a30d2073c09721a9006e416804d0e0a15c42b5838b070a0df407381f5037e095c190810f0006461445b8097011e180c14f848501f2006c62f8ca1172e1af413a8472803720b407381f103ea06fc12b810f00060df41c28321012e047c00d838f041242f40dd88b70cda0e941d485710716023c07c856b0c06121414f81c1009a16dc0d0843707be319c06d8c628037039c0df882d03ea095c0878003116e0df41c283210ae20e2c04780f90ad6025c3018485053e193c15381f103ee081459293230035043e073838503e206ec1c781971419006e1c58385053e013400d92c081cf0e3c1c281150006001408780e703e5043e023882d022a000c0878615000a15d42b58563063213fc584410f822a000c002810e80371c2438387050df21af400d8a2515b22b7445c86df0bde17cc16f817f09721a1c41c879f04f609bc604410f871620b40b48603070a0454001819500120a74306804d0e1215d42b8856b09020ff40039323021e067c35e91f702c5067e384870513ba173c56c4195871e0e140734169822a0e2c1be82cd037a05a441680030c2e001402385750ad60e3c1c2837d07fa144c19081f3032e08220b4c115000602bc0b48195001628720cac04d0b6e073497f8195183607f40038c1b18ce28bc5cf4195809a16dc36c8c6d184207f40038a2f257505a60b281158ae2158c198843302d212940b48001008e20b42ba856b07160e141be83a5022a07ac12d8321135e047c1e982cd037a009402983fc822b0e941d3819f02d20cc42198001009a16dc023882d0e0e1c142b5856307160df40f983030c2e0f6426684ff079a045416681bd004a44240ca864d08b2439a1ecc33102d20fe4219882d0c2e011c0f9819f042e105c0268705071e0e141e983d9235a11d40928209217a1d1c26c832f8e6e260a181c01b086620b402687050ad618240488095224a294412c825316521fb43ba865717fe2e9426c83e4833f05a4198882d009a1af40cf8609224a096c98d8cbd065e2f320cfc169066210cc000804d0b6e011c2b8856b0ac60e2c1be819f099a13fc08f811503e6129416683a7074a06f41e683a903820c0c34f8025221242f4267419f82d20cc42198001008e15c42b1838b06fa0f4c24781eb135e129416683a5037a067c4e244cf8fee036c2db8cb70f62319a247c82d008e0f4c198816907f210cc30b8217082e0134384838f070a07cc8d6812508ea08240e690bd0d3e1a7497f8a7f120e1d1c385812d23ad11d6057820514390fe6219804d0b6e011c2b8856b0ac60e2c1c2837d011e0c8427f84a5059a07cc1e987ed0eea07dc1eb8a3907f24a843fb43f986fa0e2c16681bd038210cc2b18571094a0e941d490bd0f0247046108495175905a61988433042e105c416804d0ad6158c1c2837d2402180c0b486bd18d62dbc0d0808f06422fec27f8bcd09b20bf48c641a1809a1af465a8433000216dc1c58385053e06848fb83f907ae15c42b58433090a1c243818c7f26460e74513931114410fe62b8856b090a0134023856306060f4c34f84ff023e4c8c50741a1996a02bc1fc81ac82d320b43019201066210cc000804d0b6e1c142b8856b07160e140b48cb50342023c07c8ba3053e121421b8115023e07cc23991f707f308141fc8b3507da31fa239ca25114e02844794437871620b4301838524020a7c5d18cb5000201342db80470e0a0f4c1eb83e50ec60fe48fb8a25114e284c05089af11e50fe605790bd035a32ac0fb92a087cb2b5451580a3117906866358433009a1c142b58563070a0df41908bfb09fe136417e8a8282d348041988433009a16dc023856b0ac60e141be8169011e0c8427f81f307a607dc0d043d98e121c149994169803620b43019201066210cc00087090e0a15c42b5838b070a0a7c24283df18ce2e341ec846704fa2b6460485ef217a05a21efc0af071e0e2c1c2837d07b209d4139917303ae06aa1ecc5710ad610cc242870507bd0cc610b8417105a013438285710ad60e2c1c283310c9e4804301860d14ea317c65086bd07b2023c5cb829f090a09d41efd32314490f6602686bd18be011c382856b0ac60e3c1c5838506fa0c845f684ff03e60bf41e989b512ca2e141abc0ff12190cc6416804d0e0a0e2c1c2837d0662328c30386150126) (ReplayFast.packedGroup 6 0x10ec89b86a8917303d401448b786ea0c5c3848702916b07f40c748b38416202a455c2fb048d229e2da92a08f97118c3e592ea91471254872487b8b7621ea44dc46521fd220e35e82da910306240c1807290ff06240c18877881601ca1c9c0950725215e35e846f04fa18a2322c68b0c8921361588ade90931af491a4847a3f247ba41fc3330d8d20d630482608e8f29643c1470b83ba1d1c0184427884e1c2a416c2ef05ce06f2406c4d9087912f609080d58a3e0352217c02f005212f4217804c900308a420e82268fef0b9425c80f123c201fa3f6c2e50d091fae26c843a8fd3130c25d83a48fb3127c1d347d58afa094c0d647cf88721f2e87d839a8f930d9c2a2866f0ded1ea610d807106ca06fa3c4c40b07a11e0639f87aa8eeb10942fd476f8356110c0de836305ce006a3b2c0090e8e087a222c20503e5087e014821f0889147636786d50aba147437b86b88ec71474369474f8ad60b9c8ef474785d606f23a2c1f303ea1cd610181ff0e2708540254299840a0a62181c425060607c40ff86008e231fcc400429983e207cc05f829882eb149c0ba470b845e01b4046470986d60d840fa470786c60d6c0fa470586d61552381c6b50df31ae430286d482eb05d436986af867607ca33bc3d10c5b0f54242c3a3074e14ec24245798bde175a14cc00d040a0a642bc862d035919b635e86288caf13549134655a5be1b1a329c00924b118b619a862c8ca30c7c093462d845a012a310c52901a9178e29280d48b9f00240f281a88b371ca4403458f801207940d54579840a003414c82ef035915d600481d707f706a419e81aa87ef0fec2b483f68ae3080c841800d067e06b22b5c00923d5158e00691ea8ab3152437a45558a921bda22ec45d009113b6279923289bb07d419b81f0899f084411d81ba89231384026448f87a20e8c242c4bd00d511d618681f288c307d422ec1bb03e20d6c21bc2e90465105e0fa823303e110061b2854702ed0fe61af8176846708cc19b804a87cb0ba402543df88761cfc3e643d997560e3e0c4818700120e3a1c9c183030a0c64090438f83ae00a21c5c18903060e1610b807086fb43ec21d40cd830a061c04880cc866318542294303884a08c430042f7885a17ea16fc54702e10b2e25d82a38a860132150c61304c509fe1ed83c6823b0d7c2a0811d02e509ee11a8a0284df184c13042578cd249120e6c4bf0d2d06862a885570ab21a7c1a7928c833f0bdc3ea419585be18743424175868a1b4a0b4c6090512097a0b1c4cb01f1045e2cd8600822b487c36a410f8c5a15fa073c4f307a502fe0f8835d03e502f628d852108a902be0ef82bf0379006e00d927e80f7006c276406b803609fa027c01b22f1013600d85788097006c1c9404785460dfc150401b808e006c52e80af0e121c1c025804d257e3262026c04700362a2452e804b186a32742da80af0afe1814650860b1946203433e89ff0fd61fcc94d859303820ea44f481ba809701ac00d80af008e15fc3058a890ac60df40258bff196e312c2da804f02ea163c656857b0fa217bc8778785009a006c3058c6d0c0a32f40238a5d0e121c1c38285710ad6120486f897915b22b5c21d861d0206091a025c06b003602bc2bf86050d361c24383804b196a4ca42da807b0d5e07cc0fa81f7041602f438885ad217a07043b28c1e817b16d402392a113fe0f5c3f989bb07a101ee00d80af008e15fc3028cb50b6a0f541e983ff07ae01ec65580bba54227fc0fb87f303e2082c8b7407b803602bc2bf8605196a16d438487070b560ea48d0404f815e011c00d807b0afd012e0578047003615fc544804d009630a4027807b8092102c35783d4809f013402580af0e121c1c02792bf18c5013e025804d169e0df4035856302ea319c5f187090e0e17bc33e898702aa2ed2025c07b08c631ec02782fb00f6118422e870500361c0c35a84cd03ea082c0f9806b015e15fc38386f90ac60e3c1be85b521d227fc850909f0fe610f4025848d092205d410e83a701760ffc191826b21da187c2f485eb131a17c42f9834f02f61e7205dc01b0c0a01343838703048a0a9c32b8655037a2f9c518407b8e0a006c381804f05f61ad4266843b213e43a4382801b0e06013c17d86b5099a02bc023857f0876427c0fa806b0c162a2452e856306fa31045fb8049217605d45b5807b0f9e06dc05d8bc9022e02fa03dc43b0f9a1e143e187e5048a0b6c31385c10ca601ea027c047003602bc2bf80bd0d5e0f5420593010176039c02790e881cf01341be838b003602bc023857f0c160b3405e86af07aa102c98083ff151212545d881bf0b6a082c4ff90a30fe6195c2f540bf82aa0ad44a640bd8036011c54480bd1882012498040bd803602f405d83a6817b1c1400d87030d6a13340fa820b07fe16d44ff857b21461fcc87785eb0cae10f2035c01b008e1c1438184f9063e1ad2027c7070e0a428484f82470872187c546404da20a006e41680470ad6158c1c7837d0036013430a804f043a07c40fa8adb04b613fc08a83d2809f20b40268615008e15ac2b1840b07aa0f4489284ff00060c6402781f2809b163c026404b808e102c025404d80d6039c219882d02c6185c087801b009a16dc02387070e0a02fc95c85ef20fa1f442bd87f5226a1e1487781690d3e1a741238967087501ae0738433105a)))) (q (q (ReplayFast.packedGroup 6 0x1b1c4278851102a1f9c370880085ff15cc2b2838906f6199c34b896f248906de06780fd0306061417f834b06920d3c49d894f07ce06dc330c56506f61be20dbc1b707120e0c2b6838d0da61b5409d86608df31bdc37a86f38c161ada17fc0cf01fa06240c188730aee0e3417f82290dd717fc4bf42ff819e03f41918189030621cc193832f00fe15cc0bc879f23de0dcc42991f9026e186c4b486eb128a0bfc4c0819f0c3218d41aa863f8d8e260a17fc0cf01fa060c3758945065e0624439817906460c9c8f791f906e604dc30d89690b4e25fc3c9913f0f3e214c1c1856d05fe1b5431f861d12ed1bae0bc80cf01fa0c8c19391ef23f248e4197461d814203ca17fc0cf064e03f403f8183030a0d544c186c70c3a173430c8945016e2f9c11f82fe8b4f15dc1c685a70c01186e20d850f81e60d3609680808647060c38086ff12fe0ae44c040cf865e06240c18179030a0e0c2b6818711aa21ac1a680cf124a1b5428786350c6623bc059891d06460b7405184b3160a1b9c46f82b9124208a430d46e7844a186e42380f28a1f15b41c18185019e249436986d50c0a060c46a834d065e15dc1c68923032a1804490861b0a1e0c8c47786c38c7a15fa287c185031221ac11484b905ca1bfc30c856502f20dec3cf88390a1d198641d81e88c37061406789250ada0e0c2e0c6f90da512c630286b8832b15b41c186d30daa181435c813b8aca0dec38e896e819f060c0c288d5069a0624435832f0aee0ca409d892305ca12e406785c10b12065435d86b509720b9437e856502f20dec3cf883909621a1a2e0c2e50972033c37e8185031221ac0bc8577071a180449082290f3e0dcc09b89f90d761ad40c2838d0aee1804490885310720624435841d09720b9437e818311aa01fc0bc85c10cc21b1c2ad861b0c3a05740ac87d1017203bc39f90c48cc312e42b2837b0d86143e3f684b18c9e1bda067c6fd030a0624435818311aa01fc2b281790aee0e341bd80cf0de60f9c29c84b10b12180449082290bde1baa258c183030a235429c86fd031221ac0bc8223124208a420e879f0f3a20e43618688844715dc1c685fe819f1bf40c2818910d605e42bb864f019e162434388390f3e0656111822911ca49b449040cf8c9e01fc37e8185031221ac2b9818302f215dc2b6838d0c0232bc49085ef045216342e6879f11be239442e88390dce1a14258819507ce186448e88ef17ce1204307809904ca19bc067413b86521bf435d8183030a23541a6818910d60cbc03f8573071205e42bb838d0cc21ad41f3813b0c021a5c34c8caf1242193c30c85ef04521b9c42c885d23761e7c36382dd0a1e23bc31c891c827706140c187d71242172c2e6813b11ca16a60c485770ada061c3f085a9224200a23f0c18907060e340c380310056079c50647d78312061c15c85a30061198635d85730aca0e241bd86610de61a5430286b68cc31aec0c1818511aa0cbc03f86610cce23ec06c86b717a91e363eb91af01e11d6e2b2837b0de91bb60c4818310de08a44b045df830606144b180ff12150d5e0c1818506ad16960c18185030e222407f8890894f02e409680ee80ff1a6c2b2837b0dea01fa1aac0fd0a2e260a197c183030a061c44b80fd11190b8e37f82e5097214dc343407f8ada0e0c34d86d30312060c0c2857707ce0cbc4d3887900fe0b8c11182290eb649b453f42e3830a241c2b683830d361b4c54185170666060c4af853906b2061c456818910f21bec0bc8577071a0b8c3cf885d10721bb4327835514fe18042c484a71502168c535841b096e1e72253c56d07061a6c3698a83030e22b425c86bd0d110d560bc879f1036061c456818910f215cc1c4841d10021e742c484b90d2e2a02171c18312be14e41ac8187115a062443c86fb0ae60e240bc82e105b20b9416e8997146a2a0450882b914fe1074171869712a2193c3348a730dda29dc25390c285c716242d4822714d6206425b87e6857315dc1c685a50c0101fe2b683830d361b4c0c1818507ce0cbc4d389071506145c4af8539030e22b40c488790df615940bc8577071a17fc53f85df045210742ee82e314e20ae4207805d0f1a1f841aa807e8f1b12b425b8a77073e29aa15cc56d07061a6c369832f134e15dc1c685ff14fe062443c82290db2060c4af8185120e2a0c1998359030e22b437d817906f621fc10e81af135a265c0db8a3501b20b643c9878d057126b611482e10bde1e5a197c183030a1a8c34f832e934f060c0c2869d06af0d5c4b249a585ce0b424d1c61109e60f542aa86b89343024c000899d83c206f401785b105d6058a4ccc4f301ce113c290898d8fd201324c5c22b041125d61d183a7075212343e7497392e639042328f9e92e7118c2338e3692e30c140f944b18962186c342496fa43e1bca2a3c54702e525ae924808c92cf0144310495185e618e434c494d874a108c1d3493da31209f42bd85c78b8e18a21f2c80d09b2454a145c3d308420f5212ec319001e0a2c12e82630afa2b6c0f981ab04560d8c10183e4926f1e9c84f88e292670c640f9492988c647a248fc2190426012a48cc095122b098c173826492270004089805a91f309c447bc193048e23ce0fb88f185f607ca21bc35b035a10dc55a42cb8842184405e861124660b2c22a48e388ca10ea460c4a1074d22fe2da91ce917b) (q (ReplayFast.packedGroup 6 0x1c040c3888700fe05e430c80ef11b6142c19486c710a21f9c25984ad0972234446988d90c7206dc46383e705ba0682077c3830ada1b4c30286c30ada0e0c36980d9030a02dc04081030306040411188d70e0606140c188c70ada0e0c36986050312218c20e8187110e15940bc837b0dee193c2bf862b0c62234405988d90a0e028c17185ef1739036605b8081020606140c18101030e221c2b283830ada0dec296853111a60f9c37b86f50cde19ac464857f0d6e1b5431d863d11a2231c059825f014609045c540b98c7a043a040c189030615dc1c680b910de020420e85ff12c102062bb838d0bfe02dc2d280810bbe12e40bc8183030a02e4465850d01b203bc1f385310ab60b940c4811510dd03be06c80b70b4a02042ef84b90306061405c88cb0a1a05e4077855b05ca06244378223022b1bb48d7871f0a1d03be05b80810bbe060c0c280b9119614342d2852d09a6257425c8183030a232c2b283830ada0dec37b86f50c9e19ac35b857f0daa18f430c863b127e1fb44ad809f22b503162508c84810303640c180b9016e06140778081018a14b4298895d036e0f9a06cc183017206141c185770ada0e3438086fb0dfa25841f389650c0204ec36a4081830602e40c288cb016e16942b98389096612b425b895b12ba25540db83e701b21bb408a80810d2e1a644a886690c6624fc4a48357065a027c16e83530ff5020606c86ed03062584077818910de162404081371032089c2ee839f12b104560c1818910de061446585770ada00cc01b83fd12ad03662bb838d01b103be0c1818910de15dc1c6841d083625844aa80d98b461802062c0b70306061405c88cb0a1a062443785a502f215dc1c687e70ab6214438f91af018a258430082b90b4624bc4aa822505c2186a062c0b70306061405c88cb0a1a062443785a500fe0e0c2b68229018a186436a83570b96255c0c1818910de0364019808081b315dc2b683fc818b060c0c288cb070615b441f89650daa18cc31a895b127e0b7430e40b9818a15b41c185c10312061405b80ff10ce088c484841d0452060c06283e70df602e429985a500fe05e41ab86b50a1632e42e685cb0bde23844808caf0b52177c17284b90f3a1f9c36288370d11033e1c1856d0e0503160c280b701fe15dc1c680c50bfe2422062c0b9016e03fc2b2837b0dee1bd4327860b019e177c06280b70b4a12e41728189030a03fc433841d0e0214cc0bc83830ada1f9c41b86850c321b5435b40cf8aca0dec37b8189030a03fc433841d04521c0429985a5071205e41c1856d071a0bfc0db88f5120a036416c84ad178e17bc949868b0daa2f2c9358356818b06141c1856d0a16141c48689030c561b5205cc189030a02dc07f88670b4a060c1b8835902b6055c1a883e711ea088c17f89090bbe10743fb40b7816e15dc1c680b90bfe29fa05cc187016e22b40628a8109720b9408a8185120e062443c818312be05e4114841d019e02e4097813323c9033e0c388ad031221e40c1895f02b6055c3fb40b9819e1074114879d06e604c409a813713f202e40aa80ee819f08a40af815d02b20dcc09b89f9094d031608a80b7030e22b40c28907031221e40c1895f00fe15cc1c48179070615b419580cf05c20b6416e8997146a284415c82ff14fe0f9c20e853902a61b5434a819f0e6e193c5358517096e03120a9c187115a0614483818312be05e430c86390c6a29cc39b85110966195208ac0b70306257c03f8185070615dc2b6838d0e021bf458a8a7f0e6e045430040cf816e0d2419580cf030e22b40c28907031221e40c1895f00fe15cc1c48179070615b41c683730f2a47bc09b89f9064646ec3b98a6b065e265c3998a7302a61b5434c87370b12168c0e88a7f031610742e68081138e00cc104432f816e0d2419580cf031221e403f82b9065e107453f43498306257c0c2835906a20f9c17f8a348657061405b89070306257c1c1856d06560ccc508834b0e6d0cbe0c388ad030a241c0c488790306257c2b9817906e61e544fc91bb064629ac0cf815314e6144425980a10f3a0564077432393f204dc25b861a82a7186431987370a2e1b1a067c18910f208941148997057229fa05bc07f0312060c0bc8185065e033c07e832710e602dc2a785570aa212cc25684b7097225dc4be89691302054c0db83e706460d243cf8225045224c42d3897e869315cc0c182e105ba24c44a28639033d0c8e2b983890306217442986e90c9e1a5430c86330c7d06de2b9856507120dec332869712de1a520a9c183030a0d241a7894f05fe0f9a05bc183019e03f40c48873064e0cbc1c48179030a0e0c0a98931044a0b840db83e7044625fc380841d06460d244a782ff1302163405b91e50102027404f8731128a45843b986890e1a18640c582a4816f0b841128183030a0e0c1c68033006a04b405b80f304121d2c0c5871b0e190c8e170822506e61b9c09b834c836f0cbc1708189030603f44398225064e05e42bb838d0df60d3c3738373025a04dc040841d0dd5054e0c180cf01fa0624439832f00fe05e40c283830ada0c8c0db836f05b20b9416e894f1302251415c897f083a0bfc1f381530c9e19a44be85350dd2216c3f38355069718d436a41538306061407e82ff07ce0624439841d064e15cc1c4817902a61a5c922835513061ad42c486191982) (ReplayFast.packedGroup 6 0x1964333863b002a19fc2ef85bd1af516b62d683a48cff00546c046678cce19fc6be468184fa144233fcd810cdf16d4198466b8ed60642333c0150cb1199620c8dff0afa0f4c1eb9079073a1adc3d582fb06361e148578dca8cc708ac10e441b899a106a330c5b51b51196631f8db70cb20cc2290c5190a420f4a32cc5b51b75168e2d1865588c60d4a285c50b0a0518fe29c8db48c7714e46f04639802a361231ac45916da11bc24746338936114a318c4c10c3518760498d568c37002c068450b8a7237842ff8dc504e6142a2ffc31b0341177e2bd876d0bbb16b42c545cd8a72368a165c4f301ce0b2c1ea45c9802a35da2e3c519009917063d5858a8b5b12348f345ab8b7247122d4c5391bcd169e6ce80151ae516966de85a3802a360a2c5d1150735158e0fb88f10485155e13986808aab0c6484345539b6a122600a8d7a890f12242b384868aa309f485a87e52312174493b454fa44a0f222a3c31f0d7114e62dc853587b64742299c2b1216114c6288850b8a1614961ce87ab0f4e44343fc85c70325142e2e485c50326142c3144511a1761f448e887f9221a18a42e881928a1f0f6c22c846f1ab6024c22a84cd215914362e485c5032649dc285c7f90ed114161ed8dc48a0716dc25cc5b91bd512ce26a85bf211d12b693487a4894f13542df90e6891f061c0c280b3167911860f9843785f642ca216c67b0ce910768e68d5c8837441c1e94419840e11d21b9c2fd09b243921b8c3f100990dbe0f98207009645dc2b6835989fe01921abc27306ab0bf426c90f086a700546be4351812202641a7cd6508de37c21a6c4f301ce0fc4925434b87a20f541eb84cd21fd0d2623184651ad50cc687391d1065f13341eb83d2865b11bc13e90bb0fa2474439d910d07ae02b48c4812b03ee016a195c4d90b6e439a064c6fb0191087e0eb821e865316d43a64323891e0e9a180c2050ac50bfe2dd865881b716d406d42f58b72483a175c17f0aa50b8e0bf82e285c3075c3b242dd8b0a10da12ec09504b90b6610a81ba84ff16e413f42d388c206fa15cc2112351046e002811a81831854060425780021f52120c2eb01f1045e216811684530c642c5422786c61f72112c3650a8d088e1a1896683a712fc12b41d181320cc20b1c2f902c506de30a925083431854169419f8a4a1cb20cac52b083105e636c809905a6098417d82a713364b64266848d08ad057e0de81bf03aa074c389415d800600ac047815b85ea03e20a9c39d07ae0f4c84e8da28277064413982711ad504ce282855d0a0504c6139912b087103668e787e50c51033e33e881c81731adc35a860b0aa902de2dd931c81031834250845680ff1b6432f4065820202dc0c18185024a01fc0678be90b7202e4040818901b22f648418b1d0262300435b86bb0bb2201439387bd078e00f41ff8189030601940398b428263060c0c2812500fe033c05c80d917b22fa42dc9235016e060c0c2812500fe1af48988bf881b3060c0c2812500fe2f9403f8183030a049405b81330d6e300406c80cf17d216e405c81310276176452b869d0d3e29b209dc0b702661adc3ad41378b021a2c2d541358b021a2c2d641318312061c40288070eda4434098413383060614092807f019e2fa42dc80b90312061c35d85d9100a201c3b6910d17ca04c61cc818f0752070401840d9819e036208ac7f30bcd043e5a083c8816f060c0c2812500fe033c5f485b9017215941c483830aee15b41c6837b0bfe2fd408a86f70e061b4c60080b717f2181c08740b783060614092807f17fa1b6406780b901022c1c2b983890312186435e80b70d2a24b45808afb110a2a3c1928035160617c433f8802822b0e342dc838907060dec305860d1802043e3128bec819f060c0c2812500fe0e0c2b683d503ea07cc1ff83d3041607dc1eb80cf0daa2fe408a81310c16043a098c183030a049403f8bf50b6a15941c1856d06f62ff437b931d0e06300208ac183030a049403f86b7021f02dc60040cf97ea16d41eb81f303ee07d410583ff019e15fc2c08bf10bde45bc38885d6819f18143018c01263a2ff205bc5b71091020603f8183030a049404080cf016e15b41c186d517ea17bc09d8bf0820307dc0f940b982022fa205bc0cf017215941bd80b682030f6c5f240d98aee15b41f940cf819e02e603f8183030a04942b2837b180202e437a80d90d421a7c4c240d997d6257a05cc183030a049403f8c010ada0e0c369856506f6260c4b286a30dea263a040c07f0306061409283830aee15b41c680810da630042ff896112fe1a844c44081810201fc0c18185024a0364111856d0706060c4c486d5030e22640c280b90c56251c059809f16fd03662b2837b0d760362077d13f060102060c181850aee0e3404085ff11ad02060c1818511aa232c092807f0aca0dec04088db0d42300406cc6b5016f1bcc37b408183060614092807f17ea17bc0ca8bf080ff03640c280b70102040c0c481830202218c11188d7083a08a43808187110e01fc2b98389070615b407786d511b6142c194810f07ce1ad41a78cb90bde32bc08a84ad096e12e446988cd11b21a542ce86630afd04560c18187030a221c2b981790f361e7442a82d905ca1ba446488d90c9e4912087c56d07061b5433040ef81b2061405b8081020606240c1810110c6088c46b841d0452))) (q (ReplayFast.packedGroup 6 0x1dec22a861b0292130429d804d0112161a0a0c13b0b0e1074318834f08b2050431a841b091216d4353827304021182353cdf11bce0fbe6cc83bf877a45f21a7cdc708c6373209dc5872422161c1a686a7069e1b9c3a5863508b20efc2be8455093e1b4c36182d3040208540f982fb048e1df485a813b038206f492282cd0c760dfc1d183b500f601342728320877f161c1a683ef093e0d3c373874b0da618d404b874d0ad2103c90a4089800a078404483bf00591d36000875b040308043b283770e991d6e0f9875b0a160fcc02d476583ee081c10090b900960a9c10a81be8eb707cc285805b0856014a1f7c34d0b0e18d4361875b06e20f4c1e884e1080a01321b8c3ef06e11d6e20487d88e9b07dc10390b900960a9c953474b9b9a11bc6af434f9b5611bc6ad434d86920d3a0a9c34d239a054a399c35b0e651bb62be86ec8e0719f4223453787760e92285c339029d054e1a686e7069a05e42c386a70a6e10cc0a986d30a15054e6d58d5b1b3e35cc6d68275056a054a376c49b0fd2114a32cc2b5216114de0bc834d0b0e1b9c32c85370fa2443409d81c10dd919665a387030cee0f346d586591b511d1e41191e885470f5414582a28e6f1d1c123473386ba06fa070c24501c202aa398c731009515762ae855f09151cc615f81dd03791cb63d5839a8e3f15040b8471b8b6e1442374c4530dd2115a285c5391bce142c2884153848a42c43c185b70b721db46d78da309e6054a389c1e103791c361b481768e07054c6d486fd8eda1be62da857a8293024c005847b0292034a065c18701951bce1398dfe81970614065463b873e18ec37546ed8d4e484436181bd248a06ec1b182cd070e1bac90a46d38da635ac1388dcc8dd70e7c91585b28277064409d86d31b991ba628c848a8dcf026483f46c389360ee41d246a78afa12841d283a7129a16741dc86750ce20b1c2a48559081e039c1f884f30916113a340c19107230e443b4463b846216ca2d2c3050b4a084402545a5860a07c4100804a8a0b07d40f881bb037e077c3838232896b02642d2434d82f212d41a685051be2161c3188dc704e61a9c28845059be235943538680869b0d3429c8de70c760cc21a6c4b5069a14142c34661a21a1e1434a4505a3ea18c436186610a091b0e31886c70f860cc484486c304e616d46e5434d896a161c1a685df0a7216d46f2434d8dce1eac3d3876d221a1fe42bd893d06991b9e361827d069a0cc2330c7ab0f4e1e1484f843b087212341d285a1037a0a9c9058dc509ae3632282c39d073614141d483a5091a04c2318c57d012219841de83a50746150c25284bb0c611b4e139827d1abd1b1e21c86c5891a4842361c39d07360f5c1d483d307a2133420292e90ed620840c88627038219ec0dd92a50b651a9e2da8dee86fb0df41cd46a189ae0f2234ec76b0f061a5634381908ba309cc2e8839d0f5644343c2819311e642ba2e8c3d707a6133421d82db0f861744881413184e610e409887c3216a42240c985d107391a1e0e0928704891546844855107391a163e187cd216a199e3c288f8896b369425a8da30cce47d46c4867f89ae10ec93087c28ccf12d46d18da50b46356a330c0910b4b0b1413045a38b7246748c9450f8d7a0bf445e44b59b4a11de3308330883748441de921503c210140dd81bd254a074c2d942798af61db420d807c83a31af445e417982f2074423b84b50b4a143c2d182790b72379231fc22f0439168e287846f0c6a11642be907d21761ee485085a3093e126c31f800b0126115406984cd0292013400a8d7b076e493a32ac0151ae118fe00a8d568a1f11bc31a84590afa36ec6da8d5d0b7a002c049877b08aa034c24f849b099a052402689fd07fe0edc1d144b588ee07442be8dab0a1e368a23bc1d108b2122423b8df11bce0d242de90bb0af6050484f87bd1b32135c8c0447788c619546db441d9b56118c6d241d188ee107425a91cd03a20d34237863b8b6a37fa1a6c5b51ad1074622c857d0c7e35ac6ff90bb10520d340e8863a869b12342508e051b060adc32f807f0dae0d34703463f88b215f42378d692176428441485a3091a12846b68d57056e197c03f86d7069a35ba31dcdcd1b0618ce13885328c470adc03f45a38ef6114c0e8861d0aae357a25ac5a3083912266ff84631bdd10766de846308de10746db44779b56118c2378da5239a356a0bcc4770cca18fc0bc82798b7a12220bcc63b08ee169c33285870b5216242bd876d073642ec3fc907d226a09e431981790d7a12d431146658cfe36ea13cc5390a2209cc2ff8dc482f347442bd876d0736105485d87f90afa14e428883e90d7a2d645aa827304f2188c6e281a102f20bec34386a7106e1b743f346338a7237aa2c5c09904c111de31d866708ee14de2da85b71c0613cc33244778af647443b683d707360f4c1e883a909c213ac202847716da1a1223bc58b20fa44d48e883d707a210141e984eb09c2133407385870b1247442bd876d0736105485d87f90afa14441f4827304fa09e423b89b50d7a0bec352862303421bec36c86dd096a1a1c5a5853688ef2ddc6e88d6f009a026423b86328b172d9c2c54685809a126c1d246678c762d1c330858b8af61db41ce83d707a60f4427084eb080a013424d858a8cb30f4c28980e7099a36246d789b505f60bf40d08d9e8c77) (q (ReplayFast.packedGroup 6 0x283e6b4808f1b2d283682b80971ec128268f882429407280c049808f1e79280e72680971c4928064358de493f716d47f247d39c9621ac6b144cf899e17f23ccc7990fa527de2c28efe93eb16144f9cf09012638724f8ceff0b0a3aea4f7c9ed0b06161478849ed9d7e160476149eb9d76160c77d49e993d23abc2c28e9e93d3025c4d349e588ca4b6a4e0c9c1012e023c74149bb9376160c2c29060936b38e42c18e78936726d404789b293c73c1404b8eaa939b3be404b8ea682fb05f40bf80a693032734049898093c338540498ef893bf277c049808f1eb9277e73b80971c51277670c808f1d55276e70a808f1d4d27662c08e1c93ab38340498ebc93a738f40498fb093a3025c0478e3a939f38f40478f2c91f711bc47d49cd9c16212e07d80971301072626b884b08c607224e5c3ed0f031e0486249c984ea14c24e3d1f111ad271671c80931f49270e00a8e4a938338ac0498f68937f08144898444915722ac22249bb9f5616047d345638ed61e0c2b18192937338ac2c08e2e8e5b1194333872c936f36444358f3a936b3d8c2c08f5e936739f42c08e78935f09d412349ad9f0621ac6d249a79d7a16147844997a07e16147cc498f9dbe024470b4989a43200fa4c2d28f1f91260e75480951dbd260670b808f1d5125f678485811e0925de680809919f525c6680809319bd25be2a5817292d321ac66b49679aca21ac72640e787ae039a4b2cdf110d63fc24b1c093011e364c4358f3c92c335644358e2492bf0fb44aec1fd007d256e75c85851de52266410876b113125660478e6092af16142be8167063e4b3427c898b068a1ada4aac46508c6220a4a8cdcd10d63f3a4a7cf3710d63632498c9311b9125266af886b1c8d251668f886b199924fe1af8172927707f48c4493190d63f2a497c3ed23a10ce609688ec8297052c19c8343868607ca387c20b0651143626c82fd0b6e1c3c286492d9e4621ac6c449259c6621ac6ad492388ca118c7464921999221ac686491d82aa0f92486c1f1033206ea485c27119e52426729886b1ad5241e11f890581f6026a481c3ed19892406727886b1acd23ee52c88e491ef409404a8f6c8e6f11bc39b48f588de4b6a479c4f90d6d21e62da8ef0834f09c40c990b7048502d605a874f043902d61028001045e08b484180b5034d1d3e00082050d860ae414bc8790ad60a5c0254301a10608bc102821d06021d3c292829e91e3232427f473784ea1cda477d10d11ad239613988d28faf11bc3eb453188de14c2470c8630fa11c6e237827d0e35237e0088eec91b713e41ea48d980223b6a46bc271032123562be868d0ce12166138885889131aec24448d38ed61e0c47b48cd8b6e2142465c6670fa1232600083f107a6147c02d48c7a2ba0acc7d048bd8b6a22f231fc001040a1b0c04a8255060a015c0af863e917b16dc82848ad9d4a025476d489988ce24f234ec2710d39225e3c1876b11f1224670680911d6d223604780951c2122262da900c87cb0bf41f248879ce2160473648858b6a37da441ce1d01223b9243cc1e50522069a439c5b51d2521be15f81be90d70e2c22e4867973a394422ec21708ba2af2431d10d0f0a23da0a9c46304e6054a42ec1c100511fbe3f78e3e90b7118c1a548598b6a43a48e790a1216a23da42ac5b50b6e3f02098c46302610df6231837c90a700ac01483a903824702428c57b20fa473c3b687f5216a1f641cc484f8b6a02ea424c0e321c9118623085d6908f119434288e3099a0f4c1eb839d0f56199e8868666908b07740dd420f85fa083a41fc2fd0b6e1ec241cc275015520c63c28844903b1af4512481b8866026a40cc00115c112b626b85b907b612b48c948158b721f42403d10d264d1fee04180010ff5200e0fb8801863607ca3fdc11b02b7056c01647f784fa11bc05587818f020e723f0c3ff0fc11fb657587a48fc30f5c05d47dd89b216ec87347d99062175a3ebc27d0a611f5620c804a8f4f1aec358479f81064214039879b86d205ca3cac46506951e1e266807c8ee7119c8f347679af218ee00a8db28c37478c3e144c981f21324016414f840e25c202bc05300ae14a40a745cd8942484213fd15504fd16a690a81e1037606f40e9863a8b4b1db4877833da4ae0e6a09dc33d0a4a1692044c13b011111de6f684631bf10dc61ff9214827704ec0bc907e85df0dc4026840507a104ee133813b05de10741a68765001616e41ed91cf216a42240c8839903820ea43c3802e85df04ec2e682670a6216a209dc4770b0e00149088003091a04ec1a6809105dd04ee133813b0f8610e430d44779b4a107423b47659bce118c6f0475b87b637823a6c57d061e09941b181f48a770f541e8853b0a3613fa3a5cdbd08c636da375c40906e10bbe292829d070e0e2417782f30dd619da373c001077a00ba34cc2f30d311b0e0c2818900a51a9e416804a8c6b04ac08440d98d7a16dc06c410185f604040c9463187a214f427f461b8a6237c22ecc4d511050cf60238251105a07cc19e82a48b4b0244416829c8a4b0cf419a81f28a230c3c2d2450d8d7a1aa2244c1930bb211863fa87668403011c152831b05ce06da0bcc0990126011a0a9c5110a1a14920a4d0e3087105061b1801a8277000413390b52112064c1ce81f707ae0f4c5cd805a811305e40a9863508b215f409d81410126) (ReplayFast.packedGroup 6 0x2a6c54ec0151f012a6e43580111b45294e2da80db0b2a16b61d485ac8f4f16242c380fb002a1e9c7f285b50bde22fc3e887e30ffe218c00882671b6a294c1ff83a312ea0ea422c85950b262a360c68a8c94a716d419480bb04160fb45298d228f4f16242c3857d10d62a642da85ef117e43a43e8907d0ffe427c43189ab00222d5c169820b0652179c1ff86d7074e25d42468595101a10f40c68deb099a1e9c2ea4a9990d62a460088de48047013c21980fb013612140118a91152b004400a8c050c5a3672549cda9183218b2548c86b00221c2e6d48b470529008e01184848b2b116445f87ff0fc642d42f780db0b2a06441ca867b04ce1c2c2e940238b12161c00880150046123c2da87d10662218c1338a8f07fe19dc43f8b48951f116445f87ff0fc617bc2da83290176082c1ca81f10b2607dc546c67b0baa1c2e35d864c891f36ec61f862c8047004443580230b6a1f44198886308b2099c24782958cee0116169802f87fe1c3a011c58910d600442c380230b6e380c435858916ce0b4c10882150cee102420285870afa0004546802f12d2109c1f682950ed61db41cc83a9074a00ac38587d501ee012c266804500990a565b38001031e070401480f701ea013402584e7008b1b2418686b6805f21ac5b38677080a102431b82d30422085407d8001057e1064700804b092a0a5402290ef087a133407a81dd07a600bc1dd86ea808b00043b58783031e4a040e082fb01ea07cc059804500512a364358b6705a6084410a8677081200040fb81fd08ea335c02588c905de03dc1dd8a8b83ba00ba011c01110d62d9c07d857b0fa243bc3c28a8b10a20f5c1f683d319ae1334011843d092a3802545c86b16ce07dc0fe81f319ae0bec15f92811c012a262da83ed03fa4a82242c485002a28d44358a850b022a1e0088de6950b21ac53bc0111bc5235600a8fe2890b121446a858114ee2a0e00a8f8894ef160420d48d5982a18b446a4957983a19dc205919a91ab00446d347e79f7616047df44858022121400a87770b0231143168dbc8eef30e43168db88d1b255c2c08a771bfd1216008886b090a16d48e7907d0fa20cc485a89ab10c6116422d845f04ce09a4136848f0cee0b4c1ff820b0bd617a42f885f30d1a1b9620d85868d1b43a4850886b035e16045b0868d031e1bec0e787970eee1b943f3468d8b0221ac0fb868d03e637ec17d92808fab0004246839f087a00b43e181c123c50afe1698211042a19dc2be802307a60afc375468d90d616045b182d30422085433b8409080a15f40fb81fd19aa232402682bf893a1a3446a86750ab20afc3ea4a77996618b24abcdf7194e18b23f0cff70b023ff2242c86b002237dc2c08dfe809f121402787e0909f3ca40478e388fc31f8404787ef802a00444db47e1802a164600887d2864700446b1404f8b12161c2be804f06463cbc2da85ef117e15ec83e87e321de26ac2c884cd087a123424a83a5074e3ccc278c3a907fe164c2f2867b0dae19c2191c08f170638fc2da85ef0fde15ec3f990ef0b22133427484f1087a123424a83a7129a390c1ff804d0bca1b5c46a404f8afa0c8c02785b50bde22fc874907d0fc6427c4d580150b22133421e848d092a0e941d383a907fe036c2c983290bca070433d820b0dae19c40dd8f448b2316d41ea87e107a5013e5fa804f0ced11fe32e839903ee0dbe2c8818e809f102c0088a0e80470f341e88405081218dc16982150422008c1e88409080a1334219848d093a10f4026804f0f9a11fc27388c910c607ac133836f01ea02ca191c5890b0e10cc0478a71109e13e427484f106460e0c1c4887f053600442474323899a0c8c874909f087a12341d2894d07760132191c4cd1d2e16dc2bd90ef087a12542be8e9506461014026849d0d1a2354466c67510e70d9c2ac484f811e16242c383d507a60ffc1eb884f173a0f4c1eb808f10e633c44ab81fd119a3a5a439c3d307aa023c205840907e21bac43985b71d2e059c18f88b71367088c0bb812490e70f5c04787d110a2218c0fb801504ce07cc0f88167017e3944185821102ea012c348c6910c9912164d98a770b0221cc5fc80110c5a36621e6c3cd090921ce2c0808f174221cc19880110c5a0d22540c2b500fd29fe1dc849d074929de53b8bf1002218b46ca46378a422632011c3a507a2102420283d30afa000429b82ef009e139c02a86f5004619c431b80b294ef023c5cc8a75802229ce3168d6694e314843f484828c5b1e24205862c94df3b6c04c8eec94db3b6c0488e1294d738544418e0b14d316e452c4a6594ca02640488e7694cb40540498e5a94c3397c8159017011e16e41ed81c91e95291675e80991d6d263e4c780991489295652a8e1094bb119c21d4a5b8bfa0bdc11e823b005929661ed81c894af0f848409291079129560478ea294a7020c842807103ea152c49f4a519e96025c81049839306025c04c8ea294933b942c08ee0948b263c0498e10947f397c2c08e62947b3d3c2c08f4a947324c42c08950946f28dc04880951c5128de7a4808f1cb528be5178a2c946b3f8c2c08fe6946341942c0905e945f025c04c8f48945b405404a8f5c94573af404b8e9e944f025c7764a258b72271e3e890b1221a271a50eceed0126384a50dcecf0126383a50ccf0501263862509c8ef0fa12846707808f1d41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c2be8951072e24ac29a8a69203a406483e85ef117e479c4d587e3091a13c61d284f1074d0e5e80d83971e9d25460088591012203a42c2802308c600544a84a37946e16d455785910122008c53a4a37955e164404880e90b0a008c2198011136b0d3c198439787b6135c35087b50f76422484f92e7072d25665cc8a728c7f123426691168b2316442dc85b5156a39ea2c8c433004603a408980fb013616142c1818b0c7e25644da846314d239ec8f3832b091a3a042c883a6936b03a42c28023022618fc8e28e7c92b326d452c8e8c92070bec222463f8866008c074811301f6026c2c28aaf065e0044481834923a10cbe102844503e202fc31f41138226025419789238b6a38b2197c5850226025471784630a6a2dfc2c18e2b0cee38b41ff832e8a6b2b3451b41139c4e044c2da89588227161473184631c4e044c6af907d155e439c3fa8a37099a13541ed89231ccd044e2c28e631716160c72f805d0a6a396c33b8e6102260ffc3a78ce6959b0f6c20f4591805e44f2074c5910b720f6c0748acd012202548e18e22959b008c074859107b616e471a808f23863c923ecc6bb24110b6e84483990ffe42d43ec40e98b220f6c2dc82db002203a40488095002a2582074c01101d216242c38023159a023c4a781c714a63d32566c01101d216242c380231292071c5298e60959700446cf4abb984e18b46d845918b2202440118abb156e2b1643580111b892aee00a8aaf0b2202440118abb158300446d84abb81d21644048802315762abc0118011169a0a5255fcccd03fa175a55dcaaf14eb00446e54a3f8b6a165419844ef8a6e13bc27382ee947b005472349bf9706082c10682d31c65164607480150b222abc00889b99aba17166b48b3d052907261ff832881d3008c07485b907b61714048808f002226e40e48015147126e69868a3c8b8b03a41ed85b9004626fc04a82db0b8a26e24dfc5c5147d216e04a8e228b5316a490840e981d20244011885b137e0fb453a846312ea004454d840b10d62ade00a8fc69537022466640e98046216c4df83ed01d2118c4ba8011141e102c00a87d2941f022466249bf941e008c42d8587137e29d60488c69203619dc20580111b99283e011885b0b0e03a44dfc4630d8a20f2074cba11cfa19dc205801101d124965c58677081600446af485b8b02216c048901718c219dc20580111b91216e5cc8a751cf10fbe400831b10b5008e01185a307dd248e2be831f02ce216e35b81f723b91d7e45f82f5211245921f7c02307b616e41f7885b002a004416d875f0b0a0f6c2dc89230b8a4972491c58510d636646cb84630eed1d7e2c283db0b72023c3af85c512111d7e047858507b616e43af841f08c63a4a42dc5850b06216c00882db1b2a21ac00a8f3e90b7023c491841e8ebf16e43af43ef87de16242c380230b7200541ed8011124a0b6c496885b0f5a3d0242dc9250b12161c49687ad10b524962c4858701f6023c49287ad1ca2216e4358a0e8f5b229c52987d1031a218a3afc40301750fbe01183db0b720fbc3af853588c614d23afc0110ebe1eb42c08015077e49723d6c01505b63cfa3afc08f0ebe160400a89008ebf005448443ef80460f6c2dc886b00220fbc2e2c463083f427420f897487df03a404785c50b020fba2e2cd9505b71a848be87b5075248b2074cd6b0b02359a011c02310b603a4219823f013a026c231827501c20f5c1f682db099a0f4c4df89e51a950b6e231827501c2238c16d909f0b8a42ea1d9c75f0f5a0eca070d147073a1eac39f878501c12a4624a82b5242629f23a2d0ef105503a63a280e9152216d453b4a918046118c3bb8a77802a3f923a2c02308c6216c074897507fe1d123bbc8bf23ce422497647458b0621ac53b8745016a1ddc2da8a908eef00446f28cd10e9f0fb405d4745972639ec375c70f05a514de1ea86eb07a5127624e85368e6b00546dd434b82aa454c21d40e981d2216c2c1802308c60d2c1ff80110e6a2adc00a848e8e6b00543bb4113840a111405f811303e103a642d82b9155e008c231800106960ffc54d874f002203a455b8b6705a60a5e10a829705c21cd2074c02308c6004442d82b90b062d8c66a83ed073a20f43d580e90f0a092417082fb0e892ae60088d969537008c231834b07fe216c54d8ab5156f16d41974ab5955e2ace0088d68953706bc2c1801112010cbe05d832f21cd2a0e0088d9c90b7008c0a9885b1535008e0118a830b0a00547f38a8790d62a1a089c113060115ae8ef856b15630a9c13390b0955b023c6cc4a838b0a2a0c5578aac816b081405f80b503e12abe205887f0ced2ab600a8aa7802236f2552c0151ff92a8e1e8856d0aee06140c4908307f92a0e2c2858310d61f9c0088b6d052a37e23f3c0111bfd1d3e10280bf0e9d008e11f80230fce2a0c550c9e51f512a7e3e687ab06792a0e11f872d004526ce23285a48e5b1194396868524ad1f9e42387e71366160454149b38f2a102c219823f013a026c2c385ad10aa13e40b392cd063e452445b86628fcf211c4d985890fce27962da85ac93671e54423840910d610cc11f809d0136161c2d6885509f2059c18f9149116e26cc1e945ad88ca16b44f2485b8dca216c008840b002a3672372c6190dc91e9e0088924890b1db4877804f873a0cbc21d4023809e121401187a71537) (ReplayFast.packedGroup 6 0x17bc10583ff0bd2202485a87ff01fa334c1f681fd05b503f633b840905a6084410a857d01fa0f5c1e981f903ee081c0f581930096099c128c2bb04bd07e604a8099100223c20b7c1f91b25055e8aa922281fb19dc20485d70ba607dc35d81f311920944288869105dd029e00a80110c5a055c05380fd02de09f423782af06670f743c042af83162514157808307b611bc13e80010fee2a5c076885c855f186454d416f802205bc049815712910aae9178a6081fb00440538619031605bc0bc80930c5a03ec0ab894904fa11bc07e82439b8a3f1c62b845c81fb2abc55d8b4d01fa19dc20484050c6e250c07180e501ae281c50f801d114905be00a802302ae029c30c818b02de161a0fccaaf145d05be2d48fc882b316f43e84157802a029c472815700220564049801101f625440b781f9155e069c3e841f984e618640c58d5d08de272c0448cca82df18640c58179012625443d5827310d603f40b781f900660fb40fe83f72282038c4a041f98c32062c507808908de4274668416f83161b920acc0a70c32008c57785b50316161c01185a91b6e2abc0fd8fe082af029c011801112c6055c4b3809712c1055e472873d12a2208c3d5818b0c32161c2c4827311f611bc1ce80ad015618a420a83ed07d20ccc09e84b70765029e00a8af3014e055c008815915762abc5a682951b9505665628fc682af029c0088a38814f005405340c9809a1b2435840a78c5a2b9c00880fb10ce029c064815902de069c1388156834f16e44fd415782ae069c3b681f903f70f6c91741f983f20f5c1f68d23262a10420fcc39907520e8c0e5c3ff0175069e3b588110ac6064c15a81f703fa07c4105916f07fe0e9c250849f0f3e34b20abcfe507b6055a0bec08300ad05be3f08a350b6a0f6c917817d0b02311c621816e82fb30dc61d816f84e21dac2b188d703260abc15581f903f61e5a0accdb51b7a36ec2c0818d1b71055e91788d28193029c3168ae70022219c138809301f6062c34e886b0e7a1db448484cf110a11a41f181570b6a17bc07e812f0192251a0abca251401029e573801110ce029c42c848e814f18b4573801110ce024c0c5812f014d03f60c1816f042a0b4a053c69d0eda1cf45578271031624244dc8587099e11a41f180fd01c6035c06480a70b6a16dc07f915f1c06170c2798a2881fb1a743ab8aaf04e203ec0ab81c103760b6407e816f0bde251a097c525105a0a6a07ecaaf0afa2d9c09786770efa102420290b50c6e03f40c9810b03fa13344b4844f093614da0abc8d70ed242d485088bf025f2abc2be8b670cee0b4c20484050c6e03f40859281099a3804250844e81fb08545b382fb05fa380c07489a2819309c40be815702b2038c06b80ab014e11b409780fd0486069c3bf877d03ee07e43f990b503e2235c10581cb0f3a032438085e716d10f8e1d583e3073126e65578885910a271a484c5810b511246250849d0922113a433c0931212160448089b90fa62c046ae818d10cd2c06049886b031a35a24dcc09312022abc4dc4afd8942253a48bc12d122d2bee00a898495cf0054570cae115e62b9a57bc40d080e013257ac4a3081a0e9a579c5b924792bc62f785b907b61c5c1e3820b0f6a07c40fb82da831b062c2c485870b720f6c3e8885110c614e40c6859495df37bc576c86b1fdd2bae0088dee95cf008c0088ae715d33f844358de095cf008c5578db71bde2abc5ae829481d308442be80e9093a0c34365804d09ce1ada570c0230022266457085810b523fc2570c86b1fd926666f685811be118b600a862c929f0e9c4a6857d129d11a61d684690735253e20489988c5b008c316894f14062b8456f8f3695c3008c04b8fc915bf16e4465494f8c5a2b7c570809315ce0044512894e95cf00444b04ae18046026c0088962938f09c44e34adf8c5a025c04780110046259c512886b1b8d28961388a2495b30f6c13fc76d0f7a09fc1cc462d8c5a2b6404b8f3b155e2b760088d8a95b3008c56bcfe113bf2abc0088db68c5b18b400889de95ab09c456b49df93be3d245578d8c93bf008c4ef827115aa2b5c7b04ad584e22abc56b8d9693bf277c5578d9301263562316c0970046004456a8ad918ba28bc3168dc695b321ac1388def15af16d44e34ad5811e025c569ce7715a32abc6b24a7389ae29ca55ac3dd07392486044892094e716f45394a9993661a720aec15d00592a2e2de840313f929ce53090ef24c627f2530c5bd0af5296627c83d29313084407444ef89de10641dd80f71516012a4a8c27310c524ee13a80ab01ba091245cc00103ba22e2398c187070606141c4829d0165151e38284f90a8d008e3988a590b6a16e40118a768e6329642da85b900462a621f7c57d07dd1a3600a8db48a6b07f440140e9842a1cc2011c0e908ca027401189510b6a16dc0088aaf153e380c6e5910d100244f404a81f70456365c29a832f1006335a29ac31b16ce15f46d48535031e064c6ff868d04ce071c12f848f0e0e0b1415d853f0d96012a401c3ed025a26241ce45358c3236a449d808919ad141604a8f2f0a6a46244018f76829f14140a7821504224aa40254a598b5a03a251bc63d0d651fb63f6839c92a303a42c8c465066114d623284851042215a074ca370b22024401180e90b720e5e2da901881d303a42c180230b2202442c28a3714c2)) (q (ReplayFast.packedGroup 6 0x26c2be82bf1a06109c1f681fd1172012c0748f150dea136417e931d0faa3c4c1d2867907520a9c1cc9113049103a633b8405081215f4074830d0d961c1435942bf804616045e182d3041619dc1ff823f0866026c15f84ef1e264c7478a445d8046117450c8a1b0c32160c15741f9836203b455780c901f608fc011858908da18642c380bf03f2118c10f8aaf00023b4c70d8bc7052f0ae414b890c83f3008c50d852512e207e42da81cb87da072a236c1b101da032401184b708da1614285446d8b8616242c380230afa11b47698e1b178e19dc1698409080a084410a85d30b6e3c6c07484ef0e0a109c45c804b061a1b2c35945d381f6008c5e385cb1a0a0afc2778f191e36136417e87b08b970fb40fe885089df0b4c10a8211000213ba2e1c5890b0e008c23683958b6a1f4410f87ad10c60f5c133839507a112de0d880ed019203ec0118a1b0a4a27d425b45259e0e024c70d44b78b12161c01189d50b6a1f444318267052a008c25b8093177d12de45f9089047e008c04d8b7b008a19dc1cac3ff151d06c60d8839501da2abc06480230606054c1d985830a4906c60768395155e032401184b708c606c42b5c0131b0112de5578302872b03b41ca8023155e12da2b1c43d21f60e6225bc5250b0212da292c0131afd11764be8a19012627621cac0ed155e0e5422e8585004612da22ec5890b0e2abc01183b3038e004c51f8d808767004c6b9439581da2abc06480230607004c18140bf816a02fa181c61d1af906c62da90e923ce428424683a5074e0ea41ff80db0652082c0d881f505f60922076c0c900462784076818b13e2118c77e821f8b6a1dda076c0c90046278475d81531dfe160477d8efd14a616d42f788bf0eee1eb43e887e30ffe11641ca88630b26099c54640c981f608fc000809d0606117455780c90c3211bc13a89cb0a4a160c2b180bf07660ae448681f904160ffc10f832901da354210fc2b9047e03ec04e8aaf0c3202fc2378275139600046a980ed87de1cfc05580ed043d02fe1028445017e07c21d9c56304ea0ecc1f789e50f0a22ac69443b39fde0ecc692456384ea11bc01180450f561e148de8247054e0bec0f98445033206f467c45258c32008c4e48511855e3ad2064c45d06060324011818b0b0a27bc285cbcb1daa0a5478b40c9813a03ec11f809b08ba0c0c011846d01921244157858110b23c3a248ced50b023b42064c27111a61db40228459004615f42c4858710b23b4c5e3867705a6102420284910e0a083c78d894f09e6126c06444918afa1242236ceb513de2eac33b82d307fe1c3c7604045873a0e6c1eb83a9008a0f4a22ec02308da11bc13a89cb08ba33fc2228efd05f628ca236c02313ee1176011845c860703ec11f809d0606026a1f7c465153d0c0e0d780230a1611bc13a89cb08da160c18182b30a22004c10783ee8a233bec67f8f01040a12840f883a704160ffc1948efc88db008c236450b804611b40c5858513e2133e55784b78026360a236c01308ba2abc6b988591b01117675d88cb0b6a3bf21f7caaf167e361457e8d8687d3004c6c44023802a2bcc01143038b0602642378275237a1e0c3be876d0fca0e741cd86290752172c1d183a50606110425082cf14990d461068328860308348b740e7856e399205dc0bb012e02646c640bb9b2602546e340a7874e0ffc17a404588920e92011c0a70b0a011401180930132025c0088301017626dc7e38fe704ea11bc4e581a706a2348a05dc5850b06026404b8aaf15762d246dc8dbd1b1609d433b848f07fe16d410780bb01ce3702180cd5d155e392a053c045014e3e04121caaf15050116011809301320fa42c1801108ba01141808931013221ac121890d1b9600bc0fc430184ea11bc04b886b060236446f289cb0b6a0d446684301921a21ac2c28583012e07e41ff846d13960fbc43585850132024c04b820b042a0ca466b8205060211121f7c0930132025c5b183ef19a911b66ca8b430dd6365a022c5850b0621ac6f38b6d1bf201146ff445d8b0621ac3e98901167a35a4022c04503f10fbe1698205088a02fe05f83019192142c18043e98046026404b80a707d20fbc30c846f002224b44358d9f04ea272c49043ef814e0fbc008886b1b462d1c6d382951b510fbe05385890b02255c4dd43e98046024c05387a6876716d41a8c90321510bbe6b280911b8d0abe2d4858683f30e3c33b4023804607e457082af07b616e4177823f012a261479e846f213a42343d284cd09b61fd41f78ff485df008c0538f830b720f6c2c18fed1f923fbc2f788bf114e02ec85d90890ffe07dc1ff90a10ba607cc1d182fb07524c5c12342af95c218640fc83c1014e008c43582af0122121c00889ad06a2160c15c832f0bfa1d6c6f68def07ee17bc55442af90d607e41e080a7004600444d68dc70b061d6c6f68def0b724a840fb856a83f3008c56b80a7004600444d6858310d637b45ae8de1052a37ba0a7c5b522dd029e0a78023014e004400a80990b7207ec5308aee82df09f42378332829f008c05380990122004456981f908de09f430c818b002a0264574809101322b4c11f809502de2abc6db809916ba272c2c3814f19a507e600a81f882fb0254048800103e60c140be41f98046029c008809915de2ba42da809912ca02445578a711b6e2d744cc82d30cee) (q (ReplayFast.packedGroup 6 0x57e12c82570406057a22ec5ef0c5208c401191cf21121f8c22e8fa5202a094400082530c12183c0d5905916be416a314c23101f6032604e80c88bf7148422745e787b618a4225857e8463179c11885fb0d230264011857f08960e9c2058a75043d17ee2f38099004617ec2db85b90afe184480f45fb8bce008c2bf80990896181c1d285fb20360ea447a45e78046179c5278231089a16dc2bf844b074e19be20586379e3618b60088e02889b008c2bf844b089a0e941e983a925f1179e04b80230bce03f42db85b90afe18447b340fd8ba6179c011923d01f918a698183a481fb025c4e680fd056a04348d88f628bcf008c2e985e70afe18442258607014e3c0c77f8275041d18760088de88bcf008c2bf86110896181c2f385b70b72324c8358faf08de09d414c89cb1a9d179e1d283a90bf6179c15a8ae3021a41aa2fdc3db2131179e836906905fa1cda2e9c0230b8718342bf455183ae145e0d58ab1037914461cc83a90741142e17e90d889e300547e844ef9d620ac47a244b7a1b20acc17d90b103ea099c10589bd035512b645f908908d9124622e8f90846322fc844823108db008c2bf844b089a0e941e983a925f508c62f788bf211216d483e89ab0fc605f4118445d87b60e648aa82f4846308c4128441b85fa266a1cac1f703d90a5e00a8ec684a3008c2bf42318b6a18442258607074a0e9c1d483ff07320e6c2f283db08de41a436c906a82fb183425084f082d3381c0088f1e822704b447e40fd9eca025c82d40bf8bfa07fc11881f080cf3ebc8a58fac80771df43f291e88047008c05f803b00ce03a652a8091012a382a033c0bf004600ec4c780fb00ce02440748e190b0229ac5578d570026106c70740e980ce024401d802315e63854048803b00462dec5578d571c36004c14a8e0e80cf02fc011803b131e019c7708581110629a476e8aaf1aee004c20d8ec880cf02fc0118bb315e63b745578d7700ce3b8a01dc03b08b9022688683ee807703a407e84ad0076008c0b48aaf011200ec0118013022605f42c089e51e1d05f60c582ae8227119424881131da10226232818b1afe16046c1827d13960224663416988ca00ec0118efb0b023bfc089c5510f861b1a074c3950076062c2c4858702260a5c07e8465004615f4009817d178e3b4c33b82d3042a08440b4870506563c6c18d80e90d66012c31e825082d30b144c4830502d10e5614b8aaf01fa008c4f28d80852f0e5407e417d93ca03f60898099017e008c0be8aaf1afa03f44be82970c32004c20d8ece81fb008c05f811301322efc0be821f155e35f40098ecf0cee0ffc01d818b0b12161c2f785b5013a026453880bf00460b4c105916f1022202439390b50ffe03f44bb81fb825a257a0bec113013200ec05f8023031a16e40fd876b104205f44be918910ae07dc4008f0c82fb008c05f821f0076008c05f818d0b7207ec40283db013217bc2eb81f703fa3404578817d080635f2089c0fb013a026c05f80230076044c3eb8a48822710cc05f802317662bcc0c68aaf1aee087c033c013052a3b2201dc067004600ec05f8891131e223475180910225019e07d80bf004600ec4c788910b0a220c2c1843314d211b40488a6b090e38645578d571c3617bc55780bf004600ec4c788910b0a25542c1897507fe102420281710bf625e4033832888db02fc011803b131e22442c289551dba19bc771403b80761172234c5a30089117605f802313060cbe4f28ee3012a3ab2022cea7012a3b7201dc09d017e008c07d804513de1864237845d086612b404d848713d625d41f78aaf08121ca40b884690b0635fc2c1846f01f60274011832f1a06052c01d4469804635cc009851088bb29142c182979dc20264782404581f602742c480450866119404d897507de1ca414b86190b0e121c1ca8aaf081227940b880231b0203ec04e832f0296341401dc12d07da00ec02f88d0872b12b401182ab93ca3bf20fcc0131d99011605f8023148a07e423780bf0046011429c818c839716e41ed82aa808b11bc04e80bf00462abc10f85b5008a3b7c5df832f0cee072c4bb40458dfa011210fcee301323c1a0fcca450b0a269c04c8ee4831b3b7404c8ef8817f087c01180bf03f226040c689dd0b02054c193ceaf011e38720c6c023017e07e40c68af313b506360fc8023031a023c10f818b0b12161c05f8981072a386a0c6c21f031616242c38023017e07e44c08ead031a0e54753421f804602fc0fc8981057e1614193808f1c3a118c10f8e1a864f008c05f81f913020afc2c28eaf08c6087c75642bf9c1a023c74f41f983f21cb40fc80bf004621640d841f983f2119417282bf03f209d44d9882124ee1af41f78785048e0bec35d8433013a08fc011857d0136279477e88f31e350b962dc8acc857f07e414bc02313ca3b042c28f1683f302fc0118a2b13d2008c05f858313c604f40d8cead012e3c1a09ec27508de16d445f90a90e7242243f280ad015611a41ce86270c520c9c28b82e507da03c4533813c817f2bcc05f40ed813a10cc48340c9847e026a05fc1b101da2abc06480fb047e008c0fc845d08660afc2c280bf0b0603ec11f800101363b445e18296857f008c15f861902a6161c20d8eb4857f008c4f68491055e160478780230b022f0c16982150422082c33b840907fe16d407d823f0866) (ReplayFast.packedGroup 6 0x5407680bf0f620b944ed47b18b460aaa3c5c0131af503b600a80fd017e16ac01180ed0f161ec477e47d58f423bfa3d8c5b520fa44d43c8c5b50af643bc33f8f0309b21fac17e820f0a1a11644cd86a904ce3bfc78086bb0c06192a3c5c0ed00463bf433f80010b6a1f443b8914b096e3c0233fcedd01223852076c4650cfe03b41958f0281db03b4232867f013a03ec21980230afe20ec309848718ae0a641fb8d3302960fb409689108f03183c04d46c19ece023c740450fa03202547b042d79ec6023c73e428189b2143a07ec0fd002a3b0415f80fd002a224405f87810b6a41f42bd913521de18fc76384d90a1a0bf4195820f15c620343d886ab0d52116c16b86dd0d820a0424c87910f1518fe011857b0eda15fc3028ec308c6479c31f90e68fa714ec1d347ad88c624aa3c0c0fd017e005475d85b90f011e9e799808f1c851e9679a808f1c891e5e71f808f1e5d1e061ed86bf09ae0afa3bfc77f0122216a3bfcf25011e38d21fdce3901223e4207ec13d1d8204f41fd80bf01fa1dde797877710aa16b23bbc0951f2a119401184f90afe0f4c30283d71f7e1dbe13a80e087f702fc232801512ea0ffc75d85b907b6422c8c940fd817e03f409e846512ea102c90b413d93ca02fa07ec0bf08ca19fc55040bf827a03f405f876f07f6008c01343fb804600041fd476f827a03f405f802300023ec47c181e7877a07840dd85af005a10c4952413d827a03f40bec015155e1cda09acd65011e364a013c1e7077a009c09a86e6827b04f40be85b9002a27820bec1af01fa05f2058c4db0791009e0f3802701621b9a09ec13d01fa02fc75e800124b23c12353c01116b904f605f80fd027a008c000801524b20fee64b866f1fd904f607e80bf1f6202740118001002a3e0c1de899c826b058c2d840fd81fa026404b8093017e008c0008a4f027a27547058e111c32386c71081350b6a0bf450d90d90b86387a09ec02301fa026404b8093017e000409e8e23138204d439c413d80021a9c07e9259027904d60ec876f037a06ac0d483fb06f615dc1c4829f24da04d4166413d8046293c04c80931c6a3914382813d1c651a9e07e80bf13a6024c000802317320054727866f8aea476c0eb8443037a06ac11583630d4d03f605f80fd0b6e16d42dc80230afe184422583a70cde008c2bf844b0c224844831466d891a01fa248c40b242903f622680fc84a309d433640fd84a2026404b80bf000203f4792925914a1094605f8251247a000424892591df51dbe8ac81d90edd1d6e416801a8923000492c84908e0b0ac4571449191aa00441798de2860319d43388873074d094604c923d239e42242488ebb0022368c1288ae3054e0ac455e8f8084a33ebc3088250827b0ef44d040bf827a16d405f8705017e04f42dc85b520ad094e0088de0817f04f42da85b7017e008c0498a4f1d2d057e2dc85b7149e3a0209ec13d02be094c1804705955e2bac783430182fa1b94180927c8dcb2abc37e4301a0fa26ac00a8bbf0cee2abc1ff83011af9154657d898e82fb05f400a923d1df105f691e8fe082bf04f405f89d5002a3e0c372813d017e27544e88f2b002a3e0c2bd87bd13fe008c4e283db07920f1c26d915707fe15fc8a583a3074e18147db83a9091a033c7da413d817e008c09e815f02fa026404b80930046000438285511c4d1c1601184ad149e02640498e1b1cc23a5c17e92410afe179e3068e9482fb1d6c04985e70046024c04c8a4f046241f44d591cf0fc617bc0be8705143638442858e1e8e0b02648e787e320fa26ac2f7817d0046024c52782310e0a070406d83a907460ffc2f286d9002a3952382c023000206ac133820f1479057e04c80970126275471a8e231c7e17bc45f8a4f20fa1f8c72289ab05fa05f49208e42827b02fc09e815f0e0a1dda191c093247a3854049923d06451dde04c8093004600042a88e608e0b026483e89ab239e1f8c01180010bde05f40eb81ab037a06ec416929682bf024c011815f07b61c143adc9810e7300545014705a126136c52782308c530d8437b45e79c36005472842319cae0054710415f9386385209ec093017e008c2f38e38817f008c118815f017e04f42db85b51f6641d47b58c9b0c524b3418f84f905323fbc10a83d505160f4c05c852707f918a600a81b0827b18a405f8231004604f43724629a39e422405f82310e0a3b3c00886291b6d1c1638286ea8e6f004c6be4705a39e4224314c40b07460ea41cc83d70f11145e7b58095204502fe0af80bf0b6a0a562dc8a0c817f057c118829504a602fa179c21723b5094e011813d800215fc0eb81ab035206ec28b82d9105a094c62e801a817f008c2bf813d0b1202fc01182f31e7a3f847f78c331fe63b3c04a83db0bde0a641678fc907ee0ad452142f38fa21dc401182f3002a260a179c001002a12dc785413da39e4224301860f05e604f47f0925b1fe104f600a813d03610bce80a925b204904f600a813d1e110a56118923d1f49095e325864305e607320afc0230462095c314870501f615fc372829502be096c309856d0aca0d6214acc5d052a408a382c23104ae2abc37586fd9b6e004476746eb80260d4a372cfb318220a52364cebd002a3e0a34ec0151df1095e31482310046095c2db85b90afe4174309901488bb3af40088da484af08c422e923d20ad)))) (q (q (ReplayFast.packedGroup 6 0x9c5088af313b61f842da87d120fa0cc433089ab08b2099c1368269016a0b5c0c38185091302cc5bd42d78cee0b4c0b4c3ff116502d63f085b517aa19dc16983ff041617ac2f486fb0dc21b8c2f885f317a602fa033c169016a1224011857f004e05a403385ab016a0b5c302815320d10b5e16b8489955e00540098d8485af1e9c78040b580ce16ac0b480b5155e0b5c76b8355802236fa16bc16905ae004401182d706aa00045e7867705a60ffc105832903ce3c4a1aac0111e310b5e557802300022dc433b82d31c020ffc105832903ce37ea05acf011fd221ac30e406782d2074400a816900ce07444358011016905a601380230afe182c30182d70b5605a40a9835509122abc00987051b05122655780131c0d0d5677f870520d505a616b85ab004615fc305802702d2118c13989750f2e0d547f5840b08ef370420fc0111db105a616b85ab004615fc301860b086608fc20f81690b6e0cc4557860308ee1d2c0088ed488ef116455780fb0c06009c0c5802300021e04398867705a60ffc10581e708ee004478b83291e2111de6ff832908ed05a65578168883f3f9c5438efe85af008c2bf86030c16009c20f848902a60b5c55780130c7d1226013867102a61dfa20fc0230afe180c3058027091216dc338841f1006118c13986bd090a208493b48038662008c2bf8603064e2abc11dc0110475107e20f82d70f63118c3cb467189aa19c2244c77f08c61e5c244467187b616e433847a78e0a41b22cac1c70b291e967ba808f1d251e5e01385c184e604c4330848d0b811dfe74d808f1ef51dde7bb808f1d2d19c62b183ff078a1ed43dd9089213e0e6492a843c8ac70e8c1d383a9091a158a31fcaad1ad512de466867089133d1c0478e56883f392c0478f3a883b099c244423b88c62ab41a441378d1604dc2d8823b24550b9677380911c3d0afe76480911c1d0a0670d80911dc5090e7e680911ca10746758808f1c3d03b604880951c4902fe22f845b0f3902d66b6808f1b3502be33d91a280cf3d140478e54804f03b40578067004e090c75a40af817e02bc4f2802700ce02d209cc0111d8102be0578027155e019c05a813903a20a040088d5b1b5a36bc0488d9f056a2b8a140c1d10b6a009c011857f155e019c05f8605002210cc20e892b1b5907460138aaf004615fc033860f159602bc05f8027004615fc301914b0b6a2abc0338011086610746d782811b5504e605f802700ce02bc05a85b5004615fc44881391d8a18fc763817789b2106a09cc8910046452c3018ec71d86136417e846303a102d67608011152502be05a85b5017e16b405740b5804e02fc05780670eee3b02057c027004615fc03380bf057e1dfc3cb85b5016a1e9405787a7092a0ad4092d0bb105201fa057c797000202bc5ec82d30cee082c1ff832903ce273a057c797155e12dc0478b83137e0b4c33b8211042a0ffc202840902ee0ca44e780af14fe012c026830b028e13a409240b5857e008c8a586050f4e24ac2318973011e3cc2033c02701da02fc09c82e500ce119420f802313ca02d23a7cb490532332a05acc3f053234a2033c0bf004e03b409c82e501f610cc011857f155e1ec4204806701224514307860902e2383c7288d5d1cae395437784871ca6055436c846312f5019e3d883ff155e04e417280fb0866194c4018067013602d400885b51b721d3c66540679006194c17280671da1200e172848f8ad6123a3d8caa30ced019e2da802305ca000403383ff0652082c0f881f7040a229c1f68cf88f5b118c548464b8d76192a033c8bf0bde1f8c3ff90bb213e019a3b7c203235504e609c87f708160b944f28dbb0ad70044769413985ca28445578139011e2b7209cc0111ab9019e1d183a70752123409c856b0879009e03382e5017e03b4033876f004e1eb42d18a108f5b02fc07680670b561dbe0118001027e009c766441f804600043d8413d9c8e023c79b4027804e04f40118001027e0f6c2dc85ab083e118c92e883b0ede023c3128e568edf18947a3466f892a0524940402785ca3f9401382e58002008c09fc38f0cdd009e09e80231c960b942318fe7027e07dc1028d2307da229c0138fe285cb04f4725808f1e7616d4011892b1fd2452c1958fea827b168c09e41cb88ca1dba09ec9e5027a008c0008c8b0cdd04f64f28fe480cf019c09e8797017e16ac0338fa8827b019c05f846505ca3ea2033c067027a3aec15f83db0b6a470c05f406780ce04f40e5884e896f36240478d5a87f7464c26a893681fb180c1184067817e019c09e80fd0b6a47141fd8faf1b460bf426c815502161d4c83e4067804602fc2da869b0afe18148e2802300ce1eb47d54025957a275c1638173004a0e1207ec5b501da02fc43591c51f0103b605f80fd01da005425b47f788ca25d23ebcee9012238822b5c4cd07ae0f3a25bc4b7155e15aa3d8c9cb224e200a25bcaaf13ca1ec425b46bf8d7e023c0098d708f63024435fc0131aad12de011857f0b6a1f443b8857b0eda279455780010d7e02d40098d77198e12dc1f68d85073a180c2318d828d7f16d43e887710af61db401180010d7e0fb4009839d1abe0d2425b86031ad91afe0098b3d05323312118c68b0c9103b600a80ed017e03f43d889db07b616e40d787d708c60c9c41d86bf09aa3acc04782308fc3386c0478eac8faf) (q (ReplayFast.packedGroup 6 0x15fc013806704e201e4330817b01d2230c04e823f0136062c0978aaf04e2000464d907305a619dc15a8211042a10148af824503ee07f43be81f302ce354c85a811f230a244c185861711ae14dc0298175009607043f483bb12d60be4326417b804e019c13886611046008c2bf80792296180c4618135a0e2215c83a40e9918606c203cc05b00ce009c0c5802307de443407481350afe01e40bd9285012a18242828f7482f72794033413580b603a403383ef221a119401380230afe121409e81350b6e16d444c902f0c0a40b209ec0230afe096412d81bd260e07ca09ac5ad00cd01e6074832f00cd01a615882b51fe5016e02d807900ce009c0118069145a16e41ed8517027a04d429c857b217611bc3b6882911ee0e642ca83a907460e94246817b012a45147b88f690e3a188c7b7417ba042487c09b90290c46409a0afc9a903d904f602d806900f2004443580ba826b3cf404a8fc880d3016c03c8067004e09c409a8a0d0b6a01a42998fe080d316d403441358b7202d43e840ed84e2275c55e81c1054e03861c888d680d3009c4e3806680b701e4033805b00d2168c033406993ca143a02dc06708ca009c138806901c20f5c1f683db07de09c4000873f221a1e140568193048a04ac0fb82b100b6348a03cc0ed139a0f6c2dc802700ce260c1388023000204d40d88ecf002614e43e8857b1afa11bc88687850eda3c2446b8193048e0e642ca81c103ee0bec1d489e303da0e8c2d885af00da01e209ac0ed139a16e40138067138e260a098c6610fa103b6033846901d3019c1f780b5804e199c0334069804e2a64033c06700d210cc0498099131e24940338069012610cc011815f01d901a603380b50aa2008c0348131026a03a404880fb0afe4514557860f04b61f4c0fa83ff041600446b48d6f016e35b2074c067016a04c407485b5027903a609a8aaf004615fc0338069016a04c40bd833100260d3c30180e882f72abc5604135826201a42d580b500ce04d209ec015048504d655b8091138504c603485ab016a019c01182bf0cfe0a042da8331002625542bf8aaf0c1235da05ac06710d602d44c7801105dd02d643580230afe04c400880b50122183c3048d691ada0d242da892a816b01a409880670022008c435857f1b9616d405a80e99b9e24ac49c834f09b203a205ac13100d2019c2d580b50022008c2bf860310d626d205ac86b002202d2098c06700d216ac33f80230afe03ec14085b502620b9483e83311356255430287d30fae102426c82d70db21bbc4cd856d030a060c17d84ff07cd04c62da80670b5619fc011857f0c06255419840eda47a2992012c025074903a63028dd0816b37140488d6280d3019c03480b500ce005407440b581da04f2034c06701d221ac00880b5012201a205acd5f011e3632034c0951ab1019e011857f016a019c0498611089618340538069026216d42268e7f1d02142c72541319ca23a5c74a85b70a1501a601380230afe019c303809300d208fc4358ab3026211b400887ab0da61982098c5b50645019e05a80230afe01a40338027026a2bcc0bd85b502622abc4ef82b10e0a42c40098180826316d47f082b10e0a41748588605026105ee00a8fee826b21ac09a817b15d600440bf41819bea09cc3028df082ff21ac011800116ba19dc16983ff04160ca40f38dec82f721ac12941358b720f6c008922f14c237ba05ac0230afe01a40338027026a024c04b860d0c0e248c05a8e2f02ef0ad436d413580d2019c008813510d61ce2098c27320b102d605a8093012e38c205acf6f011e3a1a034c06715e6278455780690606286a034c067004e2bcc4f080230afe01a405a809308da293c5bd8e1b1c421e8c3f982d6816b08fc327884b13023c1c2da87d120fa19844d58273016a1a6c17e86d905ae266c1bd8383030a060c26686f106420f9a05acf0d0c0a27ca034c57f130201a42da80b505fa02fc30190b313e502fe78580931c3d02d605a8f0b0126293c74e40b58c1a452c78640699e0e024c2f34067804e02d40348067056a125407985ab06e604c401180bf0afe2abc0bb86050c5905de55787e681e7125409882b50b6a24ac87484470af642c4851845f08b61d0c84f86ff0eda09a421e84d3020603ac0bf80f313f247e441b87df07c61a2205fc57f20ca18148334069816a03ec0338433004e008c2d580690566054c571857f017e133c30287d30816004c6c340bf9dfe18147814069816a16ac07d80670866009c011823b0b6a43a40a9884102ee15fc19383310c3a18143e98bd507fe102c76c802702ee16d483e89ab0fa21cac33082d304da09a410585e90bd61c042f885f30dc21b8c05f817b030201a45ba461d804e054c76a8023004e02d42d5823b02a643a4420857f064e00045e5867705a60ffc105832903ce3c42193ceff0c0a1e4211dc0b500ce008c2bf823b0c0a3c5c3d88ed284773c6c26c883e816b02d400a823a815f42c42238459015d08ee05a8af313b62abc35f40b580ce009c05a8327092a04c492e886b0f4a16d411d892a864f02d450887b1064d02d6011857f00ce181405a82b5092a2bcc30e85b5125615ec85d84472162116487788290cf6099c21e807f0c9a1334360817507a51876011857f0c0a019c05a8495056a1ddc2db92410af642ec8778829087a1a8c32f40b580ce) (ReplayFast.packedGroup 6 0x5947c54391802a36fa180c4630ba200545348fe884b309640088015092236f212cc01504b23f9a0a9c5ab02a5096600a83bd22fa16f47fe41d989ae0bf42df83910eb209620a9c1d90602054c484914a82a7054c8a585831539054e0c581532296160415741538b12452c0a9801514690d2e4eb8217015a105a180d14b0b02160c15783010b062a52180c5810b060abc5578581004a000c180846508c600540038e52860300442e880151b79095600a8a82846310cc1ea83d10a7613341eb83a108760ea48d387c283b303ec219823103b2419c1a5862c83b308c40ec85810b06095483581531f5d09562c085b504aa4bdc2be83a50b3a0c021a5c40b0a76436a118c1d90b061624118834b146206c47d4434b8b02160c15782fd09de118c4268ffc84630bf40ec85810b0616242dd881704620abc51a81b11f0108c62c08583055e2abc17e85bb102e10cc3ee92110e96123448e41d98926076483380110922380a0ecc49309b20bf411881d906961fac3e387cd0ea609621a5c4630f4241920ecc1d908c615fc55786030fcd076617e87eb06961f343c28249054e06f40ec857f155e2a4c30181b11bfd08c653b82fd09b213bc22c8463154a16dc11844ef85fa1fac3e6878504920ac41a584911b750d2e17e84d90695124e27784630a2a124c3d0906a892709541de849284ab124412a4517802a37021cbd215077a078400383968463180c118848504ce1aec12388310d51145636285bb11b9143e2058dc089df1b142774505802636ba277d0eb0871124e09b83a288ff180c322444387fe1e52171c7cd0f56057a163c73b0e7a1da41634233854e11fc0c741df8716085c02489d703e20c5c0ef823285b315d41c781d7088607fc16c42c78f0623e20e5cac70cb902b6163821b037d02ae232827522ba072c8de84930f061df439e876d0fca02b4055839b0c4e145420a82e285b30b6402544d3856a0492267c4630ba113262f08596809f1eac3e6804e895b16d47ff44858c061a2c321447f838206e2236d0a1021511a655e89d70e0e474a230c2b51145113627f83d28897151c96643ef802a3faa1f3cfaf0b763ea21f2c6d90d4901fe24a807e8787238c1e1839c87c716f449543bb856e04921ccc5bd0b7e40ba14ac5bd05290e5e0dd8427005901fe15b807e8723135c3e687bf23010df626a88e286db432c471435990621aaa1abc46f06710d3e2df87d0867b0db437b432f8ee249e2196c5bf02fd052624a84630292486a193c825216a422423f43238bea17dc36f86dd0f390c5615a849506e50c0e2dd899485df038c1f241258b760492057c92b056a125405742e5899a0f5c2b142d788c6170215fd15121e90aae232840b0f120f541eb84cd21fa238a14ac4d7127101fe26a807f0e8a10f2140c68711ad096e13882450f0a0fba12cc785021509560088e0682170924071810a84a7004459e424394c2135411dc7bd0f5d083e231833c83cf09cc09841b188c60d5a0c0c8630f9905fe26a875d25a9051626c837c827b0dec2b6838306420d6205ac4d71fd501e603c85bf0b763bf203ccf030b7a3c6a034d2ab0c91019e37b86b080b711840c74053876e0fcc0a28052804f11944954025804e10cc0128079095a1a42013c02500f2019c013818b0046000405a806900b615fc557860904b607d40f9822b043a0dd4104813d0b6a0cb437e80151e1104f6575821e80b701a40118025228a019c02d84650fee102c2d6832b0b6a18da09ac0131b9502d60338027004601a48a280b5027a15fc3b490b50c121fe48e785b5026902d6033802707de443409e402580f2009405a843301322bcc55b818c816b009457980b501d31a747f040b5804a019c05a80e90b5902d657982ab00cd01a6034805a804b01e457980b501320e5c05a809900f2009c02d8af31dba03ec3e8910d0022371455e89d7042e0ba40e0818f004a07dc166873303d902d65798079004602d42db85b50afe419c3099018816b009c579807900ce16b43e89015221a3be405a825281db151437a40b5957a275c10b825503824c140f6407980f2009c033827101da008c03c8a4f004e019c138805b041e02d408f87d102f716d4833411f8b72047a0afc465009d047e3d587bf23fd01e602d823f00d3019c04e890480b701e404c809700d2016c2568f4c81770a9c336407980d201e44c1805b155e004405d4069804e019c138805b00d203b643187ab08d903a600a81a680b7016c04c80970866009c01180e9145e260c2dc83db002202ec5278f531e9a03b479b90e90af620a43b685d307323d441d482b70cda0e92076c099012e2af44eb821705d2070401282cd0e66057a012c4a115ea0092074c05b012e10cc0338027004609c40748a4f02f603b408f8245214242c4874829481db3a847588ea71d660acc076417b8ba6016a08fc2b509dd03b62df90b081d3009c033827100b6025c33080ed01d2230c55c40e991863ab2034c07900b6019c04e8027000208fc1388aaf01d2218c3d5817b02fe01a404d915f048a07dc3be81f303e242d408f831511ae0f4c10e81c107ae0e1c117839909920ea4018417f80b603a455780790e6e3b3a0bdc02700ce09c443180e9004615fc8a5860302f6230c03c8067004e3fbc09a907110461e142ab417b804e019c13880790a623c22074c05b0046))) (q (ReplayFast.packedGroup 6 0x47c5db44fd98ae31a46288c0716462e2c0b78be0894b487c2b9856d030e06241de802b000e21fc100811b0306194c90883850aca06141c1837b0dee129408c86110daa1acc17d85e109fa00545d945e1985e31146158c0516422e1c0b78bdc89fb00545dd8bc717962dec2de90a88403487c2bb856d228a0fcc2c18565031206141c1856d071a0e4c18d880100ca082427e80550bfe002c10045dd987e30e45908c2f0bde0f8438b45d38b7220ca2e8c613063609922e2c31b036d17060c48185000a01522d8c4030b7a207a2cec4650a69038613880e08b2f060c0c28122827b159409e40a1830a061c50388a1014223a22cac0010aca060c0c2856d00ca048427e458b80222d5a2bacb5100222eda27dc565030606142b6812302420c7c27d455787ae15dc2b68a5f0aae07dc29cc0010312060c0c3802b005214e45d58575070a00445a3457587120e341de81e88aa3004c2a84563a31211bc38a45578aee15b452f8383071a2b222a8c011175d151e00a8b488a7306240c388528a6f182493341d583aa06f2299c54309490fbe30a809906be0fba262c6cf0daa138c29184b4839b1a5c0e684c508a5137e0de822d037d0bc6178836e897712ec291804c86ef0d8c1ae837706ea0a9414d860904c90c2618482a085bb1f043ed84de845f08bc0f841e383fe078c0d4428d8c120a3416e40c78496026425a80c7024d14c619f85e2864f11e419343df88ce0f7c862414185ce20040a0913c8a57182413145159b26378426d8df48a1f143c28a84d709b240ea28ad04309b640c2287cf5b1eae13547aa44ef89de3cd479584d51e5113be8ab84db09b23e9225fc30f042a07d205ac0b51fea3cf426d8fe0816b02d426c84d51e7502d605a8f46896b185404c8454854714841514431884a4a92099c4310265124e30782c50cf112160db89a503410d0e1a1812088ff112c7ea8fdb08ce3922225c44b24e23932225c46f08ca3fc2218c4ff0a360f4220bc09502420fbe1b282648717080c0f9437380e225bc03a436f8c2a162a1a5c4310c010546295815086570c640f642dd85ba098a193c60708a90c562638692854712ec151430187ba0f22177c80f22861a82175c53d00990b860e0868084d707f40c9425984162b6a119c5810d0508c622588da83b30e1c17041a58b0211fa0cbc5810909054e007876e81e7183425a40eb800a4812072c5b9248502be410893c815b005456e4049957a275c024823106b6474a00bc0f30b5600440578025002e02b443580eb150a37a43d68de71076368c0728de4815b08fc0a980110159054e10b8abd13ae000c17482cd06ea1ccc1b281ed070a065c13d40ad9bd20c546f54017802202bc00b914b10d610cc6f285b5117e42240568da30b0a1d942ee40ad815a02bc4358de5004a03962da85cb20fe334200bc011015e03ec01280e5002e37aa072c0fb086604cc0578025034a0bf426c80ad01d6054c24683a7074a25346f2840f05ee17bc2a580e512fd069607d8016815b03ac05780fb004a00446f1801795ea275c056800302e6005c1c240af8b56076407580151fc63fa424a82b50f5a0dcc7f38feb0c0a08cc17d81a7034a02ba119c0250cde11948cc8e4a834b009400181f3034a00547c081a70b9641fc69141d984660764305857f004a000c12c883b002a3e040d385cb0fa2348c333800b1c950966012800301d600242c3423387de1c141638e4b08ca0caa0ecc0eb11a90396072884881e707641198011004a2abc00180f305d609ac12c82ef10761c2a177c2b5092a0dcc0128003001236ba12cc0091b5903ce557825905de0c0423282c701e635a2180c2b5092a2a7c33784390f9e443417d87c503e620940fb836f0cb90bbe55780eb1bee211c0794259955e03ac5b88dfb05a619dc10581c91c0108ce0ec8011004a000c11980fb04b209ac17587a10b0a1c2a175c025000610cc163834d153e1cfc3c282e3127600246d542e38012356a163c025233109ae07580091b4d08ce075802501f60964012801104d608cc17191990b8909e68cc8d6a846700948868785046623e41059199167a35a40e4867684d700948cc88471acd0966001840b15ea02b41d18173003221da119c1f503e20bec0fb8233049108c610b838b10de0d2a0ecc231002a2abc0ec8025002205946ce41d984b200940088003000e00146ae81d91995096620583d5099a1e241eb82ab01d6009412c826b092a0ad4230843d05f61f143e1832703e509ae8cc8e5484b34664727423184622abc00a826b15061614008802508661d2c6dd8dbd0b6a09e412c4231802a03ec557857f2296180c55384630462004428787dd1b750a56012816484d700540758aaf105e00940088dbb0b6a172c83f8cca84b346646ae41d988ca09c416390c482a70bbc1b94149877a16c2081c909020503ae0758153086605242d480ea82931604081d21524220ef40f085430b6212fc25240eb81d6054c2c0917b0206125415a8373002200546e08aaf1fd60a547ff41038b0245ec00a9005002236fc55781d91fd103ae12c8463047e054c167858908660c0424a82b5029219bc8ae8439107a00443e287c30f9a1d048448785002a0e6c122841504d6105c1d480fb074a0e8c175854301d612940818567097613f45254417955e36742c183ed0e9d0c060128301002a) (q (ReplayFast.packedGroup 6 0xe145a640dda332015400a8573071206240c183830ada0e341bd848301ba2e241c2825281bb01540c1818711c611943e68785049203740718894821301540c48183002a30cc1c286a6813f00940534059830606140128122806b032c01a80a707b60162031c01516420e1404f4059827a015400881890306066c1c28185162e01640fb81e8806b032c1e0813b014e06240c18185030e0f740cd8109054e0804445889310be00d444e81eb03d2018c44f420180aa035c0c4818307ba066c02a818510e2233c01a801103d306240c18385030a2d345bb85bf04921e0c3de83c9099a0e3c29c81228213029c1ee8108827b01540c181870279066e1c4837b0592042602a8183030e042409ec0dd01c6224a084c0550306061c4a580d71151029e02a8109014d04ee2b28183030a15b403289e70241046e2df8b44821301540c48183070a0422065c0550aca0e0c2b6837b0642019428080cb002221fc5a840cb86f60e0c19085650ada019428080550196004443f8b4c81970dec1c183210aca15b4032850103e604f408d8607019600cc2bf8383071a1c6208dc37b07060c842b2856d00ca140408d80cb90fe02ac065411b80aa06240c1811b00222db400a83851889046e02a837b07060c842b2856d00ca140409e811b10fe00445a1411b80aa004408d816100aa06240c18b3d070a00545c3411b8ae60e240c283830ada0274096827508de0a7c24588ec82331164846410980222d4207fc01116ed033600880548197015404fc011162d01560658b1900aa0fb45db405580aa000c0128bb680ab027c5dd800101962c641c48183030a0e0c004800717562edc5bd805517660a6c13880cd1752097c0918bbf099a226a066c1850aee15b409683fd11d501560038b7b176e00245d583931752033402a8465177d01560048bab176e001c5bd83931752033422c80cb07060e3402a82fb041207ca066c0cb0a6a2c6202ac001000e2dec0658b1907262ea40968055179618240048bab08aa133408487510e462572065cbb7015700142ba85c0813f0f0402a8bcb0712060c0c283830aee15b405584cd013e01945ea831b063e2ecc5d484d7177e00845bd80cb0b0a2eac14d83f304e223ac07f8940819701548bd8bca815702ac2dc805517960f243db87b50fe603348bd80ca819b16e41e0805517960e240c48185070615dc2b6838d06f616042c2929317562edc1f982db03ee07f402c8b1881972f5459f83c100aa2f2c2b2857706f62f1c20786f50f42100c5e7818903061b6443e880a815716e402a8bcb0312060c0508bd5013e01cc0388bc707fe082c1e287b70fe6202c0a78bcf0e3a2f0a04fc4cd09b613545d48bbf012e165a02ac189030a186404f80ab1632032c02a86c30aae2eda065c3890706002c52340ab87060dec0558b3f019603340508119023646e4190411b81562cfc06580cd0142046404f861907120e0c047839309f60a7400781e8823315942b680650a02023c27e40cd815621fc59f40cb81562cfc43f8b7b0c320e0c04f8389053e099c5dd8bb708de0ccc1c98ba88167128424940ab813e18641c483830166001c06580cd01560a72065c0b3013e116400382670312061c5db8029005607041d4819b023502ce04f861907120e0c15280ab871e154204fc6190ae606142b6818701662dec10086190ae615b4245813b013e2cfc0c1855100be02ac1ec409f840218642b985770ada046401980cb16f6122c239809f10fe0fd204fc185030e2854488809f115d11ce5db83ed0231032e2b981850ada061c059c0b30902024c00380ca84032edc0c2818708b211bc24441198c322c6408c8b7b04022eac13e84728aeb155c36144738142186408c8b7b0ae615b424581850706061c5ea86d10d7a11ca27ec183030a0482252c09704bf13d42cb4201830a062484141e987060dec8c580a1064104ee0c48185030e21d4434809f10c1046e1ec8550823315cc0c2856d030e02cc00584810126032a062d13d01420e341bd821d228a0c6c30983830ada031408c82c50daa14fa08cc26504be06f40ce813a818b451440080a107060e342c282090b82155c2ba40ab84fa250a053c015185502860628a4f0c22060c0c28119014222040c483850ae615941c4856d071a061c43f811b01560004004800703d200c41cf916d0dd219042ff8c51014e315a08dc87f0312031452780a103060e141c483830aee15b41c6837b047e046c5d78bbb25262edc0118165233241fc0f4829b17562dec1fa8b19038e09c41ee8990823706240c1838510fe031452780a100e2082c44083ff023641fc00a85dc82370e240c4838d030e0004049802300522e3c6388c79185607a42de82b11076043463e40c58312060c1c280c510fe046c00a8bbb178e2edc5df802514e613ec5d4411b975e30ac6198025002e13ec5ee40c5818a000c0559145004a3142062c87f0002165427d831b18ae31945f08a7318b902ae050818903060e141c4838d030e00a400181e9004606644008c50814316240c48183070a15cc1c483830ada0dec0c3921110fe0ef4329802b0062046c90f82010002001c0e082c9053a122c252864f0942165427d82fb0bc213f42f180a1177631c40628b93056202aa2f1cbf9179631f400b8c9e814302845bd8b83056209cc34040a184ea028412382b10f0a) (ReplayFast.packedGroup 6 0x1274029815c8aef008c77780230aee008c4358fd7004615e600a8eee8aef00446eb454d80223bba2a2c0111ba9150653789af143914ce734903704e216147cb44e189c2013219ac33504c9033630c80cc873f080c1cf451988ce00ea23dc5bf0c49105e2df865687cb16ec1f243118622105a227c08f08f50e2e04a9194871318441c441eb812a07aa0f1c00903c50d0e182838a827f002409f40fd8b0203f219dc33b0a310cf6306844e8307025c0c142378a9a0cf208bc237022d019e309834300cd05ce15a8fdc823b023c1ea85410e3e04740b9821903e90d2e1388da884730044764408d80560134260808c819b14dc233846f201102360468239019908f611e834a85970054683425f859614cc12f8d0e81df03bc3c9453d8a8a18a2273c53d09ce101402644f78b6a15e2079c0f3058a13da25bc5c5028217fa1c1c31915b60e0c0f9447b89ca11ec2284285850a0a24025435986b24a02165c23f0a6609d41398ce281bf1834250857f01be12dc16584e10bf50b2e250840905960e922bac3e1114d083e3b690ef041d0afe2da88bf0bde44a2102c4d9057e1faa02bc083040a015a2b9c0950c1e0c64127457181060dca293c1f30d6a149c8b1456d80e61e6c03a419f833e000a2b2c5511c2e11bc77645579d863adc13a8e0c8aa3119c2318e128a9f37242a5c0111dc1132e14d8e1085f3132c17c86968a8f00547e94539802a35e229bce5d1cc6118c72c45339a32242c69d45198d5a1d8a280c27d23d2071c403882289ff13dc1b744fd84c213de19a81b686c344cc19440ed8cea19cc1b080ec866b0cd439984df09ed13ee51d91e888db0f2c3dd875508d913de416804a898f1ed4391908089770e9429983a2894b152c037870c894713d4228419b8b7e066a245c3e114f1122614788348907136c57f40578ae2015a01ac099006912060088eea88e7100c19441d5857607521f9c61307e5113e000842f8942108e22b8453074e253429e851902790e7e0ff8709009504de34585810c0612dc1cf813687f309c434a403b84ea00ec93a43f5804a000a057c46708761f0c87790b5015d0fce18d824f84c6093c13243d98cfa4aca1e3c4030b7a0f741e3424f85ce07d40f987070035092e125824f0a7d048e09183f9024d046622984cd0231067e94e84f702ce0c7c0cf8126879b13e432841838afa13d40c18456878b139491d43939476189a1c7c5b70b950e362508f00830715f427a818308a9029e2be80a708ad0e262798454870f15f41258a36818303040c184b487070254131891900350dee309918f028215521a1c3130d720d9c13243378a7a103a199c32106ba07c218bc6cf068a1aba185c27311c100d601a853685df0cdc18b804a85d7181c23e877a85b70cd41ae804a85a716f40fe83e10bde016a168c8db09f20c7c05c42cb898e108c02642c99ffa09cc7e642a389460e9a14fceff1d7609cc76e429d9dce3b141398f1c85370ac41598e1e853325cc7cc8fb508de38ea146c0131b85097e13e8ce684bb39f4138901a84a70bec093422f87020e1c14f4201874e253429e804c83d70c6413241e986160d0a08ac5ef022a27fa0eec1db03ba012a016c3bd0059066e26a89fc831309941308733066a012a01ac0350519061e01a875a830b00d425d4183806a0a8a0a0c035028104f601a898c827700d414c410f806a0f32084c035131103fe01a8af681bf00d44a740dd806a0b2a06bc03504b9033601a842e819700d448f40c5806a19da059c03505a5006e01a801a80f700d403d406b806a01aa026c0350099012e01a804a8157118c2a740a7806a0e9c29e894d08a61bb42e340a190561ff433e80a10bb64a6c2c981c1075206f41d282a7091a29f2050c67d10561ff4989865b091a0a9c1d281bd0752166204fc5bf09aa043a031c0350a32120c250894d05d60e9a02cc08d0e4208ba02ac611089d00d601a80a70aee15b405583fc806f135444d4035806e00d406680a116a100de01a803714b201541e980a109e603345ae8b43002e03145a64037806a028402a801116ae0154008801516920e3c5a38383071a061c2e08b1707ba08240fe889d01ae00da01ac0a7006a02ac02a81890306018a01ac059013e029c02a8189030602cc1c28035002a2f7201ac059013e00d405380b30312060c1c285650ada140406580dd01fe15942b6850100aa061c00a8c4d186602d42df82ef01be22c207fc18903060e1402a838906f6026430a8457002a04f462684a109b60b4452040dd814e016404f80b30312060c1c280dd00a9032e02a83dd01b902ce02a80b307ba162a059c0550b1615942b6850100aa060c0c380b3019a2d0c26d896d01ae22c2059c0ff00a9027e1c9803480b300d41c9887f00b200d42b2856d07a6133427f805500222ddc2b2837b0dea2d9c2a380b313362dc201bc1890306061449a88c5006e21b2032d1030f69016617d80350aca15b40328183030a016404c81210a020f440fa809f030601640fa820b07fe06dc02a8189070a0b140088b7716e202dc5b3409f871a0dec43f821c80b301942b28183030a15b427f8095024100d60c181850196029c01a82fb004a048201ac0cb006a0164252809e81bb0054617409f80aa06240c18015185e0e142c54059813e032c0538059099a01540c481830212037400a8011184e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c15381bf037a082c0e081570651038633e8495056a072c90d40cf9daa2abc55340c985660382041c2f70eea0e8a029c2a705c100b626c8a5c80530044778402380521124008802d00463bc2016c0290892008c0298441004600a4224802d0052112401180cf013a073c059820b010616d419487d107fe100c0648661018a14ca067c0530052112401180111439032604180290892008c1ff8403018a0662041c0830052112401180c9041a4a0a064c0830192057401181171d72160c1948576819300a4224802307fe100c06285068107014c014802301060ec453780990a89020e04183ff08e9020e06481cf0b12020c30c80290892008c1d183a7018a23041d482f7091a0b7c18a81790b7a27fc06780111de905e67758f55207205542f7867d130d03260298029004603242a28a1c81930324041c15d00a600a4224802301f6025c110808303920314239903082bb00a42248011031618640ae85890b0d057601180290892073c04dc0131d95014e029815d039e10cc0118117115a3a94047809b0aca0d8204dc08f02f2014c0e780290892008c2da85ef117e1f4483e90b50f0a26ac04d85e907fe100c0628533050206620aec05302ba073a0ccc5591f2d057601484490046026c08b815d1dd60724062415d880616c4323814e822f00a400884488137014c041c20b016500b6016928280a700a42248013005211240119282805b00a40098448805321ac04d802d02ba008c7bf85850b063f6c2bb85b900523f5404c809306be05e47658fd92152043417d8173118200bc0fa402980460574016809b1efe160c2bb85711e72023c04a8ecb02f210cc2c2848708fe3f6c1af827515223f740ce83c10002127402980830ff606640d181170052264c51081630b1a288a0cec5830b0a0f041fb926f142a08bc0ce85fd133e127455486990b1a2aaa04dc86b004600b404d83b101323f540ae8fd9012a29cc79c409b90d600b40118fd90136057453981591e7244343c2808f11f205e204dc02d0046026c049817904e200b40ae802310d6218c0ac8fd8813721ac7ea402d885a0b542168023005a05e404d846a805b00b411381c702ba008c00a88d7221a056477842278046089c00a895a844f00542a0809302f2089c13a802d0b1205741e080231d723bc42dc85ef21520bec0fa844503e6084c1fb8cfd034617f41f08a168a8300b4216815d0046265c7cc85b90fa21e1400a903d0a820bec22281f31a8207dc2ba4227885a0b52016c42d004615dc2c1802d1f323ae404c8550805b10b4011822702ba16e4011842d0aee16040168ef3143a09f4470442d82ba16e4932842d02ba16e42c581c70b26008c2cac0151d49164e047809502f2284c1af458b82ba15dc2b8858b0b2a164c0bc45958046024404785511d49164e2dc84670d8a479a2c5c5770b02008c7ac80951de61546016835e885b05742dc8571002a0884011857d115a42ec3fc8ea512b6023c0bc8551021a09d428c91e7054e189c77a848d085915c607a815d804605722acc585206d151e40b8eea8a0f3f4c238c0151dd5026e011809b02bb2abc7758aaf004621ac2a3409b81ea05740498023143a21ac04d446b811e024c7ab44498046112404c8dd5012a363c23880f51ba5112601183b108d60ec40118dd90bde141c83e89ab0fea008c2be84491b6602cc10585e9022a0ffc36b83a30752036c0e081bd054e428c17d81f303ee175435d869f0d66377a283c023095f16d46ec447180462abc6ec80c507fe11c423ac1cf0e1e02ca238c023155e1d9a235c02d1af1112601185388763008c1af8dc3076211060088a6e8763008c1af8dc30762027422043b19036008c1af83b11b8511060088a6c876303ec00888ac86c316d445f91e70fc612341d283a707520ffc1b0922286bf11040118aaf200e0ec4435835f1f891106011886b044e3f121d8c5bd20190d7e0119265061b005445642d58046089e00a8a6e844315dc2c180231d723c9c01680951f1d073e48485768303066c73a4179804605e407b8e4882f3008c709802310d605e20aec023047e057472480491c2605e60088d6082bb008c07bc0151c2500b62bb83bd005a0e9422084490942126c2bb815d0b0616040bc8093086608fc01185a9059e05cc07b802304e6281c5058a05030212bc28384710f320ec20b9c2b102e50606139802301c2457c5038a050382088423586e7076203e43d982d50ef200540e7402d8aee16042c18023005a0ac40c085a91efd0606113802d05620a9c2bb858100461c4c7ed921104e612340c08023087211fc0478f39101e3f4c5578235802236ca113c02d056a0ac415385770b02160c011857d207e3e647ea904104e606f40df859f0b42082c33983a30cc21b5c1ff8813207a16d42f5402d8aee00b42c080230b52026e00a8fd4805b15dc016809b01ef160401185a9002a3f6a04dc08f01361b148ae409b8b02008c2d480151c9100b62c58577005a16042d48023002218ea016c23f013600b411a40f58b724992016c2190afa000490a83bd242201b42468819005a03dc07a81c10b3e089c07f84bb019619cc2ac8475061a1b340fb86b7099a186c21e42358b0607c40fa84dd242a0d7c2068209127e08d4038435f810615c41af80708b1715dc0aec0230b02160c2d480151efd014e00084110106) (q (ReplayFast.packedGroup 6 0x130c156819f06a50ab683f853100b6068c261919902ce07dc00a8d570a0e0f7466341c5a21a06cc0c840ef802614c402d81a309861a6c5aa8b591ba6067c6f080ef038746646b140ef84e21194156876b0f06235c0c981c5038603ba156c76d21de0e741cd843905ba10ea077c245048e0ab407742dd8a5a1424254841505b912f625e81288ca3119455a45318a62016c0d1837b09851926011914a8c8f008c2bf41a38c46068a313c40315f118966bf8d852222360a0d1c0130a72004c3128611034641fc2dc85e30c4d0ec66ab8d7f1b0a0ec46c14313834a0c4a322c4cd15163bc2321d1cb19f9018e70f8081094212740318452836f06dc0d0460b8c22182a320d1991ac118fe83f8cec8c7741fc6a14635a0fe34fa316c5bd077d18ae2b384ba8c53099c21a46258c4a1872313c015198d18960d185ab0dd5068e02d81a287bf09f41ef45c988ca118c73e425d9cfa097486243cd9a92487c6a6436b80461382168c023149d014652c83cd00a2059a02dcaaf00b50a0627c831f259a059c14082d106d61ad2288c0ad1ae1016e30e805b11b613e401284090a2114ce00a8eda8a63004c2e44511863e4b34386812880b7016c00986548a0f119413891b489cf004c6ac405b955e016a1d9c3d70a21016e02d8015076510d622c84350a610d3604883f282fb071c45a405b955e1894557817d035e141c30e802523320d3429984e707ae004c313805b1ad1189e232839d0f5644343c288f90a6a333202dccc51ace071c02d4533804a466424e8015002635fc6ab8d850a0235da1a6c0252332487c9089215091a101402c853309ce0f5c0098433069a20f2299c3bd242200948cc84c10062070400984330da60d3429981908c4b41fc311c0250c3b004c29c455f8816157c3cf461b8b6a24ba299d10d009d141e18d8801227a08ac10e83750a0d016e0fe85ef0b6a016a015c47d085600aa270c38909da18442798081093e13820bec61702f90c260fe84f680cf293c01184ed093e13cc040838900ce18ac18444e18a66148c35b84e10d61185e527802301b90d9623285f0864b071c982880081df0c9407742e993ae2af410b82e9059a0d945c081ee8b83008c83f45a9804a0b12261c5c10bb621ac261419b8806066a218c1e115ca16a41de92150b0210c42d74385870a2b3c4eb460b89c648ea170c28f08fa0b82300c76b0f0628240c8414983c205222ffc607092d17165798f5681cb1db43de80e484970c242ff824b0b8917ee1538124876b01341da80fe84cb44340ac40ed8c1e03b413245f987fe066a1b0c0250b15069618a914a82330f6c2dc80250231065e1ed85b9032e11641b091b50d76099c0d245f7854e08e20a0c6130afe178401181408beb0f7491745f3a422123496b45f187ba4742072c02501c9179e2c38a4e8bc70f74849928923a117062ed85c082830c6c0a08262896b116426684b481ff03fc1d24313949e0c6c18984848bc317442eec0232289176e57985b08b8f009430880e48b83165479c45b18fde3a9a117d14f045d06260c4912e800b00141fa42c58c1e0b1416a45a188c609cc2d2866a837706ec0de820b054e02dc86b81248b3f07040dd81bd04160a9c2fc45998406032a2cbc585027d00ee237803a81ff03fc1d144fd8c2a13f22c9c4a10aa116362c2813a8b17183421742918522163a2c1c71d0b5115de271832682b7056c6c442f588060bd20adc0111d3d00ae0ad802a86970d2c6b444cb802a3bd214dcfd1002a3b9a073c29b01ce132a07fc49b01fd11ae2358fd28aeb152437745719d96004c6bc41198c1a04622b2c48d07fe046a1a3c3b7009905461a381508ab30e0410e45518c2a026421145458c2a0264127454188ae1144303855c8a7b1adc29e86b08a67492c29e92368a6318d40694507931607d2280c1c70191139e1e884e707a50bc61e883d3080a0d6a07cc24105e203e2270c4a10a79137e3c4851b0a5d0b7e3df82de8233128408c8080898b004c7ef44c39d4a00446c7441d8022004c76c436380263e0a1adc4eb09c107be1b1835b06f20dd40f743d987b24954888419781fa10740cb4387851e14aa1b3c30f009506de3098387036d0c4e3098313036e06841b38387870e2cba23acf911e523e9400b8eba82f716e42db817a88d73f7c26a8fd484331484261804c8427084c10c801b05b607ca0f7c20903dd0dce02580cb010a0dca22ac0230005112610883050095110636c8114885b004467d43b188de1402053c023014d0e0e011919886df005467e433b8046059218ac02306290b86011857d08aa1604131833b05c108be142822e86c316e484e83db22750c2604c84c506820c221afc48d0249031e25a8097036e068409380c70a610cd6107857a862b128405340898112235a17bc4d721fd0bb6011857d0e9a0e0a0a6c14d0a3e0c9a170c0990c2a114c1b7864d05da19a40e642df8f560392088c49502210b5619a826085030d144c5426f8b0a46c20c4c2c5031108e633e92d28313137c011857d031220b4130422f861209bc113c2bb0095036e0de81bf0382082c06d422180223b8a0e7c01100263b220e5c0151c21072611c8db0834700543c5419d802636520ccc5c91b6104562da811482f3004476e415d82ba40a426d901482bb135c26c901e81b70ca48aa80da82af16d408bc8bf2162) (ReplayFast.packedGroup 6 0x3ad20e5c2fd09b6072c769899b1dad072e17e84db0b7e0dc42364143812e050c0cac607033e108c0bbc49b06ad050e8c5833d0b7e050c75a8f871f163e2415a8125021a123471983a7074a25340ca41438b7e050c1858ed48287462c19e80970b7e072c908849b06ae050c83f921507fe05dc7ee8d2d1caa0f7423783ae8287139404b8143086e049a0e5d18b067a40047fe82b5024a42c42468271074e0e944a68e53032b10341dc844f0099042e0e882570396153c08584a1064e12341e68d7f1e1e3c4c0ca8403230e02da1e6c0111bf6134c6fb410b87820e9c4a6840f066e0ffc1e686070042108c04b84c3064e136c17e891b0f761d54850810b048e3afc1388e18879b0f041e684c3064e136c17e891b0f761d54850810b048e3afc1398f10879b025c8cc85408397072c0e8c25708620f041e684c303a236c46e08dbb05fa136c4cd85cd1b7d0f3604b858b0799107e2df85bd1ffd0f360e88db11aea37046ce8dbf1b7616fc15a81252162123413882731aba0bac6de41d180220744769433f9b0a266c6c042ed804a0b7a12bc3cd0396026427e82a70aa2162c2468327032a00446fd81251bed065678781251e25030e30a80990632155417691a50452048421f8195067e030c12b82a488230bb42bf43cd8c2a0264217843107820f34261847709b62bfc11a43cda422185424684111b8236fc1e68dba8823107c30a81eb091a0a9c0088ed7024a3b4a1e6c5fb03d508d611a8eca865f36bc0088ec6864f3c540088dfc864b3674132c0111d69067e04b819e83a335d417a8eca839720bc768419f89ca0c9a0c6cd9f00223ada07bc0151d6d03be00a8eba819301ec3f840bf812e067a03dc0bf019201ec00a80ef01f6278c0cf8f0481df02fc064807b25320b44001800700f6032407780bf002a016c261929905a2184470c8015085e41fc7898d030566072a05fc18d01ee02fc1e6418d81ee02fc00a919920fe337c0578e1281ef02fc00a818d01ee03bc280805b0b163c0207bc01501ee06360778501017e00540e3805b031a07440cf84c283a3235c3b5872700060cf483f90811a0d063607781c711ae1dac05f801501923c1c83f85bd1a0217d477640bf802a032402d818d13c20054064818d038e03bc3248525017e16f486c87d105f61dc43b081f4831b03bc28080150192016c0c684c3012e1924785418d85a2027448380ee81ef032402d8ef881df005406480ef05a2177476f40ef81de0fcc77140ef87e603dc077818d0367071c169418d80f60fcc77040ef8192016c0c683f31db9032600a80ef0a1210e403d805b0366130c04792cd041609940e381d11196032432485bd1e31074670d864902b20cbc0e8426593ba12a478741b380f610e428480ef0a46071c0128ef109ae00942de8a6102b2473c4fe90ef0ee21f8c1ff843d091a19241d08ef50752132493c40ef80b601ec21c85090a46071c07784c3012a059c77181f704c903be077807b0872142426b8523038e00942dc87d1212629b4394910d07ae063c19281f7082206ca291c0251ddd142602d84070871138e0128eea8873138c21c83bf2332005456f8e1289c746641df8439002a0f0c83f8cdf087202bc271426584ca063a271d199077e10e41e1807b097b005470c43c388ca068c44b876d21de0f0a21cc05b08e20efc39683cda332005402d8e14877f00541f980f707e601ec02d8edd1db63b841ee81c72332384423290ff073a135c3d584c3221a4c140b340f7a0fe33ea057c5b90b9501ee07b807b015e10e41df8271079a12f40118a4f207912f6012807a877f00540128a1c81ef02bc03d80250046452c21c805b077e130c047816703ee03dc254904f243e0acc8a0904c877f00541df44a98b7a232a1dfc025077e16f4778443b802a289a057c0af00f600541f1c02514dd02be00a80ae819b10cc807900d019a0f8c80840af80f610e401288ad004a008c5369145015d10e603d805b080d10560129006880f009423843df87ba1d7a03dd19900f50ed611b86b287370e6c811407b80f603bc18f92cd00df485483f806f03d212f21abc49f07690b7690a83bd05b90ce683f8d3484bb005477641b3a10234c203dc25d036603bc03d9215077a484416e903d0b7a0fcc90f9009207e071613981c480f7016c261825d036603bc1f99215077a484483f921f23320ffc203807b06720d5c2de92e304be07121abcd5320e205bc7424339a04a34d40b78e5c84bb06cc077805b04ba40c490a83bd24220b76203807a84bb03bc16e823f0366016c2619215077a484483f921f2332101c023814b00f6351c82c84871cee09cc1ab407b8c2203fc250807b09c6148c29e41cb84e2457c12281f70f0607cc39e875705f6431494490f4836706cc0e5805b0986487c2d584d704ba09cc19c83cd8b7a071219cc63b23320f7c737425d8c5a41320d9c1cb047e10cc02d84c3036618d483f921f233240dc7348047090e052c1398467067106ce0e5805b20fe06cc2c483cd08c646642d2889719d506ce0e5805b0986487c8cc823f0b92169454f87830e7e09742d081b324150e6e2328e6086a7005478041cba332016c26182dd07e616ac05781ca85bb016c1f982ad802a3b72057d21f09ae02bc80740ef8c4603ba0e2c7d1038a42c20d1c271142606cc85840ef802603bc29c805b0346))) (q (ReplayFast.packedGroup 6 0xa760158001039e004419e83370b760b7c0628405081202f4303829d02610b7e05982df01890cde01581cf0022000406e80c5080a102405e86071e3e0bd62da81e6839f004402a81cf1d990b7e10583ff016d073e01580550002466416f413d824614a409e804d093611420c1c1830afd02f6211849b05e202f4026402b80560bd40cc802b05ea073a015c2f50056169c0098264864f004c7bf402b85ea00ac33280df802615aa049c0131fb100ae17a802b0006024c06f8327004a16ec6d98d790c663582193cdc105ff00546c340df80060bd401580df002616ec04b80930022383c750827105fa429a06fc01308ed020600a8ef680d71284306808101be114c27583d107424a8c03542f585ea000c17f8313804a370a17fc43300220f8a17ac2ff05ea0c4600180251d710bfe17a82ff0006009477842ff85ea00ac00182ff0b7610cc4e3898105fa024c01189c7216646c470e42ff804a3bda17ac01105ea0fd46d042f580220bd41fa8dd885eb000c01185c300560044001809305ea16ec04b82ff138e35b217fc5bb056a271c85182fd1ab10bd60128dde85c316ec92042d184e2392a152c0131ba506162dd89c680570b44152861109e60e2427680810936127c29e8185080a0f3c270842900550b7e56a8e14859336d403d8da285733aec03d8ecc854b000c02a84e3002200946e94287867604fa117ce0d00f6383a0edc2751f11072671982731ca506862e0857e829b23fc222408b8116170409f408b83ae07648ed92970379015602a808b02172bcc6bc40f992320a9206ac6bb08ae13341f240c78b7a16fc7e0405580260152045c01500ab035413780c700aa02642c581c901aa0f042a8849b00d203e4045810b034208bc041861505aa100415d82a7091a030c83f84c3029a076a117cef51e320bd46c241db87820fdc0ed86371c423bdc1438d0883b704945798ef08117154424f849b013208bc2bb81db009a0edc04580308343072406380830216035402a80990b1601a42a8861505aa100415d82a7091a0f04061907f098605341fb8011034237747008d6d19b60a1e2f783db122d06861e083f703420a1c0928cdd0bde0f8448b428795e637620d0cd6f024a35a206ac0d5096e015206ac0c700aa185404c82d505760b0406a80d78572012c1438305034103561e0817b018e015430a809905aa0a9c2a8848d0b16072408580d70986035431282c91e423c6426d8a8a8593444478b81251e3d035608580c700aa185404c82d5054e1544246858b00222bcc06a40d7818e015430a81c90aa2026416a84010b160aec06140d59bba44446ed40c780aa0c4c063406988fa0bac24d861505c2072c1478068818f031c02a8099078211dc83f85bf01aa130c9418ccb07c21d2206ac055013241fc30a82c8818f031c2c98054818f015404c907f01ae015430a83190aaa06fc24280c7050e035418840d780aa02642c591f501ad0b2616480110bc633e2164c5e31995035e06b81bf8c2a0c640f581ef090906961ee923080ab06fc0d282c9037e072419382df05fe165c16f85b907820cdc5798055091a37746bc87031bb50cde16f85b90c2237ec6bf8df9056a42c48e790891bae16e40128423091a111c30f909c85bf0b7c0088af31de2476c1058472864f0b240df81c9066e0c9c1aa8d9f1b8616e41ed80251b962b642f7880520fe2afa1aac3270bce16e48bd802315e636844e38640864f0c9c2dc8433002241f43dc8af31d723bc44e38403143a384c2e98642866f072416f8af31bad0b7e2a6801105bd015630883a7129a108c20783370126157402a41bf837e0c5630683150afd0bb618a813e837f0b241768355037e0bfe5798dc2857f41f44d5867d0db20bfc2cf848d222a49ea0dfc1bf0b2e0f0415f8e071c12361c28182b50e060f6408690b1091a07046b78267014e1e3a15fc3571c0a1af470082bf07b637721abc5bf06ae0ad45798ddb04721b646ec43579b06360406d86d90bed06fe1e081bf06ae36bc6ef8503004a172c83f8cdc86af16fc1ab8ddd0c0e00942f18371a0fe336a1abc5bf0c0e0f041a7878506ae35cc6bc8d811512009483f8cc686af27fc41282b5250242c417e84c3012e108c2468a8123320d2a0dfc3c1037e36bc70384b903cd06fe2df81bf1b5a079c70241bf8b7e0f041b887d10f0a0d5c94081bf108a0bf416684c3265e07ba1b8cd7303ce360a1abc20b13fe0d5c41283ff074e12343818a811bfd0d5e15a80b721621bcc6d4435585da0b240e48dfd021637ec0eb81bb1bed0bb6176832780222bcc76d42ed85922bcc17680111dea3bdc0eb81bb1de10bb60088ef7002216fc1768eb9138e384c322802085db16fc77981e71d710b7e17a8f0e801b00348c542c995e636cc579928283a3004476b41c98ca610c42c481d105920c4c0e442c9864a16240e886110592293c90f82de85931844527921f05920c541aa42c9856a0b2412280110f0a0bb46d942c9847e09cc1648fdb05ea36f216fc0231daa3b2c13982df221a064c83f81fd19f10c2e10a844885b31094207425786760b62058c5bf0161072e0488488828702441c3407b831601ea08cc1431db23f7c7c6841f0396046480241cb856a42c413881611cad050e08583c10b7e050c26184db05fa072c250860d1182108c1ff8093079611b470787bb243a) (q (ReplayFast.packedGroup 6 0x66475a82951d95066676988bf216a17bc36c8ecb06aa00945448ecd000633e41ed80431585060e20f8182832b0b447c041839fca16ec7f540e59fbe16ec7ec40bf817e0a5405f802100760ba4072814d8b6e12b2072c2b52162099c85182fb03e607d4012816101ca181c83f898b06fe0d140e6864d08f2015205fc03b117a02fa08ac5ef14c503960b490b0817f0ad401d802121460bec43581f51fbe3f5c7ec820b088100ee010861710d60b3c08a8015017e039415c841304de00ea072c02110d60b3c08a8015017e01ec308829501ca3b0205fc6171dd60acc03d85b9017e185c0b08ea51d72384c0a683f719fa052c8674115804221ac30b86110306045476980e51d990456010886b0c2e184415a8115056a0654010886b0c2e05847288025034e059485882711f0d06562de857b0f7a1db42e34183804221ac765802110d6185c0c141159fc63f940d38114830718447eb8fd31fb216f415a8115a0fa428c3fa82fb03e607d40fb820b0bde04543ec85d482e70d7c9084171804218447ee802505ba108a0b4c1c904e2076a0aacfe50db23faa0a4cfd90db23f7a09ecaf31f8904be7658af31d9903960728a6082532bcc79c410f955e008207fc909029103062488020812f025c06040d783c206ea06ac097032a0082060c607033e0156211849f09360154010409387ba1d22036c06d006101ae011813e80cf34cc80b8a891f2101561a380fe8043015404c81650041015602a806b00ce035404980c10a21019e04980d50332024c06a86650126035403382fd0b76035c6c290d91ae9035e17e82e10721019e04980d700ce361a06bc09301aa019c28b40938126030406a801101ad04167bb83291ee5024e02a809300d71834323806a8127008414a8092813707c40f9835d0ab20cca049c0d501260354167806700aa131404d80131f89026e04d80df89963f7204dc5bb0db2026c17e80fb02aa05cc1ac84cd07aa10242ba817112a5035601080d50115037606e80b70652412206ec3292095035e0098ea081ab0bb401040c180aa13d428980970209019e0338a4f06d60152033c83b0041015603380551af60154033868d01aa019c02a80c100ce0154087855280cf0084329806680773bec77f803b1c2900d6004803480cf004c03340bda0fe33fa033c06700aa035c010805505da02f206bcfd306c23fa2033c05500ce037406ac02103aa13fc16080d680cf037c02a80d5021e3f947668fe31f8e3f9c7f586d9056a019a06ac0df00aa0084303810f1fca3b347e38feb0db216ec15a89ff2176490409290b1104a210417e848d04ce196c2d8867b012e03548bf40df8c9e037c125805501ba043e327808b0041037e02a80210b0a004409f8ecc81830c546f440678b7608e2015c079138e3852010c02b0042037c03380990b1618e2015c06701be00ac010809900d603cc6df40678c9e008401580df021e019c2a280c105f6133400a833e80cf037c03382ff021f008401580df00ce043c2a280c101e60bec266899b1b75043e0798dc081bf00ac0108099021e037c035801303a1037e0878067005600842a280c105f6133420e899b01bd043e01080f38c2a026416a82bb0a8a0c2c05940678056019c01040dd80223b3205ec0111e01017e81a8125207500ae01580550aa600ac02a801103f100ae010805501e615440158de900220e32015c0210aa2185404c82d50f920a9c246805500be3794092802b1bd5017e01085510c2a026416a87c9054e123402a80111dfa0494781802b949e0c6c0db40218056000419e802100be35dc6e580551b8a03746e88dcf002a0b7c6d8405f80420044771801300be0044010802b017a0cf476482df1dcd02f600080dd1dd1017e008802100aa3b72010c02100be360402f80210e6a00ac19e802100be000402a8de501ba380c6d480bd0306181c6ff85b703cd02f670082b500aa379406280b3080a102410a80bd0c0e37fc13991410d0207dc0e081f3037a0c841bf82cc80bf008409c8013005600840088001021e04a4769805f09ea144c082c0c50516102409e405f80023ab417e800720fe386c6828271025a18043ab80b3018a04bc0a58105084e017c43241298002037478d410f80aa3bf2010c02b02d200846b980151b3a0cf46d6800100aa368c06e8daf0b76490417d82fd1b1202cc06284f5094a04a2010c1690056043c0e18021067a361415981cf024a123419e8001084635e4303800724220ec2010c021067a3612010c1cf1aea16ec8e790b50376271c0e08d57032209cc0108d82839f000406e8d86838701546bd410f802a070c0b4802b067a000406e81cf1b7e38242dd833d138e079c6b68e0500430084175810f09360bc20e7c2b5039e16ec09290b12146123413982fd00020e941d38423129a10243038219094636620e7c00101ba37040628405081202f430382f51c0d070e0b4802b067a01546f482b503860b246f585bb216209c40038d62838701542da8001138e070a0b4c02b039e004414e801302d20cf47624169866e16ec4ff87f31d6a02cc0b480c4866f000406e8ec6853b004402a8eba839f004c0158011039e0a7419e8ed7066e16ec85d91cf214242d41aac355041602dc1ff8a7b07aa3a84266841a86ab07d40f882fb03ee266c8578193099a3b5413880211c1d0cde00080dd1db1) (ReplayFast.packedGroup 6 0x7cc2c7859881ab10e41e18e96812703d404940c3801a0972060c00d1a2a34940d1863e803b48441de9215003a1c4a049caf300be024c00682f304ba3f52049c0c115e600342dc8fd500aa410c17e8092818321ac02f40b1827e3f12053c00d20fe340204bc5bf0b7a41d2049c8171dd9021e0ae8afe80db00340814069864e3682031c3dd21fd017e57980f5001a237c6ea40559faa01ec7cc4043801a2bcc81e8dd51a820f8431340419d021404831403b8b7e16f4828403591963922010c2ad1f8d003618a800d006a0304010804100760d4c7f4403b806a0304329800d013241fc02081bf09861854010805f01be00ec00a8ec500c6021c683403b9f1634b40438e54806b017c00691c70086154404c83f3006a008430a907f00120154061803b09960d4c0068043238e0024261809920fe185416580151d8a018c0b78f1c80bf46e4006403b83063fa40538fdc806b043c00680690042026483f803507e6154402a80c300760d4c00a8ec51e26341c0d98f188077130c04c83f31fba3fa47c58e551a5a40141ee84c701610086006809902ca003404c80210086154401d817700da130c02f809315e60fcc0bd91b901de1f443948015017a07ec70a409380be00340218551007600840bb806d098602641f98af302f6026483f91b90082348c7c08e4b025a1f44394895e810f4204394811e80db185418c855501aa0f1403680f880bf003402185510076123404c83f320fe485402081bf07fe130c043817b01263bac15b805e8127249c04040879a42122c7e9403b801a010c04c83f3010e06bc06184c3091a025c83f8093033200ec7d48faf07763aea01dc015007633da049c00d0132010c0498015017a03ce77e80e395123bea049c483001a026483f83f3002a3c5478d81b31a11021e0068043012e0034021809907e641fc02a81bf0986021c7c08f8d01263432043c00d013241fc02180871fc63f945448d22810f120c006809907e6010c0c1907f1ff63ffc69783dd245e201418440438042471c30a840b07a20f5420884eb0ada010c0434097812e003404c83f30c2a108c0d780990c2a123406180e30985030e30a8319090a24641f780c281c700547758ef71de201e426d86d9024a481c48740bf838e412a04bc00d013200841f9809708160f542a280f3099a053417d8fdf0292243a04bc00d0aa200348dc809920fe0fcc24680551fa63f7c7658fd9037e3484724834f024a130c096875909b6038c08340558132185401084ff13ae0e1402a82c103ba0894036c09909ca0c1c0a3812680af01ec91f4041877a48549088099004241fc27f801d83c22b941cb801d00d900ee1ee91d1096a424a006c02100760104179829b0042010401d82f3059e003402b810f0ca600240b28023082a0fdc0f185fd07ea3b6c806900b056e49cc2f78a4280af0a547e2400d8042104c006872f0046015a020c03b00823b9c278846900410106020803b012e02fc04390191f223b74803807b056e04640b9901e810f008420587890a5e137c2758a7b07fa021c2b6411980ce406205fc0970076046490a83ff017e3b8c76d92e519f5046604b8041007600547718eb71dc206cc67d4097808200ec04b40bf802a010204bd07f002a009476d40418076008404b8041034e3f347be8fc51a3e3f1c1f681fd0182229c7e54097804200ec0208097086204f204bc4691f963f347be8fc51a3e16f42e54041804200ec83f8469004a3f1201dc03b0082025c00a800907ea3bd202bc00900ad025e020803b012e030400a8f0115e63bd204bc021012e102c3c4852f09be13ac53d856d08560d6c2af83fc812f010401d80971e323b147898f01038e0b4c40a8d07221a473446b8e1e812f0054020c03b0042010417982951fb9010604b80c1032a010404b80c10b1200ec7f481710231010601080c10076085c0ef89d7157a069c42281c1054e0b3439987a903da07dc020918b09861f44851910d05fa063c7e1409780760084234810f012e3fe2053c5e31a59025e7ee8fe91f160094057907f1a5900ee01d8653012e02fc01d82b30182029c03c90b121b204bc781829f05fa0354261412f8182029c03c857b0f7a436415990b1025e068406a921502c20ffc2e9825e814f0084308857f00460b74053412f818204bc03c857b21b24cbc0d0cad9038504be30881a0812f02fc010803b0182025c179812e812f00ec0608195017e00843e8857b012e0a9c55e8ecb15b23b3204bc785221a02fc010803b01821624124824505f6025c0e481bd042e275c55e884503da070416681f7040e1ea40c7827b0621072605f8021007603042c481a7037b046476641a7842e2af442281ef059902fe00a803b0ca602fa0cfcfdb021a392205fc03b018202fc0cac02110d6069a05fc2b5216200ec04b80c10b1210c40b081190329025e010861103be15fc2ff80a702d2182c0bb403b807602fc0cf8097039206f401041c98566428c0048165231600940e1cef705fa3a9204bc19f004200ec04b81bd955e01e204bc0bf033e1f44159803b214642c417d809704e206dc0b08e18812f3b1c57181611d3e025c2ab41b78ee244340e39279031e082c1ca419f802a02fa0ccc0c707cd02fe0108469007602fc0108ed31db21b64768814d0bde110410587d120fa1e144d585e507fe01dc03a8237047a)))) (q (q (ReplayFast.packedGroup 6 0x1bc0319211242a12341ff80a307ba046c8a38e5681473394937914680c7393c7fd8d2708ca1354031406f804a000c004907f02ce4b3418f81f7014648441de9215243e01bc2a182d92419028e7278d271f0a0f74283405f801a009483f8d251fda0f74329921507fe017c98c8ff480bf00348bd805e813f009483f809f2332028c039c003001201cc0218e570e5a3e32039c0731a19028e04f802502ce000c0fb80090145029618f92cd02ce262c0f486cb0769028e006917b089605a454f85a5221a20840c98f8b12523e2204fc00d004a41fc6928003001202bc7c1408b8056007409440838056006400e8f390116020a046d2110aca4852045c62f1c92452c7ef800d1faa1e847ed847f04ea1762041c02b003a3ce400c8fdd001a3f5431780831efe16e476590bb092a0ad484f819f25ae20ec7ef40838c5e39247ee800d1faa020c7eb9211242a12341ff808b02363f7a045d17b1fb61a1491040839c92020c7ef85bf1195020e7248271001a45ec7ed847f020500ae579802a803f21ac00f407988ca3912030c403082d014e0d28ce307f63472021c5bf007b13541ee909b24aa027a015c03d003a0064261802b0b06127409f806100863e6c8a5862f1f3a3e8c0418e3714c2036c2f7811709aa129c8778241014a028c96b888f1176123428f8200808718bc0308583008639b477782710022375c4eb8053157901862df85bd22964142021c62f2296010c26a823b0ed61e0c53083f91cdd010e73a8271022e4142015c03d003201b400e813f098600340218fa11f3618bc7ce85bd005645ec7d1819b05d23682015c02b1f3d010e02185bd1de221ac0088dd8808704fc174862f138e079c6b08e6f1ce2100c8bd8180807f0044709403d801a006401e813f004a41fc01f8d15034a16f4021403f807a16e4006802520fe46644e381a519d900f600e813f098600347cc803d001a16f481e403d801a271c3178e6a803300740118019007a41fc579926f0b72008c79c8d2100c218bc0fe8e4904e2064c3b587690e4e1ef4850803f0792091c09584cd04a500f6435801d0046007c2614019803221ac01e802315e6018201ec01910d600742618af3007901ce3968ce4807b008c83f862f1a4239240fe8271032642d445f8fd8803316e4011801915e600f4030c1651efd00f683f926f1a4236cc0fe91991c92225c39387bd007a01842e940659fae038476540198116008c00c907f00da02cc001919904160194039907d0b461ee41718e3f078e338a039cda11f3611cc7ce40658166082c2c3861915e62b7c7378d6108e6221a015c2991c6e09d427d40198046007400680190b7200ac83f84c30c5e000c004886b1faa34947268f8307ba0126138922f0ed609aa015c4c3001a1bf4011801f816604240f4870d094a0a8a00cc00d003e00642de8aec8033007c00e80490046000c83f8065003200ac00683a700e605b49234065804641fc1d1802b87fe00aa024c00d0b89010e0068fb2805700342bd8af30f7a174c6a040218982159c046401f8b72008c83f857b0f7a010a00ec02b003a008400e802b200e009407d8049003e3712024c01d02f200ae00e8065017a0124015807900ca005c00e80ea80f3452c2bf8603002e3c0c0d88efe805701240158065002e06bc00e8f0101c601e414a82b881c70074032801701c603ae14a8eba81c701ec2858f02809300ac00e8470805702f4032801d0056034c00b80e2805700ac032801d0092005c7668065017a03ac8bd801700f103ae03282d701f1012600e8fd3009203aa081c6670e8d00ae05e8065003a040c00b802b01c5034623282fd040900ae0818065066a01940818017017a00743ea80d10206009400e806500563fa483682fd09b215ec4e3813121ce1d5c8778e7f04ce10f400384348057040c00e80fb001a00ac0aa80b51fd60bf4487402b80ca005c012801d1e063bf42bd802b02620bf426c887b0eae1694003862881a302f48a58103017a062c012907f00ca005c00e80fb22f63f9c036857b138e04c42d280d11cf9040e05e8065003a3f4c0698103003a079c81b410381f600348bd850f20760bf43d0903908c23baa07cc017003a3bfa071cecd027e3aea069cfd3027e3e5a05ec0d3017a038c07c801d0b6a0a547d440f9803a034c05e80f901c701ec0bd40bd804602f400e806501a6040c2bd85a508ca0a548cc8e38817b00740698103038a0074032801700463bf405e8eff0b02038a081c023020605947cb410380f640ec17e854681a7034c19d801d01f603e4006847481f30cec7cb40d380ca00740698fd3002e3b32069c01d00ca24240699033002e3bea068c45901a1034e00e802300ca03e400b8efd151202f2068c267000e034406982f902a2193414f40f990d603ae2408dd281d300342188a8920a9019600e800d00ca03a2049c00d0d390196006886b1bc2004477c405f9f063fc4692827303fa01942e9401d81f20a5407c809300be0072043c5bd07323e541df8fcc80bf00948cc907f09ae00345398d390736018a00fc00313ae2af41c2801f044a0e9200ec0f90126017c0068f9301d6007404340eb801a024c81180f91f26017c81080eb010f3f2403d808681d700344eb802503820b4c19c401d877a0784075801c81f3024c80685bd001a499480440dfa17e49d417d826703ea) (q (ReplayFast.packedGroup 6 0x6640378297012e1824295828903d6246403982c301960a1404285f900e901ce040807300fe01e204bc299094d01be0378e388107022418c80971f1a38cc7bf80831f0215cc0fa8f8b0416028204bc089012a025c162832f0b7601b405185bb20fe029468d81a51f41029626a85bb1272066c6b940a39c723e5c7d680271d7501b604a80b3097e24cc0628211030e12941c581e9044d01867c6806d00c23672050c443016d027e115821d0e0e0ddc1c54097842e2b6a047c4d9011d02260068089003a016c04b8f7d1efe3e0c01280431e46005c75a4097803a2abc22e801d155e063404b80250086279471180171c19025e06283ff0166082c04583291f35022e07f9211243e074c389402f816600bc0624089801a022400e8aaf03190226044809f0116117404b80111d72009483f8cf701a2383204fc0891f723e8c00b8ec681130224045815a812f368400b8d72812738e41b68f96811f43d4421830281130224045801d011e3e646d2802506c602cc062801f04160ffc05b8fb6811f0224045801d0b76023c85d857b213e1db4049815f00d1024e71980131ab5023e21880c507fe02cc10582df06523e6c7de8025003d022e557801c81133ee47228fa3004a119483f8d1d1f46021e42a892e81073dfc03684b28103383403f8e4280f3168c7d040738b463ae2037c5ad1f2d01b671984651efd019e2328d5a80c7118c497405f95b6262c49940558c121042028c4b10a4d01264c5820903ea0de4190404586ea0e0410e84dc80870144140403b88ce094201cc0f5098500661e0823f0031007600e803b008601247e3804502ca00e2024c2870071011600a8044807300ec02184150076010c83f8f91001a40548cc8e5b200e11940248fc700f6407c01c90172422123480c85bb23cd00e6006803b008640547c8807b203e11946998c5518b2071c80c85bb25b6474485d91cf21ce0eac1d683eb0e7642d4268855b21c2063c00a91af04ee00e407880a88093010c01d8431202e00ec0219019200e41fc2c480668087010401d801d00920594020803b003a010c024c0250619010e01d80410092010c29983dd08f6466402a807b01ed01560d78e6708ca021c2f84049808641fc6988d0f00f634f48cc85bf09aa0db46734043801a402483f800d1f2601ec81485bf034a34d2020c03b0082010c01180250161010e0b28041808200742618043004a00ec00e88ad011e0094011900d009216f412190128093452c8bd80cc8087007426180410076010c317907f10d60122021d07f0076010c6e18dcb07be3332024cfc5010e347c1b28e46808700ec46c82210b7a0694216404180760034804803b001a01040028d348083003401d83dd0ebe408a01dc0190076101c0b2802a80770064015818b02ca008c01280d2805700ac01d801901dd00ee00c801d0b6200ac049803b004a41fc3178041008601243968e792422123470a82b10e3a17248ec8e7c80931cb473f404380f6071c0448ceb071e3a02020c62f00f60acc02080432422096c2468e81024a39ea021c2b304b639e2020c07b0b1214040208e7b0b7643643e882fb036d00ee00c8471005700ac00e80190b6200ec3178049008618bc02a80d31f5a38e48a584650332177a02ac62f00aa009454c907f1cfe39ec6758583151239e202ac62f1cd240e4138914b02f604c2024c5b10c5e010c327862f00da01240698e391f4e3ea423285a50af602840cc917b1f550126327806d0c5e01240128a9920fe39e473d8a8919d501267348ad5206900ee015801d003216c4011803b0c5e010c00f90391f5a2a6473f403b8c9e007400c85b1005618bc01d80439fa63e043968e4a807718bc011907f0afa242415780a502f615ec01d80431f2e26cc71c40438fa2199c73485cb1cf100ee69f8d13153233aa015c019001a3f847d2800d2062009483f8d4701d2415a00cc02b004a0594024802b004a010c01d80190c5e01542df85bd01aa031a02ac62f004a41fc2bd876d21de015402f83dd08f601e41ce405f99c60df468e40558af6068c00a85f519bd0126015802502ca00340158025008641fc01d80190c5e025c2bd8025035e17d40604043805600742ed403b805600940b2801900560074261807b007616f400a8ec080770034064802520fe01ec0d7857b0eda18bc00a822f0ca233da015c0550086006401d805700920204015836e8093062c02440578b8204ea01dc055003200ec06185792422485424683ff0236020201dc0550086006401d805700be18bc3e8910d00c63e8c0158d1080c7071c0d188b519d1017e8fa80151d72071c00a8a131c25015e0068f992086071c2df862f0fa223bc73540558086006402b805f00aa194c2bc405580f606bc00680551f36484490f862f229612347cf88c71c6d017e02f8009000619242dc90bb002a428477a80df0026042a024c43b0091017e03d800d019218bc71b914b00f63e8428c917b1f3d015e00c802302ca015a024c00d02ca3e62021c019003a1652015c3e108f5008606581f4800f001c0069211077a48542a184bb0ade008200cc083004a00ac00c805f008641fc024914b0c5e01ca024c00d004a41fc692914b07ba18bc0018ff51c9a00242df80491f05010e0068025003a3cf48a5907f1e8e010c685405f810600940158019011641fc04f805f058e) (ReplayFast.packedGroup 6 0xbc0068da4803f009c00f803300da16a46d0406d802216a475c40338866009c0178da51b52014c6d0806d1b4616f401991f5034a3322019c5bd004e00ca036c0271b52009c6d68027003e050416f8dae806749946c4402f805e009c09c402f803e009c8dc8052805715841fe4027801a01bc0138def00de009c0368de1005637d42df8033003e4c3c2fa8cd3005e025483f402f9bc2145457f402780da01bc0438503004e35ec0bf8d86804f00cc012801f058a021c017806f006600940368503004e382401e8370804f01b403780870a061254017806f00da00cc00f802712724bd426b84d51c0e130c6b78609051e1552017c06f00660094036801f058a37a40178deb092a37942818027024a4bd46b182a70396379a017c2c50c26174418d9145054214fc31e802e80df10c4008806f15e600ca037c033004a41fc037806d80da01cc00f8def016603140c4814104160ffc6f980b71be901ce00880330116009400f806d00e5022e008806d1e0e007c036801102820b7c786408995b608a425283d480db00cc012801f058a0224019801f013a022c704802500da024c0628d9b0c12102426c809f1c09022e019809d003e022c6c082df1b0d022e01284950116380c0368093018a365c304840909b237fc88080970f95022e012808b092a031416f84091c0e118c08880970f9d027601283f3003d0226019808700220224012801f1e32022c78e820f261e3c82044c01f00660094044808b8c12024a044c01f0066021c008809d0112118c050808b0eda43bc4d8839d07520f5c1d2848d25d613341e940a1803e01b4756408ba61e01b4759408981160b7c044409d8066027410786f9003e03142048f1b09b2027e0a29101012f0ea41eb862b012d027678b82df1e3d025e036844c81270b5415d80b30616093a045c06d1ee902260368f7a810f007c0198069804a0fca019c033003e00ac6ea80690b06007c0158dd500d237646ef80d71bb901a66ef8dd90b76375c8e789ff0fc620940c48ddd0db20afc6ed86091af224e424a84d925b2363c153809505a900ce00f8189006600ac00f8069208640f48189041037605642018a8b0382443405b850f031e082c0fb832a80d300447788ef703363baa019c431006500fe2db85b51e3500be309831b228a178429f8023058214741a082a08057050400f4029850229641f888db09f2106418f88b70daa02e200fc01f0052025c83f4029803e00a404b91988053007c01f80531a2e0204006806900ce1194043401f8052007c189907f1b8610c46668dcb15123722014c431003e0074015907f004a00a2015c0290166031410583ff005634dc1948d3880570884544854a80534034017900a803f00fc00f8029005501868e58cd8805300340308025005237bc54c91991ad100a60308431001a02cc062820b07fe00a41948dec805303141ff80b30416009404491991532359c59d802881132a6401291991add01866ec8431005e375a00fc02b0862003401f801f00c241d481e906f004a41fc1c78d5280c30034030802520fe4664044863f030a3552044c061001a03141ff80b304160fb40fe8089029e1c4427b4061801a237a00fc03f003d00a62dd857b20fa04c42d289ab04d209b422f845b0bd217ac3808322803f007c03080291532009483f919919e101860148a99004a4664745838f1d2d007e06283ff0166082c194801f00662a64012907f233233ba019c0c507fe02cc105808a803f03141ff80b304160ca4019808b153200948cc8e9105be3a3c00f8061002e38aa045c011012502161e0801c807f021401f801d0166082c06283ff0116009480683292015021601f801d010a022c6e580431b1a370c6cf8dc9233241fc6af808319990216045854b018a0ffc059820b00220ca4771403f807e021404bc00107ea4932042c03f005603141ff8023229602cc105917b00020fd4045808504e6024c0088dd91bba16d432c40939de20ca47774085a09a0ca4823403f807e024c04291991ab502168cc8084812702740298da9013a021602981388103014c71f403f805603141ff80b3041600348cc803f010235846b28d6905ae35ac194921f1acd020606283ff0166082c045800d01022a6425788ca810337b41948dee807f00ac8cc8043010a41fc0458093007e020400b8ce11c562a247164093801a004470b4085810a004454c887911950216021808b001a024c04288de81270034044c0111e0902160068271010a00440538f07010704b40414085801a055c7b5408387da07f44af859b09ed02060308e1a80f317b42d74073858a3c2a037c0f319fd01a60298fb280cf014c7ce40619c32337c5448e1280a7003402986c900a621ac22e405381120504029807300c2014c039806f07d2014c039850509b206bc00990e700ce01a2030c5bb0a09014e039806f011201e42de80610102009483f805281030f0426185bd1b42100c8ba848d074e253420785491d72124c24a8fa080f301cc037808900f20664277809280f30cbc03c832509b202cc062820b07fe0624040801105be36b2040ce0d1d8a3ae440588e711c501e67118f231e4e3a7c05980c5004a119410583ff058a3ccc94588e7101501ce0378aaf0332130c2779265012501be0448083035e01bc18c80951266027c0fa406f8112020c18c8095155e))) (q (ReplayFast.packedGroup 6 0x33940fe805d032e393c4538e5080c7003472683c109ae1354261837b1cad01767248e4d00c60212003cfef000e01e479e8aaf00ba01a47fa405d80ba01ca03cc37b155e3fd403980af261e393403c876d104a1c6c4138017075218241d280bb03d502be7ea807323ea02b4692405d810e1d22019c03300b9018e0198062815b00cc0d240ab80660c02054c033121d029e01980aa814b00cc11d40a38066443a050c033127101f6019807c813f00cc858409d8066479a04dc0332175025e019907c810b033c0398085002f00cc0068ff1012e3d0c1bd80cf0136005c7ed409b812e3d0c1bd9003001a3fc404a80cf00e6472c7ed83fb1ca5025e00680cf00e63f6c04d8d2b07ba46e404b409b800a3f6a04bcfdb1fe211fc17b408b8066232a039c08b1fa600cc03985ad1c95024e01987d0811700347f0405180a24882043c3db1fc1020e0088056803f0a1c00f4079806627fa010c4670041015e02b8db280ef00cc8e7406f88ca01962d2805a80c3083c02d4057858e015a02dc0330af5015e0198d5d0af600344d98db680a300cc865404f80660cc2026c165003d012e0198ddb001a37c4012857b0eda43bc0258de702be09e2025c033001a01346de804b0af61ef47038ddb1be2009426a83fb060201846b5404d8066376c0068df1009a007c6ed802521b901361a485de8097003c03d802680930d74116821c808717243f54033808600cc02b802e808700cc01781d70676095c00481ab00de0b9c10b81b8807f004c0068dee807b005470d403b8a760eca019c033007e0532019c033005e00cc435803d006700cc01d8047052a012a01dc033008e010c1a685b500763e1a021c033008e050401d8042808f003c02d404380a63e1a01ec33b04ae04ec037403b80f6001a019c141003900a62dc8a56801718c41e94007831600bc00580071f9a3f1400e849d018a1014204804d0a4200347e4802520fe466468f8e4708ca16d40fe83ed0fda46d42b185ef04ce3f3c07e8fca802f3f9c801803d1a55002e00e848f003a001c006800b002e1c7423f80290076199c3e686c68053062c023800d08fe05a42438fd51c9a009401980291e7a14d401ad07f1a4900ce7f88317103a3fd200bc00b002e012c01a4017800e2abc00580330c92062c021804920fe013c00b80ac809f33e45448ed0809300347ea8e4d1fda3cf483f80831a4900ce005814d006a002c0038aaf008a0094557818b20fe127406284050812013401984e907a6188409140338092026a005c007001619248cc400b8066013c1638fdf1fb61434005404f800e180c1c1857e806700341638fd4800f00740c58033009e001c7e282c71c8e00342c88fc8809f062c019804f1fb2062c019804f001a3fbc16388471ca1013e0c58033001a001c0288fdd1fe6013c0038051031600cc1638fdc80a3062c019800d00a201947ea4051831600cc8e787ff0fa2443446580511c9200ec470802504ce41fc6728a8907da07f445a80771c9e175c0e0857d077a01e2028c8e104e6062c0198051058e3f6a028c18b0066099c043892b092a24e492082b5088e116426682fb25b219ec1e986d70c9a01440ba4087858e3b2a03bc61b15120fb40fe84591c9e48d42c0864a80cb009447082712332393202ec273020242ca027c8471ca9002e8cc862f004a3ce2003c18b0066001c2da8fcc800f062c0198007155e003437e4007831600cc003800b0096211c2da8e508017002c1fa804a800f062c0198007009716d47ec4007831600cc003804b0462211c1638e25002e383a025c18b00660532003c18b0066001c0728025108e466472885bb1cad001e0c58033001a15f48bd80290096013c557800d0afa45ec0c58029000e012a027c18b00660b1c7ed80651fb9012e0c5816908fe00ec44b86670e7a013c69090c51e7100ee72984cf1c91008613e80d8801f00ec2c6800f004200ec04e85850012194c1fa805d1cda022c7374021852a003c01d809d00ee021c00980970b0a027c302921f0462052c004805d0126078c0108a5b0406012c6ee8dd71bb2363c38382b30bde044a04fc013013a021c03b803b0b0a0024329805d0126078c52d8203073e012c55787071bbe37746eb8dd90db20acc08a4097852a2abc6674087807616143d04077813a2abc14a8077051900862c2800903c6024c04382030041021e04381ac81270794149403b813a00ec00780090ca605941fa8e6d004639bc02e808b83ee229c1eb83d10f120ffc1a88d6080bb078c00481f103e6173c16d81ac807700ec00483f5011500ee329805d014200ec004816507ea008c04985b5002a027a049d04520a2146404b405d8142027403b805d02ca004c189405d80ba0aac44480928143027414a800d00262abc6ea409f88ce09d485d807d0ee604341c9873b0a5a0acc15484ab10721e3424c409d80ee0072049c00d2012403c0498dc2812f452c82740938f0e14ba01fc015007d01de14a800908aa01dc049834301961872049c34303e207d40ff83668117005477940778506163a01dc5b7147600ea007c383001e44b404581530522032c8cc801d0816047403b408b858e1872010c2ef0041021e10981f080e746e400e404187820102037c1d9003d01b60178f8280670ba400f402f90d6007a013c0271ae6007c12a40278026099400fc027003e) (q (ReplayFast.packedGroup 6 0x71c0c9903304ce1c7400180952072005c2614011810600040a08013001e019c0028011002a09f403e802509aa02fa00ac013028200541969052802b004400280130002003c0338609065a003400081410026414482581c702b200943ac8267008201342aa8d4505f6130c28790f4802300140098141002248442468051011a414a008c00b0072000e30480030002050400781af063215540f580530512032c195827b00ea01c409b816a8017000400982a5007201043178001001e06bc005893315b608ac008401395e600340008083000a001c00a806f1df1002e000800f035e0e2c0f789330cc62b6a004c01d000f020c000800f155e009c5578007000a0004004805b00261db4877815f1bb1002601f8000800f00240208001001e06bc557804500be00140058093003207c4105800701261dc48868609092e006c153806504ce06440e3819c8037004c0da81c71b29001e00081af008200240068047155e00140058045001e017c049801903e2001c2b492a503e60124105802307fe016400d8587225e007a011c001008e00ac1ea401f820a02dc06e871b1ef1006e1de85b302c600c200cd10d03ee46240c781c700263654119804a801701040048aaf00320034002800b0036182404b805b00961c94877802d003d006e557800d01320bec04b805b0e4a1db4877801f0036057c667401f9baa07ec6694019800200140068047155e01040098ddf1bea167466e401785f6023a008c0910439002655780110012000403b90b50016010400f400b80260002004c011000a0004557800b026a0004007802700ee026c84f80971356422438e800d0012005c00c820d1b86057c6e340198032202a00bc001008e40a40af90128017004455780050002003c01380770136427c844800d008e002c0af828c80232abc0028001001e022c013400ba04a40a438d90088013022c813809b213e01dc844815f01164042003c001008e002c02e842100560a2a002c011003a000400380111cf60024007808100f63a0404d909f000a39e473480171cfe15cc261871d0085005e734809b213e485411983ff008602dc12c84c28023002400680050022005c0118e5f0e3a396429b804e8047000400b8005001e0204011801312b1008e38e8077216a00040198013155e012a00bc011001200040078081002e3a5473082b3013e004c557834a802f000403d80010052008c00b40298002004c5578d6c8047000455780e70026049424a8d56802300140008011097900661ff80c48023000400780810012004400c8aaf09ce026c84f86c510190066000807b002f004c5578d6e80230004007808100f6005c4998adb0632004400a80191c410046004801100aa3a6404484cd014639ca00cc22b041600040d780b707fe0f44111806906d22abc10e4017807a0002008c005000212f4000860f01320c1418785730012003c040807b0e3a026c84f801100260dcc0258d6f1ac2118c3f58d5880230af4347809c8013001c0068e770002004c5684007801a00240088001001e020400280070002005c0468e8f00fe386200bc017000201ec73a4017800201ec00b8041015a33d200bc0970f721354055809b213e01042f98cee80230004007808100f60014745808d1d2d001e00680070013010473580ad19d9001e0008005097a023400680050002003c040807b1d223a2473a80610e3a3a6a002c001001e02040e3801500ee42d4000800f0102010445a8cde8003000c004802f004601cc0008039000a008c00e4005804601cc00b831906f6018c1ed802300e6000426a8079006e029c042814300090006011807300f20064006806d000e3cf40a080b50002020c0148e4c800f008c00b800d0022001c7674011801a008c04340078632003401180730022015c0038ff300d6099c13f876b04d60002011c00d004600ec3724001800200d204ec00101d90266000824e812b0004295409180020dda041c001233101e6000816480d700048b4406980020482032c00104c1013600082628047008c01dc00110d60132011c02300b601dc84490ef02be00ec02b801100024664707401b89b2006a031cfdf001a3fd40328001001a3fd423291991cad014e0008914800700040014041800241fa01dc40b0a5e0b943c44023802e2abc11a4017803a0004039800d1faa0fcc2358fd9014a2982000c02300d200040398017155e020a000c00100460102012c31d00ed008e00a8016803f003c0138dc902fa333200dc06321e9005e000801d004a2abc03485708003005c0008023225e006c03d801f004a024411f88ad1c263bd477b8ef10db2136403e8ef30c12125c03b80a91dde42d417d81c7260a07ca00fc017047e026400d8001043e01ec4c180131afa3c34987876d003e3be43a483db1dd9007e00d8099002e000403d80950f12102c01d8eec8037006c0078001802e00040128eca8037005c04880531d81005e00a80170002006a00bc0170c12191a00bc0150002005c01280911c92025479c809908fe01f404e84d9092a3f7c3248fdc803702640128fd48003008c000802f03aa01ac0d481ab049a06e400d821b003d01ae0eb802e80d301ac01740638ea6025a00cc00d00323f2202ec3fd001500ae1e881330a3600aa002c00d1c9a383c0028e550032391c03180a0800b0f6c719800d000a) (ReplayFast.packedGroup 1 0x4800d00060004009825c8007001c00880130016000481a800f1f2e050481d80411a7e020c0028093221a008445a81fd206e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41455 : (runProg 6 (evenMask 217) (s41455,get4 s41455 0) p41455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h75 h85 h98 h99 h115 h117 h118 h119
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41455 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3811,Z7630,(R u65 Z21 65)⟩,⟨(R u85 Z1124 85),Z5584,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1980,Z6346,Z1980,Z1980⟩,⟨(R Z2892 u118 118),(R Z7168 u119 119),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z379 u4 4),Z4900,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1333,Z5744,Z1333,Z1333⟩,⟨(R Z2183 u98 98),(R Z6564 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3073,Z7271,Z3073,Z3073⟩⟩,⟨⟨Z628,Z5139,Z628,Z628⟩,⟨(R Z1490 u21 21),Z5871,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2345,(R Z6925 u75 75),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7375 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5304,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z6176,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2550 113),(R (R Z7064 u75 75) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3559,Z7493,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3848,Z7712,(R u68 Z184 68)⟩,⟨(R u32 Z1212 32),Z5634,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z6396,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,(R Z7187 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z472,Z4979,Z472,Z472⟩,⟨Z1357,Z5792,Z1357,Z1357⟩,⟨(R u99 Z2229 99),Z6644,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3115,(R Z7294 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R Z665 u69 69),Z5183,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1515,Z6050,Z1515,Z1515⟩,⟨(R u112 Z2385 112),(R Z6961 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,(R Z7397 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z926,Z5386,Z926,Z926⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6222,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2670,(R Z7085 u98 98),Z2670,Z2670⟩,⟨Z3632,(R Z7529 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z285,Z3870,(R Z7752 u98 98),Z285⟩,⟨Z1255,Z5675,Z1255,Z1255⟩,⟨Z2113,(R Z6436 u119 119),Z2113,Z2113⟩,⟨Z2992,Z7212,Z2992,Z2992⟩⟩,⟨⟨Z501,Z5053,Z501,Z501⟩,⟨Z1397,Z5812,Z1397,Z1397⟩,⟨(R u112 Z2275 112),Z6710,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u54 Z3167 54),(R (R Z7316 u75 75) u119 119),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z702,Z5238,Z702,Z702⟩,⟨(R u96 Z1558 96),(R Z6108 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2431 112),(R Z6994 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,(R Z7419 u119 119),Z3424,Z3424⟩⟩,⟨⟨Z989,Z5436,Z989,Z989⟩,⟨Z1871,(R Z6268 u75 75),Z1871,Z1871⟩,⟨(R u54 Z2736 54),Z7106,(R u54 Z2736 54),(R u54 Z2736 54)⟩,⟨Z3694,(R Z7563 u119 119),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4744,Z7805,(R u3 Z307 3)⟩,⟨(R Z1304 u81 81),Z5702,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2142,Z6510,Z2142,Z2142⟩,⟨Z3026,(R Z7244 u119 119),Z3026,Z3026⟩⟩,⟨⟨Z522,Z5091,Z522,Z522⟩,⟨(R u32 Z1430 32),Z5853,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2326,Z6902,Z2326,Z2326⟩,⟨Z3228,(R Z7347 u75 75),Z3228,Z3228⟩⟩,⟨⟨Z741,Z5264,Z741,Z741⟩,⟨(R u96 Z1602 96),Z6145,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),(R Z7043 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3456,(R Z7464 u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1025 68),Z5501,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u54 Z1934 54),Z6306,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2797,Z7145,Z2797,Z2797⟩,⟨Z3759,Z7605,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3818,(R Z7690 u98 98),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1147 u118 118),Z5592,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u99 Z2014 99),Z6360,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u113 Z2928 113),Z7172,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u68 Z392 68),Z4910,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1340,Z5749,Z1340,Z1340⟩,⟨(R Z2187 u98 98),Z6608,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3078,Z7277,Z3078,Z3078⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5144,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1499,(R Z5914 u98 98),Z1499,Z1499⟩,⟨(R u48 Z2350 48),(R Z6931 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7380 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5308,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z6184,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2628,Z7068,Z2628,Z2628⟩,⟨Z3566,Z7498,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3855,Z7717,(R u68 (R Z188 u67 67) 68)⟩,⟨(R u32 Z1221 32),Z5643,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z6408,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7194,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4993,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1362,Z5798,Z1362,Z1362⟩,⟨(R u48 Z2247 48),(R Z6660 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3130 u57 57),(R Z7300 u75 75),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z670 u69 69),Z5188,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1523 32),(R Z6064 u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),(R Z6967 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3380,Z7403,Z3380,Z3380⟩⟩,⟨⟨(R Z932 u81 81),Z5401,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1818,(R Z6234 u75 75),Z1818,Z1818⟩,⟨Z2674,(R Z7091 u119 119),Z2674,Z2674⟩,⟨Z3639,(R Z7542 u119 119),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z289,Z3874,(R Z7757 u98 98),Z289⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5684,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2122,Z6440,Z2122,Z2122⟩,⟨Z2996,(R Z7217 u98 98),Z2996,Z2996⟩⟩,⟨⟨Z505,Z5061,Z505,Z505⟩,⟨(R Z1407 u75 75),Z5816,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2286 112),Z6887,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3190,(R Z7321 u75 75),Z3190,Z3190⟩⟩,⟨⟨Z715,Z5247,Z715,Z715⟩,⟨(R u32 Z1573 32),Z6118,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),Z7010,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3434,Z7436,Z3434,Z3434⟩⟩,⟨⟨Z1002,Z5463,Z1002,Z1002⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6280 u75 75) u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u54 Z2744 54),Z7122,(R u54 Z2744 54),(R u54 Z2744 54)⟩,⟨Z3703,Z7581,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z324 u5 5),Z4761,Z7815,(R Z324 u5 5)⟩,⟨Z1309,Z5707,Z1309,Z1309⟩,⟨Z2151,Z6522,Z2151,Z2151⟩,⟨Z3035,(R Z7249 u98 98),Z3035,Z3035⟩⟩,⟨⟨(R u3 Z532 3),Z5115,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1444 96),Z5858,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2330,(R Z6907 u98 98),Z2330,Z2330⟩,⟨Z3234,(R Z7352 u75 75),Z3234,Z3234⟩⟩,⟨⟨Z748,Z5272,Z748,Z748⟩,⟨(R u96 Z1606 96),(R Z6155 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R Z7049 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3493,Z7468,Z3493,Z3493⟩⟩,⟨⟨Z1037,Z5506,Z1037,Z1037⟩,⟨(R u54 Z1941 54),Z6318,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R Z2810 u51 51),Z7150,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3763,Z7610,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3824,(R Z7695 u98 98),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u85 Z1175 85),Z5603,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2035 48),Z6374,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),(R Z7177 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4926,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z5757,Z1347,Z1347⟩,⟨Z2201,Z6624,Z2201,Z2201⟩,⟨Z3094,Z7282,Z3094,Z3094⟩⟩,⟨⟨Z648,Z5158,Z648,Z648⟩,⟨Z1504,Z5946,Z1504,Z1504⟩,⟨(R u48 Z2361 48),(R Z6949 u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3324,(R Z7385 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5343,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),(R Z6196 u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,Z7074,Z2648,Z2648⟩,⟨Z3613,Z7514,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3860,(R Z7741 u98 98),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1236 96),Z5651,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z6420,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2983,Z7200,Z2983,Z2983⟩⟩,⟨⟨Z488,Z5024,Z488,Z488⟩,⟨Z1374,Z5803,Z1374,Z1374⟩,⟨(R u48 Z2254 48),Z6672,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3152 u117 117),(R Z7305 u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z678,Z5203,Z678,Z678⟩,⟨(R u32 Z1534 32),Z6080,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),(R Z6982 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,Z7408,Z3394,Z3394⟩⟩,⟨⟨Z941,Z5411,Z941,Z941⟩,⟨(R (R Z1842 u4 4) u35 35),(R Z6244 u75 75),(R (R Z1842 u4 4) u35 35),(R (R Z1842 u4 4) u35 35)⟩,⟨(R Z2678 u115 115),Z7096,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3658,Z7546,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z293,Z3878,(R (R Z7765 u98 98) u119 119),Z293⟩,⟨Z1286,Z5692,Z1286,Z1286⟩,⟨(R Z2131 u97 97),(R Z6494 u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3005,(R Z7223 u119 119),Z3005,Z3005⟩⟩,⟨⟨Z509,Z5066,Z509,Z509⟩,⟨(R Z1411 u75 75),Z5835,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2307,Z6893,Z2307,Z2307⟩,⟨Z3207,(R Z7326 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z721,Z5256,Z721,Z721⟩,⟨(R u32 Z1578 32),(R Z6130 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2461 48),Z7016,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3441,Z7442,Z3441,Z3441⟩⟩,⟨⟨(R Z1015 u4 4),Z5476,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6288 u75 75),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u54 Z2754 54),Z7127,(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3710,Z7586,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4775,(R Z7827 u119 119),(R (R Z347 u67 67) u69 69)⟩,⟨Z1315,Z5727,Z1315,Z1315⟩,⟨Z2158,(R Z6538 u98 98),Z2158,Z2158⟩,⟨(R Z3046 u115 115),(R Z7254 u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z590 u4 4),Z5123,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1451 96),Z5863,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2336,(R Z6913 u119 119),Z2336,Z2336⟩,⟨(R Z3259 u119 119),(R (R (R Z7358 u75 75) u98 98) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z772 u75 75),Z5283,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1629 32),Z6162,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2482 112),(R Z7053 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3506,Z7473,Z3506,Z3506⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5540,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1959,Z6326,Z1959,Z1959⟩,⟨(R u54 Z2843 54),Z7155,(R u54 Z2843 54),(R u54 Z2843 54)⟩,⟨Z3769,Z7615,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z180 68),Z3831,(R Z7708 u119 119),(R u68 Z180 68)⟩,⟨(R u85 Z1188 85),Z5622,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2047 48),(R Z6386 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,(R Z7182 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z452 65),Z4933,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,Z5779,Z1353,Z1353⟩,⟨(R Z2214 u35 35),Z6632,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3104,Z7290,Z3104,Z3104⟩⟩,⟨⟨Z656,Z5163,Z656,Z656⟩,⟨(R u85 Z1509 85),(R Z6038 u75 75),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2375 112),Z6956,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,(R (R Z7393 u75 75) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z922,Z5371,Z922,Z922⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6210,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7079,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3617,(R Z7524 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z267,Z3864,(R Z7746 u98 98),Z267⟩,⟨(R u96 Z1244 96),Z5662,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6426,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z7207,Z2988,Z2988⟩⟩,⟨⟨Z495,Z5040,Z495,Z495⟩,⟨Z1385,Z5808,Z1385,Z1385⟩,⟨(R u48 Z2261 48),(R Z6698 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3157 u117 117),(R (R Z7310 u75 75) u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z693,Z5221,Z693,Z693⟩,⟨(R u96 Z1548 96),Z6100,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2411 48),(R Z6988 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3412,(R Z7413 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5417,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u99 Z1852 99),(R (R Z6256 u75 75) u98 98),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7101,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,⟨Z3665,Z7551,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3882,Z7800,(R Z297 u69 69)⟩,⟨Z1296,Z5698,Z1296,Z1296⟩,⟨Z2136,Z6503,Z2136,Z2136⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7238 u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z5070,Z518,Z518⟩,⟨(R u32 Z1419 32),Z5848,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2314,Z6898,Z2314,Z2314⟩,⟨Z3222,(R Z7331 u75 75),Z3222,Z3222⟩⟩,⟨⟨Z737,Z5260,Z737,Z737⟩,⟨(R u32 Z1582 32),Z6139,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2467 48),Z7038,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3449,(R Z7450 u98 98),Z3449,Z3449⟩⟩,⟨⟨Z1019,Z5489,Z1019,Z1019⟩,⟨(R u54 Z1927 54),Z6294,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 (R Z2759 u50 50) 54),(R (R Z7133 u98 98) u119 119),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,⟨Z3733,(R (R Z7593 u98 98) u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z353,Z4854,Z353,Z353⟩,⟨Z1322,Z5739,Z1322,Z1322⟩,⟨Z2168,(R (R Z6554 u98 98) u119 119),Z2168,Z2168⟩,⟨(R Z3051 u115 115),Z7266,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z614 u75 75),Z5132,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1458 96),Z5867,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2341,(R Z6919 u75 75),Z2341,Z2341⟩,⟨Z3264,(R Z7370 u75 75),Z3264,Z3264⟩⟩,⟨⟨Z777,Z5294,Z777,Z777⟩,⟨(R u96 Z1645 96),Z6168,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R (R Z7058 u75 75) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3515,Z7486,Z3515,Z3515⟩⟩,⟨⟨(R u54 Z1108 54),Z5558,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R Z1974 u118 118),Z6338,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2865,Z7160,Z2865,Z2865⟩,⟨Z3793,Z7621,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3813,Z7631,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u85 Z1126 85),Z5586,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1993,Z6348,Z1993,Z1993⟩,⟨(R u113 Z2921 113),(R Z7169 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u68 Z380 68),Z4901,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1335,Z5745,Z1335,Z1335⟩,⟨(R Z2184 u98 98),(R Z6568 u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3074,Z7272,Z3074,Z3074⟩⟩,⟨⟨Z634,Z5141,Z634,Z634⟩,⟨(R Z1491 u21 21),Z5872,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2346,(R Z6926 u75 75),Z2346,Z2346⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7376 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5305,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z6178,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2552 113),(R Z7065 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3560,Z7494,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3849,(R Z7714 u119 119),(R u68 Z185 68)⟩,⟨(R u32 Z1215 32),Z5635,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z6398,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7188,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z475,Z4982,Z475,Z475⟩,⟨Z1358,Z5794,Z1358,Z1358⟩,⟨(R u99 Z2232 99),Z6648,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3121,(R Z7296 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R Z666 u69 69),Z5184,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1520 32),Z6058,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),Z6963,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3372,Z7398,Z3372,Z3372⟩⟩,⟨⟨Z927,Z5387,Z927,Z927⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6224,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨Z2671,Z7087,Z2671,Z2671⟩,⟨Z3633,(R Z7530 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z286,Z3871,(R Z7753 u98 98),Z286⟩,⟨(R (R Z1275 u9 9) u17 17),Z5676,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2115,Z6437,Z2115,Z2115⟩,⟨Z2993,Z7213,Z2993,Z2993⟩⟩,⟨⟨Z502,Z5056,Z502,Z502⟩,⟨Z1399,Z5813,Z1399,Z1399⟩,⟨(R u112 Z2279 112),Z6712,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u54 Z3175 54),(R Z7317 u75 75),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z704,Z5240,Z704,Z704⟩,⟨(R u96 Z1559 96),Z6110,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2432 112),(R (R Z6997 u98 98) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,Z7420,Z3427,Z3427⟩⟩,⟨⟨Z990,Z5439,Z990,Z990⟩,⟨Z1879,(R Z6270 u75 75),Z1879,Z1879⟩,⟨(R u54 Z2738 54),(R Z7118 u98 98),(R u54 Z2738 54),(R u54 Z2738 54)⟩,⟨Z3697,Z7566,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z308,Z4751,Z7807,Z308⟩,⟨(R Z1305 u81 81),Z5704,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2144,Z6512,Z2144,Z2144⟩,⟨Z3028,Z7245,Z3028,Z3028⟩⟩,⟨⟨(R u3 Z529 3),Z5093,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1431 32),Z5855,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,Z6903,Z2327,Z2327⟩,⟨Z3229,(R (R Z7349 u75 75) u119 119),Z3229,Z3229⟩⟩,⟨⟨Z742,Z5265,Z742,Z742⟩,⟨(R u96 Z1603 96),Z6146,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),Z7045,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,Z7465,Z3460,Z3460⟩⟩,⟨⟨(R u68 Z1027 68),Z5502,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u54 Z1936 54),Z6308,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2807,Z7146,Z2807,Z2807⟩,⟨Z3760,Z7606,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3820,(R Z7691 u98 98),(R u65 Z66 65)⟩,⟨Z1148,Z5593,Z1148,Z1148⟩,⟨(R u99 Z2016 99),(R Z6362 u98 98),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2930 113),(R Z7173 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u68 Z398 68),Z4912,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1341,Z5750,Z1341,Z1341⟩,⟨(R Z2188 u98 98),(R Z6614 u119 119),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3080,(R Z7279 u119 119),Z3080,Z3080⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5145,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u85 Z1500 85),Z5922,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2351 48),Z6933,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R Z7381 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z883,Z5309,Z883,Z883⟩,⟨(R u96 Z1654 96),Z6190,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,Z7069,Z2645,Z2645⟩,⟨Z3569,Z7499,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3856,Z7720,(R u68 (R Z189 u67 67) 68)⟩,⟨(R u96 Z1229 96),Z5645,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R Z6410 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,Z7196,Z2978,Z2978⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5001,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1363,Z5799,Z1363,Z1363⟩,⟨(R u48 Z2248 48),Z6664,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3131 u57 57),(R Z7301 u75 75),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z671,Z5189,Z671,Z671⟩,⟨(R u32 Z1531 32),Z6072,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2390 112),Z6968,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3390,Z7404,Z3390,Z3390⟩⟩,⟨⟨(R Z933 u81 81),Z5408,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1830,(R Z6238 u75 75),Z1830,Z1830⟩,⟨(R Z2675 u115 115),Z7092,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3641,Z7543,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z290,Z3875,(R Z7758 u98 98),Z290⟩,⟨Z1281,Z5688,Z1281,Z1281⟩,⟨Z2125,Z6444,Z2125,Z2125⟩,⟨Z2997,Z7219,Z2997,Z2997⟩⟩,⟨⟨Z506,Z5062,Z506,Z506⟩,⟨Z1408,Z5828,Z1408,Z1408⟩,⟨(R u112 Z2287 112),Z6888,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,(R (R Z7322 u75 75) u98 98),Z3191,Z3191⟩⟩,⟨⟨Z718,Z5249,Z718,Z718⟩,⟨(R u32 Z1574 32),Z6125,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2436 112),(R Z7012 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3436,Z7438,Z3436,Z3436⟩⟩,⟨⟨Z1004,Z5464,Z1004,Z1004⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6282 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u54 Z2748 54),(R Z7124 u119 119),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3704,Z7582,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z335,Z4763,Z7816,Z335⟩,⟨Z1311,Z5712,Z1311,Z1311⟩,⟨Z2152,Z6524,Z2152,Z2152⟩,⟨Z3037,(R Z7250 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z535 u9 9),Z5118,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1445 96),Z5859,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2332,Z6909,Z2332,Z2332⟩,⟨Z3235,(R (R Z7354 u75 75) u98 98),Z3235,Z3235⟩⟩,⟨⟨Z764,Z5278,Z764,Z764⟩,⟨(R u96 Z1607 96),(R Z6156 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),Z7050,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3495,(R Z7470 u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u85 Z1070 85),Z5507,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1942,Z6320,Z1942,Z1942⟩,⟨(R Z2813 u51 51),Z7151,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3764,Z7611,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3825,(R Z7696 u98 98),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u85 Z1177 85),Z5606,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2039 48),Z6376,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2937 113),(R (R Z7178 u75 75) u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4928,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,Z5758,Z1348,Z1348⟩,⟨Z2202,Z6626,Z2202,Z2202⟩,⟨Z3099,(R Z7287 u119 119),Z3099,Z3099⟩⟩,⟨⟨Z650,Z5159,Z650,Z650⟩,⟨Z1505,Z5950,Z1505,Z1505⟩,⟨(R u48 Z2362 48),Z6951,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,(R Z7386 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5345,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6202,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7075,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3614,Z7515,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z247,Z3861,(R Z7742 u98 98),Z247⟩,⟨(R u96 Z1238 96),Z5652,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z2984,Z7202,Z2984,Z2984⟩⟩,⟨⟨Z489,Z5025,Z489,Z489⟩,⟨Z1375,Z5805,Z1375,Z1375⟩,⟨(R u48 Z2255 48),(R Z6690 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3153 u117 117),(R Z7306 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z679,Z5211,Z679,Z679⟩,⟨(R u32 Z1535 32),(R Z6088 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),Z6984,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,Z7409,Z3395,Z3395⟩⟩,⟨⟨(R u3 Z944 3),Z5413,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z6250 u75 75),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R Z2679 u115 115),(R Z7097 u98 98),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3660,(R Z7548 u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3879,(R Z7767 u98 98),(R Z294 u69 69)⟩,⟨Z1290,Z5694,Z1290,Z1290⟩,⟨(R Z2133 u97 97),(R Z6496 u98 98),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3006,Z7224,Z3006,Z3006⟩⟩,⟨⟨Z510,Z5067,Z510,Z510⟩,⟨(R Z1412 u75 75),Z5837,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2308,Z6894,Z2308,Z2308⟩,⟨(R Z3208 u118 118),(R (R Z7328 u75 75) u119 119),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z723,Z5257,Z723,Z723⟩,⟨(R u32 Z1579 32),(R Z6132 u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2462 48),(R Z7018 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3445,Z7443,Z3445,Z3445⟩⟩,⟨⟨Z1016,Z5478,Z1016,Z1016⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6289 u75 75),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7129 u98 98),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,⟨Z3712,(R Z7589 u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4779,(R Z7828 u119 119),(R (R Z348 u67 67) u69 69)⟩,⟨Z1316,Z5733,Z1316,Z1316⟩,⟨Z2159,(R Z6540 u98 98),Z2159,Z2159⟩,⟨(R Z3047 u115 115),(R Z7255 u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z591 u4 4),Z5125,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1452 96),Z5864,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,Z6914,Z2338,Z2338⟩,⟨Z3260,(R (R Z7359 u75 75) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R Z773 u75 75),Z5284,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1642 32),Z6164,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R Z7054 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3510,Z7478,Z3510,Z3510⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5541,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6328,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u54 Z2844 54),Z7156,(R u54 Z2844 54),(R u54 Z2844 54)⟩,⟨Z3771,Z7616,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z181 68),Z3832,Z7709,(R u68 Z181 68)⟩,⟨Z1191,Z5623,Z1191,Z1191⟩,⟨(R u48 Z2048 48),(R Z6388 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R (R Z7184 u75 75) u119 119),Z2958,Z2958⟩⟩,⟨⟨(R Z455 u75 75),Z4943,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1354,Z5784,Z1354,Z1354⟩,⟨(R u99 Z2217 99),(R Z6638 u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3105,Z7291,Z3105,Z3105⟩⟩,⟨⟨Z657,Z5164,Z657,Z657⟩,⟨(R u85 Z1510 85),(R Z6040 u75 75),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2376 112),Z6957,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R (R Z7394 u75 75) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z923,Z5372,Z923,Z923⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6212,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2666,Z7080,Z2666,Z2666⟩,⟨Z3618,(R Z7525 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3866,(R Z7747 u98 98),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z5671,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6427,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2989,Z7208,Z2989,Z2989⟩⟩,⟨⟨Z497,Z5047,Z497,Z497⟩,⟨Z1388,Z5809,Z1388,Z1388⟩,⟨(R u112 Z2269 112),(R Z6700 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R Z7312 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z694,Z5230,Z694,Z694⟩,⟨(R u96 Z1549 96),Z6101,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),Z6989,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3417,Z7415,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5427,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u99 (R u68 Z1853 68) 99),(R Z6262 u75 75),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R u49 Z2692 49),(R Z7103 u119 119),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3666,(R Z7553 u119 119),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3885,Z7801,(R Z298 u69 69)⟩,⟨Z1299,Z5699,Z1299,Z1299⟩,⟨Z2138,Z6504,Z2138,Z2138⟩,⟨(R (R Z3021 u51 51) u57 57),Z7240,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z5071,Z519,Z519⟩,⟨(R u32 Z1420 32),Z5849,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2315,Z6899,Z2315,Z2315⟩,⟨Z3223,(R (R Z7343 u75 75) u98 98),Z3223,Z3223⟩⟩,⟨⟨Z738,Z5261,Z738,Z738⟩,⟨(R u96 Z1599 96),Z6140,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),Z7039,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,(R Z7452 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1021 68),Z5490,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u54 Z1930 54),Z6296,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2789,(R Z7134 u98 98),Z2789,Z2789⟩,⟨Z3735,(R Z7594 u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z374 u4 4),Z4875,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1325,Z5741,Z1325,Z1325⟩,⟨Z2169,(R (R Z6556 u98 98) u119 119),Z2169,Z2169⟩,⟨Z3052,(R Z7268 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z618,Z5133,Z618,Z618⟩,⟨Z1466,Z5868,Z1466,Z1466⟩,⟨Z2342,(R Z6921 u75 75),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7371 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5297,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),(R Z6170 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7060 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3536,Z7487,Z3536,Z3536⟩⟩,⟨⟨(R u54 Z1113 54),Z5570,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6340,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R Z2887 u118 118) u119 119),Z7161,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3794,Z7622,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3816,Z7632,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u85 Z1127 85),Z5588,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u99 Z2004 99),Z6350,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u113 Z2924 113),Z7170,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u68 Z385 68),Z4903,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1337,Z5746,Z1337,Z1337⟩,⟨Z2185,Z6602,Z2185,Z2185⟩,⟨Z3075,(R Z7274 u119 119),Z3075,Z3075⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5142,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u85 Z1497 85),Z5887,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2347,(R (R Z6928 u75 75) u119 119),Z2347,Z2347⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7377 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5306,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z6180,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2557 113),(R Z7066 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3561,Z7495,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3852,Z7715,(R u68 Z186 68)⟩,⟨(R u32 Z1218 32),Z5636,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z6400,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7189,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z478,Z4984,Z478,Z478⟩,⟨Z1359,Z5796,Z1359,Z1359⟩,⟨(R Z2238 u75 75),Z6652,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3126 u57 57),(R (R Z7297 u75 75) u98 98),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z5185,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1521 32),Z6060,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),Z6964,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3375,Z7400,Z3375,Z3375⟩⟩,⟨⟨Z928,Z5388,Z928,Z928⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6228,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨Z2672,Z7088,Z2672,Z2672⟩,⟨Z3635,Z7539,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z287,Z3872,(R (R Z7755 u98 98) u119 119),Z287⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5677,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2116,Z6438,Z2116,Z2116⟩,⟨Z2994,Z7214,Z2994,Z2994⟩⟩,⟨⟨Z503,Z5058,Z503,Z503⟩,⟨Z1401,Z5814,Z1401,Z1401⟩,⟨(R u112 Z2280 112),Z6884,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u54 Z3176 54),(R Z7318 u75 75),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z706,Z5242,Z706,Z706⟩,⟨(R u96 Z1560 96),Z6112,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2433 112),(R Z7000 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3432,Z7421,Z3432,Z3432⟩⟩,⟨⟨Z991,Z5453,Z991,Z991⟩,⟨(R Z1892 u33 33),(R Z6272 u75 75),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u54 Z2742 54),Z7120,(R u54 Z2742 54),(R u54 Z2742 54)⟩,⟨Z3699,(R Z7578 u98 98),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z309,Z4755,(R Z7812 u119 119),Z309⟩,⟨(R Z1306 u81 81),Z5705,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2145,(R Z6518 u119 119),Z2145,Z2145⟩,⟨Z3031,Z7246,Z3031,Z3031⟩⟩,⟨⟨(R u3 Z530 3),Z5097,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1432 32),Z5856,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2328,Z6904,Z2328,Z2328⟩,⟨Z3231,(R Z7350 u75 75),Z3231,Z3231⟩⟩,⟨⟨Z743,Z5266,Z743,Z743⟩,⟨(R u96 Z1604 96),Z6148,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),Z7046,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3488,Z7466,Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1029 68),Z5503,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1937,(R Z6310 u98 98),Z1937,Z1937⟩,⟨(R Z2808 u51 51),(R Z7148 u119 119),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3761,(R Z7608 u119 119),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3821,(R (R Z7693 u98 98) u119 119),(R u65 Z67 65)⟩,⟨Z1167,Z5597,Z1167,Z1167⟩,⟨(R u99 Z2021 99),(R Z6364 u98 98),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u113 Z2933 113),(R Z7174 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z403,Z4916,Z403,Z403⟩,⟨Z1342,Z5751,Z1342,Z1342⟩,⟨Z2189,(R Z6616 u119 119),Z2189,Z2189⟩,⟨Z3081,Z7280,Z3081,Z3081⟩⟩,⟨⟨Z645,Z5146,Z645,Z645⟩,⟨(R u85 Z1501 85),Z5930,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2352 48),Z6946,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,(R Z7382 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z894,Z5310,Z894,Z894⟩,⟨(R u96 Z1655 96),Z6192,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,Z7071,Z2646,Z2646⟩,⟨Z3572,Z7500,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3858,(R Z7727 u119 119),(R u68 (R Z190 u67 67) 68)⟩,⟨(R u96 Z1232 96),Z5648,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R Z6412 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2979,(R Z7198 u119 119),Z2979,Z2979⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5007,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1371,Z5800,Z1371,Z1371⟩,⟨(R u48 Z2249 48),Z6668,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,(R (R Z7303 u75 75) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z676,Z5192,Z676,Z676⟩,⟨(R u32 Z1532 32),Z6074,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),Z6969,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,Z7405,Z3392,Z3392⟩⟩,⟨⟨(R Z934 u81 81),Z5409,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1832,(R Z6240 u75 75),Z1832,Z1832⟩,⟨(R Z2676 u115 115),Z7093,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3654,Z7544,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z291,Z3876,(R (R Z7763 u98 98) u119 119),Z291⟩,⟨Z1283,Z5689,Z1283,Z1283⟩,⟨Z2128,Z6446,Z2128,Z2128⟩,⟨Z2998,Z7220,Z2998,Z2998⟩⟩,⟨⟨Z507,Z5063,Z507,Z507⟩,⟨(R Z1409 u75 75),Z5833,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2295,Z6890,Z2295,Z2295⟩,⟨Z3194,(R Z7324 u75 75),Z3194,Z3194⟩⟩,⟨⟨Z719,Z5252,Z719,Z719⟩,⟨(R u32 Z1575 32),Z6126,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),Z7013,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3437,(R Z7440 u119 119),Z3437,Z3437⟩⟩,⟨⟨(R Z1010 u4 4),Z5474,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1899,(R Z6284 u75 75),Z1899,Z1899⟩,⟨(R u54 Z2749 54),Z7125,(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3706,(R Z7584 u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z336,Z4769,Z7817,Z336⟩,⟨Z1312,Z5720,Z1312,Z1312⟩,⟨Z2154,Z6528,Z2154,Z2154⟩,⟨Z3041,(R Z7251 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z565,Z5120,Z565,Z565⟩,⟨(R u96 Z1446 96),Z5860,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2333,Z6910,Z2333,Z2333⟩,⟨Z3236,(R (R Z7355 u75 75) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z765,Z5280,Z765,Z765⟩,⟨(R u96 Z1608 96),Z6158,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),Z7051,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3496,Z7471,Z3496,Z3496⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5508,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u54 Z1943 54),Z6322,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2840,Z7152,Z2840,Z2840⟩,⟨Z3765,Z7612,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3829,Z7705,(R u3 (R u1 Z102 1) 3)⟩,⟨(R u85 Z1185 85),Z5618,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2041 48),Z6378,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2939 113),(R Z7180 u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4930,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,Z5759,Z1349,Z1349⟩,⟨Z2205,Z6628,Z2205,Z2205⟩,⟨Z3101,(R Z7288 u119 119),Z3101,Z3101⟩⟩,⟨⟨Z651,Z5160,Z651,Z651⟩,⟨(R u85 Z1506 85),Z5951,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2363 48),Z6952,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,(R Z7387 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z920,Z5362,Z920,Z920⟩,⟨Z1723,Z6204,Z1723,Z1723⟩,⟨(R (R Z2650 u50 50) u51 51),Z7076,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3615,(R Z7518 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z261,Z3862,(R (R Z7744 u98 98) u119 119),Z261⟩,⟨(R u96 Z1241 96),Z5658,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z6424,Z2084,Z2084⟩,⟨Z2985,Z7204,Z2985,Z2985⟩⟩,⟨⟨Z491,Z5027,Z491,Z491⟩,⟨Z1376,Z5806,Z1376,Z1376⟩,⟨(R u48 Z2259 48),(R Z6692 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3155 u117 117),(R Z7307 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z680,Z5213,Z680,Z680⟩,⟨(R u96 Z1546 96),Z6092,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z6985,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,Z7410,Z3397,Z3397⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5414,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u99 Z1850 99),(R Z6252 u75 75),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7099,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,⟨Z3661,Z7549,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3880,Z7797,(R Z295 u69 69)⟩,⟨Z1292,Z5696,Z1292,Z1292⟩,⟨(R Z2134 u97 97),Z6501,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3009,Z7225,Z3009,Z3009⟩⟩,⟨⟨Z511,Z5068,Z511,Z511⟩,⟨Z1413,Z5845,Z1413,Z1413⟩,⟨Z2312,Z6895,Z2312,Z2312⟩,⟨(R Z3210 u118 118),(R Z7329 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z735,Z5258,Z735,Z735⟩,⟨(R u32 Z1580 32),Z6137,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2465 48),Z7021,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3446,(R Z7445 u98 98),Z3446,Z3446⟩⟩,⟨⟨Z1017,Z5479,Z1017,Z1017⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6290 u75 75),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u54 (R Z2756 u50 50) 54),(R Z7130 u98 98),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,⟨Z3722,(R Z7590 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4831,(R Z7829 u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨Z1317,Z5734,Z1317,Z1317⟩,⟨Z2162,(R Z6544 u98 98),Z2162,Z2162⟩,⟨(R Z3049 u115 115),(R Z7256 u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u68 Z605 68),Z5127,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1456 96),Z5865,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2339,Z6916,Z2339,Z2339⟩,⟨(R Z3261 u119 119),(R (R Z7360 u75 75) u98 98),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z774,Z5291,Z774,Z774⟩,⟨(R u96 Z1643 96),Z6165,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R Z7055 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3512,(R Z7483 u119 119),Z3512,Z3512⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5555,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1972 u98 98),(R Z6334 u119 119),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2846,Z7157,Z2846,Z2846⟩,⟨Z3773,Z7617,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z182 68),Z3842,Z7710,(R u68 Z182 68)⟩,⟨(R Z1199 u119 119),Z5624,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2050 48),Z6390,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z7185 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z459,Z4957,Z459,Z459⟩,⟨Z1355,Z5785,Z1355,Z1355⟩,⟨(R u99 Z2223 99),(R Z6640 u119 119),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3108,Z7292,Z3108,Z3108⟩⟩,⟨⟨Z660,Z5173,Z660,Z660⟩,⟨Z1511,Z6042,Z1511,Z1511⟩,⟨(R u112 Z2377 112),Z6958,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,(R Z7395 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z924,Z5377,Z924,Z924⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6218 u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2668,Z7082,Z2668,Z2668⟩,⟨Z3619,(R (R Z7527 u98 98) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3868,(R (R Z7750 u98 98) u119 119),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5673,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6428,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2990,Z7209,Z2990,Z2990⟩⟩,⟨⟨Z498,Z5049,Z498,Z498⟩,⟨Z1390,Z5810,Z1390,Z1390⟩,⟨(R u112 Z2273 112),Z6704,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u54 Z3163 54),(R Z7313 u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z695,Z5235,Z695,Z695⟩,⟨(R u96 Z1556 96),Z6102,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),Z6991,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3418,Z7416,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5429,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u99 (R u68 Z1854 68) 99),(R Z6264 u75 75),(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R u49 Z2693 49),Z7104,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3668,Z7555,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z300,Z3886,Z7802,Z300⟩,⟨(R Z1301 u81 81),Z5700,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2139,Z6506,Z2139,Z2139⟩,⟨(R (R Z3023 u51 51) u57 57),Z7241,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z520 3),Z5072,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1425 32),Z5850,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2318,Z6900,Z2318,Z2318⟩,⟨Z3225,(R Z7345 u75 75),Z3225,Z3225⟩⟩,⟨⟨Z739,Z5262,Z739,Z739⟩,⟨(R u96 Z1600 96),Z6142,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),Z7040,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,Z7461,Z3452,Z3452⟩⟩,⟨⟨(R u68 Z1023 68),Z5492,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1931,Z6298,Z1931,Z1931⟩,⟨Z2795,(R Z7135 u98 98),Z2795,Z2795⟩,⟨Z3756,(R Z7595 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z377,Z4882,Z377,Z377⟩,⟨Z1327,Z5742,Z1327,Z1327⟩,⟨Z2172,(R Z6558 u98 98),Z2172,Z2172⟩,⟨Z3054,Z7269,Z3054,Z3054⟩⟩,⟨⟨Z621,Z5134,Z621,Z621⟩,⟨Z1485,Z5869,Z1485,Z1485⟩,⟨Z2343,(R (R Z6922 u75 75) u98 98),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7373 u75 75) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5298,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),(R Z6172 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2508 113),(R Z7061 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3553,Z7490,Z3553,Z3553⟩⟩,⟨⟨(R u54 Z1114 54),Z5582,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6342,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7162,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3799,(R Z7627 u119 119),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3817,(R Z7689 u98 98),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u85 Z1129 85),Z5591,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u99 Z2010 99),Z6358,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u113 Z2927 113),Z7171,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u68 Z386 68),Z4904,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1338,Z5748,Z1338,Z1338⟩,⟨(R Z2186 u98 98),Z6604,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3077,Z7276,Z3077,Z3077⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5143,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1498,Z5895,Z1498,Z1498⟩,⟨(R u48 Z2349 48),(R Z6930 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7379 u75 75) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5307,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z6182,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z7067 u75 75),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3564,(R Z7497 u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3854,Z7716,(R u68 Z187 68)⟩,⟨(R u32 Z1219 32),Z5637,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z6406,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7191,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4989,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1360,Z5797,Z1360,Z1360⟩,⟨(R u48 Z2243 48),(R Z6658 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3127 u57 57),(R Z7299 u75 75),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z669 u69 69),Z5186,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1522 32),(R Z6062 u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),Z6965,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3378,(R Z7401 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R Z930 u81 81),Z5389,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6232,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z2673,Z7089,Z2673,Z2673⟩,⟨Z3637,Z7540,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z288,Z3873,(R Z7756 u98 98),Z288⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5679,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2121,Z6439,Z2121,Z2121⟩,⟨Z2995,Z7216,Z2995,Z2995⟩⟩,⟨⟨Z504,Z5060,Z504,Z504⟩,⟨Z1404,Z5815,Z1404,Z1404⟩,⟨(R u112 Z2285 112),(R Z6885 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,(R Z7319 u75 75),Z3181,Z3181⟩⟩,⟨⟨Z707,Z5243,Z707,Z707⟩,⟨(R u96 Z1561 96),Z6114,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2434 112),Z7009,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3433,Z7422,Z3433,Z3433⟩⟩,⟨⟨Z993,Z5459,Z993,Z993⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6278 u75 75) u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u54 Z2743 54),Z7121,(R u54 Z2743 54),(R u54 Z2743 54)⟩,⟨Z3701,Z7580,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4757,(R Z7814 u119 119),(R u3 Z317 3)⟩,⟨Z1307,Z5706,Z1307,Z1307⟩,⟨Z2146,(R Z6520 u119 119),Z2146,Z2146⟩,⟨Z3032,Z7247,Z3032,Z3032⟩⟩,⟨⟨Z531,Z5101,Z531,Z531⟩,⟨(R u96 Z1440 96),Z5857,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2329,Z6906,Z2329,Z2329⟩,⟨Z3233,(R Z7351 u75 75),Z3233,Z3233⟩⟩,⟨⟨Z747,Z5267,Z747,Z747⟩,⟨(R u96 Z1605 96),(R Z6154 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),Z7047,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3491,Z7467,Z3491,Z3491⟩⟩,⟨⟨(R u68 Z1031 68),Z5505,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u54 Z1940 54),(R Z6312 u98 98),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2809 u51 51),Z7149,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3762,Z7609,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7694 u98 98),(R u65 Z69 65)⟩,⟨(R Z1170 u21 21),Z5601,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2027 u119 119),Z6372,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2934 113),(R Z7175 u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4917,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z5752,Z1343,Z1343⟩,⟨Z2193,Z6620,Z2193,Z2193⟩,⟨Z3087,Z7281,Z3087,Z3087⟩⟩,⟨⟨Z647,Z5147,Z647,Z647⟩,⟨(R u85 Z1503 85),Z5942,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2360 48),Z6948,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3322,(R (R Z7384 u75 75) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5312,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),(R Z6194 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,(R Z7072 u98 98),Z2647,Z2647⟩,⟨Z3589,(R Z7512 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3859,(R Z7729 u119 119),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u96 Z1235 96),Z5649,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z6418,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2982,Z7199,Z2982,Z2982⟩⟩,⟨⟨Z486,Z5022,Z486,Z486⟩,⟨Z1372,Z5801,Z1372,Z1372⟩,⟨(R u48 Z2253 48),Z6670,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3150,(R Z7304 u75 75),Z3150,Z3150⟩⟩,⟨⟨Z677,Z5197,Z677,Z677⟩,⟨(R u32 Z1533 32),Z6076,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),Z6970,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,(R Z7407 u119 119),Z3393,Z3393⟩⟩,⟨⟨Z936,Z5410,Z936,Z936⟩,⟨(R Z1839 u35 35),(R Z6242 u75 75),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2677 u115 115),Z7094,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3656,Z7545,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z292,Z3877,(R (R Z7764 u98 98) u119 119),Z292⟩,⟨Z1284,Z5690,Z1284,Z1284⟩,⟨(R Z2130 u97 97),Z6448,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2999,Z7221,Z2999,Z2999⟩⟩,⟨⟨Z508,Z5064,Z508,Z508⟩,⟨(R Z1410 u75 75),Z5834,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2303,(R Z6891 u98 98),Z2303,Z2303⟩,⟨(R Z3206 u118 118),(R Z7325 u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z720,Z5253,Z720,Z720⟩,⟨(R u32 Z1576 32),Z6128,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2457 48),Z7015,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,Z7441,Z3439,Z3439⟩⟩,⟨⟨(R Z1014 u4 4),Z5475,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6286 u75 75),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u54 Z2750 54),Z7126,(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3708,Z7585,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z346,Z4773,(R Z7819 u119 119),Z346⟩,⟨Z1314,Z5724,Z1314,Z1314⟩,⟨Z2156,Z6532,Z2156,Z2156⟩,⟨Z3044,(R (R Z7253 u98 98) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z588,Z5122,Z588,Z588⟩,⟨(R u96 Z1450 96),Z5862,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,Z6911,Z2335,Z2335⟩,⟨(R Z3258 u119 119),(R (R Z7356 u75 75) u98 98),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z771 u75 75),Z5281,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1628 32),Z6160,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2481 112),Z7052,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3500,Z7472,Z3500,Z3500⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5537,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1954,Z6324,Z1954,Z1954⟩,⟨(R u54 Z2841 54),(R Z7154 u119 119),(R u54 Z2841 54),(R u54 Z2841 54)⟩,⟨Z3767,(R Z7614 u119 119),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z179 68),Z3830,Z7706,(R u68 Z179 68)⟩,⟨(R u85 Z1186 85),Z5621,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2044 48),Z6380,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2942,(R Z7181 u75 75),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z450 65),Z4932,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1350,Z5760,Z1350,Z1350⟩,⟨Z2208,Z6630,Z2208,Z2208⟩,⟨Z3103,(R Z7289 u119 119),Z3103,Z3103⟩⟩,⟨⟨Z654,Z5161,Z654,Z654⟩,⟨(R u85 Z1507 85),Z6030,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2364 48),(R Z6955 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R (R Z7392 u75 75) u119 119),Z3331,Z3331⟩⟩,⟨⟨Z921,Z5368,Z921,Z921⟩,⟨(R (R Z1733 u33 33) u50 50),Z6208,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7078 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3616,(R Z7523 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z262,Z3863,(R Z7745 u98 98),Z262⟩,⟨(R u96 Z1242 96),Z5661,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6425,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2987,(R Z7205 u98 98),Z2987,Z2987⟩⟩,⟨⟨Z492,Z5028,Z492,Z492⟩,⟨Z1380,Z5807,Z1380,Z1380⟩,⟨(R u48 Z2260 48),(R Z6696 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3156 u117 117),(R Z7309 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z692,Z5217,Z692,Z692⟩,⟨(R u96 Z1547 96),Z6096,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2409 48),Z6986,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3399,Z7412,Z3399,Z3399⟩⟩,⟨⟨Z967,Z5415,Z967,Z967⟩,⟨(R u99 (R u68 Z1851 68) 99),(R (R Z6254 u75 75) u98 98),(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7100,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,⟨Z3663,Z7550,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3881,(R Z7799 u119 119),(R Z296 u69 69)⟩,⟨Z1293,Z5697,Z1293,Z1293⟩,⟨(R Z2135 u97 97),Z6502,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3018,Z7226,Z3018,Z3018⟩⟩,⟨⟨(R u3 Z517 3),Z5069,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1414 32),Z5847,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2313,(R Z6897 u119 119),Z2313,Z2313⟩,⟨Z3211,(R Z7330 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z736,Z5259,Z736,Z736⟩,⟨(R u32 Z1581 32),Z6138,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2466 48),(R Z7037 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3447,(R Z7446 u98 98),Z3447,Z3447⟩⟩,⟨⟨(R u68 Z1018 68),Z5480,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1924,(R Z6292 u75 75),Z1924,Z1924⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7131 u98 98),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,⟨Z3724,(R Z7591 u98 98),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4848,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1321,Z5738,Z1321,Z1321⟩,⟨Z2166,(R Z6548 u98 98),Z2166,Z2166⟩,⟨(R Z3050 u115 115),Z7265,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u68 Z606 68),Z5129,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1457 96),Z5866,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2340,(R Z6918 u75 75),Z2340,Z2340⟩,⟨(R Z3262 u119 119),(R (R Z7361 u75 75) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z775 u75 75),Z5293,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1644 96),Z6166,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R Z7057 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3514,(R Z7485 u119 119),Z3514,Z3514⟩⟩,⟨⟨Z1095,Z5557,Z1095,Z1095⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6336 u119 119),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2847,(R Z7159 u119 119),Z2847,Z2847⟩,⟨Z3774,(R Z7619 u119 119),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z183 68),Z3847,Z7711,(R u68 Z183 68)⟩,⟨(R u32 Z1210 32),Z5632,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2053,Z6392,Z2053,Z2053⟩,⟨Z2962,(R Z7186 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z471,Z4970,Z471,Z471⟩,⟨Z1356,Z5788,Z1356,Z1356⟩,⟨(R u99 Z2226 99),Z6642,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3109,(R Z7293 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z663,Z5179,Z663,Z663⟩,⟨(R u85 Z1512 85),Z6044,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2378 112),Z6960,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,(R Z7396 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z925,Z5383,Z925,Z925⟩,⟨(R u99 Z1796 99),(R Z6220 u119 119),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2669,Z7084,Z2669,Z2669⟩,⟨Z3620,(R Z7528 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3869,(R Z7751 u98 98),(R (R Z272 u2 2) u5 5)⟩,⟨Z1254,Z5674,Z1254,Z1254⟩,⟨Z2110,(R Z6434 u119 119),Z2110,Z2110⟩,⟨Z2991,(R Z7211 u119 119),Z2991,Z2991⟩⟩,⟨⟨Z500,Z5052,Z500,Z500⟩,⟨Z1395,Z5811,Z1395,Z1395⟩,⟨(R u112 Z2274 112),Z6708,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u54 Z3166 54),(R Z7314 u75 75),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z697,Z5236,Z697,Z697⟩,⟨(R u96 Z1557 96),(R Z6106 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2430 112),(R Z6993 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3420,Z7417,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5434,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u68 Z1863 68),(R Z6266 u75 75),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2698 49),Z7105,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3670,(R Z7561 u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4742,(R Z7804 u119 119),(R u3 Z305 3)⟩,⟨(R Z1302 u81 81),Z5701,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2141,Z6508,Z2141,Z2141⟩,⟨(R (R Z3025 u51 51) u57 57),Z7242,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z521 3),Z5083,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1426 32),Z5852,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2319,(R Z6901 u75 75),Z2319,Z2319⟩,⟨Z3226,(R Z7346 u75 75),Z3226,Z3226⟩⟩,⟨⟨Z740,Z5263,Z740,Z740⟩,⟨(R u96 Z1601 96),Z6144,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),Z7042,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,Z7462,Z3454,Z3454⟩⟩,⟨⟨Z1024,Z5499,Z1024,Z1024⟩,⟨(R u54 Z1932 54),Z6300,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2796,(R Z7136 u98 98),Z2796,Z2796⟩,⟨Z3758,(R Z7596 u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4898,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1330,Z5743,Z1330,Z1330⟩,⟨Z2181,(R Z6560 u98 98),Z2181,Z2181⟩,⟨Z3055,Z7270,Z3055,Z3055⟩⟩,⟨⟨Z622,Z5137,Z622,Z622⟩,⟨(R Z1488 u21 21),Z5870,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2344,(R Z6924 u75 75),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7374 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5303,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z6174,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7062 u75 75),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3555,(R Z7491 u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u85 Z1122 85),Z5583,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1977,Z6344,Z1977,Z1977⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7167 u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3810,(R Z7629 u119 119),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41455 ok41455)
