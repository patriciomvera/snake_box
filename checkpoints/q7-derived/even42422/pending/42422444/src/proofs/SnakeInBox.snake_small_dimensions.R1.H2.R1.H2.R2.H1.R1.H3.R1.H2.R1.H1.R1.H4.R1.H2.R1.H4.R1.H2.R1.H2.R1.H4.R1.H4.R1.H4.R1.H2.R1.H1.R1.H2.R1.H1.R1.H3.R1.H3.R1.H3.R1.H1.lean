import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s39713 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 69827243729007) (lf 2113542) (lf 2113542)) (node (lf 3691307015) (lf 7822122127965194256400) (lf 3691307015) (lf 3691307015)) (node (lf 1564833) (lf 8043699252721969889338) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 9076743917160580661260) (lf 6241820749) (lf 6241820749))) (node (node (lf 1207006484530167821) (lf 3293467) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 130304007577771) (lf 6862900447727854010392) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058124478226456770) (lf 882794047180668942) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990851) (lf 909809595483504662) (lf 1990851) (lf 1990851))) (node (node (lf 151736094523416) (lf 3539277) (lf 151736094523416) (lf 151736094523416)) (node (lf 16241868980) (lf 7822203199355556839452) (lf 16241868980) (lf 16241868980)) (node (lf 5436416017) (lf 1107978977626996778) (lf 5436416017) (lf 5436416017)) (node (lf 7584211023) (lf 8707745999584586399782) (lf 7584211023) (lf 7584211023))) (node (node (lf 85837127663781805736280076) (lf 3383707) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16845873339) (lf 7822257243650597011486) (lf 16845873339) (lf 16845873339)) (node (lf 999917878962176150) (lf 9076545756577952743432) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905775308983) (lf 1126007667170328644) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1543626759) (lf 2105597) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 6862963493724590800912) (lf 92919941079177) (lf 92919941079177)) (node (lf 178126521466949) (lf 9372081028500401651824) (lf 178126521466949) (lf 178126521466949)) (node (lf 9298154428528259072156) (lf 7748380186566983991310) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 1171471) (lf 3211559) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 9297969744653746339864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 945844442500841494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974887) (lf 9076545766473557393434) (lf 974887) (lf 974887))) (node (node (lf 10256777044238889312262) (lf 3375457) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437512784544570728470) (lf 8043618171436002656284) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 185823505580115) (lf 8657944646) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175177937) (lf 8707809049979369701414) (lf 16175177937) (lf 16175177937))) (node (node (lf 86441664369572614550798358) (lf 918841536971112478) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107771) (lf 7896134291938117009438) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 9002920909869565952008) (lf 14564384921) (lf 14564384921)) (node (lf 16712114361) (lf 134148204118086) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 9740205143287027277830) (lf 3514795) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1342104577880981547) (lf 7822257235954015617040) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5302181895) (lf 765700456466169864) (lf 5302181895) (lf 5302181895)) (node (lf 14967038159) (lf 1125977980356050958) (lf 14967038159) (lf 14967038159))) (node (node (lf 113811198697611) (lf 3391797) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105904783) (lf 9372080980121890029592) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960629901) (lf 1107974029354909722) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250187) (lf 945840591525789722) (lf 16846250187) (lf 16846250187))) (node (node (lf 5973155865) (lf 3408241) (lf 5973155865) (lf 5973155865)) (node (lf 135801968320663) (lf 8043744272225569259548) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385285) (lf 1098993768604794962) (lf 5973385285) (lf 5973385285)) (node (lf 68727597867093) (lf 945849385739665450) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1318945) (lf 981891933365026870) (lf 1318945) (lf 1318945)) (node (lf 16980091037) (lf 8043600163634562908200) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 675616917301673996) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578660539) (lf 9003074072938827055186) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13624254603) (lf 3490065) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064422538) (lf 8043708236831480463376) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027399305) (lf 765700456734605324) (lf 14027399305) (lf 14027399305)) (node (lf 1827033) (lf 9076545764274534137878) (lf 1827033) (lf 1827033))) (node (node (lf 79724190736521) (lf 3260741) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702697) (lf 9371657643955939688476) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929432590) (lf 91268122722342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 90167336026148) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1270064576834289691) (lf 3506553) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12416622745) (lf 6862972508620426952734) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254355) (lf 5534662808028219293704) (lf 65426915254355) (lf 65426915254355)) (node (lf 134705544077493) (lf 1098971775352291370) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517413531813) (lf 6346364587667236257808) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 7896134299634698403884) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 8707745985290935238668) (lf 138003676356811) (lf 138003676356811)) (lf 114852675792889672121417788)))) (node (node (node (node (lf 13020250244) (lf 115457138711701987074490430) (lf 13020250244) (lf 13020250244)) (node (lf 11678318759) (lf 9297861653864642740240) (lf 11678318759) (lf 11678318759)) (node (lf 1515697) (lf 8043735281518988918842) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 1098955282677874700) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787525) (lf 3440925) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884139) (lf 7895918115857467949080) (lf 130304812884139) (lf 130304812884139)) (node (lf 8634058124478159274122) (lf 945844441963970574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1876165) (lf 945838392502534166) (lf 1876165) (lf 1876165))) (node (node (lf 1237015) (lf 3195219) (lf 1237015) (lf 1237015)) (node (lf 7852171301) (lf 7379508363183486566428) (lf 7852171301) (lf 7852171301)) (node (lf 16174948559) (lf 945863684692525124) (lf 16174948559) (lf 16174948559)) (node (lf 62129856700463) (lf 9224254833649393369126) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 846764701413228684) (lf 927848735286345744) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325083) (lf 9150422816960100646942) (lf 12819325083) (lf 12819325083)) (node (lf 1108007568553951382) (lf 9076563770976462258184) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050661371822262) (lf 1098989367538040902) (lf 1144050661371822262) (lf 1144050661371822262)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335497) (lf 8043555114444149587984) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747289221) (lf 88521021857818) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604059) (lf 765690006676520974) (lf 8523604059) (lf 8523604059))) (node (node (lf 43432789811215) (lf 3457321) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770743847) (lf 8043618169236979400728) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082829) (lf 1125988427595989014) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712081609) (lf 9002776804577094483994) (lf 16712081609) (lf 16712081609))) (node (node (lf 118209782210711) (lf 3490145) (lf 118209782210711) (lf 118209782210711)) (node (lf 16577405111) (lf 9371783744745506291740) (lf 16577405111) (lf 16577405111)) (node (lf 8929206034056162730178) (lf 135248588226630) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011597390000) (lf 9224317884044176670758) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 105014032031895) (lf 1080971123556745246) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094009373) (lf 8043735266125826129950) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 1062924286232985608) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979451) (lf 1126034055449444422) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 110510650499205) (lf 3178765) (lf 110510650499205) (lf 110510650499205)) (node (lf 163831125229611) (lf 7600959357463881646096) (lf 163831125229611) (lf 163831125229611)) (node (lf 44535120453701) (lf 945844441561317384) (lf 44535120453701) (lf 44535120453701)) (node (lf 14966972575) (lf 1107963581578461198) (lf 14966972575) (lf 14966972575))) (node (node (lf 927837190414786698) (lf 3522875) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 792729753094504590) (lf 6641539521041959993372) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8707854109071898132620) (lf 882795697723179044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 6272640672762163413028) (lf 1941613) (lf 1941613))) (node (node (lf 828750302635278472) (lf 3539313) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825655833) (lf 9371927859933582409756) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 135247849963553) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675405039931916340) (lf 1107978974740922410) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 270353) (lf 927853686511222860) (lf 270353) (lf 270353)) (node (lf 4228341791) (lf 7822338313941447966760) (lf 4228341791) (lf 4228341791)) (node (lf 67626072629275) (lf 738667309400621068) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034555501002938) (lf 1126015363751723090) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 11476885643) (lf 3277077) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898341) (lf 9298140877041540218896) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033081294923) (lf 945844441829752844) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 765694407407386646) (lf 1810649) (lf 1810649))) (node (node (lf 114908697059465) (lf 3342663) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686289) (lf 6862963500321660567580) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 1062940782329954342) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057627309) (lf 9224480012531250675748) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 120409073901723) (lf 3244411) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 8855220868584682405918) (lf 16711622809) (lf 16711622809)) (node (lf 47834326425623) (lf 6124994647185017716744) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298262528114529304756) (lf 945863679390826564) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99517413499013) (lf 7600743184681767469072) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 7379508373079091216430) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855771) (lf 945832893065248780) (lf 138003407855771) (lf 138003407855771)) (lf 139105067245757)))) (node (node (node (node (lf 11074117765) (lf 9445881521099733975230) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 7379409277394614468624) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 9371927876426256826426) (lf 1614019) (lf 1614019)) (node (lf 16980353243) (lf 9224470992137856385036) (lf 16980353243) (lf 16980353243))) (node (node (lf 112710479093893) (lf 3408159) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 9297915701458217795608) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458688581) (lf 1107974028549603342) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676901) (lf 1107967979624972310) (lf 15906676901) (lf 15906676901))) (node (node (lf 30238247673863) (lf 3342675) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685058213) (lf 7822239228152575868956) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 111055641034785) (lf 14027432081) (lf 14027432081)) (node (lf 69826438094895) (lf 91266847653926) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 17044242358287) (lf 963877532842246168) (lf 17044242358287) (lf 17044242358287)) (node (lf 12550758555) (lf 7822320294045380313118) (lf 12550758555) (lf 12550758555)) (node (lf 5973385289) (lf 909801896486158344) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 115456103563334) (lf 2039929) (lf 2039929)))) (node (node (node (lf 22541129293831) (lf 3260675) (lf 22541129293831) (lf 22541129293831)) (node (lf 11879653541) (lf 7527055287578597376016) (lf 11879653541) (lf 11879653541)) (node (lf 8412670170696942895236) (lf 134151224172660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054815) (lf 882783596988366862) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448981879765196806) (lf 3244331) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 61026049810447) (lf 9371846792941266337816) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629963) (lf 882794047985975322) (lf 130306960629963) (lf 130306960629963)) (node (lf 136355549839560) (lf 909811792090808346) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 963870386419859607) (lf 3244397) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292311) (lf 7896125283639350624284) (lf 12819292311) (lf 12819292311)) (node (lf 1089990970954113218) (lf 945866983227408458) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007283) (lf 1098969576329035814) (lf 2007283) (lf 2007283))) (node (node (lf 105014031999119) (lf 954870334929666092) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107373) (lf 9298140884738121613342) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278219) (lf 1107960283043577864) (lf 51133398278219) (lf 51133398278219)) (node (lf 1702429936633724986) (lf 9224317903835385970762) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 756688309946753156) (lf 3326221) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 129205167038635) (lf 9150485859658302554128) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166948361) (lf 1107974028146950152) (lf 48933166948361) (lf 48933166948361)) (node (lf 778321) (lf 693636813369327638) (lf 778321) (lf 778321))) (node (node (lf 9346855575561) (lf 3440961) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719401) (lf 7526983236581629083676) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 90170758905892) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639378441600868428) (lf 747687705479266340) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1269787) (lf 3277173) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 8043537107742221467678) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 137449758998638) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 909820590599782442) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1319057) (lf 1117005970372755534) (lf 1319057) (lf 1319057)) (node (lf 8523341879) (lf 7527109346167288709164) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 747674508655378444) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 9224480052113669275756) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155085) (lf 3277079) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 6346382606463792283672) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410416455883) (lf 1098966829160628236) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777825) (lf 882787997719232534) (lf 1777825) (lf 1777825))) (node (node (lf 6493974569610265067656) (lf 3162443) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16174686353) (lf 7895981168451274506268) (lf 16174686353) (lf 16174686353)) (node (lf 122059683872910) (lf 1125991177113255974) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104127393965) (lf 7748398214159633039398) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 981886983818403978) (lf 3375485) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 34638576050203) (lf 7379508364282998194206) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415315) (lf 675614718278418440) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 1107993268392083524) (lf 8121147479) (lf 8121147479))) (node (node (lf 1026919682362613892) (lf 6346382602065745772560) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 499769) (lf 7896134300734210031662) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 1107962482066505740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664527037)))) (node (node (node (node (lf 1006706695) (lf 1056893) (lf 1006706695) (lf 1006706695)) (node (lf 10920724719606218145800) (lf 9297870661063897497616) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 46734412161093) (lf 9372081008709192351820) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 675618016813301774) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046280383705464964) (lf 3227941) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 8043555118842196099096) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710733) (lf 747686058896179222) (lf 59928551710733) (lf 59928551710733)) (node (lf 974959) (lf 747682205236772890) (lf 974959) (lf 974959))) (node (node (lf 47830836371463) (lf 3539291) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702859460773) (lf 7527109337371195686940) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 129749620408353) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 7748542329347709157414) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 52228882915343) (lf 918841536836894748) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150619963546) (lf 7600977379558972555294) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901657) (lf 1098953083654291464) (lf 8120901657) (lf 8120901657)) (node (lf 16712130805) (lf 129749754937414) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653513) (lf 7379517363785671557136) (lf 11879653513) (lf 11879653513)) (node (lf 5839069255) (lf 725162012505718792) (lf 5839069255) (lf 5839069255)) (node (lf 14967070935) (lf 1062927584633339918) (lf 14967070935) (lf 14967070935))) (node (node (lf 96216999387275) (lf 3391789) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510351) (lf 7896134288639582126104) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 1157540563290570778) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355549610152) (lf 1098962979258941466) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 3825410071) (lf 3285391) (lf 3825410071) (lf 3825410071)) (node (lf 16577388695) (lf 7896134290838605381660) (lf 16577388695) (lf 16577388695)) (node (lf 51132995625029) (lf 1107996569813041226) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 882798990151155754) (lf 16846315731) (lf 16846315731))) (node (node (lf 8191075032088930599054) (lf 981891933230809140) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685058205) (lf 9372062969021915398174) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905995) (lf 675616914617319436) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067163835) (lf 1107996566927294538) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 900812294652559497) (lf 3375377) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 837765199746654346) (lf 7896125277042280857616) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912455598217) (lf 725164211797442572) (lf 114912455598217) (lf 114912455598217)) (node (lf 729121) (lf 747680006213517334) (lf 729121) (lf 729121))) (node (node (lf 82208726765350394861289480) (lf 3547567) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3288670225) (lf 8043492070646436053020) (lf 3288670225) (lf 3288670225)) (node (lf 52232104534031) (lf 1157518573862993958) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057873069) (lf 9076563786369625047076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 50031738740763) (lf 3408249) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639145) (lf 8043555122140730982430) (lf 12416639145) (lf 12416639145)) (node (lf 1098997070630109380) (lf 7453115184498247565320) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641074869) (lf 9076743933653255077930) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1315079681447624741) (lf 1117009268907638868) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819325103) (lf 8043699245025388494892) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139035) (lf 765688907164893196) (lf 138003542139035) (lf 138003542139035)) (lf 68727329366077))) (node (node (node (lf 42334217805837) (lf 3473689) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 7526974227183351070744) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129206375243915) (lf 725164211931660302) (lf 129206375243915) (lf 129206375243915)) (node (lf 1990885) (lf 82470754631702) (lf 1990885) (lf 1990885))) (node (node (lf 3557007385) (lf 3293515) (lf 3557007385) (lf 3557007385)) (node (lf 16308986039) (lf 6862972507520915324956) (lf 16308986039) (lf 16308986039)) (node (lf 5436465169) (lf 945849391041364010) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368015970476) (lf 9224137740059081523238) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 4093878299) (lf 3473789) (lf 4093878299) (lf 4093878299)) (node (lf 11585104751533025091610) (lf 8043600158137004769310) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122609976631447) (lf 6272640657369000624136) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775538391) (lf 945863681269973060) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 25841275035655) (lf 6862891436130552741904) (lf 25841275035655) (lf 25841275035655)) (node (lf 96718788214909369626001440) (lf 8043744285419708792884) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 9076707888363561631756) (lf 6241869909) (lf 6241869909)) (lf 9445872513900345000124))))) (node (node (node (node (node (lf 1138821) (lf 69826975227999) (lf 1138821) (lf 1138821)) (node (lf 10846928735012546469894) (lf 7895909104260166680592) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1548473) (lf 9298077849736501100602) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 1062926485256241164) (lf 8389369941) (lf 8389369941))) (node (node (lf 112709673787531) (lf 3326235) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460059301) (lf 7379409281792660979736) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1157532865903755278) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 133056612303042) (lf 9002920917566147346454) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 151738242007064) (lf 3359055) (lf 151738242007064) (lf 151738242007064)) (node (lf 16241868982) (lf 8043564128240474112028) (lf 16241868982) (lf 16241868982)) (node (lf 7583965201) (lf 1125993376136511530) (lf 7583965201) (lf 7583965201)) (node (lf 7584210991) (lf 882796793812254758) (lf 7584210991) (lf 7584210991))) (node (node (lf 103914386186381) (lf 3506559) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 7896044219945569435678) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571222) (lf 765686708141637640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 945866977925742662) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2617368583) (lf 2105593) (lf 2617368583) (lf 2617368583)) (node (lf 11342766245) (lf 7527046280379342618640) (lf 11342766245) (lf 11342766245)) (node (lf 117111747322053) (lf 88519813898248) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 747675610851360782) (lf 1826911) (lf 1826911))) (node (node (lf 17043571204103) (lf 3309863) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709974640019669132) (lf 7379517368183718068248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 1062938032812687382) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 581671) (lf 9224119719063502241818) (lf 581671) (lf 581671))) (node (node (lf 10256777044239291965446) (lf 3408225) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104730989123407757334) (lf 8855274910680699322396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823505596499) (lf 17247879238) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175177905) (lf 945847188595556390) (lf 16175177905) (lf 16175177905))) (node (node (lf 86441664369572614550798350) (lf 927848736225869854) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 8043708244528061857822) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 9076707886164538376200) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 135247849963590) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 9740205152083657170950) (lf 3547567) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342104577880981547) (lf 8043618164838932889616) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5839052807) (lf 882794046778015752) (lf 5839052807) (lf 5839052807)) (node (lf 17114587351) (lf 945833994456023054) (lf 17114587351) (lf 17114587351))) (node (node (lf 113811198828687) (lf 3359031) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 6198817663272125448220) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 1125988427864424474) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 9076743924857162055706) (lf 16846250155) (lf 16846250155))) (node (node (lf 84628054252200188107210760) (lf 3457393) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653869361651826838) (lf 8855419025868775440412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820741) (lf 1108000967859552338) (lf 6241820741) (lf 6241820741)) (node (lf 68727597867061) (lf 1062942977796128810) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 270367) (lf 954870335869190202) (lf 270367) (lf 270367)) (node (lf 1564735) (lf 7379535391378320605224) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 9076473701182937939980) (lf 67626072694859) (lf 67626072694859)) (node (lf 138004481663163) (lf 9076861049233799479378) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 10403045515) (lf 3522833) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 8043744265628499492880) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 882794047046451212) (lf 14564270217) (lf 14564270217)) (node (lf 1827025) (lf 7231889371298733047830) (lf 1827025) (lf 1827025))) (node (node (lf 97316511015053) (lf 3293509) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702673) (lf 6862945485923151052828) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 141298384814118) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 1107975676206039076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 7379481342685233922078) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 6124958618387998687240) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513108) (lf 1107978974741250090) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 95119098552453) (lf 6862873421732043227152) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 9298122878036193493036) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356763) (lf 882782500161093644) (lf 138003676356763) (lf 138003676356763)) (lf 114852675792886373586534460)))) (node (node (node (node (lf 9463472261) (lf 140204578693311) (lf 9463472261) (lf 9463472261)) (node (lf 12215189671) (lf 9371648630159615164432) (lf 12215189671) (lf 12215189671)) (node (lf 1515681) (lf 8855419042361449857082) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 1107962482066833420) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293082253) (lf 3473693) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 8043492068447412797464) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1062938032275816462) (lf 1679437) (lf 1679437)) (node (lf 1876133) (lf 9003074039953478221846) (lf 1876133) (lf 1876133))) (node (node (lf 17044108140551) (lf 3227987) (lf 17044108140551) (lf 17044108140551)) (node (lf 11363716799950966136868) (lf 8043591149838238384156) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 107762944950340) (lf 14027448465) (lf 14027448465)) (node (lf 8523735119) (lf 909818389160575014) (lf 8523735119) (lf 8523735119))) (node (node (lf 990895282853224602) (lf 981891930814890000) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16845889723) (lf 9297996769550045495326) (lf 16845889723) (lf 16845889723)) (node (lf 1777753) (lf 882780298453483528) (lf 1777753) (lf 1777753)) (node (lf 1117028513516011702) (lf 1107996566926999622) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 4765048839) (lf 3195139) (lf 4765048839) (lf 4765048839)) (node (lf 12416524455) (lf 9297933711458680799248) (lf 12416524455) (lf 12416524455)) (node (lf 8412670172896167502018) (lf 93469293944874) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087583) (lf 7453250295785603809294) (lf 6376087583) (lf 6376087583))) (node (node (lf 43433863553039) (lf 3506473) (lf 43433863553039) (lf 43433863553039)) (node (lf 25841409253391) (lf 7822320290746845429784) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 738678859909857306) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712081577) (lf 9076563780872066908186) (lf 16712081577) (lf 16712081577))) (node (node (lf 100066162573463) (lf 3514795) (lf 100066162573463) (lf 100066162573463)) (node (lf 101717107859607) (lf 8043681221830785957916) (lf 101717107859607) (lf 101717107859607)) (node (lf 981902380739748034) (lf 141303753916486) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16577896691) (lf 1062940778907402278) (lf 16577896691) (lf 16577896691))) (node (node (lf 122606218076311) (lf 927848736896958504) (lf 122606218076311) (lf 122606218076311)) (node (lf 8389107757) (lf 8043744273325080887326) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 9003074032256896827400) (lf 14564270233) (lf 14564270233)) (node (lf 68727731871803) (lf 1126035154961088582) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 92919001325701) (lf 3244301) (lf 92919001325701) (lf 92919001325701)) (node (lf 102816082665643) (lf 7822320286348798918672) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964805) (lf 1062938031873163272) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587295) (lf 9224480000436622770190) (lf 17114587295) (lf 17114587295))) (node (node (lf 927837191354318991) (lf 3350935) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 855780697969082510) (lf 6715326497336932417564) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8707854107422429315212) (lf 90170758578212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 747687702794911780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 972865490711134344) (lf 3178869) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3825639465) (lf 9372080982320913285148) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 135250735710318) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407238955171892) (lf 1125993373518839850) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1319071) (lf 954876383787122766) (lf 1319071) (lf 1319071)) (node (lf 8523341883) (lf 7527055302971760164908) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 738667312084975628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034554964132026) (lf 9224480037820018114642) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13624369291) (lf 3293461) (lf 13624369291) (lf 13624369291)) (node (lf 24741897609229) (lf 9371927853336512643088) (lf 24741897609229) (lf 24741897609229)) (node (lf 181424653697099) (lf 1157540562351046668) (lf 181424653697099) (lf 181424653697099)) (node (lf 1810641) (lf 9076563778673043652630) (lf 1810641) (lf 1810641))) (node (node (lf 114910844559503) (lf 3424585) (lf 114910844559503) (lf 114910844559503)) (node (lf 16174686381) (lf 7527046286976412385308) (lf 16174686381) (lf 16174686381)) (node (lf 114363102478478) (lf 91270270533670) (lf 114363102478478) (lf 114363102478478)) (node (lf 139104127590605) (lf 7231889380094826070054) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 837756402579759242) (lf 3277179) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1531963) (lf 9297942726354516951070) (lf 1531963) (lf 1531963)) (node (lf 65426781003799) (lf 675614715594063880) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1062957271447289924) (lf 2023543) (lf 2023543))) (node (node (lf 810742502202318980) (lf 7822104113566684741648) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 516157) (lf 8043600166933097791534) (lf 516157) (lf 516157)) (node (lf 138003407790235) (lf 1062926485121712140) (lf 138003407790235) (lf 138003407790235)) (lf 139105067180253)))) (node (node (node (node (lf 13221601413) (lf 1153061709118423230) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 7526983229984559317008) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 9298239979323086733370) (lf 1663171) (lf 1663171)) (node (lf 14832853149) (lf 9224479999337111142412) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552835717) (lf 3473695) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 6862963498122637312024) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 1125988427059118094) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547845) (lf 9224480004834669281302) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830433718279) (lf 3473751) (lf 47830433718279) (lf 47830433718279)) (node (lf 16443220149) (lf 7896026204447548293148) (lf 16443220149) (lf 16443220149)) (node (lf 16174948553) (lf 111061479538758) (lf 16174948553) (lf 16174948553)) (node (lf 13503584177088541343790) (lf 1098969576328708134) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 34636696870935) (lf 981891931351760920) (lf 34636696870935) (lf 34636696870935)) (node (lf 16845856939) (lf 7896107270340352737310) (lf 16845856939) (lf 16845856939)) (node (lf 5973385241) (lf 945830694041993224) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 1098993765584617542) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 40133315338247) (lf 3293443) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716168319113) (lf 8043564121643404345360) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172895966150788) (lf 137449759055994) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6375989279) (lf 882783599672721422) (lf 6375989279) (lf 6375989279))) (node (node (lf 9961593097067841052678) (lf 3260715) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 61026049777679) (lf 7822338305145354944536) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849485) (lf 88521021374490) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549839528) (lf 945840589646643226) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 117659959279767) (lf 3260781) (lf 117659959279767) (lf 117659959279767)) (node (lf 16577454263) (lf 8043699236229295472668) (lf 16577454263) (lf 16577454263)) (node (lf 1744981) (lf 1062960573539254346) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 1107976775717994534) (lf 16846348531) (lf 16846348531))) (node (node (lf 122606218043535) (lf 981891932693938220) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107357) (lf 9371927861033094037534) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278171) (lf 639588117598289932) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204713140467) (lf 9003074068540780544074) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 900803498022609028) (lf 3211535) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102816082649227) (lf 9298059812248247402512) (lf 102816082649227) (lf 102816082649227)) (node (lf 12101460473106039095304) (lf 1125988426656464904) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 761945) (lf 6125057705276382412822) (lf 761945) (lf 761945))) (node (node (lf 26939175854093) (lf 3473729) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719377) (lf 7600770212876601507868) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556295) (lf 1098968479837356068) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639371844329504812) (lf 9076545771971115532324) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 32437673631771) (lf 3309941) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 6862963501421172195358) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 1108019659557224564) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028069) (lf 9002920928561263624234) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351717) (lf 1144027568137027662) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8043618180232095678508) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 8707610877302113878028) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 1108019656671527022) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 24740957921293) (lf 3375385) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964941) (lf 6715317487938654404632) (lf 59926403964941) (lf 59926403964941)) (node (lf 129206509478091) (lf 1107974028415385612) (lf 129206509478091) (lf 129206509478091)) (node (lf 1712289) (lf 909809593067552790) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252850316) (lf 3195211) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 8043555121041219354652) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465229) (lf 882798996258062378) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167116) (lf 8707628905994274553894) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 981886983952621706) (lf 3391869) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 67624193450011) (lf 8043591150937750011934) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748119) (lf 9224047651573859532808) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1126007667170000964) (lf 8523800663) (lf 8523800663))) (node (node (lf 1026919682631049348) (lf 6420169578360718196752) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 499761) (lf 8043708253324154880046) (lf 499761) (lf 499761)) (node (lf 9224371956933029609626) (lf 1125976880844423180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664395965)))) (node (node (node (node (lf 1543577607) (lf 1056889) (lf 1543577607) (lf 1543577607)) (node (lf 10920724719606218129416) (lf 9371657637358869921808) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1459212463857270853) (lf 9371909876321398472788) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353229) (lf 7231871352502177021966) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046286980976582794) (lf 3260709) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 7379481339386699038744) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 765700457405693974) (lf 44535388872717) (lf 44535388872717)) (node (lf 909383) (lf 7453232287984164061210) (lf 909383) (lf 909383))) (node (node (lf 47832447049751) (lf 3162463) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098981675520925860) (lf 7600896313666168111132) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 50033618231379) (lf 129753177489478) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 909818391576526886) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 52231030431771) (lf 954870333855924252) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094124085) (lf 7822338308443889827870) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 1107960283043250184) (lf 14564384981) (lf 14564384981)) (node (lf 16712130777) (lf 1099008059235991622) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 7379535378184181071888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47833655336967) (lf 725164211529007112) (lf 47833655336967) (lf 47833655336967)) (node (lf 14967070927) (lf 78072708120590) (lf 14967070927) (lf 14967070927))) (node (node (lf 96217938927759) (lf 3506477) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 9371873814539030609944) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 1062938033081122842) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 1107970178647900186) (lf 16846266603) (lf 16846266603))) (node (node (lf 5972893719) (lf 3309935) (lf 5972893719) (lf 5972893719)) (node (lf 105015642742935) (lf 8043708243428550230044) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158341) (lf 1126010968322555978) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056435) (lf 7748515309948968140842) (lf 2056435) (lf 2056435))) (node (node (lf 8191210140627843104918) (lf 927848737836482614) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091061) (lf 9372080983420424912926) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 7453160222693544607756) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067032763) (lf 1126010965705211978) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 9597722763) (lf 3408145) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064430763) (lf 8043699229632225706000) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14564270277) (lf 738678858970333196) (lf 14564270277) (lf 14564270277)) (node (lf 1056849) (lf 7748380190965030502422) (lf 1056849) (lf 1056849))) (node (node (lf 82209907429036952849072140) (lf 3178821) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7583703081) (lf 8855148809891132719132) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 882796797234806822) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639757) (lf 882795691616272420) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1270046982769180699) (lf 3424633) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12416639129) (lf 8855211861385427648542) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364932) (lf 8707493781512778776584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 1062942977930657834) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 160531650773029) (lf 981902379597906006) (lf 160531650773029) (lf 160531650773029)) (node (lf 12819325087) (lf 9298077842039919706156) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 765688909849247756) (lf 122610245066955) (lf 122610245066955)) (lf 114852675792889672658419804))) (node (node (node (lf 1206988891270283277) (lf 3490073) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 90673421238059478307602444) (lf 7822122132363240767512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129207314800843) (lf 738678859104550926) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876163) (lf 1098960780235685910) (lf 1876163) (lf 1876163))) (node (node (lf 5704491033) (lf 3342667) (lf 5704491033) (lf 5704491033)) (node (lf 12483739828) (lf 7379481341585722294300) (lf 12483739828) (lf 12483739828)) (node (lf 5436448841) (lf 1062942981353209898) (lf 5436448841) (lf 5436448841)) (node (lf 9298226494919463764140) (lf 882796791127900198) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6241361947) (lf 3506557) (lf 6241361947) (lf 6241361947)) (node (lf 94905178124558541550600218) (lf 7379535385880762466334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804116164759) (lf 747672309632122888) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538359) (lf 9003074065242245660740) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3154452519) (lf 7379400270195359711248) (lf 3154452519) (lf 3154452519)) (node (lf 1564861) (lf 8043618185729653817398) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 9224281840953506480140) (lf 6241869901) (lf 6241869901)) (lf 9445872513899808129212))))) (node (node (node (node (node (lf 1597573) (lf 115457138711704186634616894) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 8043483056850111528976) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548465) (lf 9371864826031473524794) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 9003074034455920082956) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 3375389) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 7526983234382605828120) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 88520216068110) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941733) (lf 9076707893861119770646) (lf 1941733) (lf 1941733))) (node (node (lf 151738242203672) (lf 3457359) (lf 151738242203672) (lf 151738242203672)) (node (lf 1482805) (lf 9371729701549977747484) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 107762944622660) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574799) (lf 9002893904764476096550) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 121506572230797) (lf 3539327) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 8043618172535514284062) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108004270019068054) (lf 765686710825992200) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310192311) (lf 1062960569982206022) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764852231) (lf 2105585) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824393) (lf 7600833256674315042832) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713432342661) (lf 88520082333708) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087639) (lf 9076545759876487626766) (lf 6376087639) (lf 6376087639))) (node (node (lf 25839664226311) (lf 3375401) (lf 25839664226311) (lf 25839664226311)) (node (lf 8707709976289488437388) (lf 7896026202248525037592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 88520753266710) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711983305) (lf 765696603746287642) (lf 16711983305) (lf 16711983305))) (node (node (lf 100615985504407) (lf 3440993) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639143) (lf 9150422815860589019164) (lf 12416639143) (lf 12416639143)) (node (lf 120410953392339) (lf 134151224066118) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057660081) (lf 9002956955159259398182) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86441664369572614550765582) (lf 963877533244899358) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094074909) (lf 8855364983772758523934) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 9224281838754483224584) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 137447141654598) (lf 2056315) (lf 2056315)))) (node (node (node (lf 84122371432581) (lf 3178761) (lf 84122371432581) (lf 84122371432581)) (node (lf 163830319906859) (lf 9297996761853464100880) (lf 163830319906859) (lf 163830319906859)) (node (lf 12027664488512367419398) (lf 88519813414920) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967038111) (lf 9003074035555431710734) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206245908618) (lf 3359035) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 6346391615862070296604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 747687708901818404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 9003074042152501477402) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094462601) (lf 3482023) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 7852433477) (lf 1126015366369067090) (lf 7852433477) (lf 7852433477)) (node (lf 1675407239156768852) (lf 93465870909482) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 270365) (lf 981891933633462330) (lf 270365) (lf 270365)) (node (lf 4228341815) (lf 8043618178033072422952) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 693631313126834188) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501134042) (lf 1098993765584846930) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 11476787339) (lf 3178773) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 9298122862643030704144) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211803272) (lf 88520081850380) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105567) (lf 765694404723032086) (lf 2105567) (lf 2105567))) (node (node (lf 114908697059469) (lf 3342661) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174686383) (lf 7379454319987958022172) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 909818394999078950) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091597) (lf 9003074047650059616292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 7600842271570151194654) (lf 12416524441) (lf 12416524441)) (node (lf 52232641470487) (lf 639585918575034376) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298276040563618513076) (lf 9224480015829785559082) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125905692598437) (lf 7379382255796850196496) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 9298140892434703007788) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 9076680866765797359628) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245805)))) (node (node (node (node (lf 11074084997) (lf 1153061709118619870) (lf 11074084997) (lf 11074084997)) (node (lf 12215238823) (lf 6346391609265000529936) (lf 12215238823) (lf 12215238823)) (node (lf 1450145) (lf 9150566947541339553850) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 1125976880844750860) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552868493) (lf 3490077) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 7379454317788934766616) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 88520216395790) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443613413) (lf 9076861016248450646038) (lf 16443613413) (lf 16443613413))) (node (node (lf 30238650343447) (lf 3277139) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622757) (lf 6863008536317934354460) (lf 12416622757) (lf 12416622757)) (node (lf 14027432137) (lf 1107993271278157892) (lf 14027432137) (lf 14027432137)) (node (lf 8523735087) (lf 945847186716409894) (lf 8523735087) (lf 8523735087))) (node (node (lf 990895282853224588) (lf 927848735823216664) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 138001528610987) (lf 9371783745845017919518) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973401673) (lf 8707745983091911983112) (lf 5973401673) (lf 5973401673)) (node (lf 1144050661371592886) (lf 1126010965704917062) (lf 1144050661371592886) (lf 1144050661371592886)))) (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 9371720687753653223440) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 10805583942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054863) (lf 765690009360875534) (lf 6376054863) (lf 6376054863))) (node (node (lf 43432789794823) (lf 3522857) (lf 43432789794823) (lf 43432789794823)) (node (lf 61026049810471) (lf 7896107267041817853976) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 747686059164614682) (lf 130305886871749) (lf 130305886871749)) (node (lf 16174882985) (lf 882790194058133530) (lf 16174882985) (lf 16174882985))) (node (node (lf 117658348617879) (lf 3539297) (lf 117658348617879) (lf 117658348617879)) (node (lf 135802102669479) (lf 7600977378459460927516) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089988771796639938) (lf 137447141326881) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16846332147) (lf 9003074048749571244070) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014032031887) (lf 954870334661230632) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107741) (lf 8855419026968287068190) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 9224434961141814099976) (lf 16711884953) (lf 16711884953)) (node (lf 69827243499579) (lf 945866979804856394) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 92919001391241) (lf 3260685) (lf 92919001391241) (lf 92919001391241)) (node (lf 129204361732267) (lf 7896107262643771342864) (lf 129204361732267) (lf 129204361732267)) (node (lf 40136939708425) (lf 88519813742600) (lf 40136939708425) (lf 40136939708425)) (node (lf 778333) (lf 6125012669280108625942) (lf 778333) (lf 778333))) (node (node (lf 927837191354310794) (lf 3375425) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 855780697969049742) (lf 6862900449926877265948) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707854109071898083468) (lf 909817295487451172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 7453232293481722200100) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 972878685320454294) (lf 3195253) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 3825639449) (lf 6862945487022662680606) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 135248588226670) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 7748542331546732412970) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1319069) (lf 963883583041880142) (lf 1319069) (lf 1319069)) (node (lf 4228309039) (lf 9371729710346070769708) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 9076536751577721241612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1108015258624966764) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13624500363) (lf 3326229) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 9372080975723843518480) (lf 59926403964965) (lf 59926403964965)) (node (lf 181425459003467) (lf 1062938032141598732) (lf 181425459003467) (lf 181425459003467)) (node (lf 1810593) (lf 882787995034877974) (lf 1810593) (lf 1810593))) (node (node (lf 97316510998665) (lf 3457353) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879653521) (lf 7600833263271384809500) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378728590) (lf 141298385141798) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104127590573) (lf 765703200816054310) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 981871590655615114) (lf 3309947) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 33539064422427) (lf 9371729702649489375262) (lf 33539064422427) (lf 33539064422427)) (node (lf 65426780905495) (lf 7453160220494521352200) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523817079) (lf 107759522070596) (lf 8523817079) (lf 8523817079))) (node (node (lf 1026919682631073957) (lf 7895891089861657165840) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 516153) (lf 7600959373956556062766) (lf 516153) (lf 516153)) (node (lf 9224371956933029675210) (lf 76973196492812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067180221)))) (node (node (node (node (lf 13221798021) (lf 1153061708849987774) (lf 13221798021) (lf 13221798021)) (node (lf 89462576903014139050622984) (lf 7600770206279531741200) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1728707) (lf 9298140910026889052236) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 6124994650483552600078) (lf 14832804045) (lf 14832804045))) (node (node (lf 6346382602072256233604) (lf 3490079) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 7527046284777389129752) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 725164212468531222) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547813) (lf 6272631660065350516762) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 3359067) (lf 47832447000599) (lf 47832447000599)) (node (lf 16443154597) (lf 8043600157037493141532) (lf 16443154597) (lf 16443154597)) (node (lf 14027399313) (lf 111059332055110) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 1107976775717666854) (lf 1974385) (lf 1974385))) (node (node (lf 52228882915351) (lf 878288799225069596) (lf 52228882915351) (lf 52228882915351)) (node (lf 16845856923) (lf 8043681222930297585694) (lf 16845856923) (lf 16845856923)) (node (lf 8120901705) (lf 1062924286098456584) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710259286072) (lf 1108000964973576262) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416524453) (lf 6862999522521609830416) (lf 12416524453) (lf 12416524453)) (node (lf 47834058006599) (lf 725156514947497992) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 909805195021041678) (lf 8523603999) (lf 8523603999))) (node (node (lf 9961593105863934074886) (lf 3309867) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 91277957943850287122137102) (lf 8043699234030272217112) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871693) (lf 909815645750247450) (lf 130305886871693) (lf 130305886871693)) (node (lf 131956697792680) (lf 1062934181703106586) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (node (lf 12282290327) (lf 9150503880653881835548) (lf 12282290327) (lf 12282290327)) (node (lf 48933972369477) (lf 111061479833674) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 1125991174495911974) (lf 16577880275) (lf 16577880275))) (node (node (lf 122608365592727) (lf 927848737299611694) (lf 122608365592727) (lf 122608365592727)) (node (lf 16980091067) (lf 9298239963929923944478) (lf 16980091067) (lf 16980091067)) (node (lf 51133398212635) (lf 6124994649384040972300) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204713140459) (lf 9076861044835752968266) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 900812294115631236) (lf 3244303) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 129205167055019) (lf 7600977371862391160848) (lf 129205167055019) (lf 129205167055019)) (node (lf 12101460473106039078920) (lf 725157614727577612) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 761937) (lf 6272640665065582018582) (lf 761937) (lf 761937))) (node (node (lf 44531361898509) (lf 3506497) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703087) (lf 7822131141761518780444) (lf 7583703087) (lf 7583703087)) (node (lf 43435743043599) (lf 1107975679092113444) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441399271468) (lf 765702101304426532) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 50029859676187) (lf 3342709) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639513) (lf 7527046288075924013086) (lf 8120639513) (lf 8120639513)) (node (lf 990910679573217476) (lf 1126035157578367094) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139104933028053) (lf 9076707904856236048426) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29140078370853) (lf 963886881576763476) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 8043681230626878980140) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439131) (lf 747674511339733004) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084829) (lf 1126034055449444462) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 42333143965709) (lf 3408153) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 6862891440528599253016) (lf 59926403915789) (lf 59926403915789)) (node (lf 129207314784459) (lf 1125988426924900364) (lf 129207314784459) (lf 129207314784459)) (node (lf 9445732885817342951584) (lf 945838390623387670) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7674638256168252850312) (lf 3244363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12550856885) (lf 9297933718055750565916) (lf 12550856885) (lf 12550856885)) (node (lf 5436465225) (lf 93469293461546) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167084) (lf 765703203500408870) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 67623924883483) (lf 6863008537417445982238) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804250415255) (lf 693629114103578632) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 909834884250943556) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368103) (lf 6641530507245635469328) (lf 1368103) (lf 1368103)) (node (lf 466993) (lf 8043618184630142189620) (lf 466993) (lf 466993)) (node (lf 9224362949183415074970) (lf 909804097925365772) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9445872513900345131228)))) (node (node (node (node (lf 2617319431) (lf 1056881) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 7822176171160722800656) (lf 97318121824421) (lf 97318121824421)) (node (lf 178125984563269) (lf 9298239996915272777818) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832738461) (lf 747675608167006222) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980775231620) (lf 3309861) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 7600842268271616311320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 882794047717539862) (lf 51132458639373) (lf 51132458639373)) (node (lf 909351) (lf 7748380193164053757978) (lf 909351) (lf 909351))) (node (node (lf 10256632915856673923078) (lf 3318163) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1499191) (lf 7822257242551085383708) (lf 1499191) (lf 1499191)) (node (lf 1522266157846528083) (lf 7382548513) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13577380161132323012656) (lf 9076707902657212792870) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 52228882882575) (lf 981891931620196380) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094124077) (lf 8043699237328807100446) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 1125974681821167624) (lf 14564384969) (lf 14564384969)) (node (lf 16712130745) (lf 1108015258624950342) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 7527109330774125920272) (lf 1400875) (lf 1400875)) (node (lf 4899528711) (lf 738678858701897736) (lf 4899528711) (lf 4899528711)) (node (lf 17114587355) (lf 1098956382189174798) (lf 17114587355) (lf 17114587355))) (node (node (lf 113810124972175) (lf 3522861) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904807) (lf 8043744270026546003992) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793800333) (lf 88521021702170) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 1125984577425817626) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410057) (lf 3342703) (lf 3825410057) (lf 3825410057)) (node (lf 135802505322663) (lf 7896161312436369653788) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704933445) (lf 1062964971585765458) (lf 5704933445) (lf 5704933445)) (node (lf 1990867) (lf 882798992835510314) (lf 1990867) (lf 1990867))) (node (node (lf 8191210140627843104910) (lf 954870335600754742) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12684992669) (lf 7600842277067709333544) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195851) (lf 7748308127873434304524) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204578791643) (lf 9224471026222716846154) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 10403029131) (lf 3440913) (lf 10403029131) (lf 10403029131)) (node (lf 1053937981860438154) (lf 9298077826646756917264) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119310502109321) (lf 1157515273583230988) (lf 119310502109321) (lf 119310502109321)) (node (lf 106390194915959185433296928) (lf 8707610882799672016918) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82209907429036952849072136) (lf 3195205) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7583703057) (lf 9150296715071022415900) (lf 7583703057) (lf 7583703057)) (node (lf 61028197523471) (lf 91264163037217) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639725) (lf 8707745998485074772004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1270064574955225115) (lf 3449251) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16711622839) (lf 9297933719155262193694) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716100) (lf 630578722004631560) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139104664461493) (lf 9003074050948594499626) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 160532187643941) (lf 5756068777307456864272) (lf 160532187643941) (lf 160532187643941)) (node (lf 17114325179) (lf 9371864818334892130348) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 9076563773175485513740) (lf 138003676356819) (lf 138003676356819)) (lf 114852675792889672658419772))) (node (node (node (lf 1207006483456327693) (lf 3244315) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 97318390292645) (lf 7895909108658213191704) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416439435) (lf 747686058359308302) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990891) (lf 1107967979624644630) (lf 1990891) (lf 1990891))) (node (node (lf 5704687641) (lf 3457357) (lf 5704687641) (lf 5704687641)) (node (lf 133053390700724) (lf 7527055294175667142684) (lf 133053390700724) (lf 133053390700724)) (node (lf 5436448785) (lf 93469293789226) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007367613317292) (lf 7453367402570055188518) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 33537051025421) (lf 3539325) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107371) (lf 7527109338470707314718) (lf 12685107371) (lf 12685107371)) (node (lf 135804653068439) (lf 8707610875103090622472) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204444672215) (lf 1098986069003452484) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 2751782919) (lf 7526974222785304559632) (lf 2751782919) (lf 2751782919)) (node (lf 1564857) (lf 8043744286519220420662) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 8707809035685718540300) (lf 8389369947) (lf 8389369947)) (lf 9445872510601273245884))))) (node (node (node (node (node (lf 1597579) (lf 115457138711704186097745982) (lf 1597579) (lf 1597579)) (node (lf 100067236446375) (lf 8855139796094808195088) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548449) (lf 7822347331036307374138) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 9076861010750892507148) (lf 8389369933) (lf 8389369933))) (node (node (lf 86321394720901) (lf 3391773) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 7600770210677578252312) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058123378647646346) (lf 909815644944941070) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007269) (lf 9224281846451064619030) (lf 2007269) (lf 2007269))) (node (node (lf 151738242203676) (lf 3162451) (lf 151738242203676) (lf 151738242203676)) (node (lf 64325524299813) (lf 6862999529118679597084) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 909834887673495620) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574767) (lf 9076680881059448520742) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 121508719730843) (lf 918841536031588368) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325099) (lf 8855274911780210950174) (lf 12819325099) (lf 12819325099)) (node (lf 1108007568621101206) (lf 9002776794681489833992) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1144050661371822294) (lf 111058056986694) (lf 1144050661371822294) (lf 1144050661371822294)))) (node (node (node (lf 2617434119) (lf 3162371) (lf 2617434119) (lf 2617434119)) (node (lf 11879653543) (lf 7895981161854204739600) (lf 11879653543) (lf 11879653543)) (node (lf 125908377247941) (lf 88520216551438) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087631) (lf 7231889366900686536718) (lf 6376087631) (lf 6376087631))) (node (node (lf 25840603766799) (lf 3424553) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 7379535382582227583000) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1098966829831716886) (lf 130306155323595) (lf 130306155323595)) (node (lf 15369576617) (lf 765696606430642202) (lf 15369576617) (lf 15369576617))) (node (node (lf 118208171548823) (lf 3473761) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639127) (lf 9297996768450533867548) (lf 12416639127) (lf 12416639127)) (node (lf 133605361361107) (lf 135250735710278) (lf 133605361361107) (lf 133605361361107)) (node (lf 16174948529) (lf 9076743931454231822374) (lf 16174948529) (lf 16174948529))) (node (node (lf 87421577519247) (lf 981891931754414110) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107765) (lf 9298086841542593069086) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 945830695921139720) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979483) (lf 1108019656671526982) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 92918464454789) (lf 3211529) (lf 92918464454789) (lf 92918464454789)) (node (lf 163831125213227) (lf 9371783738148436525072) (lf 163831125213227) (lf 163831125213227)) (node (lf 1646665) (lf 909815644542287880) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 1098956382189502478) (lf 17114587343) (lf 17114587343))) (node (node (lf 927828394321764490) (lf 3506491) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 855780697969082534) (lf 6420178592157042720796) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8707800064226900869260) (lf 765702107411333156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1126029664986939562) (lf 1107970178648227866) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 119307280507017) (lf 3506545) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655849) (lf 9298140883638609985564) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 1126029660020228204) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407239156768820) (lf 1098971775351963690) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 270361) (lf 927851487487967304) (lf 270361) (lf 270361)) (node (lf 4228341807) (lf 7822320299542938452008) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 9076491715581447454732) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034555501134010) (lf 1108000964973805650) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 13624270987) (lf 3227925) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 8855419019271705673744) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 909815644810723340) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 8707628897198181531670) (lf 1826977) (lf 1826977))) (node (node (lf 97316511015049) (lf 3211591) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686313) (lf 8043537106642709839900) (lf 11879686313) (lf 11879686313)) (node (lf 122059751022794) (lf 945847192018108454) (lf 122059751022794) (lf 122059751022794)) (node (lf 139104396091565) (lf 1107975676206366756) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622825) (lf 8043564129339985739806) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 639585921259388936) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150688575524852891828) (lf 909834881834991684) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99517145063557) (lf 7526956208386795044880) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 120410684874907) (lf 909804095509413900) (lf 120410684874907) (lf 120410684874907)) (lf 139105067245789)))) (node (node (node (node (lf 13221568645) (lf 1153061709118619838) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 6862900443329807499280) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9298140900131284402234) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 9076897039547911536652) (lf 14832853197) (lf 14832853197))) (node (node (lf 95118293049477) (lf 3359007) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 7822176175558769311768) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162635) (lf 1098966829294845966) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676933) (lf 1098960780236013590) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836387863) (lf 3293523) (lf 47830836387863) (lf 47830836387863)) (node (lf 16443187381) (lf 7379517370382741323804) (lf 16443187381) (lf 16443187381)) (node (lf 16174948557) (lf 1126007669787672644) (lf 16174948557) (lf 16174948557)) (node (lf 7449731119) (lf 1062940778772873254) (lf 7449731119) (lf 7449731119))) (node (node (lf 1302559) (lf 954870333587488792) (lf 1302559) (lf 1302559)) (node (lf 138001528610971) (lf 7600959365160463040542) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 882780301137838088) (lf 5973401625) (lf 5973401625)) (node (lf 1144050111280234678) (lf 1062964968028782662) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121808009) (lf 7379481334988652527632) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 111061479989322) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604055) (lf 9076563774274997141518) (lf 8523604055) (lf 8523604055))) (node (node (lf 43433863667727) (lf 3162411) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743823) (lf 8043681219631762702360) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 765700457674129434) (lf 112713566560397) (lf 112713566560397)) (node (lf 16711753897) (lf 882790196742488090) (lf 16711753897) (lf 16711753897))) (node (node (lf 117659959230615) (lf 3178861) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819292327) (lf 7822338307344378200092) (lf 12819292327) (lf 12819292327)) (node (lf 1089990970819895490) (lf 137449758998598) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16443662547) (lf 9076861025044543668262) (lf 16443662547) (lf 16443662547))) (node (node (lf 122606218076303) (lf 981891932425502760) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107381) (lf 9150566932148176764958) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 1098953083654619144) (lf 1794139) (lf 1794139)) (node (lf 1702428837122097210) (lf 9076743951245441122378) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 110511187435657) (lf 3293453) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431499) (lf 8043681215233716191248) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120437257) (lf 1098966828892192776) (lf 44535120437257) (lf 44535120437257)) (node (lf 778329) (lf 693636810684973078) (lf 778329) (lf 778329))) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 855780147877691534) (lf 7379409283991684235292) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1695823) (lf 1062939682818326564) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 7748380198661611896868) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878685320454280) (lf 3228021) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8120639541) (lf 7379454321087469649950) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 141303753916526) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 8707773023381373927466) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1319065) (lf 981897981551394894) (lf 1319065) (lf 1319065)) (node (lf 4228309023) (lf 7379535393577343860780) (lf 4228309023) (lf 4228309023)) (node (lf 104576584816600607743361050) (lf 6272640659568023879692) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9372076526007534436538) (lf 1126029657402884204) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 7453250302387237781643) (lf 3211543) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 5829873772398985314328) (lf 33538124898317) (lf 33538124898317)) (node (lf 181425459019851) (lf 88520082178060) (lf 181425459019851) (lf 181425459019851)) (node (lf 1777873) (lf 7748515298953851863062) (lf 1777873) (lf 1777873))) (node (node (lf 114908697043081) (lf 3490121) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686377) (lf 7822194192156302082076) (lf 16174686377) (lf 16174686377)) (node (lf 122059751022734) (lf 1107976778603741222) (lf 122059751022734) (lf 122059751022734)) (node (lf 130307497500845) (lf 7453250308979743342630) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 981886983952629915) (lf 3342715) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 67624059232283) (lf 6862999530218191224862) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038939215052822) (lf 7748308125674411048968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827109511223) (lf 1098986069003124804) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1026915284316102788) (lf 5829873768000938803216) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 516145) (lf 7822347324439237607470) (lf 516145) (lf 516145)) (node (lf 8191345281055680184474) (lf 1098955282677547020) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139104664527069)))) (node (node (node (node (lf 882795696314450053) (lf 1056895) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 10920688686960707141640) (lf 8043492064049366286352) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1613893) (lf 9371927886321861476428) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 675618014128947214) (lf 16980353237) (lf 16980353237))) (node (node (lf 7526974222789667537028) (lf 3178789) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 7895981166252251250712) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625469003) (lf 738678859641421846) (lf 59929625469003) (lf 59929625469003)) (node (lf 15369543845) (lf 6272640667264605274138) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650327047) (lf 3391835) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702591025317) (lf 7379535384781250838556) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948497) (lf 115459526115398) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946257) (lf 1125991174495584294) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 34636696870927) (lf 878304192388087836) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001260044443) (lf 9298059819944828796958) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973286937) (lf 74774173237256) (lf 5973286937) (lf 5973286937)) (node (lf 13872528070710125068344) (lf 1126015363751493702) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 22541666230281) (lf 3326211) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342749833) (lf 7379508356586416799760) (lf 11342749833) (lf 11342749833)) (node (lf 43435608825863) (lf 725157614459142152) (lf 43435608825863) (lf 43435608825863)) (node (lf 105785658223678075989245982) (lf 945833992576876558) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 9961593105864873598982) (lf 3326251) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 97318524510375) (lf 9298077831044803428376) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 945844442769276954) (lf 130306155323589) (lf 130306155323589)) (node (lf 136354744303784) (lf 84669777887258) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 1677910025) (lf 3342701) (lf 1677910025) (lf 1677910025)) (node (lf 16577388711) (lf 9298077833243826683932) (lf 16577388711) (lf 16577388711)) (node (lf 64327403610195) (lf 1098989370558283850) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023667) (lf 9076897053841562697766) (lf 2023667) (lf 2023667))) (node (node (lf 7010483411371519295630) (lf 954870335063883822) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685058221) (lf 9372026940224896368670) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 7231799293808627335180) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067163867) (lf 9224434997425697816650) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 900812294652502148) (lf 3293455) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 129205167022219) (lf 7822338300747308433424) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027399365) (lf 725162012774154252) (lf 14027399365) (lf 14027399365)) (node (lf 1056857) (lf 7231871356900223533078) (lf 1056857) (lf 1056857))) (node (node (lf 26939175837705) (lf 3522881) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 7895918118056491204636) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330891) (lf 765703206922960934) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507057873101) (lf 9002776810074652622884) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 7600833264370896437278) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716114) (lf 630578719320277000) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104933028021) (lf 945849387618811946) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1315079681447624741) (lf 981901280086278228) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819325111) (lf 7600977387255553949740) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 9076545758776975998988) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 1126035154961088622) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 42334217707533) (lf 3424537) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723149) (lf 7379400274593406222360) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410282221707) (lf 725162012908371982) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925349) (lf 1062931982679851030) (lf 1925349) (lf 1925349))) (node (node (lf 7674638256168252833928) (lf 3260747) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16308953269) (lf 9371720694350722990108) (lf 16308953269) (lf 16308953269)) (node (lf 7583965263) (lf 909820594022334506) (lf 7583965263) (lf 7583965263)) (node (lf 8855504637150434525356) (lf 9076563787469136674854) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1946378253) (lf 3441021) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751533025091626) (lf 7379517371482252951582) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 135804653068499) (lf 9224065665972369047560) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672243) (lf 9224281871739832057924) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 30239724216359) (lf 6715317483540607893520) (lf 30239724216359) (lf 30239724216359)) (node (lf 1056817) (lf 7896161325630509187124) (lf 1056817) (lf 1056817)) (node (lf 9224371956382669815962) (lf 9002920912068589207564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872513900345131196)))) (node (node (node (node (lf 4764803079) (lf 2105599) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335525) (lf 6420241635954756255760) (lf 101716168335525) (lf 101716168335525)) (node (lf 178126521434181) (lf 9372081016405773746266) (lf 178126521434181) (lf 178126521434181)) (node (lf 16980353181) (lf 7453232281387094294542) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046286980976582788) (lf 3326245) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707655931444491223180) (lf 7379508360984463310872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 88520752939030) (lf 59928551661581) (lf 59928551661581)) (node (lf 974919) (lf 747682207921127450) (lf 974919) (lf 974919))) (node (node (lf 10256777031044749778950) (lf 3342687) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 65424633159703) (lf 7896044218846057807900) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823237144659) (lf 10805428294) (lf 185823237144659) (lf 185823237144659)) (node (lf 13577380161132188794928) (lf 9224281855247157641254) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 86440483642843358226989070) (lf 878304192522305566) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4094124061) (lf 8855355976573503766558) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 8707773004689676255240) (lf 16711885015) (lf 16711885015)) (node (lf 16712114393) (lf 1126029657402867782) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 9740061028098951421958) (lf 3482023) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32438747504683) (lf 7600896307069098344464) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839118407) (lf 747686057956655112) (lf 5839118407) (lf 5839118407)) (node (lf 14967070879) (lf 1107963581578133518) (lf 14967070879) (lf 14967070879))) (node (node (lf 113811198713999) (lf 3359023) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 9371927857734559154200) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1098966830100152346) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 909811794506760218) (lf 15906726059) (lf 15906726059))) (node (node (lf 5972893705) (lf 3375473) (lf 5972893705) (lf 5972893705)) (node (lf 135802505322647) (lf 8043735265026314502172) (lf 135802505322647) (lf 135802505322647)) (node (lf 7852433491) (lf 115459526344786) (lf 7852433491) (lf 7852433491)) (node (lf 2007157) (lf 909820588183830570) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843072142) (lf 963877534855512118) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091053) (lf 7379508369780556333096) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 8707538819708075819020) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578791611) (lf 9224480033421971603530) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 11476770955) (lf 3457297) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578930204810) (lf 7896134284241535614992) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13490495625) (lf 747686058225090572) (lf 13490495625) (lf 13490495625)) (node (lf 1827037) (lf 747680008897871894) (lf 1827037) (lf 1827037))) (node (node (lf 82209907429036952849055752) (lf 3227973) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879702701) (lf 9297870667660967264284) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330831) (lf 91270270205990) (lf 61029271330831) (lf 61029271330831)) (node (lf 130307900154029) (lf 1062939679261245476) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1270064576834273307) (lf 3473785) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12416622761) (lf 9371720695450234617886) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9224002615577585745928) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 9076861027243566923818) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 160532187676709) (lf 5829855753602429288464) (lf 160532187676709) (lf 160532187676709)) (node (lf 12819292335) (lf 7822347323339725979692) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 882782497476739084) (lf 122610245066907) (lf 122610245066907)) (lf 114852675792889672658288700))) (node (node (node (lf 1207006484530069517) (lf 3277083) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 97318390292621) (lf 8043483061248158040088) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768011) (lf 765700456868823054) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925315) (lf 1125982378402562070) (lf 1925315) (lf 1925315))) (node (node (lf 5704687645) (lf 3490125) (lf 5704687645) (lf 5704687645)) (node (lf 16241836212) (lf 7600842270470639566876) (lf 16241836212) (lf 16241836212)) (node (lf 7583965257) (lf 1098971778372239402) (lf 7583965257) (lf 7583965257)) (node (lf 8523751535) (lf 7748515307749944885286) (lf 8523751535) (lf 8523751535))) (node (node (lf 51129237069837) (lf 3359103) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107355) (lf 7600896314765679738910) (lf 12685107355) (lf 12685107355)) (node (lf 1108007568621101266) (lf 747672312316477448) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204444672183) (lf 1107993268392411204) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3154436103) (lf 7600761199080276983824) (lf 3154436103) (lf 3154436103)) (node (lf 1564849) (lf 8043681238323460374586) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 945832894944395276) (lf 6241869853) (lf 6241869853)) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p39713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137442a4ced9a56432c676503f83222e8a6a7c93f117f260445f4d2b9a9e34aa671cd230d3a338a695cd230d3234aa6a7c69b0d3e353a7ecc06521f133b67ec869b19d923e63d8903f11f144c635f828b04bd20c64188000a25f0afc106512d85f20832489c0d10169215e48e8856920b24144a28912a257179c244496b927225aa894c8010f61449e2e4846ea24b0cd409951238f6240b42914ffd834e04ca45bc8b70f62232c4b74be597a61ea45f24a31946229540578a1294673ff450b80af14653ff605480ab16cd29265b18a4890ab064401080b700023ff442a51218e9a1d6c341511f877a063288ec2e901e5446e31e8814a233190c2bf511786620c0c1ed812aa22b143430786748e3b207438e51138a2a03ca888c75f0c2e1fe2887c82106c61d5c3d1418d839a0632845c24b2115443617482a0a217103c186829aa2131cdc2985107875a1f82460c00f0d122302882c68f085d440e3478432a203197c33184c8a1ff167432085070ce9128e20c84fb0945435e32e90d70349407e000901f02b543f60308482a1f7005400450f9857e098260bcc17083d0d4e1a9821aa1ef08dc02a50f5895e018404b50f3928e21864958860a1e30b7428180daa1df1cac874c6870d052236495888c98231cc43414b498d261a0a594cc1116922ca40ac8ae0982343a45c68155182143b621184cca1d71a3437a502fa05e1c7a874c15702a62eca57bc375048d28b657b8a0b00f228b257bc07500ee2bda873c5250aa943960368008a1c7019400444318d2e10c2865c823103e0cdc86548a9928a22a2870c3f90286234443bc95d10ed437e46883f8a1bb21dc4ae885c9187260446150db838a05543158887910e060243dc92b10f543660338008a16b1d0c85a50d7911e248242fc65d10ee2574492483f907e217a447c981111d435634a8764a1a742b420f50d18d2a07c2460c45f085d218e85681dc90870afc104483b9086218a185c83b11820c2a867c41d182f42b40ed4943907e250a602cc050f56305a37ec01106351be637e86770df1433600582a492bf257c476c94511d9432e39b8788a193004400450c780160022862c00d001143068608454a187074c18d50c1882e1572456c843115942fe11b81eea17b078418d50bb8126002285cc061001142de16e85030e3d42d61d387e292b30eb430587970fc625644b9c97512e542ce21090b191ca42be44f81dea15b2274471c91d11c542ae05082caa153078435950a787220bea852c73b072a0c0a851c06302e54286291890d8002243449c8830a13f069c0b6509d9fb6242a84dc0010086209c422c965108942660318008a12f088410450958612077a849c5c30a41424617381e104750eae1d583a1073a2bd21d5cae907562c9a844c50d2111062e0e6818a907b197441e8924a10b1974402897f1241256e0e68613210920f641e895b0f29423e10282cca11b07341d983d7081d2fb65f685eea1170b7c150508988461192843c05d0011421631d8674a107168c2ab507d8822141c31d908120fa19d423885a3086519963328667081d4206306860f0865233e46783f8a0ff0c0439e87310aad41f628384e897db14ac29687390be52e3e23884c896c72e3c05580a916c52e3e5c780a717d941ee2088430a0f3089c1a1507780ba025283ac7330f0d41ce421892c925320f44ad48878cba221c4ba8922917325d445c4841908224a432e50718756181c367827b094622ec47fc92b11fd25fe4c0897e90df259c437506f841a08ea836c52120d70584834c90b10fb255c43e506780be0022832c6890861418e35d86faa0c30e2c197905f8e760c0a82ec6bb0ded317662e8c5b081d416e17383b703c20a6a82cc7330d05415e35d90558d0a1a0a829c3b705ce103a828c6910d2e130a0a4c1cf029106de0e581b699b3335c66c840e88e711cc34148f58a4623d4437504f88d63fde7fb8246a09b1a3c341504b88220022824c1cb07b606da429c85312ce23ca823c521208b11b4821c8b112154106440903f923a25b281ec6c30d0540ee3628682a073104c004503792ae215281ac4130d8a1222819c6c3206523164c088c4a0670e4c1304809902e2022818c975110d40be1fc8943128a234a816c90b12d3255c4b4502b80be0a1404a50298d2a1a0a487c7370d05240e49f8981120520d6290890f0e9620d44a9492f92ca24ba414c245115e20a449786d4a04f20a449786d090e324e4438502580161332811cfff08dd20b64168000a0430aac124501f9ffa21f280ec05b200920e641c88b6a03722d4419c001106a20ca80cc46f202f3fdc124501592ce214a47ac967121122c64ab88f4905f22c40ed882f1131227e41c889ea0271cec34150118826004c2578432a01f225c457500d91b6241a7f2c0011fca077a432c96510c9402e0bb815ea0132474487500792722432802c0130011400e0bb8106912f259444b484992ca2122800c46d1fff000447a8ffd92ae20b27fdc05b01913fe67f7841c9fef22d47fac91d11f13fce249846c9fe3239c4794fef91e2236e4b288da9fdb016c07080c89fd7108c2614fe983ba3f9e0008fe5912e25944134fe384ea12647f0c17701013f7e02d80089fbb1ac4359845f0475239e4b388e69fb7255c4584fd98d461a7469148a192ce228227fc2ad04910b6e27f82db0e39) (ReplayFast.packedGroup 6 0x46ec7d0889911360c2489d8fdb124e0c7412382450e920dac1538771041208b46cb9175225639e28e4cd231a3e44743448739239647228ecc31d22e9475e3e687c707c6207a8eac7cf0f8a0ed43fe51d38bf210828e8c3bb0ff9473e1ae87a285b70b6c34f8f90a39b22647ed8246a39714bc296859d08ae46e28e4c52f0856471e2d7848b08d947160ac80b6a38716bc29791c18a6646fe8c28420a37b1a4c2a78432a37742547d051b98ba6177433a51b7802610ba8dac54f0a5946ce39c8530a36308ac10451afa30a10728d6c22b0656082a8d5c01b10610b6e34c82daa353142439451a788de44e6821852085b70b6c29cc69f1dc10b6e34c919b0a720b6c34f8f6d092644e28d2c2270411468e29f8f6ea2bb00848a6515382da07340c28674a2a314fc28f51478e5a43a2690c5c522a13476821846e85b7159c1368f6d1a42347416d911d048a454c15388e5113e457242bc857116914e68cd8539228e09b48a7869f1d6e10444ba8395225640141828e791bda077c44e884f228a01fc6cb80cf045a117c8d0c00f00a9451e136856b0ace39e48a3911f1d6d451e2e2911d08d914e68cd826d093214e424584990d1209b434f8ded002610cc2999146a33f243428f5147a28e147a29cc48b0d1210442b38ded002610cc84385331d6e17148a385208a6b14cc29042db892622d445788e31fea225c4978421083a11ac23681db0da614d429c84f505b616e44a2519d90a223928cdc6a123211f2e41c82448f931f2c33e87c8a333084c0ed5197856209128cac00f1045353e6a782b4a327007c6b451918d3e4642384c46b0e121b4a8c8c6991e21225644a83f8a31f1cec8c348c7912a231a8c6c6890026208c217859b0c2a19d28c5c59f0f4546268078244a30f10443448682a30b236c000518386d640828c0c5af08d945fe1558244a2fb038402a517b841e082a8bcc22103d545de1ef840ea2eb04dc00d9173824221c44185171803220ca8b7c83711f611aa8b6c1a701890e3e1c08300870b0e141c748ed924223b4229516b8d2e259a1c7c38f081d45a63d98682a2cf0dac1235165843a08228b1c4bd086545861f081bea2bf034403f515da2b208228adc4930a7a10828acc20f03b5455e18e820ca2ab0c7485251538926108428d846ca2a311bc8218950a227237c4728fdb113e444a8a7c5c5208a25428a6c82d00023f6c44b914b848e45260ef836b12ad451e48589071fb6225c8895145803620ca8a1d0091139450603f913f909e22d2802c05d200944ee106820b054e083c89d513d854e091289dc82f04891f9e39687e70f9944e629e8964a26f0064068882d109601fa89ac89d116a444a898c335041944ae39d83350605447e19a90a4a23b23c447d8897223720e4889c1db048a444610782a70411442e02e80132095441e208872d1691436e29d851ea16b1f4438a86d0a0a71a5c2195029862a25d24c0c697002a10ca4bac73b072a0c024b3c01503e5259628f900d08412576396902892b312642354957860a0c024a8c5c50a45252e7fa846e928b250c4904939876e442a498c81912b124b62ff90da925701ac89544a38c02128a48ec819220d23be40d90b491b30d7c829479790361e5a3cac81b0f2906060e28180900b205c4024807902e201a06cc1c901b11e4e40d87928fbb20643ee40df8392037a06dc1c901b51c7e40e871e8287071c0a147df90321f7a3f1c8190fc51f6e40c87da8fc320643f0471b903a1c6a464c8d9119122f646c88bc919724ac47748959256225241bc8cb106d220e465888290db232c436485191962142440c91d110121ae48e886a909f247442748fd928a23f2475c95d11d5245e4ba8916922b260448a49279272254243fc93910fd21a649c8868924b255c498484b92ae212a423c967108d248e4b2894a8cbb24b432e4921924e197248fc9250cb9246e491865c91ab248432e4637923e18da469c91b0c6d0fe646a83f8904f234c1fc4001904e000241bc837000120ae4158000a03b104480e41a1838606820d1c1c30345067e0e1819e81bb072406e41a583860692047c08f223d207e40f911a90432084888510983a24472882c1d1222543d600990f4a20710548844431802a10c287ec411220943c620990fca1170ec484550b78822440a848c1c921e1422640e90b6a103104484050658b464222815c35f21212096008902a9047104483240f783a203da078c1d101e103d60e880f4885f104421740f383a203ca0c4c1cd031112162098484837f072c0df41bb839606ea394c8250e5110b6208842c88671044219452d882a14b2295c4150a5514a620a852885b7207416d442b882210aa297c4150a5d14c620a85308903104c2404489882612220a7c1cf029d052e0e7814a829b073c0a644838826120a243c413090d1ff641087fc902b207c40a47a390461e8a0dcc1cb037106f60e581bc9027207c4094811903e2042407c81f101d203640f880c8ff720843fd47f990421fe23fbc8210fed1fd641087f4a0e7017c89848c18822230281ac06d2069234610c83f911a2229e4ae88a691af0fe432e907311ad23361fc8379118a2332899c8cd07f1432e1fc88d911ad34ae0d380c699db016c070809889e3069c85144eb85660ac477642cf89e2198c27542c985920ffc1674ce39a56432c6768ce2a1f3)) (q (ReplayFast.packedGroup 6 0x4d2e32281bc9107220c47d5349801a08849a253478c2a19d29a2c1ef076e07c2265c06d0909131e265866b098d45e600691788c8f191c4095343889a10729a0c64710294cfe1b2812aa67b08a4103533b826e010a997c5c3265d4ce631d86410a614c9e9938fd8a66f159c69053358bca46ca999c22d041144562ce9114a663136c237532f88de4cb68218522a6571afc3415225a44a237a994c60f0989059e1d9816703154c9e104825d07ae4c961ac931aa647098498d825ca6430f840948645037d4c7e26d885388de214c05b52738d8a49ca98ec4cf019e032298dc2e70762103a98cc545083d4c5e11186b6a62b14844368910a61b07440e7930ca627317c9438c56a62305dc656530d801a4c32943c1cb039e4a1a987c1cb039a0e440b5530d84420142985c1d103964c1a984d30508414c1e15f80c4a60b40342904ab9888e0162544c1d1039603124f6c1d10396073c55c89ed01522a22981c73d0a594c062cd92ff8c8219d297ec7c106054bee2f28486a5f31cec18052f7892611aa97ac3db0c7e05a40dd52f3862a0bf2978c73b05fd4bbe02d80e1001633b404b92ed877a062a975c0670d82121a974d1cf0ef6415a973c781239d485e2cd85250b05196632986570cb21ea41e59216a5cb15ec39a852ca063182c4b9903111721f840c0837504f14b8e092814ca5c30d3c3a18792a5bb190c96e52df81960324322812907c2018c0dd52dd87c61e14408523b895a48ea96dc02f00f94b662d68369029d4b5e17880f68f1b16b42d0878ca5ab16742d5812ea5a716b40a646a78d4e1a0a968d1470ff944fe13991db227e0912967c68b03d94b3633d86b2a597179439c852ea36f12fc8db52c980be09741ec825ea3f3183c30a852e81eb027404b82e901e90cb6115832d0415338e67191f8a31b338c8c6515399c6454a8dccce323710e166718384a22b338c88a50ff99c643fa49ccce3127141f6671907c92b7338c4ad48d999c62362846cce3211919d66718674881f338c20752c7850209728c2d185083d4b162af8444a5874a4c5d852c182aa2c9a81cc06b20714afe21088e312a54af68048952a577450c29050a9a1520a72431c863083d4ae625788c0a56f09cc12250858c6a0f5484252b58e0a1c1c3e5411d90e20472959c53b12c929f656b810d14f929ce565810f14e54ac639c903ca55f1ccc81e52ad96662e740a98c00a55717a40b652a997a22bac0a98b54a5134a245754b53958a2d640ab8b52a54f02a405387caa54b038402952a38d860e5c12f488b8302424441f888aa54304e446b529f899e489294ec01503dd4a6e0059200a5330dd4124529791c6107a94ac0631a5549163619244a527303c0a98b46a52301a40b9528f84da4532946c18b01354a2e2e4837520314a260aa8b54a50f0cd40954ced801633b2942cff511394a0e2e28520a503111c20f527f8a76107a7fbcff708d949f649286d2a4f7019c06651239002448a93cc89703bd49de03585e7090d215e42b80b6822b2e0c5ba8115150149d63d38b8ca4e701b412f527180da0982937c061095e1212367c6cf048949b6142801103dd49ae3b58804a4cb00349324887838a0ea403c8886a4d3003c2175267a02e11aa932c22103dd498e18481dca4c3107446d88aea4bf0a2c262525d840a0b1a92dc68d0d051f2e3e5846aa4b3236c20f525789161072858d01b049125ae858841c916f22dc12448b392d622ca92ac2630489415635f9054a4a71afc145805f04b949463488682905f20bc123524f83d20c02926c9731235492e04486f8810f018c0b580870189252e4a588b4a493122c2998980a48f170c291524580d20e5c130524387220982920c26b112e076a91fc6a319b148f635e8061096a121291dc6bd090948e616e8503246f251c38f4bed8cd219842d385a117d948d630685f2a4670054217523185ca1ca2917c2c905960b84105522d87ca06f2641cc81190619d2915c7390bd214ba914c0cd018e0b8c07b5227803a009c6b55157854e455a912c8b108d5488e32384e6a44315ac8ba521f8102487642888faa43704ac90cc5a1029d348e34c8d22a42f1f7c90ac973119d46462b5851e9a470b6c691800d00221a7c35091911bda365c11191cb04e6082c1538335048a39e4909c01b20354846249842108da14cc2d7852ea41f406c123520d8446082a905c1770102212c4164d2385b61a7c3508d22a41300746cb52078d161a0a902c5e92365480e10f83250415480620a9086a3ff105484c51fd906221fc0ae51fb80c605c28fcc3b705be103a8e8c7cf0f8e18448e84c6b98d631a42074cb9997232dc207490389c2240c38e51778e521aca691c68b1a3e348c7888223239607bc0f8820b05be0edc1ab9176a3ef406c12251f58a761d2a1c7c73b06220e3a8f9c00111b61dc28f8c5a7029947be1758728a3db24a43cb51eb8fb217f446b51e9803a20da8f3c8b108d9479618a82fea3c746148ad4317862e43428f0c1750101477e2889108a3bb00447ef51db84e601fa8e5c2230411465624584328f971f2c47d42db8d320b6a29cc45f23290b6e16d8538a3931084299852ea377238c2105113803620b23b8c4930841027e15382488137027c001809a85b70b6c8cd869f04da1ce43b88f6d0926447423685af0a5e14cc88984208ee31a7c8e485330a9e) (q (ReplayFast.packedGroup 6 0x2d3c66a4b718002225c0e881cd235e077c245826301352b9602181dd187928e66218cc914722b945848c9d003600044228043041e084c66d820b063a45d4682856d066e3432584c1cf039a29dc0e5812d0256439c55580ff05ea2a7a572c1cf03962a0c0e68a7702d62a9c0a98cb09473073c0e58a83039a29dc0b68aaf02aa32c2088c11b00162ac40888c43026e327494388dd99b61a8c68241118006046c008800b11ba28e40888b09006e046c0058c3915ca008c9438c3e95cb00dc16c835101b2217445381fd0431044608d80030022002c46e8ae501f203ec20f88e5113e077c1d48a3905b200dc5588671039619b4584810b022200840898b9116e22ddc06c8b930aba1d7c17a885b21ce1cfc5cb8b7b12e62e5430587ab0fbd2efe34e8c4c969f102c203873705fe0c6c587c6870f321ada572c003023600440058a39006e23740e581cd159e2c3c5729287067230fc3508c50961f30e40858b0983a2073441b8001235e239444b848b083e026c07e8afb84c6077a572c1cd03962b3c0e7812b161e043461c4a3991ba102c0e581cd081a073c9e693c7159e2b9411d8a39040a04ac587810d187200bc0004a3b8e620bfa51cc1cd03962b3c0e880c515f6029c61b8137250e31da46ec40b03a2072c0e6840d039e30f409b8037192e04ac46e8acf15ca08ec10280c514722bea46ec1cf039630f409b8c97025600dc20581d1081a03e446e8bbf16e208ec10280c517d228e60538c7a91bb073c0e5812b08160734206928705ea08ec0b58bc3169e054c655411b9562102c0e881cb039a101c206840118c6237408d8a11159e4c4c5a780f9279a2dc40f38c5c91470814062411b91ba046c08593c918ad046e46e8ab118c6102c0e881cd080e1034200811b242e27ec4519313186a00349e18000823723740e881cd161227ec51d811b01f228e417a8a3696134efc58453c3a78e31729dfc8dd26262ac4631840b03a2101c2068401039e4efc61a930d00b231749e693c3040a4f129dfc1f5277e23729e4d28716114f1e46d8897083e03f40ee531383a2073c107803700b230d246ec1cd039e237453b5297899e031a90bc003039607341b5815302d6316246ecb090236073c55193c703ea199c9439313066e31cc94b921711b94a5e0e78aad0ada319246ec1d1039e2c2408d8aa313ca072c54192971536081402c8ab118c62aac2a280ff2792005a08dcb090396073c18e812b18ae04448bd811a8223072c0e7811702222a0a08dc1cf03960c740958c5727962c245588c63023608840f38c35026e010c54f884701fe237208dc1cf03960c740958c571562318c2058407081a100462e93cd15064f1c08d8aad21ce2aac07f8fe8a79b03ec07c8862a797072c0e78b4f021a2a3294bc00303a2072c94b53c998e20c5454f50e78ce219b487353c7839e072c5418003039a05b4557815518b12c265848c5ea52f0a9c05380c518a92c263518c64914700b45588c63081607440e6840d039e27ec53b802f006e2b949e182a7278a0c74102823b18be079c1018b09114603f494b53c5839e073453b81cb159e04ac587810d18ad4f0e0e681cb159e07444fd8003018a4f1c57d4ab1801e004c61a8401081a102c203801518ba4f0c10782131562317a9e1c00f002630d49e1813727894f1e0538c54a78b073c0e5801318ae04ac98983390d4231ca9e1c00f002630d400a840b081a073c546823b250e315c84dc01b21354f06423882a9563004c200840d03ea001433886670ce6073c34486b50d6e082c9df833718e6473c398868318de1ca440a86bb1562200463a53bf826e4c4a9dec73b07021f1a9bec50b26f94eee1af835704154ee6008829703e54ede2e38522a76b0dfc20753b380c6069c27893b182d64ebe309818ca75b014402b851522114eae099812b0b4215fc39e82a385fe0ebc181429f853e101415153a9804a13548b741eb8812100c1ab81f103d61a4415050dd85ba140c38e458986aa16640a190dd01b916162c486610b094e9e20a84130c8213a4337857ea74b1234248891e8c371044209861b0fca130a3c9c3550f254e8e32581bea743008c00c8d7aa0931cf49d1830320920f6c0de857927414e8e39e83e1264206f49d0c63f0a614e7e2e38520a73b19f4149c20d04160bfc18183d905c20d7c189840e851f0a54147840e851b0a34149840ea737147c806d00d083d4e661f186430f0a2052410c3bb10414e5e360905886770cec10653958ad2147a9c9c86d11c94e4609b8100a71f0884006868b239607c4932938d84160f7c1ab8ce2a7171a5c0f8538986b6082a9c3c7f70ffa197c30888150f9d4e1630887faa707079c104538184460d74105537f850a097412f92c926b94df617180bf01e54dee29d9308a6f30a1414384cca6ef16a42d28430a6eb1b141ef83d724e14dce3e487cf0e5a1ff29b8c3b504bd4dbe87f86410862166c33a5053802a1a5c82984872466168c31d860d0a0e19d288ac63922294db628880f6a6d7125420e53698c8a48b29aec011050a49b49a7935d03e54d9e3e9874aa6cb170c8d3536380d2097a9b0d24d0fbd4d7e153825ca6bb0ebc170840ea6b718740c648dd91ba107a9acc61903194d5e0f9835f03dd4d56006823303dd4d4e4288936a6a3003411981f0a69f0a14008926d06be07ca9a6c59b0b0d) (ReplayFast.packedGroup 6 0x2f945d8891d0fbe1d0c3668b7316a6078414e823d06ed50b601c8501285705dc06f54298396207440d8bad0d562ebaa13c72917592d162b4852286432a2c0e684070cda0c845a387fd168a508e3ab875521532c2c07e8b3e968b07341908b4715162d141aa8599215150863b68804a15307345a2881b0cda101c3fd87fd0e5a1cfc0e58ad907920744502899d038219cc20686870f2e1ca44b18b4305ba432c1ce839b15e62c2c3eb87cf0d8642a23ebc66708021ed487788148643072c0e68ad9079207445028a8b0ce60e841908b4506aa16643eb94210fa21f242cc83551032199c0e084012196258c3ca876b10291f5e0e681cb1012199c2008d472846204459481cb039a2b6431a881903a228140e0942516860b7428190cb11ae258c3eb8796a84b19cc2068728a84720640e681d1140a0704339876b0f2a258c865942185ae0b7457991ef1685433639b83030f0a440a190c7d115160c843e490cca83f1d6459f50cd9012351c0e681d1140a072ca0f8b430d961b349568af3204a314c01c803716561abc573502583a219cc33681cf219a1abc22f902500a143360e88407081a073c02c8053046e4332a0fc1cd03a228140e786ab0d522b9c02c803718a50c863338401102a0e8440c81cb039a2b641e481d1140a2a2c0e08673081a1dac3bf8b15021a0d243948b4305ba44cc46183209013199c20087a510262022a0ec1d10396283c16e8b86a837072c0e68b8902aa2c92960c1cb039a4b02a0cc1cb039a073c53a81551501505e0bb9090a82b2d140a98bae97cb054c3058bb09517072c0e681cf1516054c53f483d90360d542cc883c901319b420387a50ff607440e581cd0ce62ca4a08940f1486505440482d705ba2f948f78c0a90130734590866d080e1e943fd8c0f0c160eb40e58b850c6a0f540e78aa903a2290c40b81c1282e432c4c288092832302c3b68c0d0d522ffc280859711ad50660e090cb1292074486e8a42a82f072c5c28635039e2aa40e88a43102e07041a88355178a30343558c0b0a061abc38e8bff128e165c420541583960734594866d080e1e943fd9411281e19cc20687290dfe302aa09c10d069222540d25411839607343d687a92585503e0e581cd0f4e4b069608b8aa81b199c339806500da13b2a05c1d1039a101c206829d054a017ca04c013012d501e65a8c59093232eaa02c3570685500e2b3915081ff03fc21054018b5e12229ffc2df05491f9e30787e6a7fb184c0c553fb8c264bb28d3c53f234d4fe61bf8300a7ef09ac0ed53f5825219140dd44cb8d8a132a2a9c5510aa619d29f9c4ad090d214e26d82b310a54fc612393efa01e077a9f6c72b24b54ede39986bb0f9d215e42b8248a0d74edc2e3906aa7d7121c2828488a7d31aec39687e50f994f9e3fc83b506220c029f2c01909b6408a9f1c8fb08dd427e001909ea5b74b6c08153e18a7a4f7e20f93dd91c24f6e80393caa7b30e4493953d7862a1cc43b453d5801a438a9e9c4131256179c9e8c67d0a614f3e16082b9081d458e0099162a79b0c041ab8302a64b12bc24151d58d824752868c3d703e64c9486853018a0a1ce48fc873923664c0429748238a8e208a9e5c53d0a4110c62088430a7930e2c9e3c33306054f16135900303be4f0e434889aa77f002c7ef52598b8640b6290902d0f5d48fe91d863b090d231e194830f05f90dee1e4837b118e068a90bc2230d69448e1ca816aa1cf026c677829ca1371a6c6374d0d83a2072c351869b19d64c1c67e4cef83a20734008809699070c749064a8f8ad6448a50eca1d00722a3a62bc31521a130463438c109873349c5f4c6a119bd2f0e351869f19dd2e5e29e930897271f4c41a4b918d3a347a5bbc6730cda461c341868509992dc60e881cb018d2d3e64485e718f12c263e9854506121d2a572caaf0d461a6c6754ab19a0a1a6c6854aaf9a3e2ab634e8cde954f1a8c6564aa39966113461d4a9f889a044254dc6670ce6139a546cce50d3a34d2541ccad14ef1a8c6594a538f321d92528c40b080e1034200923f19e9293667a844d188128e66728c472332333251bcd1713f71a6c69f49e58ce2199c339866d190614f464448a38816101c206840118d614f463147618396073c02e812d1929149e2bd811b9966046634f8cc0822319c40e881cb039a19b40e78ab10236004408889fb13ca284407d80f9149628dc2ae87590ebe1d8439f8a5114a60d542cc83ad0c1604648738a4f02aa06048f68888823307440e58a11039e27940e689fb025a29340878c97193a4f3410786b6822f0eb43ef411182362ac408881cf03962a0c0e68a770016004400181d11472045c0b58aa702a630ec65581190062007400d80a3151a32b464a8c79114604aa08bc0030022002c51c81cf03962a0c0e68a77000a045c0b68aaf02aa30ec6558119003a006c6569287192904665b8800101fe496208bca39039e072c54181cd14ee19c43368b09022e0c1407f8aab0aaa439c2938aad15362a348c28119006230e254dc1cf03962a0c20581d1081a083c11d82ff040a031454d80a7186e426c63b411786d6102c203840d039e2a7c18d873105ea045c64b8c391546083c83781dd0d0e0a9c44c86831fb609541248c9a9547073c54682130416326208bc1cf1546072c54181170002211444b8ae5041e2dc41058cc5063e)))) (q (q (ReplayFast.packedGroup 6 0x1bfc86e4b1f82f25064190941b039607340cd8acd0bfe199c0e08401163e20543b5883c96ff20eca154b1f82f2072c0cd94190c4a189c5c18b7f03960734566899f0cce101c3368401102a204c3c18a9b0d821f3434187fd0eba1f6232bd0ef0ffa1f32190cb270396066c0bc81cd0cae2c7c19086250c522e0c4c18b28964f072c0cd899f10120734203866d102e20646198b2928662e2a58fc1cb033607340bc94191012164c2c7859717022e0c5bd898316522c7c354941d03962e1c4c1865703a2283c33384070ce619b42068401039e1abc5a6803706a2037c42e8861114e251c10c821b0e3a07d40e987070e0a2d845bf82c7281a139c362927326e6121c1528c530126014258fc1cb03a2283c0e68acd0ce619b4038807521da2df232bc1cb03a2283c1e7c5030a022e1c3548b7a864305e40e581cd03362b342ff81d1141e50640e088410cba25ec41d8321170e1aac3548b4d16f60b64a16432182f2072c0e6819b159a17fc0e88a0f28322024203866d0e2a0b74190873f0ffa4b0448e86cb0d9a2df45a983cf1702195c3ecc0f916dd195e0e581d1141e102c203865700e2037c01b831b03c22d3232bc4070ce619b420682a5099a1a2c0f084230d690f3e0e581cd01f62b32190c1cb039a2b34203866d022e2e2c3fe875501f62e020cdc17928320734203866d02aa066c3fe832128360d4e3aa8757163a03f45834321839a05e40aa94250c56072c1908b29102e19b4203819b0ffa1cfc3fd93730d8250641aa85990cee1e440e881cd13f22c8c28181c10ce619b4358879712c221042fd85f916323fac58e419b83a207340bc815513f25094591850305ba072c1908b29102e066c31594191012070496087c90bfa351c36686cb15d22c641a9941b06aa166446b88410fb225843cb435383a207344fc902518a600e401b8b170d5e2b8a190c1cd02f20554339840d06421ca45914321833605e40aa8667039a100440a88130ed60d4ca0d83cf0bfa2c9c3da8320879f05e4a0c81d1039a05544fc85030c56070441e43538cce100440a81d1039a05544fc850305ba2074315941903960704203866d039e2d9c4c18b0d02622c7c08683491946163c3cc87fd194e47ac9604321839a265c203866d0bfa17e45938b1d22421ff20cdc1d1039a05e40aa89f9132e50640e583ef07aa065c0c983d3079e2ca457c8b0d284a2d9c591941b0a06162401b943115c505e61908673081a05e43948c0a82f3073c1908aa906a630342cc83550cae073459081d11486072c5c281c1080e19b484292930ff61ff40cd817902f5066e4e281cb170a07341ea87d7165105ee0cd850305ba05ec46b419b85ba066a842c2dd06aa0eb4842819b833606641fc8861282d42161d6860b0a060b742cc835511ae19740cb883b282d0d4e32b8321039e2aa40e68b2103a2290c0e58b85101219c420581c1080e19b4a1a835306a20d241a68bc517f62fd43558b6718162ca4281863525a21ff43d186af25261dac5ff860b0b2e4212968c1cf1552073459081cb170a070439f87590eae302494986050b264d8232bc321138a072c5c28809039a101c3368817103230cc59492930f6a4b421a9c321286e50d41a981cf1552073459081d11486072c5c288090382101c336840d07f2233c86f8861175e25cc4538bff28522f1401b80fb1812195c3fe92930d52182c48e821b1816074c28186cd01be2f4c03882a4a8530c84a1b943506a650a2a1bc1cb170a07341ea83cf16522d9c5fd5435839a0c8459081cb170a101c33683a5075a2fd4a1a9292a853073c55481cd1642074452181c107f22ebc3578bfe975f2184a1646578e7e1d54949860b0fbd0d4e0e88a4305b20b745e286ab18150c8640481d1039607040e68a8b0642054c1cf8a1706a6193c32b86530b26163c2cb859917522eac5ca8baf06ee260c59488c52186432c16c82dd16a21ab45d650c383960d443578b50918b19c420581cb130a25f4402876b0f461cfc3aa88c49307199c200877d10290dde0e581cd078a0f2c5bc8b6716510d4e0e5832102a6074450b839f1516102c0e081cd080e0ddc5a8803705b20d444c18b29284a2eb440e8503284e0f145bc8b67175e05dc06f80f910ba2dcc49488a70f2e0d4c39f90c2a84f0d4416c803707f22184a15498395160d440e881cb02a6285c16c8037073e0704339840d102e0f2c1fc817710c2037c281942686ef072c190815303a2285c545880903820734203866d28520ddc1f6834906aa0d345bc8baf16e61aac5d6850316ce2ca4401876b0f022eac3178805130621045f294358eae1ff2401c1cb039a054c5b38b2903a2285c281839f0ce2070488791cf17ca2ec43e4873f1aaa1f7c4bc897b1286210440190dc96cf199c200877f10290dde19081530396269c0e68377078e0f141e58b6716f22ca4a18c205286a199c2068401286150d6203866d0ff650ce3eb87fca863205440982c70e6650be36187cc86ef0c840a981d10396285c339840d06ee0b74a1343778642054ca1481d10396285c1cf8a8b03820fe4430942d172a0ddc3578bae918b1f7c5d843778642054c0e5942f16e62a2c0e88a17038250a41cf83f910c250b45ca86ad175a44cc46290cb12fa101c33683770ffa1d7c07d8ba8a85f0c8407c8a8a86ef0c841cf81531012072c0e68407081a) (q (ReplayFast.packedGroup 6 0x46a32cc1cb039a05bc0bc8cbb0f9a330c3e986d5126e227c341868b212a32aa30dccbd0d8a104c874872b06431a6466040c18cb21c140608321082619b42039432864319b420380c10ffa1c1432c81cb039a05bc0bc8673064232bc365861b0fad1b2e65a8cbb03a2073424594070926026c412940b1961186e30d89a086431ecc3da866d080e1ff465d81d1039a19cc365832104c609b41398cab18b2257430d809a8d9732d465d8493230e32c2190ccbd047a32d433987830ffe31e402d922316e103061908713073e1c1432c80c1039607340b781791976199c0e88401197a205439987cd0d821b0c65a8caf0d9a1d4c365878318f21ffc403c05b16e2133c1e287ca8fff072c20386730cda103426482a116a91e0e26d82b10f951d4e33381d10396101c339840d176228645ae85ff054201c444580a109b613b45d346cd873e07440e5840d08021b3411f8273176228645b585ff2156222a389c32103962e142ff81d1141e267c3828659018207340b781791976199c339866d080232f440a86570d821b0c3da8cb5195e2e2c1d686cb0d9a2df482784c909b601c444546578e66101c33686568e0b1964060832102f2072c0e6816f080e19b49b98cbd0d821b0c3898b8d0e0e1c145b04713839607340b781790182196465e84070cda4dcc361832103a21034200839f0e2617fc3a98a1b0f060b2c050888b00e201cc1508b5e8f0732bc0e58407081a2db4156823f195a2d7c8e5829c8ea71bfc65e4705997a1c146578cb503a2072c206840105962a6c50a8b7100b63164a03807325691c4e65e81cb0dfe2eca32cc179039607340b786670802330c32c86cf90261a9635287ab0f522eca352d275170919660e581cd02de05e4661866d080e1fec333840117622e2c3d688131775066e15381d10396133c0cd40c182f2072c0e6816f080e19cc336840d01821fec6618729170e2eb43d58bb48183072c0e6816f02f232ec200865901821ffc35282a7284a2e949a08cbd0ea61ccc3e887130f9a24ec49e86c10d863fd441c8cb5195e1b3c23546a583961a94a128b688d4b030432c8179039607340b7866703a2101c339840d08021ca440a8b87174a1ccc3a987d10f9a1b0436184ed0d4a32ba060c65902f2072c0e6816f0cce074420386730cda10349b987c90e521b0436187d1170e2e9465784ed01822da4352c0c5047e016c1508b5a818332d465d81d1039a0304352848b0926501ca048cb08d4b11ac81388f08cb305e40e581cd02de101c339866d081a100426786a50ea64dcc3948cbd0d821b0c5d68bb70e2232d45b48469059619645cf47538ce6103439481cb080e19b44d494331769066e065819a8d4b133c0bc81cb039a05bc33386730cda103420087d10f921ca465e8815175a1ccc3e686c1196a11a426d8b9f18f21966264847380b62dc2190c1cb039a19cc20683210e522b6a190c1cb039a2b64566816f02f232ec33386730cda100465e832115be1eac36586cd19862b4456287c9102a1ccc3e686c10d8632d42648caf010a11cc26784db16e231e2239c66703a2072c0e6867315a61f2c27683c5854e0312190c1cb039a05bc0bc8cbd132a101c33687fb0ffa1f5c37f8ae0833702ac63c4179864207340bc819b02b207440e5815713de509456d850305ba20744ca81cf14de2024338840b080e19cc33686590ffa2b7c2fe83a1078a2ca43e483cb1a8e3544365870515a22b4c3a985930b1e165c2cc8ad515ae2b3c56e84230f461a943bc847309851d4e0e581cf039a29bc33881c111aa235c4bf834906aa20145658add0ed6473a1e2c1cd02f2066c0ac81cb02ae0f14564866d080e1ff456f83a10bfa0c840e889ef284a2b6c28182dd103a073c53788090cce0704339840d08022054409875b0e661f3448d89210d821b0c4b9883f0fc21b2c3668ad116a6132414e807103c2037c01b8ac2878b066c0e5817902b2055c0e6866d080e1ff456f83a10bfa0c840e889ef284a2b6c28182dd103a073c5378667038210041a68753102a1dac3ad891f11ae24a41e292e115962d9c56e475b839a072c0e78a6f0b1e166456b898315b91d4e0bc819b02b2072c0e681570cda101c3fe942515b6202459487c90dfe354232cc321039a05e40cd815903a2072c0ab89ef284a2b6c28182dd103a073c537880903821cfc3a98adf0bfa0e843ef897b1082164c2c7859915aa2b5c56e875913062b24594834d0cb11d4e39f8321039a05e40cd815903a2072c0ab89ef284a2b6c281881d039e29bc0e087530eae1d7c56e8ad506aa16642fc91ed123d1d4e33684070ff60c840e68179033605640e881cb02ae27bca128adb05ba20740e78a6f10120704339840d08022b241cd834d0ea62ca49b983cb0d821b0c1fc90cb10c226144038707158e0b2c050909100e213241508ad100ee2d4a3a9c1cd039619b420387fb0e5a07444f78503132a073c53786670382100440a87b50ed61a0c890875315aa2b742fc883c864305e40cd8159039a072c0ab8995039e29bc33384070cda100431286290c4e2b5c5948ad3102a204c3c18a9b0d821a0c3e687fd0eb61d7407ecad501fa2b220cdc1d1039619cc206819b141e0c842818729170d0c86339840d0e5205e4a0c8321283616640e081cb039a066c56685ff164e2c7c59486291082251c0e88a0f170e) (ReplayFast.packedGroup 6 0x20542c7878514050c860bc81cb039a05bc07f8caf064203021bdc0c1079218ac121807102f2072c0e6816f01fe32bc2ff839f0302221444783218642068a09fc24300e203540bc81cb039a05bc07f8caf0182074404d8a21145227c424583c90c5604fc2ff839f03021e941bcc885111e24540d185cd06431e0c65e424381aa05e40e581cd02de03fc6578cbb03a2101c339866d081a3164150827304861324a038a228487072c0e6816f02f2035407f840d080e0a8465d8caf18b209cc0e88a21145204fc3d289f1073e17fc060862b0792119c0a0c5cd123223241bc413f83a2101c33687fb19861eac51540d582f2072c0e6816f01fe030465d80d5091604fc65a824300c2050462c8c3b093e23046584243891607440e684070cda1034200848709061b043fd8cc30c8e439c6578cbb03a20734203840d18b20a8403a8273145a2bcc3d38af4828301840338c5901a231e209fc48b197632bc33881d1039a101c336840d08ce124ca038cb10136004c131829d012e260402d8c79014e091445a813f187641fc18a91450aae3254293876081ab072c0e6816f02f232ec07f8caf03a219cc33680d504c609b41398cab18b2004404d809500c241440f78223150504fe9868a8281ab05e40e581cd02de03fc65780c103a219cc336813f01aa32d426492a7100e31e206ac1cb039a05bc0bc8cbb01fe32bc06081d1080e103406a82a100e243d4658853718760c84315837b08ce02840cd8cb32686237c7ed892504861b543698141212220ec48c432182f2072c0e6816f0a6e30ec65d81d101fe103420380d5054243d46588071195e03043388673064232cc551846526862cac46f89250daa1b4c305888b073e2ffa29bc0ff081a101c06a82a1053a04fc049842583a2073c11b805081ab04fc0e581cd02de05e407f8caf018219cc3368537099a158406a8425048e22d40e786cb152510960e78a93001e109461d8039179d158665781cf153215840cd8245116a1c140078425187600e45ea4705839e2a64365c61b187600bc419461b83a2073c22f80528ac30dec657453783a2073403890f500c20254005824c86f731e4190c0a7014647da126ccb10ce219cc551846502210356060862b0792119c0e581cd02de05e465d80ff195e035463c81a31122245c0a088290337019c0e881cb078905062fe87ab0b9903560bc81cb039a05bc07f8caf18b2030431584671976029c06a8245116a22bc804892f0daa1eac0a086c1198505060e581cd02de330c614840b0382101c20684010fa217f43e685cd0e5a1ce43998915197e32e466088d50a6e158428f413f82f2072c0e6816f01fe32bc0608cbb18520704203840d039e093462c82a115d62a545ec8bd10bfe18ac1e4839f027e32d40cd87a525d6173463c8919122e034c06a90cb0282246a0cdc4070cda1fec66187ab17b504fe61481c1254e068c449888f107e0c8427c819b11aa091409f88af01ba24bc16e86d2864311ac3e588f111f60b4c49788370da600bc28180dc849b32bc0e881cd080e103404d829d19de016c0308c79254e32d207fc0ff049a072c0e6816f02f2186c36581d1080e19b4131809b18b20c840398b3316320dec3d287ab0ff62cda1bdc0c1049a072c0e6816f02f2186c36581d104c6026c62c832100e62ccc3158b19197609dc11e8cc306f61b0c054825f281a2cb2190c1cb039a05bc0bc824d03a2186c3658a3d14b60c840e884070cda1e943d587fb14b90c860e581cd02de05e430d86cb049a07444c38cbb04c6026c62c827519560c84203866d0e0903fe19081cb039a05bc0bc8cbb0c3632d436580c103a203fc655882518b21c4c661942f0fa21b5449a884f1fea11ac03f84cf03a2072c0548c7900ca031a389c1cb039a05bc0bc824d0c361b2c33384070cda10043d287fb0e26204c4998c150f5a3062389c7a50cce1004601881312651c1666186c3285e25743fe40ff8642072c0e6816f02f232ec30d86cb080e19b438281d3049a0c840e581cd02de05e430d86cb01fe50bc66187131962502c5ec8bdb0f562f42389c179039607340b7832101fe50bc661824d1976186c65a86cb0e26247c36a8933980a1e9c3d48c00923f0c8407f942f1013199c20088128fff1a1c3cc86b08faf1a1c3cc86b28e2724d449b88e3113e1dc40ef8533060a1a1c3b440ff849a072c0e6816f02f232ec30d86cb03a2101c33681cf0fa21fec36a8935126e238c44f8713196210740ed81df088e083c02c8c3b007603fc4fe47138d86441a126c66d0c3619cc26187130d260734264801303a2017c04a81cb02de05e420883210d06093465e86990d3a33046568753866e0832389c1cd0ce619b430d84c90986004c0e8805f012a098c0e5816f02f232ec4128cab06421b2c20387058ffa32fca178cc30fa61b5449b86cd913e425232cd32d08d90c860e581cd02de05e430d8cb5197a0c8465e8673081a1ca465d86670816101c33684010e661cac39a87fb1986204c65f8cb90fa6170c60e86ff183d186e06081cb039a05bc0bc8cbb080e19cc336840d0802104c81a806d0d8a49cc243826309161ca465e861b0ffa32fc32c86cd0ed61ccc66186470fa61b5449989270e0a1bfc60987ad18391c163e981c1039a073c5a58c21183e2b042ff87170c5620f407d87448d9b072c0e6816f02f2))) (q (ReplayFast.packedGroup 6 0x2aa44e2867101f630242ae85570d1e09ee39c868283b3224c389874118121d0c5fa81cf15521d3c0e88a4303b22f4c03982d70e7e05f413880c10d9219c420584070cda0c6c2ae81d3084609ec5ff8baf1175224e0e88a4303b22f4c16b83a5181620640be81cf155209c40e094370d561aa45e28bff06a22ebc1fc474f83a2290c0ec8bd305ae0e946058073039e2aa40e68c0101361d3c38986ab0d524c4c5e2474f83a2290c27e81d917a601cc16b873f0ce2102c203866d0e861d045fa8c09063615740e9841720e1076639f81d11486102c20381d9100e1d3c16c82dd178a302c35587130e8642f45fa474f8182076440383a518161b6437181cf155219c433680fb1812155c39e813e874b182c40c817d03a2290c0e78aa903962e1413880c10d9207040e690850a061c4ca1b9089128e25244a188612196224c1a48bc50e0a1abc5b38bff1652165c31a892083b30304203866d0dba1fe437689c5202505f613881d11486073c55489c50182101c33683f3075205f41d283ad17a6303c37386dd18161d3c01b803903b22f145ff873f0ff21cec353474f83a2290c28180c10d92037c430923683b32f4c06086dd17ea074452181cf1552271401b8039005e2f145ff883303c222740ec86a70e9e334a48cc7e309fa4932479c2dd0a0640ba442c1cd03a22814590827101820b5c16e8af30dce20a23a6c1cf039a29fc3a6874f21511f6e372940e86a7140c4a2908881fb09c407e941901824fa439f86c9039607344048b2906a6072c0e68acd07aa18ac0e889f92832073c960940f0bfa1f6c4b8897912fe250c402876b21122c8c35586a9110a2b8a07ec0c127d21cfc13886c903a2072c0e681cf02ae05644f78a6f10122ca43d68629079603f456f83a10fba25c44bc897f128620143b5908915b61aac3548885158503f60e581cf039a29bc3aa875701f923260e581cd04e203049f4880916522a2ca1194109053072c0e68b4302a62eb2408c1cb039a09c4333840110222ca454581d1039e1aac3548059119220a401b803d149d23260e581cd15ce054c5a8488b8f32222a449c03706a2037c0be90ca9117074452181cf15521aac3548bc5110b016401b882998a631444008c4c8e2709c43898c0c900f09c40e581cd25851f2e1e588048ec30a1c12d4719a0061c5e43280008e27072c0e694148e0b09c40e581cd17f62dd40aa8b0c8dd713bc24046cb8e66415a32bc061090d172e20985618e76415a29bc0c10d761f343e785278d761bac8b444978f9a1f243999340891f07440e68a2900ea2bca190c7b3230d09c60e581cd02de090e65e869b196506860e881cb174629840538bf282f3008481141418e6e04fe20a868281ff1af403084b5090d035635e8682818319cc0e6824303a204fc13181cb02de05e465d80ff195e09b46558011012a018402d8667028213b40e6813f04c6090c0e881cb02de05e465d80ff195e09b46558011012a018465a809b091611ac479901500b631e4138807101aa03040e78a61147e27fc4f4862b079208fc2ff8181110a02d4447810b034105060e581cd02de05e4121813f04c6074465d80ff195e09b46558011012a016c63c8061091e32d209fc24301aa03fc0e581cd02de05e40e88407081a04fc14e8141091633bc030805b196a31e4190852714c2123e26a8cb2864305e40e581cd02de090c07f8407081a04fc14e8141091633bc0308cb508d232ec24b848f00e203540608c2903a2073c29389ff13d20c8451f452781fe101c206813f053a0504121848b19de018402d837b8cce19cc2764321879218ac1cf8181125a2214447813b0341050607f8407081a04fc14e824301aa05e40e581cd02de07440a08a3d14b633bc4fe806106f632d20a0c0ff080e103409f829d01aa05e40e581cd02de074433681410ff6330c19088090a4e1eac3d38a468a4f29143d68a6c86f319cc33684130822130a190c179039607340b78cc30cda101c3fd80d5197607445218a690f521f4c5358cbf0e621a5418a92f316ce1d920a0c14106420de406a81d11316199c20086c10cae20521bcc141027e090c04280ff039607340b78179195e32d423688fb1072091465e82a703a2072c3c180c518f10c8606a8179039607340b780ff195e074420386730cda10349b98a6b0e5232f4360837914cd050609f824301fe101c206829d00e203540e581cd02de05e465780c102820c821bcd2b519690c860e881cd13f21e9465d8247115e24bc19083ad0da90c860e881cd13f217fc0e789e30c5619c43368181110a24542e5851901f203ec51a8a41062a155a0a0c0c10c561e94121807101aa05e40e581cd02de03fc65781d1039e0f240a089dd0bfe0e7c1bc81808283030431587a5027e090c07f8407081a0a7403880d502f2072c0e6816f0cda0c8465a86c126e605042ff839f0302173448a8884828332d420983c90c561e94293814103a20734203866d0bfa50cc504432181fe101c206813f053a03540bc81cb039a05bc20581d10ce619b4200846709860dec29383210bfa17e42d88a09140232e42a787fc8a4f07440e684070cda0e841cd8a0913ea0c543fe432186f6030431580c1079203540bc81cb039a05bc07f8caf197630a433381d1038219cc20684010642223c3948cbd140e1e0c95a87170e32504c50588d513ee) (q (ReplayFast.packedGroup 6 0x73406c8a7f15ce2cac357871306aa1664203866d0ff21cfc3cb413f832e05ec0e680d91642072c56c83c903a2281406086710816070406e8861074a04fc38987a306e6443c9f48b0b18660e6c1fc413f839a074406c8a0502f6037443081971642072c56c83c9039e29fc06086710cce070440d83550b120fe4084810d021e0e741cd8b1516822bcc58585830dba1bb417b813e874b07340e880d9140a05ec06e885912fe218459081cb15b20f240e78a7f04e21dac1d287130b1204340878195162a2d04402878516510e960cb81cd01b22c840e58ad90792267406081c106e60e941fc839d07362bcc58586dd0dda05fc3bb8682874b073406c8b21133a09c406081cb103a205c619882916521aec3d986e10d050dce0e781cd01b229fc1a4834d162a2c2c5b3817e832f05ec0e680d9164209c40e58ad9079207445028807032e19343038603255a2cfc0a9837316521f241d284df01ba21641f6897f24d5137e0e781cd14fe07445028039005e2cac8d784d98846343a1f6c153039a03645908807074220640e58ad90792073c53f80c10d9219c420581c110b621844b983f90fba0d5439f87a30e250e960e581cd01b22b640e88a050cce19cc05080a909de2cea1bbd08f16290dce0e681cb04e2201c0cb8607255a03644ce866708020dcc59d934110261ccc29b4373839a036440381970c062cfc0e582710c0e4ab43268b21074220640bd8ad90792073c53f81d1140a07040549413162a2d9c3898355104e20fc06e802d007241945954197900e065c0a9c7a50cce10040e581cd04e2201c06c81531641065e0e680d916420e8440c817b03962b641e481cf14fe09c406086c90ce2102c0e087e112e225ec4be897f21960d241aa834d162a1c4c5858b67165218d440288410ed6164ca0f87a282f7073406c8b2103962b641e481cf14fe0744502827101821b240e0865b0caa13f428192ad10521ba43728807075605ec3f0897d21960d441aa8ae702fb1aac389417b84e2199c0e581cd08021e940a9c7a901b7204c59440d984e2030436481d1039605ec5458153142e065c1d2817d07da0dcc1e383770e26166406d880717ca24744bb897912fa21dc41f84d916fe050c0bb84f910aa036226cc27102f6054c0e581d1142e2a2c0cb83a502fa0304364837301b62f94403891d12f62ebc5ca8979128600dc5a886ad211220a206dc27102f62a2c0a98197074a05f41bb87130b32072c0e683cb16520dc40e88a17073e03043648667038219cc26f88290a06163c5a986f1173a01d4304862f128e218447f884101b6128426c80a108ce13b45d1462f83a2072c50b85030e3d163e281807304f222e44a0871e89bf072c4d381d1142e199c0e684010dca1b843738b9d0136204c40a8075255e31821d2c1d1039609c40bd8153142e03040e6881d103220a45d886e50dce2e7404d80751849065e0e881cb04e205ec0a98a170182199c0e6840105ae0b745a988290db21b9c0cb8813102a076639987cc832f07440e5827102f6054c50b82dd105203040e682d716a61ba45ce80750dce201c37186d9134e2a2c20584070f921a9463a829701f21a0c5b98731063505f60e5827102f6054c1cf8a8b03820734203866d02fa193c329858f0b2616642cb8bab17521c4c5ca898321862ca486588c50f4a50443aa87f882fb072c138817b02a62a2c06086c9039a05f41a48355069a2de43898b7316ce2ca40bf880717ca1f24a08891d12f625c44bf81970c5e2eac3c08811100620a20cbc1d1039609c40bd8153142e07044208503100a20a43b5881082ff030433884070cda443c3ab93b70ff105f60e881cb04e205ec0a98a17073e2a2c06086c90382073441388cf07f2250c5d7817d284e05fc0cb88d717ca182495686e511e620a20cbc27102f6054c0e58b51172a030436481970e361ab441441978142072c138817b02a6199c33984df09de2e8a0bfc1c102f60e7c467817d219625f4413883f03a2072c1388153142e03043648667039a10040bf80db0c9a01cc03a8b53255a1bc440387e10f4a1b3a0bec1d1039609c40bd8153142e0e7c06086c9039a13f428192ad10521b94374880716a601cc818417b84e203040e881cb038207340e78b851552290c0be81d9074a1c14389881b0b32065c9f4880916520f540bd8741181505fe41388d7107e05fc06d4197839e2aa438287130b32206c1d2817d03a2290c0e58b85138a09c406081c1039a101c33687431816421416e850302f6303c1ea819703261fe459485890d761ecc01b8039178a1a9c5ff474383962e144e282710182199c0e684010e860f54594874f90261b2c40a4743839e2aa438287130b320e940ec817d03a2290c06081c10e83206c36489310f2e303c4b186e721960b5c5e94705874a07640be81d11486073c554827101821b240e094370e0a30c44798c0b0d561aa45e28059006e313a382c271286e0e940ec817d03a2290c0e78aa903962e1406086c9038207349f488091652205c3828c0b05ba05ec86586530b2625f460487e30eaa303a382c1cb039a09c406093e91012222c59443a5839e2aa41aa834d0e262fd41d2875901f630221d2c1cf15520d5438983490e0a0d445e283f5138a030433884070cda1aac9748c0b0ff20e9440341d98182101c336873f03b2303c3fc86bb039e) (ReplayFast.packedGroup 6 0xd440e881cd13f218ac07e941906aa166440d866703960704200821b09fa2c6437292c106de036e3d287a701b50dbe0aa81cd03a227e40e094190c560d4410d84fd16321b9496086e9075600dc16c86c9027e1f840c9897710ee050a1a8c1cd0bfa17ec96086e51631086e01b82d902ff05fc0bec65d1076037209fc1d1039a27e436481c10caa13f458c86e90dca0eac96090cb12fa1f8208ac27101b25064060867103a2072c0e6866d141e2b3408a8b29043605f427e850316fa2e1c37486e516a61f240398c7501f612fc2ae8b80822b072c08a8b4d03a2283c07e80d904e203043338401027e13f42818b7d170e205440986d70dca076209fd41903960744507803705b2073456685ff133e166440d86c90382101c3368b7f12fa19742e0891d25821fe43d99056822b072c4cf81d1141e09c406081cd027e507416b8b530dd22df427e8115043504fe06c81cb039a2b342ff81d1141e03f413894190b32206c06086c9038204fc594862902f604c45bd421b84e203640e581cd165205f43148acd0bfe03f4a0c85991036030436481c1080e19b4420897b123a4b041f687f882fb101c33687a50ff2503a098c1cb03a2283c0e086ad026105ee01c850102a72dfc32e413f8396267c08a80c082630d4c5c341158cce10043a740fd81b209c406086c903a2072c0e780fd02aa055c5078a811712045435786ab16f62e1ca0e9089175e251a08ac0d904e203f40aa81cb02ae2e240e78a81169a045407d8b810eb21f6208ac27101b203f40ab81cf0396055454081d1141e00dc16c8b89133e03043648671081607343d183cf027e037c038807300ea2d4c5be86f10dbe2ddc96087770ef61de439986a5022a04c4654413f839607445078671079e073c540803705b219b442e886111d6251c07d871f17022e1c3548b7b0b2e430207ec0d904e2030436481d1039a05ec07e813f02a650644fc821b02fa140c2808b230d522c5a0bec1d1039a27e4571803705b205f406e421b83a207344fc81cb159a02840548b1b0333199c0cbc67309dd05f60e881cd13f22b8c01b82d903962b343158671038219b40e7885d10c220ec47589470e3e2c8c3548059162e308c2cb84550cba105c2fc855d1639054e20580d901fa054c3b5827103a2072c0e68407039e05644f78a6f02fa2b0c1a882d9006e065c56d86a900b22b3c6268c4f033222ac10d81d306120c6c564436d83ea072c0e6840d0802028415982cd158d06660e681d1039627bc28081cf14de165c333867310c2232c06e8453014213742778ad2832f072c0e781cd04e203640ac8a6f03a227bc01b82d906a2030436481c1103a140c844893f128e25244bf8861115a037406f821b0432008c418882d10d2212c0cb875b16521eb43e54197908217ec2fc900303aa020209fc27101b205ec06086c9027e1abc0cb81d1039607040e6941913f22b345918b170c56207416e85032112165c01c894710c2232c42080dd08aa17ec2fc80a3237d065e06c827101821b240e881cb038207340e7815913de29bc56d8acf103a0b7428190890b2e00e44a3894310c2232c06e845308aa009441b88e502fa24842fd91d282fb036413881cb039a18a43128b2913062b5a0bdc1cb039a506c0ac8adc82a70364338840b01fa1e8a09fc1cd027e1aac592413f81b209c40e581cd02b21aac56e40d984e207440e680d91642281409f82d905ba2b9c414817d0182036409f8271039a2c840e88a0505ba20a40bd8885100e0b5c57986e91666181c27e86e30db20fd41fb81cb15b2073c53f899d0d9207042cc8153028604340ca8b15108225ec4778b0b05ee1a0a0a9c0d9027e221440381cd03a2281416b8af3018209c459082dd10521ba4599860707e61b2443a897302a61f820bfc1910332217c0a1417b839a074450282d915ce073c53f80390d5a2caa09fc1cb039a036456c81cf14fe07445028b21133a09c4060840b080e065c09f80a10322029c0548b0316760ddc1b683f1073a0e6c5798b0b0dba05fc389859902f6050c01b803915ce2cac0f0831b0e9a1a9a0bdc0c1039a03640cb8b2106da09c41ce8af30dce20a40bd86c910f2250c38f436d8396073413880c101b226740cb813f01422b640e88a05014e2c0c0548b3b06ee2ca440b836d0332064459083c9039e29fc338840b03820dbc1d2871306e644cc86f897f10ee20140a1876b0b261e8c3aa8b3e874b16641aa90e086ef199c339840d0802204c16584ed0a4e1aeca06848686df0db40e680d903962b640e88a05027e029c5818271033202840cb8b210792073c53f899d0182070401b803915ce2cac357871310360d5489990df12fe24a41d286bb06de14dc594436f839a103420088050ede0dda1b6c1cd01b2072c56c8271032e2c841e481cf14fe0704203866d06d904fe0cb81cd01b22c8413881cb15b20f240e78a7f0382101c336813f06db1e941b787f90e7e2024594881711921c4c2cc835523da437a09fc197039a03645908271039e29fc0e88a05018204fc0168037005e2b9c419889d09be0e741b6839b15e6076c58586dd2056078463d8fd9198d137e0e781cd01b229fc0cb81d1140a04fc01b8ae700722cac357871306aa206c59081cb15b20f244ce80c10382437c49483a50d76137c29bc7b30d4d137e06083ed8d761cec3e743a5839e))))) (q (q (q (ReplayFast.packedGroup 6 0xdba07ec69101f9036e1ee80da892f0f849fa44558d224ee21fbc3e927450fd6986938e87e701a498743ef88224dda1f6c59f25cd0fae28b92d687ab1a3c8db43cf80d24a8a1e5c36925a50f26362927087571cf418143a58d2e48ca1d1c73d0601023e30c808e873b104c81d43778e6247921b9c1ef0006097a1b8c36502990dbe036848686a70efc1a8c6170ff509e619a827905ab4eec17f4279866a0bfc138c30304370ebc18d41d98cd619bc283842f085a1a4c2ab417f86fa4f3a0acc5f70cbe17d20aac3410419054e39b833905fd04fe3988766826318443fc411585be0b1207ec011052e07ba07dc2d50e39037e0a18323118621ca06dc7c101b318f440940c18cce072c0e68401018209c407d8b2901b2204c40a86bb03b103660e581cd04e203ec59480d901b605640ab80c1022a037c2df86510c9a03f40e78a6f06aa07444f7899510361b240e088090d761ecc293868315a21bb45a9809b00ee319c2509273120231841b88130822b1e9440440df8396073413880fb165203f406c80db02ae073c0ac8a6f0b3207444f7881b01821b2433381c1080204541f5815501be2b7c3f0897b108213f428184f915a22b6c56986d7092e204a06fc0c101fa206c13880d901b6055c0ac81cb039e07345378599022a0fac07d8b2902aa054c45e837107de07444f786c90382037c4908943027e2b440bf8b530dce422456d417f80ee09e209fc6c903960734372813f15b505560e581cd132a101c33685fd0bf617e456f8ad115aa1b6c29391210ff104fe0e681d1039642244f741158396073413880fb165203f406c80db02ae073c0ac8a6f0b32265440d80c10cce100408a813f16a60e740a985fd0bf62b7c56885271025054e4be86c9039607040e6865d0fc2037c56f413f839a07440e589ef038204fc32e84fd0a062b443748ada827f072c0e6813e822b03f413880d901b6055c0e581cf039a0564537835503a227bc40d80c1038204c45a98115027f17f42fd8adf0de22b4208ac271039a072c06c80db02b2070407e881b02ae07444f781cf14de0d540988b5301f62ca44ca80c10cce100408a8adf0dba1bb48b4881282630e7416b90ca822b03f413880d901b6055c0e581cf039a056453783550b3207444f7881b01821b240e083a10fc2432c4bd82dd05ae210456d8b5309fa1ba456840fb81fa09c406c80db02ae072c0e781cd02b229bc1aa859903a227bc40d80c10d9207043d68629079603ec56f85fd07421f844bd897d1082432c27e850305ae2b4456d86e916a503ee06d83cb01b203f413881570396073c0e6815914de0d540e889ef1036030436481c101f617ec56886e50de22b6c5a9839d11e503ee060827101b2036c0ab815901be0f2c31487ad01fa072c0e781cd14de166440d81c111aa25fca1040df839a07440e589ef09fa140c56886e515b5036e07e881b01b209c406086c903a2072c0e081cd2832166406d873f27d2037c0aa85ff141e2024594862901f600e4280817b026221041f982d712f61f8c5a986e7258103ee06c81cb039a09c406080db27d2037c0aa8809165218a40e88a0f0bfe1cfc07e94190b32206c0e080fb09fa21044b0813e81f7036413880df02aa072c0e680c101b61a349f4899f10122ca431485ff01fa50642cc881b0d922df408a81310dae03e45b780fb0d061d445c041318396074450781c1170e50742818152822b072c5bd81d1141e166440d803702622d3206fc0c101b64fa413880d9283207440e689f901be00e40178b17022a17ec2fc85b7163246bc26c8b1c822b036413881cb039a2b340e889f92832030406d93e910122ca41ea862b0e7e03f41aa85991036070408a817f12c2258c42090cb09fa140c58c8b230dd21b941d5417f8b3204fe3b68792822b07340e889f904e20364a0c80df00722c5c01b8ae305ba1ab459140df8396073413880c101b64fa44048b2901b22b3431581d113f21cfc07e941906aa166440d86c90382037c08a8b23027e0fcc16b8ae90dd21b9c58c8919258104fe0e681c1283207444fc81cb159a18ac08a8b2307aa05fc27e813f0fb62c6208ac2dd0a0605fa06fc1cb039a2b3413880c101b64fa44048b2907aa03640e889f9283203f440d81c10bfa17ec2fc85b50b6e0d449608b19163a34ec59186f10ebe12b416e8ae9160e343c1d18421074a2394085883681b707440e680d904e204540aa89f928320304203866d01be17f42fd85f90b664b0458c8b1d0ff21b6c06d803706a62b8a06dc0c104e2036406f85fd258204540aa81cd03a227e406d8b230a060b744cb80fd28320d542cc86c90396086c0508191014e02a40a18af9163621e41bb894316521bfc38d4353839a2c644cb81d113f200e40178b17235e1a9c21187391a11086e0e881cd13f2140c16e80dd10c248e206fc1d1039a0364138811502aa27e406d8b230c5603f4a0c85991036030436481c106a5036e0e680d904e204540aa862b01fa50642cc881b0182199c0e581c108020d4410d8ae306e61974420883b12f60dbc57480df16321b941e480db25810dbe1a881cd0d92102c20386e7258223bc85e8b0681bf07440e689f905ae01dc06f803906dd0f261a886c9039a1ba437283ab0fc24b021b9c0d904e204540aa81cd04362b8c0e889f90a020dbe3568b168437030413880d902aa) (ReplayFast.packedGroup 6 0x302634e8e7894df008c5374c05a03640824afc79512be114a601cfdb24a9250625d894098030c242a289f097b704dc5ed91aa97ff09b41224bfb84c62d6a4f8c49513e12fd63428dea97e7151480148eb826e0412444c8eb11112f961588854967f1a1459f4bdb90d204125dac68517692f66070894497ab0ac41244bd386d6407a5d8c68517612f4626d8f90979f009c503496392c610825e2c5c51a3a4f2a5ddc175020d2ede2f58486976b1a1c7224bb3813e08325d8c6871f352ebe3428ede975b09d45d4c49f02ee2c642104ba5a6a60202537c83314dd1d763ae87c6974737445cfc69d1bd92e5601391be971b26a42104b8b84da2e1a5c4c0e1012d2e1e0108b85856247da5c1c87f02c12e061ef82c496ff1a747704b7d8d323b8a5bdc021106d191e3c583e30c8d2de613a913696eb17147f94a058a7a28125b9c53f0a412c9e2498b2696df12647f18b6da43a11b25b5c4d516d329849f14b6787b606ea5b0c49316bf15148df4b5d8ad24aca5adc48b19d929063458a4096a713542374b518d463bca534c68914d12d3626a885496970fdc3e74b3b8d0a2cea5a1c68516852cee3458b3a96871a1c7964a0595b2281259fc6871eb92cee3438ee495e71a145794b338d0a1a1c7454b2b8d0a1a1c7d94b298d0e3b5a593c5c5208a2c9629d928293e327c48014b238a762b6258fc27301012c761398246952706445494b1b8d0a37f258cd19d01012be609a8af8962f09ac7f24b1584ea42ba586c69b1bfd2c2e1848b02960f19240dd4b0384ea3f9257cc44700ad2bd634286871d892bce3438fc095d3127c13a808091a30b444684ae784d64252571c30927892b86184871895bf127c8df4add8a7a1f0456c883695b709d484a4ad9888610f49cd4ad783120ecc1de825e959f00948df4acd8d36378a565c6851ba52b2629f9394958f1a1c7044ac39de609d46e747db91ca1f6c9e54ac18a7a1f02554c6a31d2d2a6e24591c0953300a47294a938ada048a545ca6b11392a0e3518ed0950309b489a4a7f916a091a537c8b522fd29ae012883294d31a1c3428f7a94cf0c247f24a61804a20da52ec0e10129296e29e91be949f04d40824a478cee0afc993912e948b1a8c521c69b1e05290634486851db928fe29d93de947b014c51ac051088e083c8674a2b8682082a514cee10d3a3b2a50dc3090a7e286a511c5c50926258c8ad4a21a286498a50dc1052786498a38bc13700360c242a28717020928662269318942f113429e841e8ef300a42b48778941f1134401c53b1005282e226853d1007200c20f4a09805220da503c5c50dc128162e289fd8a7e1b824fcc5c520450dc61b8805493ef197c33584e693eb0c242a2810513e34e4c21049e392c201424d4d27d11bd26861ba920e933f007c0148d6e933b00a47f349978d363f224cac2e3081d26160138984930f0ab41224985855a47da4c1c90d279616bc243897f891646fa4bec8370f8125ee1f281ba92ef122c9844963a3ce237a28ec5c5121a14724b0c149029a16ac02a49518b3615524a4c65f0cd216024a2c095013218740c54665881e199433885809283130433a493d8c7648d2495c92b1c4924ee1cc830292670bac1788098926319e433b838706060f7c130492b8d32388a48fc3b7053924760e681d1012924661d783aa9203166c2ae48ff805220ca479c39304bd23be19b820691ab083c0ee48cfa72a113480648cb8fa61eba464c1df0daa249444c48c787be0eaa462c339214922f61ef8ce291771a8c71f40ef897603bc04c48b9a426091a456c44d235d226e337858691270f5c20744b3895212ca445c22d0415221e04b92ed013121de1eb8876910b1eec1da87f890f312249f592fe86570cac99f820a90ef0f64106487580ba05c2439c65f0cc21572430c66b0cde157242fc35b0299216e296885b0a6121761f281be90b718342ae485991ca108241ec2a7040d20ee1078206905310f441942998c221fd2148c2990522103a411c69b0d3e392240ecc910d3e3212408d2310d7120261b59072900f38dc34d8e42900b1714236480391c2401c9ca47e39c7a1a6c72347dd866a0bfa3edc6ed08411f663e9902c8f970cdc17f47c19222239428f8439083d1ece1b583a28f4f0e4c83947978f0a1a8c3c9c69d1c751e16711869b1c391dee3068615090d1de641b891112a11dde2e2846e8ec31514647475b8ae614b23abc39307451d5633d90c68ea3098c9af474f8d3e38923a6c5e50b1e4c0424447438b8a40023a0c8fb08d91c7e486939e8ab70e4418045598ab619a42ac471d8e961c6e493889a8e27124c9bd44b3896619d2382d2bd0e911bfe33085f08de31214244848b0b5e4c22376c5af0916121a373c17504c60272372c48b0dc7111c8d746e1921a148236ec3d72769182630488868daf01748a94425801a1092367c1c710791aa639e93e68d4b1a54868465d87b24d7232dc41126dd1956829848483b314140ec41eb86b207aa329c4ad247d19460308a888c9f0af4104464d856e4592317c00b254918a635f8760822f182c08b46078d7a4fca301c69527ad17f639e85308bf300949d045f788b6208a2fac731118d16fe03093248b6b1cd49e4459386b64b8a2c7c6c125f514de032930a8a4f019498344fd8d164c5a26fc39125211366034924289431054495436f8d8a)) (q (ReplayFast.packedGroup 6 0x17c14282589f7f09f411781ee8d4b1cc418a86a49f7b18642ab4fb78d164b8a7d8c3b903193dde1dc93589e5b15349ee489386ae224a149c731052523ce29f9315200522f61ab88f3117a40ca306c7e50d764fa43e3863d0c1a17ba78fc731060125964b28f2d1e3d25960088d3b12ca0bfc1808325065e3ddc74391ca9eef088c9674e87851e422a4b2c22328423a1c00a8f77002237ec69d86790e621cdc39e820b03da3ef47df8fb1064a0cbc14785450ad6259424f8fb6a8430cd41054cef8e7a45d48d5831d10d233bc17f541f8d12115c35a538b865e0cd40dd50258d8a01b41c382bd04c13cd6480941c9e5300549c54ea3865e081a74ecf351d3e172478d4e9b9d363ca474e85c91e313a6e75185c70b863a6a751d0251d45507639e852ea7731dec9dc541b80da1b1412e5419861a0ca4a035417862a1a540f654158fa61d1aa09c57b28230ce4099540da81a0562a02c737066e1e3a47ac3ab280a0e8a091c8f502451bfe30686ff0aad3c167928eff0a7e3c12792c5450a7a3c92a07c32706c204aaa06c5f10c1e132aa05c3e106055026141831104be19f41804b07818a2c1c06454078e7a0bfa9fac7370605062e30c818aa7e70cd410353e7872201a412c53e380d200229efc1bb01951a963528300a7bb1cbc29753d787be0b9420753c9829e04aa9e1c6f70de60efc30b87f8a773166c43c53b78c1a14944a85115a22a41ea9dac49508d94e8e34d8eeca7430d5c1ae8764a22b10cc88a852ea68f41ec217859b268d4e5e257842e9e7b3cf41598eeaa72b0aac1588f22a727171c5c1538f84ea077a9c6c26d1bb5244e81b8912a6ff09ac53753778a761f6a80dc68d20354dce048935a9c8f141c7234fd980ca3f6213dc41304f54dbe2099396992b104c64a474d8d821d32077c00b01dd4b5e34592d694a71a1c52953678d4645a28f2c68723c94ac620a92b0a36b1cd43e548f38d8623ca329c6bd0ca545f639791b4976f01ac5db41c9801645f20bdc1c902f52d2e5a58172a6bf1a746cb535d8d4237c29a9c6991b2d3b163438ec4a69302dc2d7836b2683063c0b9533f8b5e05ca99dc53d0fb54cb62d78f9901fe37b2993c83712224bca872c41321c94c963f287c4a62f1334241531390d2040a987c5af17054c2e28991eea60f1a7c6c453058d363f5a980c69b1f71291e0f6938303dd14de29b8a469da71a7c76952ff813e031297dc69b1da130c63458c30a5e714f428f4fd98d863f62976c05f26fd4ba67f39198a5cf14f450352e3846e00340f852e180ca097a523c065148d4b5e0028c30a5a71a747c347db92221f6a968c41321b1294e3958a52a0c71f9483152c38ace4e6a960c865115d4af60118e16a56b1a7c7aa501b8d821cb480d52af9f164ab634c8f869fb314dc15f8fd9108609741c6822b26354a9e3e882630df52ede3608bb691ab0c1446a52a58d363c6a7a8c69b1ea14a8e34c8f8aa5273c44948c6991e2949f67d386991f4149d634e8fa0a4e31a847c5526b838a071c081433d867a0b0c10652378b8648da92ac69d1f3149362879238a487083c35a523f8d6e48e61778728a46f4c143b84f658d3e3d9256ccad9140d48ce34d8f34a4631a747d252138d7a43ba8f6c69b1de93cc634d8f30a3d73d1434e8eeca3cf1a747a251e58e561e643b151d38d3239f28e0d19b22d23c528dbcf9d233b1a647cc51698d3a1a847d151658d7a1ca28a9c23701f9450e73e91398d3239e289acfab0d323e92899cf49221f1a647a250ed9f0e1a7478550e78b8e17147c650e19f16302c7ce50d19c7e432e34d8e48a187171c7c650c18d363cca85ec6110be142be3f286f2a157190c40648b7900222da854c31508a942460108832a0371f9480d508f8b5e402a844c4b50df5406e3b487650ef6406a842c2b1253141fe15890b0a0eb1cb482b5069a0d2402a60fc7e5183e4fa2378c53d0de141c63f28768a0cb008c41b4121803604dc0905053844607ba828c69d19f935be3958d6ea08b171489c8804a07712541358ff6a0630a5c676502f8d3a3a9a51fc5c7147d403629d900d1649409e2e193e4a04b171478f501b8b4a1552809c20d245e0fec1fe887707ce0bf43c4879906352e4e1848b929fe70dd48104feba28a2a027e0c64310253eee34e86a11f7130866108f1a9f671a743508f629ef73bd434c8ef69ebb1a8434e8fc69e5b1a747dd4ef38d3a3eb2619c69d1ea130a66148c331d8d35be3cc8d6f0eca185c2aa4ee58d3a3d5a771c021032221c643888308ee71dcc3d84edd8d3a3f525c1c02103222e0c4184ec58cfa1e6483a87b50ec9191e323878690e321c40914ea18e6e0e72745c70d0f61394e8e58401081a0b2a723c66b0cc614342f884829c8b0084712c56b214130ee9868c3a9bfb456c2e193dc9b9f1cac6b7c7990ecd34760c280f499df04dc182810499a70a140f94cbd8e561e643c34ca98d860982653c5c908d9328e2a2936686a71d9c1a98764992b1b048094c538e7640f261dd349212e0884932820b03e20b7c1ef93bb081d30ce3508e9e9863472c11181f1271a07ba614c69d0d323a82611d3bb19c5308634c8f1c92bb1b0c4ae4c1f8f8a30761ee88149833006c99d4c1589b611aa13dc6c104f5180e3e886029827136c5f244ff89fe009c80d4c0f80462b7a606c69d1f21302e2e2849312c5) (q (ReplayFast.packedGroup 6 0x101c206829d0536021408884110d1e004c353809682230214206840705360a740e881cd08ee044404b80070d4f017404986bb28a61a0a0d0c1d1039628cc0d041d789a6136c642411188ee075c2068407053601c414e82630ce219cc001800500161a9c0888465153e344a088c477000a1034203829b0016000ca2986ef0b5e098c14e81d70d4e01c400186710cce07440e5867308ca139c08880c7089a29346428d1f0562136c4a5c94b04891bc600286828ddf1034203829d0536415c52446a7a8a630f46238c41189a1a9c37781df113a22647fa8fdb28ae11ba377cc410cce0c141848c4f06020dac12388b51fea11bc2d78a490d76416460f46a783a2072c26784db018e30da23bc40d080e1a1414e424fa502014a0ebc085081a101c14d829d04c6341c0eb800700ba016c658809319021aec12780c106d6514c23b85c51a1214bc34186710cda1a342ae447799e6098c12388b51fea320423784db1a15093e68385af049d109602986a700a1093e5b58d0483af341c67981d10396073404b800528a61a1434186bb1492024c68585af02d60dac12388b51fea11bc26784db08ed024e333866d0be62922042c40d080e0a6c14e8263091602b40498085097e33242128c43049e336c10994531a0e1bbc1b580c1060216bc182846d250a075a377cd0519e6341c0e881cb209e133c26a8477818e3202127c0ad081a101c14e829b097e024c2128c43250e093a212c1d1039e237417cc22d00a10a9633381cb039a19b40b6816b072e17b2127c0ad04c6122c203840d053a0a6c25f8c9d1a0e33cc00d8837106623ec45a9458815b109423b806d0826105c339866d26f2098c24581cb039a101c20681cf049e2a2c05680c102da092c378812b21ca002c15286ef05f24caa378c36b03a2072c004800b018a325c3788c9918fa009c63b4c998046008464c4c978816101c2068401198a31ec6558c9718ba008c668c19102ee407a650cc8f109b42542a2884c815b109423b806d082602b4004484da15a1082378c1d1039e46bc0008447112e456402c40ad849e109423b8471082e19cc336937904c6122c203840d00160a94377806d16e21b1420986830b5e1cf4362806d0de231a464480ad07e63282056c1d1039a05dc040884d109621fc416815d014602b44ff4a8b882e19cc336842526f2101c206824f08ee104c036800900160a943778a8b08e20304125912d26552a2e203840d082601b4004800b054a1b1424483f315164caa650c6f1196d2a2e3338c530e7a50324f5c01d25d1093e1318425082e19cc336937908ee093c2388ca1080e103415286ef0dd201b40e881cb13d630f40638c3719a21ad41078c451516076a668c4170ce219cc23249eb882e122c33886731a7e42ec668889d03b6083c4f550bb80da2dc269fc06d047a102c203840d0802317489b8c7b1a1a332a668c84f11c620cc20e8019006601fc62a4ca188ee1094036841321752ef66428b83193d2e466658c7b19a243e464b4477884a105c339866d24be130a127c4250182093c20990bb08ed2d8e6868cde947b1a8c5c84477884a105c339866d26f2105c00b90e4884b11dc206840706f20a6c0f184250ce6105c15086e90dde19c44f5c4650d6900f601e89ea88ef19b4339841706f21314209840d080e0a843778401001240e423b80c1192a0e62212c379081a101c212829a86f328f4042829706f242ea524c0c10ce2199c0e584070ce610048c44a2f99ce33e469f84ff19412846339866709de105c338846503a2072c68f8c4d191a11345b18a49145e02bc5084a4983a2072c5244a3d812628f42458407081a0a7425a86ef0dd2490a51ec41704c6122c339866d08ce130c26282970516024c0428bbd147a45fc867c66703a2072c33984e7018d28f651e84670cce19cc206840109ce2dc41658209041e076c867889d113229347fa8fdb28b311b4a2bc24728ab16bc1b580c0915b007c45654538ce2199c0e584070ce619b4200873b0e7a17b406091898dae0e625dec66d0ce6105c23384c5010a024c261828b052e122c0e881cb081a100416380c504c6102c206917f28a608ec5de517f998e33443c18c7a977b199c339846709da103420082c70816101c8bf8cfd1882336463f84db0566084c5de517fa3121e0c6268ceb2332403c8bf5189991a30dc63e82ad23124662a29c2631479490e1318ccd147a333462384170ce219cc2328d13089a490c8674a3d83a2073c51e54518e6e0bfaa27c3dd0731513630a8556a8971a2435b5449a87208341f2840e827f0c5434a813ea88f12544b1540b8e7a0f6ca055445a8660532a21c0151e524c6c0f94919866e24648da54418c7a17f2a1fc5fd283a166c3208586a87b1fdc3fe85d30c2e5072a1dc58710b550e610582e104194e163fb93851e5a1feaa1bc815103e190c2fe543586c2501aa19c5a10b4e14b2711c2ed01ed079670f8e2309a638720f0c1e103ca1da285fc68b217d50c62cd86170ce950b602e80610be550ae1ef83d907fa0fec18d8731060506e61f0812f037150a61dd87f8a1870e0497c4ebd9d7a3ac48618f829d7b245c7cb85c91d65245e2e285c31d79173648d89170b99138621a84e0a84f1a440f7499587be2652a12c72f0ed1508e1eb8342a8431a5c0f753158d0a1ada30fc61f0ff94b8e9918208a067) (ReplayFast.packedGroup 6 0x72c0e780af0156277a127cc9f0ce2199c0e8866d039e0dac0608c9b0e7a0e8c1d5831d0dfa000ca1690e508fa519ca34847f11ea28b462d8c55062a216c638855f0a8a2dec8ba88e5049e30d2516c36b0182326c1d183ab0cce19b437e942d0006439423e946728d216bc23f88f5010a28b424a93b511f629dc63d83150ec2258a53bcb7b193d28b61b58c9b07460c141d5873d193e19c40e881cd1a76321c6668021062a216c69b92dd16be15145bd8a2d12aa1ea43a548f5810a0c7439e8c9f0ce210346318cc91902341c18a885b0abe2dec8ba88fb1886490c9868b8088ff0dac06085af19361bf400186670cda50b4872847d28ce51a423f80850746103420088f518c63204683826b29120c1493c88f091eb519c333866d285a0c142d788f518ce29dc62a4d51888e32ae3c8931494ef327c5bd88fb08de136c63748f5a8ce1cf42d78c9f04d6077c44e8ff5276a4574643447f993e33cca478c6088fb0dac06086fd00064394333866d285a16bc64f85f311ea019c23f847d14ee32bc6308cab18fd29de1b58c9b07461cf420a80c10b5e327c53b837518ea324c655c17723f929de1828c9f18b231e40108a7719560c5465f8b5f093e494465d4a77880e10340e9826b0536077c50f8899054e51d247accb11a1e0dd467948dd993e009c0148cde8dfb199c336836b0182072c0e6816b0be61bf46588d0f06ea33cc2658a7711b91bf6333866d06d603040e581cd193605ac2f983a30e7a1054626840b080e100437e86c5099649cc53b88f50012493c877831a94ef072c33381d10ce6149c27746fd8cce19b41b580c10396073464d816b0be60e8c39e841503a2103453b809b06f2025c37e891f0d7a496a53bc36b19360eac0e581cd02d629dc678833702360dac64d83ab066e0e8c182905106ea34bc34d8d50a0a3414463051fd804206448fe5051993e313433886670b0e33d498180290a661c62678ccd7195a0dd46784a7786d6072c0e6816b14ee1a8c6974a77a0a20dd453b4c9b8182199c0e581cd0cda17c464d85eca93320dc9bb5497821620caa4ac1cb039a05aa0d0c6670cda14642e185ed0341244e489882ca92707440e5852711b92d8e51e806d047a07440e5852716c5524647f8a7ea91f33dc63f8495291b0084800548b8d7a1beaa44c2cb2485521e2f880c106de0e62381c8b5126a4adc38186d2a90b13bc91d548384d60912a40c68d265551ce0e881cd28e551c60059471281951fe39686730cda1a0c883868d098551f60038005123951ee35d9106a09b1aec208904ca8f31a34398932a8dfb102c20386fca8ef005434b81ef284e0212a3acfdb04892bfe0398afea8cf072c0e6946695df01dc5774ca58d0a1bea64fcc4d193e1a6c6525473812e51c6056891c86f307440e68011104a0de2464c7d3119151a60e581cd28d151be2f38e52a8db2b9c13591cca8d7021483b546980c605aa557c065155d519e2f3946580d605b2a31c4470861518600f8836993b31346588c8117063272a13c287284d10960e881cf08492abe557945f847a3432a2ec1d10396149c5e1545b8e760e4c181545987260eaa557c1d10396149c5575287989a451464f51898cce19b420984150bdd00e601c8102a2ff0e4c0604c4da3124a1c66f8c4d22fd515e2999302a31331348c452c5899e4b123a8c0b50ea201eaa06c1d1039a002c04b477789b61dda9bcc0231809394e0e581cd1ca5186e007861aa50b13b450f436d86da4a06659925f82ee319257ec83110fe402a52cc1cb039a460c0b54a318b5e4282513ca03144e01e452c4a1f83a2072c0e68a1f1462497c5e5807315f9497e05380ab1731490e2d7846d08de133c50f5189a50e2f0a8bfc6a11a4d456634786fa953f19c43398a9e86f307440e6891d06f2025a54fc465153d44de24591aea25b1a6468f4c97992e3392829c68b20a54396333866d00d243942f942538d86094c8eb50f9810a026a85dc4ad21f910a6214852ea09f084c7f449f38d3e350a1b6ccdf1a3e199c0e881cd0ce610342008c8509de0b34159836d13e602a457f4c9b80d605aa64cc49516bd31360e581cf18992b9624c916e946734dc5af8d06943f07440e58a3315ca326403c8a0d015e287a64cc1d1039607344f980af13dd2b960e581cd00ee02a403a8ac49467289403a8a32944b07440e68a2500f227fa088c667039607343368007082a17b40b6408595ca04440428965866e4832088c08515ca4c340e881cb039a3264827847700c60314063816b02da4a1c15384cf06d616bc088901908de326c62088b1222504460e581cd1932413c23b8063022205b42d7816b06d6074406282a7010a47fc0f48cf71a72259445b8d34a09f044420a8c99010a101c2068739209d044664c8ff70e76101c20690cf000e016c088504fa3ba04427fbc6670396073433684770bda394e031816c98a31a7c6284d3f8ad215b46a14d0b988a32146938d17026e15ac4f64d09826e311a5f8c6670ce613a40e881cb081a100416581d71742297c0538bf098ef31dc8ba8c369a0b088c1034c99810a394c5724c9789aa31f2626c33902552a2e2458ff683af2a2c68981d71a3d2a2e26a84dd1a6928ce0e581cd15fe029c56946ef8e72415a23bc667080e19b420084768d4f018c0624477873217cc0604111a0ae0a82042c1d1039a)))) (q (q (ReplayFast.packedGroup 6 0xdac0e581cd092a4aa439c81510182462464f801b04d609cc17c824f20ae312a17cc739193e009c82b8ce8849f1ce49869057199d068e0e881cd010a026c64f801b004e073c67b8c67188e33949868ccd04d6044408581a2832f07440e680d3155e021404d8c9f0036009c0cb8c5f19ae30fc24a863304d63314125c00d217d065e06990cf01a62abc042800320a607440e680d3155e021404d8c9f0036065c61a8c41187a12541358632832f000c0e881cf05f1034e64f80211701027e64f866703a2072c0e6866d049e027c1bd80d3032e05441b781130be60304332809b00be0a2ca38824b018a2254516c01b004230da44ac6670cda05442f98c9f112a23d40c885b710561cf4298941d10de157c299811f237e342424985c91a8d23d664385c91925225664f8b83190e322c24990008ccb327c0e881cb18ea319c2e48b8318aa149c0328c5f004e20dc47d9297224d0dbe1b780d30ca3426c632436f813e0dec069819702a2327c332836f0b5e01b444a873d049e07440e6809b104a51cca388b8311ea1944506c02900363112328c2631fca000418288970602076c125820f0ca230dc8cc820918f9199644a8c9f0cce07440e684070cda1004630839901362924a16837928e20e8c1318cc718820c1400d8fe4832f027c12781cb039a283433280d306f6027c62c8197195d2836069837b013e044c1f98c59032f017ca3994710499044e0e881cd21f23182069c6670cda065c52885f308ee0dec1278c9f03a2072c0698527022632d46618cad092a009c80085c3196e50742998b948227065c5288477049e0dec06981d10396149c333866d0be6327c0e78a0d150a2a340898a8f1a8a17145164a8f8b924002089c6670cda17cc64f81cf004e339c74d914f02262ad2546c1d10396149ca0e853311ba46fa542c24f06f6065c528847701a607440e58527151928b68508b9d021e2ad2506c495151905eea40855c81a7327c0698495196a321c0108cd081a7199c33685f3193e102c203840d0802034c0bd8cb5198631e465c85c3291905ee0e785b7190e324c0bd85c9156916de64f85b71a6229546a245b7993e2e0c9c985c51a7505ee64f8c871912453c089874281a7199c33685f3193e07440e581cf283a14cc5068c2f1a7632d4643819117062dec010901f150a284c2e085b711ca034c20d859702f52836333866d0be650742998c9f0396073c5068a2d18f217245ce8ab50216400252ac5c91705283664f8a0d192529460cb809f0cce19cc206840107e6021453f8c7f05964a12516cc9f141b00848df4197813e093c0e581cd032e19961f9946700d605b42d7848f9a0633e464f8c4d0cce102c203840d0802204c67e8a8f1a0229443329404832f027c0cb8067091e07440e585271a1a33d244ac667080e19b42009486891f065c04f8b6314a1065e04f848f195e199c0cb84ca891f027c1278c9f080e1004247839918fe4c3c060448f993e093c1b785af1706310a1e2cc7b233230da1bdc09f049e33cc1f983c518c6123c1b785af07e60dea247ccb1193e343c33381d1039619b468385f30b92030464e852719b6009c41b882d11f621f4237846d02be133c03c80cb0496123a1e2c09f19e60fcc6588d0f049e199c0e881cb039a19b404d805f078a341c2f985c90182327412580c4878b0dbc2d7837ba92632720d1c6fd13c1066e0e881cb106e42c447d82a708de133c065411183a2072c0e68b55158a01d4506409f956208f412781d10396066c1e28477022228b404f8c871fee018c84c80c5054e092445a837b0346311a1bdc73d193e0034666826b229a00a468941a3a28a327a04fc23d08ee021424a8633034611ac35388fb06f620e404f41a3892a05440e881cb099e068c72980cb0b5e0a9c80b93b4834709ac64f81a318f6092445a9145186e42c4986802718f918ce64f81cb039e091c54a8b55292e22d20d1cc27193e07440e581c1039e099c137863300e6279c0d18a128c67327c0e581c1039a073c5688a7903470f4c31981a302722252353c1d1039a29545eb807316590dee11e847703a2072c353837a945b0f1411e80850336093c64f8021145a0a9c1558a1f099e2d3c24a916e969f3394104820f0e22472c666471184d647349fb46fd839a073c538807515290f161278c9f0dfa1c440cd83c50dfa104c038823d080e19b420684010596323434c8c910e6e2d3c35e93ed24a21fe414d8ca4969f01c411e8407081a0a846458273093e2f2a516cc9f0e23008485846fd854e0f140cd8071047a093c3338407081a100451686fd169e326c1cc806b090a1af44098c8d0542322c139849f17ae1c445ee4b4f847a327c20384010a32519c1cc80c10b5e2d3c621cafd170300a464246fd993e008437e8a1e94ef345ca338cb2945b0f140cc447f826e00fa1e2c19b049e07440e58067078a327c62686670816101c2068401049222d4457889714ee20cc8a288dd188a4c344098d1f19961a641358d2703be501419b8305280e19920cdc24f193e11fc5168c5518ca00a45c0819b21612e0611e847714ff018c8674a77993e00a48584a2d83a2073404d826313bf199c11e8a490cda50b4a388c9f292231149438a7e91eb30f454f8cca88ff327c010824f03a2073423f809b0dfb098c907447f993e008441988b504920ac4637447d83a2) (q (ReplayFast.packedGroup 6 0x21204fc113033205f42068407032601c464f824d0322044414d82a10d22325404f424d82fa064c04f8113176e104c1268739259614cc64f802115be415c65d424d813e044c5db8c9f02fa00842058407081a100465c883712224bcc64f8569196505f604f8113176e327c2058407081a10040be8c7900ce4bac2c78cb30b5e32e40cac569034505f60cc8193013e044c64f81d1039607040e6840d0802073c1268067184e093c4f2829d04ee0b140bb8a0114f62b545978b01027604dc0ca849b093a0b4c0be429d8ce219b42aa4277993e31343388667039607340e7817714f62b54086810f16222cf419b8582849f1b0433386730bca1baa126c09f0226163c51b8113193e027c36084870b1e313433886670b0209342b585691a4e347c5568733280a0cdc97e424d8226027c36084870b5e064c64f819903a2072c0d18cf5190a148c850890b003623747ed80c5188a4c3415394831995068e01490a08333044c333867309962abc27741938ca2044c04f86c100c212140c9840d00c20de40e881cd0136101c14e85cb013d064e5578198822707440e681130326068c62c809b010a017ca39940d0499068e04f824f0326027c338840b03a20734203866d081a1004042809b18ce068c6358555114609dc63682a5106e2b0463242a58d7607440e6809b193e008462a94691ca61eec6524277993e072c0e7849323c62acc0858b9a8347327c0e881cd0136027c33881cb0cda4aac91580630a66157462a83c5004247cc63641938226027c3d28c9f0ce207043368193092a127c24d849d185e32d4699824f010a068c08883c5106e157469b891124561514698851f279618c42b185cc849f072c0e6806925560a920c9c113013e327c0e881cb03262abc04281970222042c41b882d16be23ec7ed824f195e32d465f846b078a133c65d836f0195093e0e581cd00c6448a088c24f0221065e0e681cf04ee29e20c9cc9f013e044c0c9802116be20dc41688fb1fb6065c04285430c660f1467f86ef146518ce0428c9f004220b47ed8001109218cc67b8d3304e609148ed80a7022118ce0428c9f004220dc47d863319f61bbe235846d099e16bc50f80c1054e0dac8584633993e008441b88e50ee2478c572853309aa48ac68b4543810a32bc65a8cbf08d60f142678cbb143e0dbe139913c832f327c04f81130326008441b88fb032e45fc8c08cb4832f072c0e6836e8327072c0e68c790326065c1b7c069072e05aa0cbcc87193e021463f8197004e006c63e8c37261a09dc63d810b04d6044213bc1d1039e2a5403989e6832f20dc5af88fb191e11b41e285af19160304139836b0c65064e64f81cb039a073c5688a79021600045af8849191e020413183cf078a31fc1398c8a8227027c0e68197022620b443e8193155e150c24a836f04ee05dc5af899912ba323a13bc49504ed150e64f8c8702ee0dee0c8815b28aa47f21b7c001109220dc472827718f6321c7f1842102ee322c3b0808105f3098c1e24277993e072c0e6819102ee2b42127c1d1039607341278ad100e6284a127c1d10396073403c807713dd064e0cb8113013e021412783c5010a07340c982771a6605dc24f827315d509de41b88fb189a07440e581cd092a4ed423585af0b8a4a2426780c104d609cc1b58ccf1a7a42c42fe8695062a0ddc153855f03e60c7450f80cb001a31da0c9c085193e0004424883711f6072c0e081cd039e30ac67b8cfb092a05dc56f8aeb15a201f453c85410a8611ac16b8277032a064c27c92a0849f021408981970ce219b42ae824f0ce219b42ae81d1039a34dc51981770a8a2bbc500424f906e23ec24a93b50b5e1714a0e8b5f1a81044e0cb8c9f013e102c0e881cd080e1034200824f05f20214089809b18ce0dec62e86ef06de3152377c82d1fb6319c123826d18da066c2e28c690ccb105437743c58d1a418a1bdc82d1fb60924153883711f607440e6809b013e19c40e5866d06f631540cd80cb0b5e17142678c6925ee5074636869120c615721bdcc9f06df304c63742f9849e065c64f809f03a2073455782f9104a319c62a8837170623ec47285c518d2105439c905706dd0be604f8aaf049e327c1bd82f918a90dee04f8aaf0d86093c0e881cd0136017c145947304c600141bd8c8718f6322c249914719410dee64f809f05f32e0c2d7917e849f065c04f81d1039a0dac0008897049e044c55782f906f6315463e809b00be2094131940d07890dee0608001112e20dc47288fb0cce19b40a885ef0e7207440e6866506f6026c02f828b04c6503442992111471214e6258ccf233233a21bdcc9f032203042d7837a8ccb327c0c880c10b5e07440e6882506f7319c62f885318dd0dbe9088c6c85f3044c557836b018216bc0e881cd05f220949868c6718aa30d49f28c6e85f3044c1b58aaf0cce19b40a880c10bde31340e881cd07460eac182831d066e0be404d805f04c632a41538fe517210be664f882b10de31546398a9318c9093e0cb836b018220dc47d809f0cce19b40a885ef231216bc0e881cd047a021404d8c6708da124c3778c6c832f054404f8c9f0cce07440e6866d0052034c55780850136068c0cb836b018217bc632873902a20dac0609189155e327c00d80270816072c0e68407081a100424a92a9049e3364620930d198e09d482b8cfa849f) (ReplayFast.packedGroup 6 0x95604984112079068639c852882fb32cc940817d190902b604f8671189a199c2c3866d260617ba04fc1a104aa024c2058407084e027c0568473063502b633b873722fa153c29787c30f6e02b41d5409f8cce068412a82570ce6109c27386c3236a027a239c2550126109c0d0866704ae19cc27386c3010a0054829809f947a027a213c09306db1cdc8c3409f83a2072c2068401058e032c04f8c7c84af199c33985e50d82507412b848125d613ba12bc093084e325212ac2430342313433886670cda09541b685ef01820dac1c98257145d0db60d080930e6e0db212ac0930e6e068412a836d8d82461a12ac1a10cce19b42f780c107260dac64f8c4d0ce2199c12a8cf71a6a13fc12b8ce484ab199c33984e701820e4c62686710cce07440e5840d0802095406582c704af160439b8093280a1efc8c34255993e03041b585c51706103420082cb18fe323427f875318f9068639b80930822327c33384070ce610041bd836d19360dac1cc890f073a095412b8a8909da06842db8c89190e1de464241a1998632dc65a81a118f10db61bd840708020db406083990182024ca0e854f08e610442fe87370ce61034487932b04a2095c394852705ea1e044b38093081610347ee45278e6e024c208840b080e0bfc87d831a88e7024c208840b080e0cdc8da890f06360954682436d86f61cdc33384070cda10042f9836d066e0e7449d436d86f6199c33685f30e6e0e741b68667012619b42f981cd03a243d423985270d464a02293c401080e0e641d18305193e009c4188869177e123e9c88c9e88e710042038399193e07340e78c5f187e4c44678813714e90db6049837b0cce19b42f981cd03a243d400792d111ba3a841b6883110fe1a8c04981cd03a2199c33685f321ea16bc6568c5f262233c40af4471895a1af437944258b8611b21bdc68901250de62368d1282f7283464f40ad8f021d8a04fcc9f0816072c203840d080233946568cd919d6136c0c882b116c9024e049837b00d6519c04f8ab1015a122c0e581cd07e6448c64d816d06d611c42128071096a51c448e837908e618c48d7817b149a11344ef8c4b04da30f2212c093084a104c04f8c1116ee1cdc1bd83f303960734049806b156205b4a33840d0802027c2388b710596199c62686710b06327c24793331a161a6c508448f86f60fcc0e581cd012601ac8918ab102da16bca338c9b06d6123c04f847116e2122c46e882d237e3f6c3b08a591e491096049809f0ce619b436086bd0d8a11d452484cc86f7024c209809f156202b42458c9f189a19c433386730cda0dec266807100c251c448e837902f600a454f91bf0a6614f42a28c49084a313a0bdcab10126104c04f848b193e31343388667188a332c00d817b237e14cc29e8d17084b1cbc9ee852d08ea43bc2c3437b993e1094049809f156202b425a837b0a4e1a442a181ef03da00341828c4524be040609b91ab10d204022a1c52706f61b8c1118c388a4f0dec665842506f61b8c5588093013e12d435e848b03a2073c6938543041e149c46e8cdf235e084c37745278126027c25a86bd1a4e150c1078825116a31942938cf504d62bdc2e58d2e904b2ac404f848b193e07440e788e3228a1074377cab91889150e632809f09162fa42938cf527ee09ac44e884f24be0202293c093013e2ac40568c4d0cce07440e5867300da49cc293836b177a13bca00437b993e07440e78029106e23941bd86e30a86111c02c822d1785150e5589257013d0dee04986bd08260dec877854315610dee3388c9f00522ac404f848b189a199c8df85330dc6161c1bd844d189e2d749818c488dc7024c319c6bd0d0a104c487454386f6113462844259562027c64f8cb30052122c0e881cf084a2a9c11686e300b110965588cb315460dee64f8029156244dc04f417b9562027c2458c9f026e2a7c4fa8d2481272ac404984250cda19cc04f84c50916327c2a28b5f0842006c31888df188e4a7c2394093812619b4339809f098a07340e88ab1015a41dc212807102f6311c54f8d1282f7024c1bd85af013e122c23680930cda19cc04f84c500ba05ec0e581cd02d60dac21288fb107222c464f81d10396444c4168c4125fe18c20bdc3f30127027c55880ad0cda19cc262947d098618cc82b86330cda19cc04f84c50126130c55880ad28fa19c433385f30a8605eca0e45438cda024c3198673013e131455880ad28fa130ca4085428daf170c5cb4543884a027c2458543193d18ce04f84250916327c398873d0a8734dc65f8c4f1a82006c3a140938cda19cc04f84c528a619cc336809f0986131404986bb156202b4a3e854328fe19b4339809f098a10945588071189e2a7c69245438cda19cc04f84c501261094558848b28e6016c318882d116218cc29986d71a6e32fc2a187430b5e14bc6a046d78ce619b404f84c30d762ac405684c528fa51fa319c425156219b4339809f098a51cc02d897f0c6328b464f454388da34da212c6730cda027c262800b156251c402f805d28a602b4a3e84c301261aec212437b813e19c433381cb0ce619b436b84c486df072c0e69464854b0dac18283a2853b072c0e6816c813f027c5584277832e0664127c075049b01e44f0419983a207340e7819714e201dc4ee419382ee05f664f8021106221fc1bd411383a2073404d809700be))) (q (ReplayFast.packedGroup 6 0x2bc63d896728ee0c14107803f186e4c3464286a3192d00fe04f80c100c6034c4158847106221a43288c9f026e123c039803e815f189c64f81d1039607040e684d109aa0abc05780ab08fa27bc09c813b0bfe30b446b40c1813e03041b59494818305ec03a810b193e0304014883711f6122c08d85af08da327c0148cf7216233dc333867309ce2dc469a82b1190d042e04f81cb039a042c1b5816a821705ec0498075095a027ca338c9f018200a441b8911106622d432881cb039a05b42d78b451a7a2c7467c40c1813e072c0e6810b0b5e05b203ac17b00e902b641b88fb16a501d604980c1021e315403a824f118230da03acc8501a6327c62686710cce32242c08569106e23ec03a82570b5e02b203ac1cd010a321c12a819708da01dc03a8af0821f0304069809f02a2327c62686710cce07440e686730222319461281a1033a043c63485810ad2066441b808509d2319c47489ed09aa4ea42228be11672297c28085970c11043e6328c61184a034c04f8c9f0cce07440e581cd0ce6073ca3384e918ce13540c98833106e16bc45a88fb02de11ac1b590b1048e029c4f489ff021e04ec1d484fb125906860888c6518c2309406080d3013e054464f866703a2072c0e081cd0ce6073c0d09467010a13a463384d517322d5c0c98a1515a620b416b83a90bf640dc0c080b7150e2234157813907f106860888c650182327c62686710cce072c3398c690b0215a40cc84e918ce13545d0419998ca327c2b480c101a628c412b41118182034c04f8093189a19c433384070ce610340cc806b28ce095c2c085af02225214150410f993e043c08cc83711d21112088c093193e04440cb80d10346043c46081188333199c339808509d2075c0d04197993e04440cb810f03a20734513419783a2073c0cb824d0331095e1b7809e84ab072c0e6809f0b5e05bc64385c3072a324a127c09f193e07440e79467010a04dc13b41a3832e01dc37e41a1839a1a9c512807700ea2bb2060c0c1013e018c5db811b0b5e10043338813193e042c04f8063189a199ca37867103a2072c2c0840d0802031416394051a7e068c4fd411b853a027a085c11b013e024c0e881cb039a20dc41689111fb6093c1f98cf5021643d40358c6502d60dac29082470a6609ac1398ccb1a3612b44c0410b8216046c6898c9f049e15942b1883711f60684616809f02a207440e681cf06f20214237848b013613cc63281990c1201d44f0424f8236042c4188869106e23ec0d0855f013e05440e881cd039e345c53b8d1308da122c1f99303010a14cc04d8103049e31920d0c09f07e6027c04981d1039a068487a801328d50686085811b19ea327c087809f02a2024c203840d18ca068453b8837105a24447ed825505420a6c25685351301095604f94670126072c08884ad1a3609cc1238b5906d617ac64d41a1993e042c087811b010a344c088883709161d020c9cfff0325066e34b929c832711bc633410b8236027c0a8810b214229da0bdc3f3013d04668508c488217327c0608d13190a008441b88fb03ae11ba060ca7f013d02b68508c88813f327c62686710cce19b40e7809f0b0e02b40bd85f301820dac2fe81191a4e32cc6978ebd1a2e15ac83590a102162af208cc09f0232199c33680ad02f617cc04f8671189a161c2fe8c9f1a7e064c0bd86670cda02b42f9809f0ce231342c380c10bfa0dac2db88f528ba11da0c9c0ad0cce19b40bd85f30182027c3388c4d0b0e327c0e581cd039e2af45d58b41021a2ff417a80f917f105ee056809f0126327c0e881cd080e100487a817b1aaa33046938c73005220b443e8193073234040608375211d064e04f8093039a074487a817b1982349c0c9806728bd05ee34f912c823705ec04941138d1e12b491d8003085d02b604f811b013e02b4693869b1a9502b634f809f0ce231343338587015a044c557933500ce024c64f8cf51a2e15ac0cd817b8c3605ea0cdcd17012607340e890f518ca20cc85088b50b5e0304303836b163a346a0bec00f25a1044e0568093039a074487a81130d3e05f2089c093039a074405690f5013e064a056c09f012602b400981130916066c40e8c9f013e2dec47d81a11a72349c121c4d508d5068664f802104862dec47d8667013e19c462685870d3e344c3a1846d1a2e16bc2fe419b8126004c02d8aaf010a2472056c09f0236027c0d080ad155e1a7c0c9cc7303263242056c0930336327c0d08029106221a404f80ad0a9e14cc042869f18e6354c0498ae120063354182916a8343102c338809f015a024c0cd854f0f4631342998c9f0396073420081cf1a4e31940be92811a4a2abc0428cf5034209541a18cdf063e29ca12ad0cf0006024c30d905302f62b8466541a1813e19c462686670b0e024c64f840b03a2072c0e68401039e2bc453e8a0300ee09ac5898b3119960d0c21184fc833702b4299809f0ce231343338587193e072c33681cf0bde066c6938d171966344c2b5851d0b8a2af40858baa8337027c64f8d3f005220c4803851f13e502b639d837b013e19c462686670b0e02b40d080c106d6327c0e881cd04aa066c6938d171966344c632856b0b8a453c53180751681066e64f809f0052095c34f8cc11a86340469c85c50335095e04f8c9f1a7e095c63c8c890ef2321a12bc09f0ce23134333858717e1) (q (ReplayFast.packedGroup 6 0x23c004460184ea12648af45918902121403585f0817b104c05e84e889470f84087403d8c02164449088fd094500de01b803d149500de01d803715552ab61dc9372814b00cc16980a501b92a9e00a829095471cf419a8a7d05fd2a7e331866f0b012a560bd842e95271b0424044a5894a0442211c6c124de4e5c808850708452a36396868d20e12a26001863b0c7e0332543c7990cee1ffc35b82ef04752a1639686bb264929fea038a7d8f760eaa250c06b0bb6198c32f84a109061af42664a7b8bb6198c32f88a30bfa1af4320931694f3153c9ee4a77815e019c12a84e3247529d63c5878907ba3f023ddc3af10ee50e43dd4a7380ce0a32538c54b022120d629f83091069298e29f8b9294bf025c9fd80988f774eec087461b8e5e1eec30d4a59866e4292528d4370f89293683d87ff0a1e0952524c4e309090666009819888531a4c2a7872f085610a483d4a3d889a007c222846f0abe16bc20f85330a5528e69e08040946f40442578061146719dc2424a318dba13c41d9818c945f177c3384a2d8e6e04bc96c878a944f4d141504a2585860cea50fc4b52915285620990b894273ff40958575029d2846087824f141b08c40f74a03868608740874a0189ba2f924ffc30d0339020e116808293f718fc4fd85f102b2019c061860f090927ee31f922c93eb00ac57e49df8e76277a28dc4450a3611ba4f9c6bf258d0de61d7837893df18ec28281108b5316a43d149ed8f321cac6e786170ec90abe34582af0d051786030828c83970f5c0f981f106b2072a211c6c104aa108c2f0848681070824208845f001e230402a8511001202e4041885293d30aec10345a7a88a169c42f943493cf12fc46049e587f6101416249e1893e09cc36a49df87260f2618083c90605259e00a869712ce07bc182820f11d63064299946293bb179c25784a5095601ac2a381111332191432493d2933305cc0b683b326b5265624f934292d703fc91e863b096a004c85d868f03b242dc2d190810221250626d849508d50f261ab83c924e64dd40ce42f785ea0bdc8eb493d80ae47c4218493b80d21afc143942704be09740f9935705c2199a49cc067090924b691681328cab031432a80cc923b145c28886f8920701b414646e982da1ba40b848f58d0a381a46ec5af2391023e034922b0bd20f3c1cb808f02e1236624f827512d50ba633c85e705d214c227bc70109ed0ba633c86770bce01ac1e8852e81e30ba4078475d8cf219dc17a875c917b14b42e8817a914717f41e8941c912b05a4824941291270c0c17d867d0236097a371c301279a067227ac73b00d242941c2855a823b0474418434787d21b8a191c2ef06b2043a0fbc34703ee0c8a270c4f509c113de27b8902911b0e2c3e783e3060521e61fd84050595214e17180f2904b136c0bc481d8fee0efc9b848178a962074219852f000619f440b481d8a9619e42974817890e27da3b0c481090619dc00184328ea71674088474da1ba43cc2934741800e34aa01fc03f06ed1bf61b3810e8ddf4ffc922829e8dd30f6c0df46e38c9606ea36ed09f21310da62d683690f45138631684e08d4f071c2cc88408a4f140c29346a58d4a19d47a182751bb11a9676f8dc904e63b5233ac26d04d637aa339c505171d19c639a85770a6119b671093951de1199e1d783d9021d197619a82928cb748ec3478607027242ea32cc547022119562858e228ca310141fd82cd04b118c628381108c4f069c095461b8a4a1da22f7c6450afd16de72c8e610ace396a2c1c4bf0865159613591f68ac7434c0ef45538a0a02620dcc1b90379150e45a888102bd14d61358dd28a531bcc175829a8a4f0b7406e451d87be0672039c12d0266169c0394169a82615ec06981690bf913fe31f86450bf913b6361881289a30e4418144b384fe0adc12c4229844a08a4087448f8e6a0cdc181447d88ae10ba23bc52d127a14c2239c72f0a9e10320ccc689085e12e40cc440d881a14b2213c30305fe21dc207c3af021d00fe01f86a4852700fc149440d807e4452205c03f1845101e01f8994880300fc9a343f9807e50c21f9c03f27ad0f4601f93b8875300fc43c4385807e22f21bdc03f1d0d0de601f889286df00fca21431f807e4b8a16bc03f28910abe01f92d6853b00fc4a04291807e30c2147c03f25d90a3601f874c84ef00fc2594257807e0a4212ac03f0aa505fe01f817e849f00fc146424d807e1b720ebc03f051d074601f93ce839f00fc9ce41cd807e4c8a0e5c03f2635070601f865c834700fc32d41a1807e19520cec03f19c5066601f918c832f00fc8dc4193807e0e120bdc03f21fd04ee01f8938827300fc83e411b807e2362088c03f0ce9043e01f840e8217170c32c40d386724fd2060c81707a2437a05ac01528421a2c1d286e90d6902be0338652813f018c0d792288127002c8434085834e3ff403ac12d00e70d6c0a7403f813e024c0e681d1007e43d402e8013012a0fcc042403f813e03040358063007e321c0348cf70ce6034c3288c9f0cce07342068401105a13a481b82cb1a6a075c1588b8715fe02d201fc03f013e0304034806318fe034c41b88fb00ea122c23584db19f900fe04f80c100c6034c41b88fb106622d4049866d00ea19cc03584c90d1e01a404286510916072c0e6846d08d616bc0b7836b048e0924137826b04ce) (ReplayFast.packedGroup 6 0xa45d84c5185d231545794241967609ac33c8001105a2c5c44b8fdb060a4fdc1078209054e09041b58300989f2cec61f8c51176a313c030806b18962bd462c8b43188e0b54599831d0322047609b811c98b309ac9744c4f989e2ec262ac6772675313e61f8c4311ca23a453486790cee313a628cc3f188623944748a690cf219dc0338bb1189f113420e841f091614cc24284cf088a157c296853d15e5310e5d88c431762311c5048b32989b1a1c3428daa98971a143438e0498932ccc623c33505a9311629b8c438d462d0a620c6a3176130fe00f8bb0987b14f42e29308987719e433b806912622bc261cc82d106e22c461bc8e5242130d613a938c986315ac9594b9997320bfa43ac35f0ccd0136026812a81e70f9405d81bf036e198c31f887501e530be04691de985b0d840a74c2b86b20d7ca034b9386b22e4a5f8c86d02ee4b6c41b4a8b87fe2fc204ac095012e098c5454c278aca44449fb4baf8d162eba213c4db0562406216ad4390cf20b542134b1f893205dc58f4c25a1864bc4192810e98471cec18187cd06020eec1ab810e983f4fac24384b102213076272811097fb2fe40a44bf185da2c1a5f4cbf1004e2fa25f8cbf11c2a00746b04bf1804600845f84bbd977a498a5fcc36527112fc600c8d6897d3008400d8d628c3f0f0430f4be1895e2eda5eece6d24423dc25ebc69d1ef128865108b72979712643a14bc38b8a2dca5dfc53f061209b484a8ad3113a22644358fdb020e055c1234811840a20425dec89d201245425d5c3db01892e862459044973b1adc92686b091872e744618e1a973b3cf415582b11e052e6e2e8811081b31e6465e878b07c603625ccc7bb0605184e18c82350462043a0b3c61302cd2e4e170820504752e4616f82e312892e3e18081cb28a12e063cc86870fae1adc2898464927b003c49e460d8c1a078206fc34901bd2ca63438d6e8b63006c2d8442380c2108a501c3591405169e39e85a6813f198c04f43a5874a45aa569c53f15a5223639d888c86f70f641bd436f8d2e0dba560c68b165128e634b8a388a03104c56040bd8c9202f2052c501014927b634389ec92771a4449d44b380be12ca339c60f0ce511c6347847096ef004c9cb4b71801a3efa5b2c37d28112d8e0068c3a96b31a1c6e747cb8e6e1f2a4f7c60f13dd22163088884953f1e6439586870ec60eec6e747f18f16190c3c4431986321fc45294a3987aa12fc14b80fd08aa1ab482e83a58336005485b83a510421ab437c48cd821e093c118819a8fbf0cd409745b1826e28e2183c26d113a22d40ed81df048e09141a582d1060e0f1c46643a1892609b44b187710b62237c4728fdb124a227c12382450daa076c0ef83c705a20e843ef834b242929362178a4d0ffe1e6433192392895252634d8ebe8c8b1e3c3c48949153e19142cf811096af1a6c74f4b558932170c80044c38a221324261808920f52d3e1f283df02552d063518f38967b48fc3584b39889a1d32597c49f227d230e4618e32965b167428a8110951b167c2d0878902561612461c2ad1c4d202e39081108fcf0bac35a477d8d3e36e2379c405058d16de3518dea8b5b16dc2d68f150ad23c9a2d6c56b0ada3c32260ce9f0d363a62207c19723650e363218c1c83c3078483a43798f9a18f43e3429b87b20672140c6690cde13120f0c72d0fca2a34346876306c62cbc1db81e105d6043c1c5872d0fca479435d91d70605078639687e5151a1a343b18363165e001c140841108261aec379829b03c2075c07e86b50a1a131430787e707ba2a12140c3b70d760a04087838d0f8e230c654429b8fca1aec34686f30e5a1d8c3cf91e50822104c5978a8d06c62ce459686b508c20a6c12b84c50cbe183c60f429b8e5a1a343f287630d761bcc20a8a8d06c62cbc3cf8b39165a1ad4230877d000a0edc1ff829b0982023414e8051081e202c3e383790b592cb659787e50d761a34379872d0ec61e7c20a8005151a0d8c35782e720b6130425d808d053a1df4029840f165a16b259cc6bb0de62ce435a811b05ce416c11d829d10ee202c3e34b398822143423248c387ce06720fbc8c3079a07da3bec59f16722a143be91189673183c31c8110966318ec2734b2f878a1aec34687e50dea143c3968763165e47943cf8c1f0c1e0442597c6bb0d1a1f9437a872d0ec62a341b18723081e18f43e3838b15d9103e54293e91016103a2d6c5ad079604cc31f8110965b1aec3f2872d165a18f417a87c6965b0bd49f44b13a3ca42d43ff4b118e7a23ec41c88f1112e09b48a54b018672034c2bd80db15fd29f68da833714f92bfe39e878e8be718e42c386690be51d5ea2c83850ead2bc6034839109b21b8c12f451b906e23a447d851b0f812bbe2e293e495db0c3c189810e95d717a49158975072a42943af87c907c64334a1b4ae58d82179424047b5895a1a3c85d85a308650c863da832095ab171c834939e8a872bdc1ba8542906b20d49538ad3a5764252568c8c10a72117c1258fb7046e023402c8ac586c247c2560c0612191070634890730382494a55ece5915731a6c72f4ab5892a4dea559c30f06524bc2558c73707220f22557c05b01c22c1a50cca19215a498a555c2e107be497205ac23708be02d2525c73b07260c024bdc7e521d52486063897b019123f600184738d2611ca047c41500d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205e32f86610aad1d862e888170ec1316e2a584b102221204298407580ea04ca5ddcbbb02e1196630a86589277005449d4c558bfa4c0c2ef865898a3003c8ff4c4fa81606ea626c73d0791312e2a384b098930edc1504c4582ee150a621c1371b353106007904a987f12bc0358998986f19f42974a718b3629c2613cfa51f321f4c7d04a15802628525fad025021d2f4e007845901d2014a5dbce83026e36825dac40505ce4a32572c54b22c518c622c8110894b12942a58ae50c6210ba211c6930026108a252c4ab0949120631c8641090129260338a48976312dc22c800f21f92e6e143916a96cf153c0f04b438e7204440cb85790a612cfe1dd82f6967723ec61b4b3387ee1912595c37527252c3624f8b0c9353127c4d4841c8963176c5cd44a78962129c0884b238032159258dc111099a18e42404b1996321072586d261256d2bd62058114941b28340874af384260772563d241115d087610e821f021d29de7f38c2694d309ac44f911a941f0cd40e74a0580ce12b43da86070866420453b855692fb1cc418a813f06ee0c045ac87a12845246e73d853b1ce922f621090b311be0c147ed9167074500ee45a88af109e238c44b807f083a00ec0ed482f83be42cc44e85331fea4604a0e4811964625f2305c1c50c164d821b4c7a306d2167c09747e1a0f6513421746fd85ce1bf23bec00d03dd1d7633b873b0eba0eaa3bdc6770e760e2c1d583a307c61d763ae91d08cf319e433b877d09ce1dec45e852e8efb19e499c477b8ef6168c08842c185720b040ce866725c1164627f8b6687970f2c351935c87970f2c6eb4125824a03121e5c6991ba901260249332817309b44174049988e0b5419b85b70d92101c024867906020dac197832501e60a9c05c83cb0b223734136914d005237c22c8c5b7049222bc44b86991b9630d484a8ac687971df46e140f3856e0df408740b99bb61a646ee40498d0e19ec05c8009001e16dc364840705aa0c9418d83bb0772101433b832f033a0bd412f8305066e311c33c887923ae012407984470fc103ce10285b70d9203cc02c885f079619bc40840f38cf6002400785b70d9219dc9be80e901e620440b58791239e19a433084cd0b22246c5028a0f0ef928166f28df11c02371c5028df8941f283c5868de8941f15ac382869f1bbd1c1629d870521b5246e5078e0e80930b541028337064a311c33c94450092016407488112316473c429c5a52605012633d8009001e0b5419b8c470cf2118c024885b0b0e13fc401c641018d02e616a8205064a311c05c82e28fc31f844018db71b72370c5348dbc9007214c6f28df110063802429c69f0d3237b23f0ce090d3637ba05cc00310be258433780b910a5101e16a8325188e19e448d9097044200343f08af30622101c4b04af3a2f2422c1804acb804224a250bc5050989283e34c8e08925314ec47ac56b233d16de2db8a1716362fd434282411252311c6df8a0f1ab6222c19b869f11e924a6342892894d314ec9614a17942e29a447a4aad8abe515a534c6850d3e37aa50bca7d0b6d27ce1be806513e6043a4b9c06d1145255e33c86770b621f122dbcacb0d0a16da494c6891bc1246e33d90c48fc3425c11082e28f2b2bb461242e38006015c02880b905c644123aac023005636ca3a2c73501b214c22f5c73b06064e643e445b1a87a0eec861453780060e544ba8bb70bd62ab40b84225844a27a228dd41d07463ddc0b843f180d60a321d3c37517050d3e265848d274a246c4948973074e1e541f8834f0fc21d2a1d3c7490e8a0e9c3f044cb9032206c3a242418cf616c46258537167e017c12090c71899090653484cb176a2ec40128241165620dc47288fb11d213542268a3d0a362bca29bc2411656132c5da8bb1004a13545348537106e1d5457987c18a3610643e0475584822cac2658bb5176213540128a69204616bc41b88e511f623a46208b430b62312c33c8531147a157c626929b15ea1d54153820d063a3b8c6244755905640548e290b08ea30dac4ab81dc8b6309045958a69092a2ec429bc2411656132c9d48bb489972cec6208b430a6e2cfc3aa889d116a16c42658c4a8b6316c43a88c4d14d222b45d845b18ea231345d8801f14d211346208b430a6e2cfc59d8679188e2ccc2d88001229a21140ea8c188b63006c2458fe517b60404131841902ea16c44fac0cf01351d563a88c4d18822d0c8a28c488ea331045a18537167e09045958b3b14d219ec9df8c4b092a2ec43a888e31fea20cc20e843708d51d4644e88b509974fdc8889482848329a41208b3f0996310c3aa44cb9762090459f84cb005600945a185371769132e1208b3f099631145da44cb8d462bd42658241167e01b433d86770012002c6258831000205dc43f88490ea2133c81a84850b5e122c0ae80a900f91d462658241167e01b433d8b431056405400088490012002c62581770cee1d444fa8855189127d615380a717a60982265cc4311ca29a462684cb15e6285c5d844cb84822cfc61f8c4311ca23a45348bb10cf21134456841f091614cc26592c50a591d560368c508483310c59d8a690cf219dc1208b430eaa312c6278bb500ce2ec40158b17060a0c041b58c5515e60ba44518af50b5e27d2627d37f16751d566278c4d00c21d52120cc4f189a09046258c5980162852120c2411892) (ReplayFast.packedGroup 6 0x281a294c1db0a52008c3aa8e351c6e125461e452983b6000442488db14a214a46f48f831fc6300424a8f8f1f2632248df45298b5e171429e8de708422b845d6848b1f123e149f486bb0d1a0f143f28381072614a2528ca5100461d5471a8e37092a2e5a528c83711f629445bb8e35276a36ca5bbc833116a0aac0dc94831bd129464189007000221249e5873b02a237a47c18f4118023f8c1c98f930c1a3e3a4f5c68908b62dda4abc6a31819024684c80910db9076e29b81db195d14de0358536920713d479c48ed89ea39923bdc26b170d14de20985370011076e35181db16fd1b9e24586e68e671a3c34985e50ef650dc4ab45cb8e761b042f28d0714f2172a321c64323a9195e1828cc083b71a8c0ed45cb8b62223452845bb8d3a1a847bf45b385562ffa265c01d1ac9076e4ef81da83f31a747b641db9206104c360914726ce1ccc82b81f9230e132c9df85cb00c2054434e81db11da4ddc9048836899716ec26585b28b773e6c7a3826d0b7504e600984af24de195c3448139085d132e0309377099620da476cf3904da3daa2e5cf9b1e8e366413689ea8b673ce47b5826d0b65132e00e8d0a83f3277c34e84130d82451c481815109961ccc8c390570d4a076c35289eb0b7616cc0fc8755229a37622ddcf4714de38f2265c69d120605442e586a50996076e20986c1228e14648c78c6300ce3e849bb889f106e07f40ed44cb88261b048a3918f1a1a132c2d9cf3914de38c2265c9eb03ea0f2c0fcc53b03f22444472895521b61484210927f099616ec2d9849b093e163468c88ec83f3227c41c883703b6008c0fc8e29256e38e2689c01d1b15343e3f2831a9a1b1a847d342f99b363e9c17c89ea9a17008c62c8d649a13008c8df4d078bca17f4a0e859b0d82228c00184ad09021292481c69d1205327e1358c9f03bd341644a8f4892073e4436087390cca461c9658533120617843528f991eda37b47a2849f1179340e19382fe9a0309ac12381df19ff0dac18292f899fb09ac24a88bc99f7004c2064cf9801e11ca67bc19d04c133d6135914c99e7136c66d4227908644bc115822700ca0afc197810f039a0df433e8259076e0c02678c5c316e533ae10788ee99d315b46774ce786122f6a672c33522f5338e13581de99bf009466dc5c32045336647d93b4998b33246428cc4870b0aec8d242538d761cec1c9945b20c24be41c2832504a5335e2e1882499ab170c668c56b00364282667c33712320eac65e83870f3a043c079822711dd332e19b945a98e71cec19a8c732255094e12982090236096a129c2b704a61fb40874cc999963322666c6991d6d332e34c869f1d6d332675d869b1d8d23e647c846e9167091c45988ca998f0e14a2d4cc5995e1302661d40f063530de29c8c371181330600e904e997f401c8d5405788be015a65ec73714ea0c0a309c73702a6034c19c83af0c2532e639b8cb8921b24348494cbb889a306265cc0d3067229d265bc4150e6a415265ac30502a5204629d881099671a1439987990fca18343b2838b191d32c6013802b1c9d2c062bd8b00995f1a8c656c69d1d6d314e629945a98bf009462f4ca987fe41ba650c4110d1e4caa64fd00f130d32764b4894e9937124c1214c9780be431a649c26304b52c4613684931621314e39d8385000e314a1c2c393070a0c02588cb11117a11b4648c5330b5e5072647c6bb03c20c3c57687590e4625ec966825720b5323624a91be99171c9c3584c898a660782643c12b26d204ba515d20303ae505a0aaca2b02aa054c069822710e91e568308794990b1cdc19b8b9899032bb478f4c7f86d6034a02bc00f00ae051c3f0432188221cac3cc90ef150e512c1fe835906be1fc43c48a530642204a309d18709da1e6430944ed8fe213b24f9c17f070e27ca63ec135025d184e3ce831a86330c64309810f0e461f5a562cfb70a722b1411b88c108be02d456891010cb2144402c437b8446480c18a803f282e0e8c008837b23951ef620a874521de1ef465e4b01960217f263dc44d083d25264a48eb098f31e6463bc73d082a1a0c3dfc2a3075613b63c483dd0f7e13b4a274c7590e648d20e5d40703960e8a318c4132425174e2e98f2c88bb11743184229a03a0894114800f0012043c103836105c531ce3dd82fe98e30e44069437186e2014a637d079021d13862c684e08c7b18f43c747538c721d4a636cd5b1b1a12546cf4c6b9e1e31a634d8f2a829b19bc0a6490584d6483a316d3b102e515be34d8d7e89c318b421a84e1120a15ba633cebb1f56171c7ca4c659d4e1a6c75241b9a7b620c2096c1b902590f4639a852f07a2440a631cf391ede3b6c7568f6b177e3da262fc4d50231312e14392e0986f122c299846d0feb410c849414ba866052a14cc7f50532152ca0e48c7918e27fa54ac6bd22b128ce61b92768de70f6437983988a134f4493b4351876a0d42089c5090a26044a33cc6930a9e45f40bd842a8b7f004c04e44718d1e1af4238860718be1bda1d4c68f18390ba6030854b05d20ea46258a5f0a2a142c519842e8753151c2a585fd075216fc0bd8677085d0ba62f382e90bfa2a542df442d885a10cc283867898c3115c2154c1d8d7a4f0a271c4e31839317e1df81308567317c15982b11ddd317e70f82ad1c5506ce2bc81b300e5168e2d1859d2605317600980610cb5)) (q (ReplayFast.packedGroup 6 0x2b8e32f8ae2940b1a3c50242998b620a62463c8c7074503ce15e80f2880f1a442034c3f8bce30fa60fc6bd183d30968308c248d4f206c3534a958d7e312a284c5e70a111d862568a94895712ac3b04c89882a00222dbc6c90b6d25ce362897292f71aec4bd4bd38d16485a43ac2e110e902f628580bc8303074c0c048358a7e20d20e1c1c321ad28b619c8a2c97970c6c1db865095e3134457883df09b120962e4882495e745840b546e98baa1ba4a0e4ae38c220fe4a0e46e98c321ba2527c5d51e591c36386928a930b0dd452a49038e762f2a476cbd3022122260318c408faf0c144ba8cc485f32c3c98587d683030be427a82f91a16060236ec26b092a42ca32bc6dd0c3228c2294c6a321d906060c086a30a520be40318c4112ea0c14660935e8bf7009c6b845978d46479a229c48b191d06060c0845305f21a8c32b8d928303114c0c086a305f2195c6c541818d46114c2fd888905f214a429e806302a225d48528597060a33040c080271ad60ce4644488988a60be46c186578cae25d22fdc45305f2076c4ba830502a21e946c88d151a222bcc29e85fa90c718542aa47419a3218be419889d1a35114e35184528b2f09ac1ca84951205114e66c82f90a5223b4229852905f226144ba83051bd2024c3a08ae31ce9114e29482f9130a25d418284531bbe024c3a08ae31cd9114e29482f9130a25d418281510a7a327c0c080271b72024c3a0820f03ba218c44e844710d6293c3174181906e20c47f291bf11ca21a41348491091a107c08281070b2e06044448452993f26144ba83051bb2024c3a08e6515c7083c0138fe8930b429403181a70f0e024c070874115560312476c0710f0e23b45718f3b1cde09ac4c28f7895c70e5403184951e8209ac481cd271a0216bc42791e102e123b647680710f0e25d41828903004e398c64f8e70920725d41828b17120523b6038878712ea0c1424a853d21662e5413588ec92b7024c3a0c0e1001642944ba8357072a018c0e489e308c611840d384f10e82256c8914787872a25d403181a727660ee489142f98a52347c351878705f21ce4662852915c6479c34e8d97003a084c94788331f3222745b392631f412b8e208800f0a724efc239853323ce1a746f68ae31f410be635182f89a0322d444e8d0099671a7c70547878d461e1a51ac0e1146a18ba3c3c7870a520be468f81f90d3a3d145888c928f8b1f141c687cc85f30be46064c9199fa32446934613906e23ec24a91c32769158e223856285f31a8c6928cd9198a0be439d8613196634ac34e8f991b2e00749474d2b8e7641340fc4cb3805a34ac0138cb29a572e8473646139a4a0be466c8d2b03f2184c34e8f991a463e8a695ccc50b8a14a40fc8411203a1a746f68b7720ea3e82659c74309161a746004bcf8d464b4a52fc69f1f710be66928d2b0d46076c6628cd914be171429e930909161a8460582f9179e39da17cc23d0a321aec342883505f24164659927494bf076c6628cd90b8a349c11e8a5f0a5134ae0ed8cc51a4a14a466c86a30b8a08f4695853d18164c24350848b1a5e3e746ca865702a534be28c86bb0d0a20d417c815320b20c146598cc11b3134ae2e28d27047a297e29e8c0b2612122c3508d2b00b6002c07093bf25de297c04b861913ad34ae28c8df10b6e37ac35d88350ac232cc6f74d27a76a23c447d889710723402692c6a31a492936343845f149934962948d1f23cd29360078a4c9a3f01945cb40f587aa12fc22b80f49a3715940fd93f69a3307fc0fe8ac7958e520a2fdc89d09f7238c80484fa8b9b063c99f44fba796147c210841f0c4a17ec2c684fb0b99345e34e86a31ed934369f491c707890d3e248834e991f11ac7f784208a531a8c66c87930d46076c2948cc5214a25d4685839509ea323c6628975060a13d48f382ab0d3a3e645ffcbff04da4fba647c6850d761cec0fa82c9059e45a48c380d3066641646478d0d1e823e4415584db1369343601191e7055626d426d8fa11cf23db45bd853b237e244423485209a1748142f48aeb12ea42941ca85eb06ae0c6c3f685b099b31a8c3c3c1db25a514a635185290f2516ce039852c8a531a8c29445a58b4a1e1a294c52919b21a24011882d1fb6199495885b2832f065c3384859892a216266cc52903b64b4c66c8665004620b4425875700be1a746858f6b1fc6377a685c7391a0f30e47cc4cd9804620b47ed86650b671a742d9475d8eba0e8a649c6651f3132263508d9a974323045d0853898033db44608d9696eb1a747ba45298d4614a2528c68f08551dde2e28b6a807b13ec01e4529981a1e4c2948a5103b6008c41987770822004c3448b75175b281c299843309161d0a2d9cf990b663d125bac8b51f0a16cc79f86c320b249c23bbc023106e23ec96987771f322dd47b64b978e76331a528c1db0a52008c5cb8013097e4b4c52890b6972f008c41b88fb25a61ddc3d38f45004620dc47d87770b8a1cec236914d0916098c1e28a071f4214ec7b64529981a14a40ed8bad1c6a36cc5cb8e38975b14a40ed8bac979747441804bad80461a746f68f8717963e625d0c533174114a629486bb231d1836396860c972f126440288f110923f8a294c5291ed214a4718852903b6008c41b88fb1ece1ddc7b64b7f99263f925bbc30911e52b8641b8cd888a7413c2294a518a66) (q (ReplayFast.packedGroup 6 0x3dc47d3853d06124ddc4368a6911d637c49df8d9a9fcf073c64286991e923eac7ce8f711f4e3f8e136871b8e3642520e7cc111eea073a7bccf25190a3de47eecf951f7f1a647c84f79911240747928b7d008a32147bc8e791e8a3e8c6f68d970ad6006c8ba91570ac93de66428f25008a222480e8b7d22861a647a48df11b363dde00d8a76952f3e746ca856b152d2df65be8ee09eeb0cbc1928f3c808b321403392d1066a069c0228dc89e4b321476d8c851b8e3cec2098f750d36361479292d11b8e00a4642801726660a9c34f8f630aca382a7bad01d1b6d3d6e34d8fc69b6f1a6c6c280291b6d3b6e34d8eda9e7b09346404db78d3e3d8c53b8e0a9b0b1a7c7484d3d9a7a1ad261acbfd1b6e3d8c7ad8d851cd2159c61a8a97826e2a5a6dbcf3d005215a46db8a77026e380c1368a969e7b37046b8801f14ed3cee19a888b1b913c969df8ec88aa31a4c2a84ebf8e563afa76dc69f1f8d3b2634f8f7f1b62282c7484ebfa76e0362758c6991f293a9634c8f708f3f1a1c3cf4e87844a043a42fc6991f391186337846101d2217c02c45518aa210aa737c01f0ac9398e337879b1cb7116c59e448980ce1224242860f0be218fc72d4123805215a409146f78d22075c37b4e6182e642340b64e479c8e119272dc0670cc6139491440758cbe19a42bf80749ca7062ca0e487182ee402c15281008b9b15ac43885cd1c4938ce0348391066a44c41058e2b857a224a713c335226248bc43b8d0fa8560bea514cdc716fa28a2421c3bb1a1d0afe15f88430cfa13625becdc7190a2df2710c5c911074ed4441900a9c3f402c82091289227006448941398d8a04e2707cdc714512ab609b9173155a2f6a579c5df15e5021e032841500121cf41c8855b034e4f34278816b0baa3ec41dc81d1010d102e1fe840a97970cdc2684843857e13442ad93e7065e046c4214a7180d20e442ad93cd179512a62548a4888fb12e423e41998aee29c40cc4e098bbe139a703c5e707a1381633c8a3c994b1afc6524dcd8026419a672c6c5082643ba205c409064e1f7a19dc6c509b24f641c89025066a102c17d431fa35a1b14036833b063d313e3988af0947b48ec3298471022613ba4ccc681001123a647488fb11ca28f2048c41521b202444cc475b8e5e15243ad448f86d6123a51dd41d269a17f2250c5e70a5e14c42cd85870c821282519c4150cae14ba05bd341016d266603384150bce069c4cc8657146506161d98398812310542f3909f0122061428490f10ae6138a401c22d03911f7e5768a3a826b069c022c12b0266051c02288030afd010e2af87df026a33940214a8980062a2462780cc95071a6c5418a7d1b9929c622b8a7098ab15dc62a422999f21cf420887dd066a0a8c18d83fd08124cf411482ca9bcb15ec8814de19fb622c44fa4cbf80ba27d2564ccbf1591163e256868f0d7a1ce42c792cb12be000c33184a49bbb1a4c337845b0f3f1e7c59e4ddb84e6483a6ebc06b1881373e2f38a789b8f373c6428dc68e8f51443a38cbc9a6f34dc1814dcf8d36373634f8ee69b9746b419a865d1b920834a1c887905960c6c1c482fa9b9346b419a81a724363ff26e3c69b15052936344800f08be23045268b9d0f361f8253ac79914e9086e65c815301a61e743cc821a9b8720cc13988b515ed2a660158a988e670dd456a45cb8e66172a33cc4ad0a9e23f42558678885b01842164dbf872241ca207c547081d329665290728e8f0c143c88746994b12d407f828b110a32926a5c3291a9519e633c923a9427054c19c81a7281e284a68ec3391ff928de2f3941d0bfa166c035854b13ba3472216c4af00260ba42168a36894f1af403384e3094e12126dec329061e501a68ec4e30905025e0678096897b004c02e84bd1a3936de6ae8a771b0936ae5778cc496470ac45914bd58caa08224fad33109b60ac49a48bd482b7122c416887d206e06445c1815b08d205d44fa80b29b43008c4184d9f84d612543c14d8d84d6091a5cdc305173535be8dd88b491f30dd4a36470d86ea172438688f89ad3368c8ba8e849ac305dc0804d5b86ea2bf26aac409058d354e2e4837520152ba60bb8ae89a970c3c17f418780c617541bf818702e11da639e86870a9a0c4c3b44d4795160822417c4950a6620bca0e83050b5e0e8c1b5903a99a709cc13a8ec88efb0044669422f845e1df26a2c18f00b603326a1c4951ff24ed23d9c3150f65052e39e814a9a83003401f480da15651044064d3f8bce01ac451471b8e362c223aed2b104a60e4c3ae4d3d8b521aca69dc375216134e669c8302880f101c5b14d39a64205ba69bc2ff054634d618d83fd073131d62fe8c75260534ce2a28bda95f70c1457d4cd98926336259fc325065e309459f810e9a6303f422a8311043934be8ba8db089bf0e4403484df16ca4ec2695c73d1a16481482b85ea9a4f0ac498f4d258a66346e1828bda9a231cf43094d0192b2126495b80ab23b53366912841c993f1f4c24c86d08bd740a42f483950b6217aa637c6c70d05316e008803e8c17125465344ed8cfa13b21d6c3ad0c1512962a384a492bf151c62d45958b2a257a374c65f0dd111fe00d847e84a7332c12947bd8f7a440a625c35918dd2ed61768bb485d3004c17443a9895a0ea2238c4ad08e1308e4468c2295170b845454b91880a2e425c7c737171d) (ReplayFast.packedGroup 6 0x64e4e28a69190a010c1bc838518e61e542c28193198a450c1158c630a7a438434c8f8705b63e62115c3850e76309448f8c73190a407404186a517fa453454b801b1b220b6c6cd419380860e1461290610e762e64192810f07720bd41828c73190a018c0b885af228608ac483889703ba077c107867504da40744ad81931f0908ae64285230ad62dcc11549c5990a010c39d86c11732271459f4a69990a29a423848d58fba23549f94a69808629a44fdc6bb13f529a61bc80430d3e32141c28c73184a0c14512826d03be26764ce80ba944b1a6c7e649fb990a1cec1c28b3f173127160338537057631cc6a343799b8e271212ac6bb0e5a07843f2837904a9246e34d88598d3e3dfa229c1e1078a14cc229481f94d22162269c4d312b10f0648d8e6c8327010c0c983c11f3a39f47f58d9a8783348c8ce4193870a018c0d391ad159a28944fd8193021e426440f816b078219fc3e34b778d363d82566c38500c6069c8d68a250326043c0b58183002d2afe34f8fb4954b10fc4fc49fb834e27ec27849b1847e26c2366c6cd26ed27ee1958192938b28a4770499f96b611b247cd39f213a2bda45cc6990d3e3d1243bcacd1bbd200e34f8eaa8edb11c489947618d363e02308c5c304d644749da460f9bda12d634c8df0886b006c19ecd970d32366a196cea51ed9061624f91ae813f18ec04f411d9f12170c7d4410b867a0e141968a9f021d010e1138042808b006c08e4043990a010c7ee8045008644ca022c04500862df421a810b198a056475e8375053e4abc3078325066a0cbc4078611096a06146f6461186ea1a6473e8df10c2206145e2814918861c2c55f460f8c1e184434c8ded203a3db2308cdf1203a3dc2307c3752796048e4858fdb1765042e21a804500862df409192af228618442e18fa30ad633440858d970c1e125429e939b1bda111c40146118b861a641158a2115a614fc184820f04d62f6c1058df11b360c942f8460f9b2e22247b6422b84563e9a21ad135008732140218eda830b4efc02d80e10016271404a88770309010e021847081371a6c7b14043808a026c6e3804309ca33142e2869f260a1a6c14f87791c163a449df83350d022e62021c4e5198a1a7c021869b1b61010e2e2801f13f220ac3bc90a109a610d442380431d21139634f93008137321404d84718d361a7c7b142fb8d363a2204dc09b04f3321476d422b870a073a09ac69b1f59048e0318dc9066a04d484c8681052609e204dcdc7008a321479d8585190a0e1479d806301364ccc116888b054e0c74192824d0be2048c05d81950052170c2b285cd1c25048e45c869b1d01026e64283851e76073c091809a839f3dd41494123817600a434d81951062170c8038fd728063f5205dc69b1b09026e0318f3b190a0e140e78471054e0b0c27280290aca048c18e8b9904161a041158009021e005c1bf818305f605c40b583b7035e02ec04d860f0bd9048e2b48bfd190a1db4091820b0fbe2a941078bbd176d048e192824d0246043a272c69f1d0911c6642820d041246c418e824d065e3cf4625820f08e21844091c18302e205ac2d7818f0245073e79d8c85070a018c208901d039e11c418e820d04160a9c10784e488e31d841538471117300a42b2876d8eda37e23b0c20d041246c4126820f0c2200a42b487608edb1a646fa47618b9a35a2308ce851d06159c5de45f181c2002c4f144e588e200a42b48565177a37da254c0e100160142244c01f1ae111c66b68e6f1b750da62b49174808b3214022429f84d63112022c045053e2df424484711fba104c9df8369096a12a435e868501fe48f42d784e50be21844844826318221a645698fa6896b39e47d28fa31d6e365c2e38cd08953450c34c8f491b363fac7ce4369a35a28941b486bd0d0a03fc91e84b504ae139485e86fa86d346b420993bf00ce0cd4623865d1732306c1b4867d09522cf2238c29f1fba122414f8b7d008a104c23886bd18221d8434c8fa51e8a3adc6f688f91f411d8675d8c671be22ddc7d344718d4a11c44cf86991eda3adc6f6853d1751194e19a888a89130a7c5be8045203a05f424486531f2e3d047598e751bd2364c1ba826b1171194e244901d053e0114033876d0c0e194c2d785f10c221d84131899f228615ac291890b1fb61a647d28f4515ee3ada3b6c29f008a122480e817d16fa1a944cf86990eda39e24cfcebb18ce3d247d58c451be111c67a18deb1d6a3e7c0bb8bf6853f3b6c209804513f6161414f8471277e391a238cdb71b8d0a7e033841302fa0a7c4cf8c350d7a181c2568c110dfe11c452886ad04120a9c34d8ec11eae34ec7e44c35933e407434f8ec31f863d647e58dc31c010a7e80e8dc700ce104c14f86bd0c0e30442d7869f0d363b1c7058b771fa50a7e80e817d1b8e0a7c34d8c349c8f1a6c76449fb870a01149688067235a1224512810f066a311c32e888b041a2e641b480170cfa12a460d8b3d01fe48f44fd84e52755306e96a8e46916f0dd445b4489a35a0e14022901d02fa0cd41068b99058619f4087848909ca030c9d54bf78b8e150a3b6cf451bda3ddc6cb40459e4a2df464280450b0a104c1c28f79039e15647f38fa11cf23e447d18f6d0a760c242b58bf70e0a4eec18d876d07f6203c60d4fe7808a32148a18eb108260e140e78c8500ce3f9c35e86991e92)))) (q (q (ReplayFast.packedGroup 6 0x3c448f40f586c603d216bc0191cf6194c6cc420d9e921f5c73240f1816e2b74078420b866e160a078cc8501e104e609c86331ced03d681286c501e903c65db80b70ac20b5c0788e7d066a082c11e9439041a0b2c1ec8d0e84171b347a440f18ac202dc16b80f10d323e9473c820b0cba3e82105c33502463adc81c804b866a08f4a1c820d04160b2c5a7804b1b95048e29d837502464e7a078c561016e0b5c34c8e7901e23d12366c335041644c403690251c66224c6438bf901e50b5e209841700421b3411e881d1f563e8c16b8b8717163aec13591b700d637c435e8c59293230444c1481d8042104c56586991f421cc4608928f101f1af47cc46cd8fae3eac7a4806d0d8a203c75d93d915e2098c39886cd1f4d203e010853d0e3d1f5e2b58021264d15862b086ed98e6450a2b0c5370e76104c01086ed251e1f5c2b08f9c8faf15ac34c87d7063a3b8c75b47d7a0be1eec97846ed93be3d244ef88b8816f321405b41cd866e1cdc03690250d8a32f4a28830306c603d607981cd11dd02de05b80f512351ab613589a08c030c141b5813884f30bec0aa8eda81eb03d413c80b681eb020c07a45838f960c0c1d4c305097904e613693f081eb04e407a83a8897b0dac2e643a9816e0ea434f90d1082212f42b087d6897b4c043bb8cc509aa104434d89fb1b6218048028e0a875304e405b86ed21a210443448c9507521a2464a802508e229ac45a869b13f62b346d8826d048e3f9457b836b060a332478f84bd0b06382a1d4c6bd095a304451e800321fa10cc1d486ad0e46082c104832f05951dce18e92208273321405b81390dda1dcc8654801866a3314106820b072201a471547738ee61f5e2728b7915991bb634f80b682731dcc208806d0d8a03c409c8c11147a1a7c86886c500da1a6c4fd80bb1c161bb46d840b7816e32145db47738d861cec826910719bd19d631f81be8b9b42c47f482a719d511a67a58f491e7e399466a8d82867700842e642d78b8e00847128b2b1e9108ae1ba85c7106642844b68772816f08ac05b8f910d3203d47ca40b7845602dc07ac3370e6e404a068ccd723a619745fb40b7816e0344115913501ea3e8c7b68f870106170c72282d71cf103d605b80d1045644d495185c309b6335c34c933123a63d247fa83350cba0ac44a58a8104d646dc6f88f710e1a222c07a422b81a20b3c05b822b1f223e0c5e286991f2a1cdc0aa83371cea2ccc2688cc502b23af481f422b81a202dc642913504563e8c7b68f870106170c6cb8cd11cf20cd432e820b1f42083c510422ba26a3a94041822b23a60c7e19a91ad041a082c15e80f3112601a4234422b99ae256a068cc851fba034419680830d120c7c1158fa31e8a39e46cb856b0042467c29990110b0637b2115c22b22850c7e04182d7866a46b4106943910f20b2c16b8b4f24324492115c22b18ba1a647a48b8b1f3908ae34c8d9b1be22c8c7a440d19fba02dc89a80d1065903c60369025066a08ac18f40d180da104c3628c11010604e451e881d0676161433a8fa31cf2309c6cb8ded1f3215ac068827514ca03c45f146758d8a01b440e8139204a203c33a8e7d1cf636e46b58e771002034413a87d317ce03c453646758272008434c8fa71be22c2c7ce433b866a0cec23442db94ee37b2115d1ad041603cc44940b799b231cc05b8f671eda3da473684db004227e46a3882b212220dc6628f39202a22d447d82b113ea159402e8dde816f31cc39d9187010641343618d67016e3e447c18e751f1e0ac460987d717fd02de63980b71ce62ef4691822a816f34ec05b82db1f3102de01082b1170e2e2c83f8c130cea36541b58cc500ba02da6b3cf411cca360c79f8f431e8a008457784db198a180452c8395214a37647a4831d00ba17326a3cf67072613d48958cc51cda00844fc4d3b9f0e2e2c7c24d2394b2331266fc73b07261b0ca2d91d7065e4e1c1dd92f899b31b04209873b0ac2461c63989df1ed63ce47b68b8b1cd903d607a8cc48f8340dc6f0464389aa009441b87c1275112962a585e5266a190c2524c6780d2310232dc06b0cb52de626a8cde8ddb1bb45bc483d841e20f254fc7990e5e1d8c54f938498c7116c2a8443f887e4282630c4d5089a3362623c69b1c591bb6376819498871354893492d8b92402a330c01f0d36359a234c20d190e2fe40a786610b4224b2058c5af00320004424882b202a034448980b108d2063c03e817502dd30d62088dcc983700644159015106e23ec8b888b5164627d402e8df28c03256490e860097fb15c45c049eb8b5e2eea4c1c0611f263dbc6cc853d0032260a25ec01313d61a243f0901108ae12f48414bf78d323e9a5e8c91116e5160e00c8a7687ab004c34785828683004c23942db85b60d0207ac01300ba0f5425f80f508b63ef485b434184da2a0489d91712122366c1a08d6a89f7442c662430789f60c1a05bc019105a40dc9f284db0b5e02da5e2cbd11c6d2c5658a8b3a977b35ac5778e78811f023c6624bb79c761a6471f4bb38b920a7a5d4c66523392df620a872f21d12b369828faa952f1af4534c4150e5e496a512d2b51e7d27ee34f8a24938b1a7c34d8fd292b71394957419388ea3184258404380863f640c98a69123f3e446428eb08a47101418d4193832627ec0214193990a29a40c99132845739cc73e82db1ced) (q (ReplayFast.packedGroup 6 0x1cf4418928f10d23e6434782b71b2e0b6c18e940707560c141b588eb120a14cc67d8dec85b72ab48ba83090abe45f47d042b7a5360b6a129c2b1183615946ce929b1be5083639e8069072213442ad86e9279a0cbc0e68af302e107361dc810f09663ec209ac04b01e2034466286991f4a06440108a55106e0dac47d83ab194e0c742458045180103c602580d11a1641240788135190a04e47b881cd1cf904e666580b6826b012c0688d0b209203c43b580b70d323db40e68e7881e3342c6629061004206440788135190a04767d19437023904d664280b71e9103c66858cc503220084830876b286e03c408e80210e7a4a3c649411d8e7a136c1588d2710ae16bc1b5941d07461f243e7875f0d7616c2078c76b016e22e2068c04b01a204740788135255a083209ac417041604d42f3806b15460bec73e413584160adc07a8135112a46d473f8e4f060a0dd409c4135954639f207acd051cc903c602580f104a603c4084811d01a2105c02580f5026a179c69f806b283a1af429982fb1e9250fc7ce848304da0cea17dc5fd283a166c37491b5066e32f43ac855c826b03d4010873d05f604d48da8337060a12f41d541359f4604d475d42fb80423d248da8919066e0c141d58fe90732083c1ec88ee81eb25cc626806d0b5e179c1b58b831d7646d419b80f5197903c608e80d100961dac4ad876b0042042407882fb0bce01aca0e943f1536120a17dc0210d323e9475b89a106ea09ac136932d170504d60108cf5171604d2078c0f111710476068804b05f60ea408e8a7d063d0ea617d876b12b60c7e20b873d0bca4b2c2f086c113be4cd43e28533063e28ec6dc8e65090209ac19dc48b11790c7e30b87dd0ebe240217dc021063e0bec7c58ccb07523cfa17dca7d05f50c7e010876b255a0bee08482798bca4b2c3609335147614cc4bf848081a3034413c804b05af2a8c53e8e7c856f1b34149cc851cf909e606882298096082e5519138839b08a419a9125065604ac2b9814e81a3012c068820b039a094e53e8f8a839b0424025825304b60a4c0e682788527179ca0e8293236a246419b8cbd06c61d6418d42938bce50740358f71287e2774241427994fa3aea12dca7d1e91094e4b98c4d0b5e0dac5c189730bce1b1439e91871d59082e02580d10ed6256c3b581090416179c0358a3b287e120c27f8c3f0659082e0788021117207347568eb7085a0ac42b28dc4839b008439e8833251e22d40e6826b170e2bdc7d241cd826a3db42168dec826b008441988b517ca42142678df3247a3e7a078c73d12e631343628af10b5e0dac5c18ccc81a303446428f710b963e2a068c76b016e256c2f085cb1bbe3db43bd8f38816f4184a1b875c8097012c05b8e430d3602dc0258e36816f03c406880b700960bea078c1cd016e009402580f1026a082c6628edb0e6e0cdc3e5830309a20c141b5869b0b9a3d5a105c4d5004a408c2e48996839b034405b804b01e2073410580250d363b6c1d48f56841702dc1c984f50d8633145a68a6b054e22745258afb04b507367d78fad066e296426e8cc517ca516c7a640d18d3e02de02580f1039a02dc7ca858300423e0c7cb83370e6e3e444128eb30f9613441818305097a3d0205bc04b039a03c405b8c731f2a3e0c73a8a5901a23e446628c131e8107360258fbe82ab202452a412380ba25d40c183bb22460fdc9de40d18e76331c02f8f911bd22dec47d894080970344091804b0d3e432c0aa869b1c3103460688123009600a42b4869f039a20dc4889247190a392a0e6c1230d3e00a402581cd0d360ea472441cd824600a40258c471996094a091cc85176e012e05b804b0c86034664280f112b5012e642804b024607347d58fa30b86136c8d380d0839b32140258123039a082c73e8fa32256447c1b58cc50b8a109a105c73b004233d41d480211056405484888b516f623ec7d18df10042304c65f8cc48247012c07881cd041a3e2c39b802104163e2a08ecc73190a3a12025c69f0ed602dc078811d04f21f5c0918cc522861a647c38fa50c2237b402e83351732012c4cc4123816e047413c87d70ed6450c19a86991f4a08ac091865d05ad09e605b87d70ed61bb2129c73b0d86516c1c98301167e0c1415b8b7e839b04740e68c851e92321407882530ca639f2129cc8500423e8c7c584db19ae27e47d584f51989073608e80f1039a360c7a48f3f1e8a1cdc19b902715de0c0c7a583951989073608e80f1039a0834129873702aa0cdc5de84d11989094e1068fa31b3639f45778800841b39cc0aa8f8a839b047407881cd041a3e8c7c58cd71f55083639b8337060613441b58cc51d7a2e0a0e6cccb09ea3e8c6cd8dab1f15047608e888b11720cd43b5820d2285047608e910f0ed60c7c8a1411d839a04243b580b701e211a408e820d052504760108929023a3892106c56b063a3b8c662839100d20cea0e6c0b701e20734129910e839b15ac084876b039a1b0c6b341cd82120734a2d820c839b1cec084831d1dc633145788d6681e303c440380f1039a09e42b042fb85f605547ad4561839a03c42b085839cea05547ca4561839a03c42b0823d0d32389c7444561839a03c434c8e890d9a3d5a0e6c0f10042158434f81cd0d363f1c39b820a87530cdc82f83a925e1073634f85830d363f1c0e68f568b07277c6428f588ac3) (ReplayFast.packedGroup 6 0x12949654557895a1ed42198557102e19ac84084ef1525191e001801d0002219409c853f13d5188e0c780448c2f136c48944cda0560be217dc72b0f32185c334866f05f6167426680d90c8e120a30bcb2903ce2e02308c72d0d761bc20d0c6bd095a06822ffc01508e51736001828c8b97125436b45bf8fea10922dec5e51bc916c614088628b3707bc9a2910d00a1160e20a8735240d15b639a857b0f1d158626a84db1ed9154613e81ef05c209621c1c68b0ef90a0e034828307061942272c5130d65132e015801d1b2113262e19446897b238c7fa84bc84f71a2c13d44bfa56e20e459d44bd892a23749da44b38d82481a257c24f03dd12ae1828fb6894320149249282871b015c1c6448f83ae2832240c02b004e4af219dc023067511a6319936688a718bc6f644279c724efc6f543ad8d8e461a1d4c2ff28460c021d3c4b708ae43f21c6c23708be24f21a4c6a324610cee01584ca866f00745aa432d8d4222ea02bc697046e015a195c6a10d463eaa18fc6a11f550bee337879e85d320641d640d98e56036216dc91b06590b5e02d8b88856f1fcc3b442938d7642ba13cc4af05d109c605d914284d31cac6a5426580d6381a12dc66b15c5094e20a8d2a849b010c76742298a9612aa01ec1d30079010e021804a84331fc43df420d84e61c0a105c00b146907365148ed0838f017c5cb4179872a240a09cd1e917a1047e2e18c3682331afc08c411d89ea0e4c30641198d1e004c02f84bf20e60a2c21985bf0df618641d987f882271cdc57840f38b86469a068c4150e5e2d22060ce0f00970de401ec04b14fa00f205bc73d194100f601e80ad90462eda04dc66f0b4613242a8403d809629f4025803d01a22a8c05d403d809629f404d80d1004a012c05b803d018203cc2af856d0bfa16bc08980ad1f71044e34d80d081e71a6c34f8fb9026a382c94d8db1089a317a060c03d016e026c0688025009607d48248cc5106e280447d80c10abe15b42fe8fb90b5e2d4a060ca6b113a0094415886f106e23940c8841702123b8c08f831d038e0d24a0383ab060a0dac7f281dd1706407c13282690b5e17fc2fe941d14760e34299859b0cbe188c20f8c7b0892086445588a70d4e03042ae8759177100f605b80d1009600f42af856d0bfa16bc34d8fb909aa05e201ec09b016e012c0798d0b01a21a6c34f8f7f010636c47dc84d51fae35346a4823d004a1cf48c386c70d9233bc08c8cf5204645bc2de803c81e7034405b8cc501e61a7c09c40f381a2026c34d804b0e7a044c7bf8025251e41347e640b781360424068802500961cf405b841701e6179c250941d287e2a6c87840f381e6157c2b685fd266a16bc34d8ec7074e3f5a079c23d004a03cc664873d1dc60c74a0383ab05460c141cc8fe907b220ea079c109004a09e205bc10901a2012c05b806b0bce5074a1f848313ba246a05bc09b01a2012c01280b70d36332442c873d085a03d49478fcf0d5a380a05bc1090cca03ca04dc04b14fa03440258113023a02dc04d84710e7a105461d932b0ab60c14980869b13f6318458a8db12536382a04dc09b02121cf41c884d10ab601a49e6832f0dd2082c2af85fd0bbe45840e6816a84171cf4268831d0d36246c6338d2e816f012c08e811301a2331409c80b7013504e65bd84e5159a23ec621411d82260344025811d1a7e1b1404d411d81a211c40258c4d06d625cc2d78b831991044e34f80d081eb19e435e8e050d1e12b400190b7183a044c4af40f38bca4b2c2f086c1266a172c51d943f0b36197c3318b1a81e3501c30083aa81a3012c08e82d701e6047407a80f101a2012c16d8cc5056e29f40108f491b3e37c494d805d1b361f0488940f3823a03d4068804b0272082c07984db04a5082e39e8e33041903ce02582292092331489388f1112e0a4c39e83350656235407983aa8273047407a80f101a2012c010820b198a04e47d28fa3091e2952105c73d09a22bc419b86bf18723e7209cc4db00421cf441b882510aa2cec68882a71f3e494c6f9411d8096082c06880f5023a012c3b580f100421a647d28f45130a2c446628f99026a37b409c940707560c141b590b1107a3fa209cd29b1b2e0c74197832502720e8c1828aac8273095c084836b06fe093420b90b1054e1a1462587230d6a0bcc2d1851508c904d667e826b105d0476025820b0ed603d407880d100961cf401086991f4a04746628af10d7e341a08ec0210e7a20dc52a8b3b06d634448db90731bd903d6078804b01a2342c8248cc5026a04e408e80f51622324453e90610e7a3e8c73e8f9d1be2136c19a87dd0656095c2298270823b41840108191106622d408e91b5066e0c141d58fe906d6083c10382a710aa092426d8f44823b04747a4413584161cf40108c39175103c602580f1026a0b5a129ce79112a3e8a114cfab112a39fa106cbcb1cf904d611480f1809604d415b80d1009603c409a820d05b6331412d825305f629f47b842fb81a2012c53e82b109b6042423382cf0e7a20340418d9b02960bec09b83fd08120b2c54e42fb89b600840849445026e4f9483f87ad1575094e010825285b70b6c6428fa285b7136c5f288251e950836010873d041a13442ad831d066e0c147b88c67155a366a106ccc5041a0ade53e8fa2841b20946678faa826b04240258135041a1a647b68f450042))) (q (ReplayFast.packedGroup 6 0x1a5c00a81cb061a1cf4206854b0fe6075c1d284b718aa1962094c0631a7102462f3941d0bfa01ac39e809102520ddc3da886123f213bc241430b86ee0c543c090d4854b00348ff427b8d161cf40fc94190fe6123c08781d7001a01bc39186b30d6a1e6c232866b0a1a1aa437c41f986224fe2037c1e704624fe4087403980721a5c03792b10d4632b401c806f0e7a41340cb8039002a1a5c03786530d46072c182873d081a14cc0d18b9f0e32400c00e84cb10ce0a946c1406f8d4600e400a869703960c140cb806f195e1cf42068533173e1c640118c8900ca1e4a037ccaf0d4600e400a869703960c1439e840d0a66065c03780150d2e2e7c38c8023003a1ba49688d6480df00e40cb81f500de1e7c01c40d58e7a0e72037c73d01aa02d403740d58d2e105406a41a38d2e1ba2037c0150d2e072c18683110e7a0e9c24783ff281603dc0d181f907560f7c03741f98de601be065806e83471a5c00a840d0a96068c23b4039807232ba0d2c27d0462505a09ec30d021d00e601c813d007207e46a081a483f31a8c01c827b06161a2c14e8bcf03f2105439e8495095600748f48c3911f6329c7d494791f3d12ae6ce8d990f6638820fcc73d0d16065c6ab8def1be637b418a83a306d607e46f38ea1096907e600e85c9187247a46f5896f196e07e2185c27b032e377c6c58f6f1ee6007418a8831074621fc1b5900b125a16bc4b98f66855b17246a1427b832e1a2c68b8545173e09ec14ecea126cd09ee13d801d0996367424a85c912c509ee6468bce83f344a46f841a58e7a1a2c7db813d16e20c44186810f070e0eac1e4833106661efa09ec68b256100e609e902f032e04f401c8d41001a1a8c6ec8f391e8e12ac2a28bf313e221a479f8da125a238a209eccaf0072350400681970e7a105435181a51ede37bc0fc8fa9027a3e2453992cb1c7a14cc0118adf20ae3e6a09ecd41001a065c6f781f91f520e3c39e8d11004e39ec3af8279027a3e6a13ccb3b10a22c7a0fcc3751c423e2496893791c790696351803904f20e3c3e281a5053a07e47db824b060a098c13d8f8717e64b044c3429d832e09ec6f341a583f215146a0802d0e7a06940bb849513e2511c6848421191e2e5418285af11be2394a0385fd0f6a212c43683ed23f23f8403e8103166a099c27c858884f300e435181f9032e003413c829d001a3edc125830504c62fcc43388691fb6368457b86ac853b37cc6f3837525a21d546028db284f315140d284ab13e106960cb8b9e827b1a440e5830d00ef043c0eb822e807309e4632827900ee065c3518dd91e72360c0bb801d027a47a441688311e8e23944258869007e1a5418a81a50b9a0e8c30d8f3f283a1254299807d0072106a13cccaf00ee1a8c0fc8279053a007441888690d3a065c3458ded1f42069401f8377062a4e642e683a30f96186c542429d832e1cf46ab8d99007e0ddc18a85cd074636441b588830b5e0a742fe42a59b2a212c58f429d9b2e4e641568a85097e365213cc0770d4607e49af801d032e1a7441888690a8a1a2c6f68c8d17e63e1c18285cd039506960bb93030bfa14cc2d78107054a2bf203bc0770d463ce46c1813d1e8e0ddc18a83a307ae0e641da8a531f6504f600e81971bb215145af8adf092a3d0c2348f3e80ef32bc35180770d3a3e946cb801d06ea074c41890b1241e21a415482ab04f205dc57e826f203e16bc2e085fd283a157c2998cef0206041c0d2813d0616224213cc19703ea37bc1bb831507460f5c1cc83b514a60f2a03bc1f90d3a3e946cb801d06ea065c85881fb00ee09e49b340779056211c1ba920f16be37b473c807708fd09e62bd8a2c80df01bc644421980ba004461d839116ca4d3c26890330aa20f7c08741978022480410c8c35053a086413c80110d2e072c18683110e7a10342a38ae50b6a043c127819b176a12e40cb865884f309e43d642198a02105410c8c9710021d645808fb2900308648a98759002200fc5a086a31e7e3d1c7328f43004e2d823afc73d06620e2c18142198022086402f8c888433086414ec7591f65086620a875d0eb2004401f873d0d16481c0e5830506221f5c2da833318ea0c0c10c85710aee0e1c14e86a31e723d0c41b875e8ff30f643be47f5a2ca1ad213cc0110e7a1a5c13c840c8fe71cf43f8c3330ef51f5e008868b03960c3450847cb8e7a20dc34e88fb11ca3e1c9088f98853b03f414b829d0d561be412d86a88f8b4ff472947bf8b4a17cc63a45a5a83a21cc51d455da76e16942ae47b59e6a17f23d6ca390f3f1a5c3b4477d821e093c11747598d161d643be801103960c3418893670b6a23323bec0110d161d6439e840d082a1a0c13c823d14721b1a3acc5010eb11dee1c483028eb3004401f868b03960c1420a86a30d3a1d643ae883110d2345c9b38d971f422c042a288eb1cf11da639e841518dd1d7e4aa8b3b1f1a328c7c4475da3ba0cea3acc011007e1a2c0e5830d0d461a840388415277e08dc12580fd04c6093c537940b1c6238d42138e3f1c7a504c2498545172a385a381c00d046e289c12546e9816a1ba22cdc00d046e092c7db93450b3644341b0896085f308dc17c824a8ddb018c06281a713c51ba600682370496117c9a2910d00a91b362458fe08d5b3e349688e408d4f35d484c8d648ca711cc2524557940a155a252c7390b1e) (q (ReplayFast.packedGroup 6 0x429a1a4c65f0c7e06341a443558cfa0d549b342b980ae04f434e8039057211a41d384798d461a7475e8fa10272365a234c06516ca07d41c884df276606b4083811326cd041e1c8806516ca19f426893cd020e0d0a1d3cfad0b823f1215cc05700ca2d943fb813d00720ae40c4855d02b232bc5e785c507071a8c34e8ded184e05dc5a342b980ca2d9426f81ad070609f415c93e68707043c1a680b10e6e00542dd436d850e092a12ec39126c5086612e828f0cfa08621aac39109be156c26880d322c2197c31f8fb10691041e08381d127cd09765b8839100d2137c5b2834d0cfa136412f83e513fe4d44087413d80220a1402f8b6506aa19dc61d893104ba0e0c5c8813c86ab017c5b2828500220a3c9a7926d0cfa08644a282ed021e0e1c81983df06050d361c884d1279a128a0ecc1d909cd0d261c8806902e10bee33784570fc10946087838706620c0a083c73704fa09449e3810e80af165c083850100ad041e1a4810700ae00e401f936706ee0c5478f83d7001a000c134831905f50d26083833b802a00fa083c10700ae0cb412582630d3a1a8c5378e3a865b003496842a98056009c73f427b8056008c720426f88261af492841078aba041c00a805704de4d9c00a8153060a0ce468b853d04f600ac150c01d26bd09ee41b80011222219428f81050abe31f2137d36704ce20dc34e89370c66080c3518d17184e27847cc4107820e0d22133c02b244d041e345810700ae07cc1318a6f171e4b4419641078d16015c23481068407378c6ae8ded14163702083c10700ae1574968869d0d46345c71d8ded1f3214f4607410780ae00e410193670622015c01c8e630fc2099c0698cb90d5e066c15083ff020e0e62133c36d0e6e0c34188805704ce104c01c9039001211e4219881704f60c0c199810f0462066c13189a1195d099e968833a84070684035806e820f005481c406f8d7a1a4400a84ad074e281421988170dfe1baa02bc59706aa316c02b835509c22dd418a87310b0214f401f83771e3e003418e836b07ae132ca0b820f06b201bc083801d1b4a2b542c441078a7a20ac4188001241e2284434900711b609bc13386a3040649ac1548a5b083e148428f849d093601e4312858d0206041c1a68d1511ad01be0068dfb1ab2007403784aa89970d5427083151e3e0dac01f800d04c6132c907458980de25222c0c0391de513861aa83150e62015c2c4855d007e0ddc78f8011001a0dac1eb84e1003a1604a0b83590c06357c24a8c3d00de35da301c53d0dae48dc92c848b18da1f4437c86ab21a91606270801d06ee0c5478f83d706d600fc006853d04c6091c45a88e32012456c84985811b5a102c0eb44e1807e004429e84e10d3a3234706458986aa015c2c4803f001a180c27086a31ee5180e0158d1289c3170c18a8f1f06d620b448689690a66180c3d743558aba015c30d8bcf1a2e14f435383551f521b5c48692370916008c00e8f9b1c7a40c46cc4355802248c429e81d30b8633c49b286d7121a48dc09c86a11216241c246869d0046009c0ff8baf1fb6219446d82452632098c27081f3060a1c1408283550b291a9e29e802b1022243476e461b8aba015c5e7861b0a7a1a9c3548fa91c2200ac64646a98a7a172c486802b1bdd1a9e29e88110d421a743538df31f561254646944725662e5401189170abe39fc68e8e408d4f20442e58dec8c37186c3518f6e8c3714fc3518f7319e2243430d890b03fe300c125461b8a7e170c48681390056362a2e0cda7003a32646ff458980ae00e45eb4235861a4d42058c68b061a08d40f84057802a00fc0588c330b1202c435180390b82360c02b8ad1034517067a5839d1e8d162605880391dc902c600a803f016113e60138cb1188a36e2058c03909f2015c05884f90aba1a8c00a84111b22132c7c48039027220cc75e88b5213238d48108c7f1f7502c627c80b10072015a250c90b11ee1282058c55d0d461044058875d0b1102c600a84110b8236746f98fa9003a04e44198917116a426472082ab230602c22e0c0150d2e10442e08d990a7e33c4486890b004607fc7ed92990d4d170600e84b48b0300740138d7289f3157435185810b823e2427c8ad11b2113e601c8fbb09f23af409c45c195a2489c2c4c6a1147216246ce8fa91f5604e427c89168b13005434b85c3096a36646ca8d9b0a7e1f4c27c902d06ea35d22c0c6a30aba005434b85811f1239cc29f8027106e24448c881a31f16364468d8b8e8b03068c351855d244e160400a8697096a48c22c0cd99074a36722aec6a30072303227cc0150d2e1cdc5c781f9061a1fc446644b5a3d2243447d8533232a1092255c71f12910e9629f890c873b170c09c427b8e6e104418882f5289e481c276878f0f3616020cbc737060605c40b7833300c606fa094c817220210ca048d35926b610ca01cc73d032e00e40fc812901220e4426f93cd281613fc087827d27ce074425581be82531cf41ca922b0bd2481428d93590251024639e803903f2065c351839d04f634fc2f3806b0d7a507453d935902da024425a83a486171cf418543a5a83a14cc2fe855f18121a746778d9684f70e741d2803904f60c541d1838926ce506418c427b807209ec9b340778d2201da25fc8130ab912d6345859a895705a49b343a58d161da21cec039002a40e43cf803926ce) (ReplayFast.packedGroup 6 0x33142af827b0552347419542879216241c7ed88970ea2092211ec69d0d42060411e8fa1106e2394488883312a6436c93f853b0b1a424c37091bf0ee234b42dc834e847b065c4ab40e98d4203a439b87411be103a60c0823d000a07d4143802703fa07fc5638755079603a46dc4287832e060431782871bde37cc6f3853b12190aae09a8dec832f49d40cb8b0126cd0a0e2138d94832f105414181970423099c9df8480832f2f3c35082ab005a20dc472883312a6227493183090a8a2d7c98c8211032e1d22155c69d1cf21c5c6cb42838e7a0a0c0138cf5173d0a1e67a8de8850739cc09a8db8849f2ff43a24235916a227413591491b190866107815f83921b9467640399a2e00e4351879302be0014060869d03023e94155802321620dd427d415f8f260014060869d26fe37b204ac09502ea057c2a1887f04c623dc4cf40398072345a0ecc2a3060604cc7fe81b10731053e12b83c4813f053c96c85750f1500e601c936680eb069c03a8a31013e17b201cc039036640740be81d9047a00140ed821904ce1cdc351869d251e18c47cc42198e6e054c19c80d305060c4ca278399222e1e3461641d982fa00140ed823d0c6603a413380050e6e08f410c40e982a6034c11a8286807300e412781b3203a060413486930e6e08f400282b902a60ce406982830626513c1cc942b222e0f6c3c68133029e15f400780e903b2032a074c00f01d2013c20042b983021a8c60682b911121a746f68f871f4a2ecc75b42b983021a4c133869d1056211c6f68e791b2e3e1c7d28565042612d423f8cdb054e000c98e42839112284a127d01d047a001414181b30302093c0a980d3050f0ebc69a424f83020a1c127802719620aa47398bb31b710a1e015824e85070014444823504ce06cc127c69d106622743518fa115ce37b211ac15301a6069c1d78cc2845f019c25385d1183d00e601c936684071af469f40398072345c0338203001e3222101c42d000a2c0413383790e6a08ba01cc03903f706040d9c00506f100e601c8d1680e729e48be86930a9e2a7c00281f50642479422b87ef0ea500e601c8013001e01ca01cc203036601cc8ff868f0e6a2c0420681fb0ce216bc01c8735000a0de41358cf5005613e4154407380e61cd4133800506f208be67a803883671cd411e83ac80e74b942bd8de5036601cc0d3923484331a8c352914c8407016c64441fb8b4e152c2a388ec83d7093c11782c683d308cc18b41e7846e3edc22f838d06c6512a0dec5e713ba14aa0cbc48d0b29062622f82370496230461791a082f31a5c329405780b6297201cc6a3173d00160fa805700721a4435d800507260a1c54a862920be0dcc1ef82e1059904e618a81390676406c001803e82731cec18a87e521aa078485490290d2218341c58381027216c41e286fd0c22315a09ccf2906ce0dba002c039000a115418683110022015c348848f050a4d9a002c03900ae4d9c35d86910e76481c0028139071e0a14247413f861a340a09cc30d03d60bfa01cc0390826015c39d84b28073015c01c868b18a503ae00884ae8073165c0758057007208649b340eb81d64d9a094c2370d1617c42cd40eb979e015c07581390496098c7db83110d1608d409480d303e60dac3be8247116a3f6c427882d00561a746f68eb7163e3e62094c0571f6e0c443458235025104e67db83110d1608d44628129850a1df42cd40eba6ce2f3c09480570aba1a2c39d80390272005400886f1071e0a142ac84c70312065c0a9833901a628b418681e903ce04fc1b587b90f86167c2be810f25b218840958111037a1c9c07582f3054e092445a900902f220ca0cbc69d03f620c441b8283200e23ec10182b90b8a2f0c0cb42b99ca23abc5058eb6827304a402b855d0d1602c409c80d303e60e3c1b5810f046207bc1318247116a402434e86a3195e2f0c7d04179805600746ba8bc31b3104e6094855d0d3a07ec02b869d0d1605e40588283105a22c41c78285021e08c40f7826305d6093c90786b50d660dac3cd905f0efe1a7409c417984ce2eb465741298aba07d4294805712ea0c14852831d118a0e5439d81f90252000c00a80110c5a063c34e817903f700742fd41798506191c0228e8e8253015c85283290e7607e4142810f04622314345803903ea07bc13182eb0d6a1acc3bf81790cfe04a40fd909917d107ee34e8a6f106620ac45a8847048a07ec14181790cfe111c60c90991c310a0e6d491e31b1d04e610184650cd61ff43e485af0272065e9da8f7c8253429419482850d161cec0fc810f046207bc12788c5072a024409481970bb20ae210cc3150d16294c5ac89ed04320a0c3f491210f723b142fa8951021e08c479442b98d160bec08883ef1cb50a76345823103de0bac69e428587160ccc82f42838e760e2c19982fc843300145c741f387160cc482f41a58b8a23ca09fc4ed20bd015e10c83150d2a1cc402b813f050e1afc37881f2827f086402b81a5062a1a5439883771e3e0e1c1be810f27421e841a8813e8433015c14182190d7e0a1c12e836d06910a0e02b868b05390866141805704320a1412542198072015c141821902b21a8c7db8ebd06221fdc0c486a30d3a0e0c75b421998760862141c05705720a0c1a4c03908f2255a141c13d03ea137c141834906aa097426c827d07ca217408789ff064e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6c8a742c58d020c0c19880d30602105422c8007001620443bb869f1e6e1e141898c8101c2082e105823d172203142c984a882c7104c02a8cc50d020c04181841508b23b340b180d31841058e20a845908263c2c1ab831d000e2af42b48ee30f0a03840b1821987be0f8406241638826105422c8f0b157a00a42088efd060a2abc0ce82191fd101560b180550826105422c8183a54a3c2a02ac41508b21a0433f8af100aa058c3c280c10822001c0c18eff1dd63bec26a82c51e021a7c1368f0708d211bc47b88fb200e20e4123836b01a62d1472b44698b5e170c7848395118a2d2a162c055082a11640b187850822060c77d84d5004a3bfc3408b7920463c242d78975072a4f3424d4183882a1164340867f00aa058c3c280c10cf6060c78682c51e1e14f42348c8f26ca122c78b8975072a4f3424d85af204603a414183c503e6095a24dc67f18464fa42914469882a116416bc4db1e210b165788eed092609b43c18f108307015420a845902c61e14321841508b21a0433f8af100aa058c3c28ef1000e060a0d5c41508260b3c33689b48307009441687c11e45058e340867f15e2046e01c859680ab01540038413001603847f680c50c92058c0c1840900aa001c07080c5035a3fb432486810826002c18086ed023606ac04c418380aa001c07080c5035a1a0400582c506024f340878183076e015a162c055000e03840628fed0c92104c005816382c60b5c0d5c50509cd0156340867f15e2105422c84691aaa1a04234867f15e2105422c800b00aa0b14087837f03061b8c02b40558d0219fc578841508b2001c00582e101da0b7c0288055013241dc4b085ab0c3a06ac164447f80723eca0d5c50d022206ac24582a70d0219fc578841508b2104c94a84cf02f627bca0884f106d64d9c7bd9267184111e601c8f4088d30f7c3bd44598cf62d8c02140218042009c3c2429d8d160a7469e82e52705114e33787a309f910ce18a822323964b3c62d908b1e3d109e1bb8223065e28aa20fc72b14a627b49fc89750ff50c66134837706660c62207c71517a50fbe53e873d14e23312056c0ad14fa1e5a1edc73d18710e9e1fa804a84b71cf42a7917d14f2115c3b1825b0ea50e4e8c588530f450c5e1bd804a8597072c90182cb24ca08849f9829b118d0b2e9018221062e4992096c38d025a012c3c2412d871a0b2c1c9812d1c350e4e165838d074e38740148e1505e6358c00687390d2e10342a3854b16861164217851121ed04b6165838d07b60e9c70e80291c2a1ce420a8417072615ec6f29205025a2fb43de885a87270b2c1c943db85960e341d38e1d005238542de874e825b04b48d942cb8d1619941d38b632562088c55382912396483400882a707be0b2c17286b5088e198471c8e291c622c346d943a787de0e9c71886651c720f6c71a873918710e9e1d38401954e012a1f7c3a714fa208a1edc3a706db1b041b643cb8d120eb62e684a4874f0e343c2439392560e36002818101810e0e29981e11e090dce786937b1e250d9639d81f3027e075a179c01f05e507c61b0836503e100de01b8a1d178d0dbe326806d16ca480c5fa436d8e7229cc157804a82f317340bc414587fa0c9c0a2812f269604aa1b3c4ad0a8e29421aacbb1001e103432c90fc869f506c0bf9272844f089c02543499e1e09d46e841db800a076a16ac73905aa218429742d58e7214bc8d9887307f102fe2ac85851e0a16b44ea405980861cf40258067114617442ed84a72866168c69f8c8908261a0c16a938b00b2011c05f820880b303141028058862f278c9d6814d22110c36348920303ae499217ec739081e14b217dc06301910bce00c8e1c85cf09ac0ef93c5113a14cc42786cd08650ae60028ed503023d2a155cf9f03023b7a150c5f9170904b62ee812c850700940108e58848312c4338423d880a0b9c4a2421188120b842f8420b8cd24bbc070800b028e122c4a28263041507fe5228efa8367350c21e8ae0832f3c4c0f08f1682c303bc788869f1e6503be34d91c081d320d4789409581a60ce40a98beb10ea2f02049c0e10016016c2e48375012900e60d986a30072024c0b0869d01d203bc39893670c62065c011928f1f31065e9b3863104d21a74209800503ea38ec7cc90ef277e09b45438d97088e084c29e8c1681df03a4030869d0a7a03bc537906504da203c3ed40ef8d3a060400281f501de084c8e08fa10436286c09b8e7881df07d40cb80ee82c3024c0d986a301d21a740b0801d18b2365a0b0c16112ad065e136869d03023e8438d8fa482c31cf494793670d3a18cc7cc40ef80e2104c1418633238103a634e84530d3a34646f64093979e00e435181b3012603a4398818102c207f40ff828701dd05860c08837122203be34e853d21263e92049c0390d4606cc074819712ae2c4434e9367160239e420a82110e6206044198837229a20b445a88fb11ca098c43e8093198a3e947f983750b92449c94c8e3b02c2133c1538d4481271cc420a873f04821a0c34e818100ba293c04987450f32157c2bb8571197a044418e80ef22ea365a049cdbd0e7e090420a8181000a07d454f8533083e111c0498a86832f00e435181b30d3a0aac3a08de881d32f3c34e80e9032e08f44ab8fa103fe07f401186a103020a8415c82870d021cdc9df8e3e857314ec59290db2126) (ReplayFast.packedGroup 6 0x57c209814d09cd024e0b18fec811b013c0268007011a038404980c5035a025a049c08d01c2013c10c80570d02104c1f3815f0f1e08dc4fb817b0391023602b867b0cfe0a3c0498057000a105422c808d0f0a104c1678413017e26d2046c413082a116402b80050cf619fc1478785016602fc07681aa80a73bc47768eef0c863baa027c67b009e015a026c67b00ae0134027c23701d5013605e867b0cfe015c1478005082a1164209802d078602643c2804d035206d41f283e107d2013c06180bf136a274c4dd89cd1ef61dd41588f32809f1e14084841508264e9c09385ef0b16167c05f89d113a626ec4c6876f01bd013605e8415022a02a40298057000a105422c80bd01321e1433d867f051e1044340841300160cc4099804d02562a340f7804f0afe023432f8555016602fc4e389c90832272a054c0bd01324e9c198813280a7015c002841508b202f404c87850826014c09983df059e104c0c54053817a002c05481470b3a014a054d3a700ae001420a84590f0a1a04003867f082644642bf8639015205cc0b3818b817e26d44c480a7134505ce3e781731d3502a64e789a70152262a04cc0e10362086409980990b4204aa05ec18b02be058c209818b02be27dc070867b0cfe015c147841508b2002c05e819d043204cc0bd82370391067633d867f00ae0a3c20a845903d5057e33d867f00ae0a3c0af418b88260b3c20a84590cf619fc02b828f059200143c280bf136a1dac08481d3005a08dc07589ab067e0b4410b89bb03ee22920b3c67b0cfe015c147841508b227943fc411587c604540998147223104561f483e30255030e0038413001613a4335850b0a0a221a05ec00708260f9405e80c30c9204542a984e882c7104c16780e113ee001c00580c50c92139c33785050a0e4bbc8b6837082bf105422c8007001603847f680c707ca0b1c5c89295042105162098785059e0b2405980bf035626d4076c0ed0c8604962758f1081db0acc78d40bf817e0b5c78540bf89ba135478d40b38592104c167878508223bf446185611369027620a8411017d026620a8007018e04cc320857e812f1054340800701c22abc0628219068e1912049c41508b20b2202bc00700aa024c04e8057012e02640708219160e02cc0708219082a116400382c7080a0b7c0b140b38d0219fc160817f0601026601c8cc5000e19fc351809907ae0f7c19982611f65026620a838d08263af40ac81b7134e30240c88792812f024c351805500ae025c340830306d60bfc182809d012600e42098cc5082a3d0476a8f3f1cca0264013849c812f1a0418182a3000e002c1c380968133104c15c8f3f1cca29547144057813a024c02a84150822104c1fe805701320c3c1b08357071a06dc2ac81590d463af44d389931382275c08683c080af100c20483fd0126104c02a8cc5082a1a0417f830106520d641ae805701820e340ac8399016603b409286a321cd04964dc89af03aa26ca076c4151eb902ce1c684150d0219ec14583531eba10442dd84150822156420981590d463af429e89d6813b0154340809d028a0c9c04c82fe813b1a04003867f013a0c0c1808331016633dc12f40b3813a034c23f8092813b015404e811b01250276003800b070e0df404bc10f01da09fc4a2409388260154662841508b210440058093024a03043c28097028a02cc04e8efd1e16009400088650d3e3c740a983051fd214f4082820f15f2461204ec055198a024c092841508b21e140058097028a02cc20885c5013a2dac77d409d8166171420a8459000e002c3bb8c3d0916124c787853d02be02741318257051607cc77688f91e2d057e1d981670316275a059c41508b2104433d80070826002c77f8f0d1e3213540128b6b106e3a6c47d8381071611ac64d810f09163c84499825720b9025e3c2836b082a001c2098abd050606440af8f0d1e321354504901f105623ec0ba901508d602cc245809682bf104c1b58abd030617145c1412581260154003800b02be0ffc0ce820b09522e44092420b81c2001c005823c833b024c0af80550d020bfc11c8409080a038420980070392058c14d8fed018a192428384e682c703840058944824b03840038125155d057e340815f05fe015e02b835b06b212a202bc3d70016423408783b100ad057e0708007075e02643338bab021d02661b0835f0951024e02a841508b21a04005830306020d5c049824d01321e14070821902be043c1db83b900ad057e20a845901321e14340830301c2086478684111dfe0c041ab800702c62af45578a8b005206740af4163880a038420a845908223bfc3408303000e002c1054099882a11642098f191e1a1354012868106020c1420a8459000e19fc209800b14c22dac7f288fb0b5e3a6c131846b1846122c076809881271a04180830506060154662841508b2001c00581630b8a0b1455e84690936024c3c2802123fa1d0c3738fe481270d5c070821901262aba10cc007043112763a18bfb1fc9126e20a8459058a2af402a8cc50ef2058a234c41508b20732162c055198a058c20a845901a60b147698eca858b034c20a8459058a4a4a049c411082a116477d83050cfe104c15382c1033a3bb4676809317fe122c78b8f0f0c1a0dca162c68106060cc4069830106ae105422c8411058a3c1c99b84cf09aa1e147f6819d0ace)) (q (ReplayFast.packedGroup 6 0x60c2d7857b1af602141798e1d017e408a07eca2f0a8e152c39a845d24d20d544ee8f0f02d203f46e88183050620dc47d80bf12b103f622e8111097249a2020c01b0a6614fc76585451df626042458f0d235645140008869126a211407e896704c61b543e98f1702f2060c0208f1081fb15145208ecb0a8a14fc299801b000221148d588691df63c34787898112ce1b7c03cc141028d01062a2853f0a66006c41b88fb000221148a28935235621a409b869b1df63c348e086890e6a050403c8ecb086226044b384470916098c36f8c19008211ac60a8f0f05b2135c0954079803620dc47d830914ce0404a0e840d0b5e004c23680791ba103be6c58bdd1ed1032678886cb01dd025e12a84b7012d013e39d904d009d027629d92bf23e9013e34286bb036a25d4852835709ea14dc39d8395009e063442187c707c6027406483b702760bac18d82930b620782064c6fb0dea143c994409da14a1aec1ca873b12ea0d5c02788430f8e0f8c17b839501a625d4852835704ae1aec0da804f008613d429b873b06f206041c1809d058e043c64081230ab2014c487814d136e26c44e1409d86f206041ab86bb080a0c6c3f283c512f61f1c25d82e505e2488c9f68ffb0289013e07e838f2052001435d81b512ea42941ab8537072a027404580d314b2043c0eb8183031a02cc1c185af0bc64ebc02780050dee122c0db404f85de0b94178872503de139c00180c9009d06de236896303923bfa04ec6bb071e25d485283570e76027483081d7043a06f204ec1b72052001439d809c839323dc8038b72836f1aec0da90290ab20e3c4ba90a506ae13d429b873b072a447c0f983650f0e043c0db82e1037b1bc40f741b7800a1e141c182cf017e2fbc5ef8c07047e3dea07ec38f12ea42941ab8011036e03f40f9848e81fb03f4814838f000a1cec8528a0320c2027604e9056836f00441c78975214a0d5c045848e831b1aec4ba90a506ae1cec1ca93e90f9e1f3444687eb0fda0c6c348816f031a0044247416f872a05c40b780630c960fdc0698814836b1cec1ca8aeb0bd20b543e641b1800a0c6a0d7c495035b14f428c81ad06e616bc2e184211e2e237c47288b110da06bc3c2806312ea0e541828bba835f305478841ad8e7e3374670853d035a3b2c21086d711be3c5c4588975072a13d41828eed21660e841318d0d1e1d06b662d90291ba2172c78b40218a7a30f450384950042006c6e880531af506ae00a85f70e6a461c34b8311081a043c247854b046207bc175827d283e044412086710bba1b1a0d4c0730759062e9c086b282f723fc2448832825b099c0964173876e0ebc328412d8052464a085d3c90b0d03460c180391e7d01ce03980d1028d026e0bd818280e717fc2a7941d260601cc3d28c8500960e1432e81cf013617ca068c5ff19f21a4c190879904b5026e33c8ddd02e501ce39786930a9e04b4039818b01a229e429683410bfe18e408585f30b0e293c2d1859f013610ac3b186db230d067673f8d9d0327006c556410b8216012a068c0d11b9e08a40c5807311fa1cbc349854f14f214b42ff84750bb611ec025842b165a24820c5c073141e03420b9c6930a9e064c068407380e604b40b5d2331e2d04b60398cf902e62d9c2a7922b0d2605ac096818b088e10c4214842b198a012c2d783410916060c9d4817a8317062c0b5840102d604b40ce848b02e617e441b88fb017e11aa0cec16b025a05cc5b3854f245646f48be8a791302004c2af85af198a012c0c185f902f613542228ff108dd062e0b581730802060a0b9c54f259505ae1a0854f0e5e29e429685d302d6115c3a9416b8d2611cc53c85af14e6153c9158015198a174c5b388fd0856130c33980c902d6060c0b9817b9e1e37445b78eca82e71a4c239801511fa29cc2a7842b0ba62d9c2618a790ce60324915816b0e5e14b40638497091616bc1bc8d1f030611b40b9946111f505ce6bc80f11af905ae15d879480e707ec351854f0a7201cc18f41678052482a0b1c137262646aa0b0c4951fc24874305415f8d363c8a0a6ceed1dd635e472a88cf1de1051e9b3816082874e8c77a40af8b1e02ba099c2a11e2104ae23584f70da5049e0de8508822b0dd474c410d8d363752076c10f04fe0d3a070c5df035e428a06fc2b10c2d01360268c9681af10f441b40c3802a1a5c034839109be15441a640bd8d363c4a005c00b00da1b1412e941b24e64b245c8837d17b20b32059cf311e2502be054873d01e902a635e84ad04522924057811108b60d9a04ccac304da14d204bc69305261c8412a409386120b9a046c273171a108446f884b1fb6476c8af8245163a035c86e83c71a9d022e39b87f080af054c30080d280a701349df405180160134004404f82e219d40b5404d801600b4209867f0cf6104420a845900ae074c002828f009a0ff41a2823303e24d540f4935109520144131808b0ab23c141ab836315ea1e144cd89b7137a263c4d689d9038a0f34168881b0b32085445588a910f6209c0a1839f0042483c029404d80ae001420a84590826013404685850b5a013c3c282cf082602fc4e6404f809a105422c8057000a02342d68585009e1a04003867f0826024c1f383e507b2057c04b863b02e6276a04bc04d082a116402b8005011a16b42c28abd01c2013c10c89bf01260f944d2810d1322) (q (ReplayFast.packedGroup 6 0x2cc1848adb010e22740b5884f1fc2023a05bc0b70065021e13a88c88067051439e809d1df601b40c180330f0a39640f48c39106e3c3c47d86bf15e23a646888dd10f4e41cc145816b06d6056c6534033813a3bec06a8033013a347c0b5806d0306048c6e88349010e058474c4087813a01b40c18f0f092637441a4884d01661cbc58a83050ab500ce04e8f0f1a3e05ac03681830926105476593d51af61cf409e8dd1167621440198e9915e2137c043940b020d00ce54780330559035665b8146813b051c580869b1cbe00a404e8a450e7a105482a8f2b0e7a01b461c8182813b01b439e81471602328403980b30d361054344903d1e56397c0b587d3013a005456281cb081a34946bf409d80521a2403980b30d363b441848b031baa004c20685330e9628244aa406d843201b404e828d02d603543628413028e0f4448786890b0643bc62681ff0b5e383c059836b047e1a6c10f8f0e847f3cac10fc8cb193a2c220afc56d028d027604e82191e1a027410c815e81ab1a1404e821901aa3c8c20986c5043d08f6347823284731cbc2a487670b3e14b206ac68501a9087e34c890f1e4d08661b78226813b086404e418b843e062a10cc51906de010a04ec06d172e05ac11c839106d608643628413182202cc04e87d304661a14635409d8a7640b42d785c7090e30a474c848b16ba027465a8e4c84730f2439b8146843307fc34482188467243c0a342199d42051a10bcdd1093e3c3a10ac6651e550846111829c84170034165409f813e0522083c2bf020d07ee3958a7483cb19dc3fa40f58d161c0a054c0a901e902fe05f81e483ef1a2473141f18bd6342a0f7c04f0ddd07ae00e82f283d3008c14141d5871a09ea0e4c01308f906f60398298836f00140c141b580a60e9a0d7c0a10181065e4288bf083231cc4059418da43e11b209fc13f04a106060218eca82ff15bc6bd403382ee00cc03e417990fa21fc25041698a7e1f620abc0050302371a0aac5c5163e12645b6414f8b92387a03cc6850d7a01e2095cf0d0a7a0554003c4c9000d03263198146800f125478b8007025623c446d84210a66065c29d80c88257013c74c880501933c3420a80c8800f12542338f0f029e11b400385af1dda09cc0958935126e213c41c8d0101022c7470e817502ae0dac8fd8e988257119c0038eed04e61254235812b0da5053e4788147092a236c210853326d6111c4978f0f162615140594007830612540038f0d029b201401ac1af1d31001e0038735028d001e0c18495000e11b42d7846b00e2053c78780351e1a14bc29892110a66237c492814d207a3c5c78881470e02327c5c686d11e2609d43e8830b1d950536787814d04ea1a2c765414f830612540039054829b1254003846d0b5e11ac0388f0f006a3c342978533171a04ae3808f10806b11b42d78805084a3a6478b8069079e0e5ca178171077e187c4ae86ee800f11b42d780070d0210547868805084a3a6478b804f079e0e5c7878263285e05c43e88175174a1b52010c0f31df6119c0828e99035a122c01a80211e2500d60798efb08ce14f40828e99009e3c5c849890711b6219498c812b1d9600d4486412b91b64c6422389230a7a0c245108749041e32aa082c0f31df614f40c18519025602cc1b98b25234e27f4806848d0922241c4328923006a3b2c1848f11233604143a484d70d9d00d622a8297060a041401a824b1af504ae0798efb0a7a25dc07980211df5014602f925320e636fc74c812b00a235ec179801b02fe102c72c4021a52642a40a78f1702d23a640a68183004205ce10d8e5882d33c448548ecb1b7e3bb40b486311e1505a629e872b0b86424c9f09365088e2c3c387820f050d046674c804f1e2d03ce0b48f1702323c344b581830b8603cc1ea853300261044290817321323a6208ccf171e221a3c057807303060464776901d1c3a02fc34c870d1e2a021474c416988220322079cc5d1c3a02fc62e818307aa14cc0798f1328f64d9478b40f398ba060c0b48e99009e03cc78b41738a3225ac0c185c5121622c42378013082202fc7ef8e1c82d30f54299851912d6060c2e285211216104439f80c912d23f6c78b81191dda0dd494c8e8b1e2104ae07f818325ce04ac77d414f850a2acc0a740ff81fe3c344b581691df503fe07f85af0a023b2c35e85e51e2e29a46528eed06ea048c70e8b831cb2225494941698d7a0184a4c8f13029b18c40a3412b8a32004c4b5868f175a060a091c12302563bec0a68f0f02d23c42095c073025602ca0b4c0531af6006c0b483db030505a60298d7b00361cf420a928f0e2e3bb478986990d8a43bc78a41559e163c443199290829b014c6bd841502563c4c78886991e2a1b2c3a287990abe476465e41459602051a07ec0b3028a3b2c09580fc828b017c20a90c881fb048c02f87571c3a03f40b981311e2e1cf40e98a711d3202cc23381450fa605547874131904204c4a0e41459c3a3a648248191059e02fc5d340fd80be1d5c78b873d0602156c1b58e9901fa295472c412b8256407477d412b80a635ec38b81239cb203f65809292810b01cc0598735082a021420692e50026003c00a8e591ba235ec765801b06122c5c5818eed26563c3a042c5330a8e03f46bd80851cb2040603980b319ce2f6c7658305002a072a07ecc5101fa3872042cde50bce) (ReplayFast.packedGroup 6 0x26547af41c180220a420dec2bb0586043a0ddc05520a506c63428a1e835f176c11741ad841e32ea0cac41523ba052a0c6c0230b2d062e397807303061a6c52281470c2635fc3de8dd50abe15c42bb80530f0a02fc3978c3918be408c79584470b5e1ffc796880a82e3060c539816a82c313fc2bc85b282bb008c79c80391df504b609682a5029707a42408784827f282459d413d807207fa09bc039026a2c446e9411d8be650fa050c4ff037500ae0118ecb1dda048c77d81351ba1009e011802b153204b401480531caa395c09a8db48047001c08e80070d461a740fa8147160239e401384150e7a415401180ad00ca0284620813e8143001c39e841503ea4154351869d028e2c0473c8023015a01945cb8107000a383c6cb8213029604dc0508073037a3e84613830915222a8411d840503610286003873d082a07d482a86a30d3a051c5808e79004e04fa011c00726ce04f400380a1071a008c00281af0d3a1a8c0ae841700e60fbc7d08fa506122a3c660848b1801057665b8735027a001c011813f8d3a1a8c6838d16827b001c08ec00b179d04165e7800681fb345c00340ed895a318a005c00703ea0324003800506f204140ed800b023a04f407e813f1f2225cc62685af06d6056c5808e79004e2bf46f6810701d9056e9b38006827f001c0ed8fa50b8e298c7d08ce526cd04f692a8006823b041400380fd0239002e08286c5082603f471d800b18223e8208eceb715624d9a005c007000a0de41848023020a3e640fa8b0319823f946f68d9704c6002a076c37d070e03b2083c3290f3a32f2082c6a3000d03f634e800681b70cbc181409b81b60f747e0853080fb14b42f993dc800f001c04d807c81d319c42bb863c81ab198c337943a800f000c003807d0c9a480c5b2810f057a0e1c32781e304b1030e56e8d951bfa367205bc01f003639d2051c5130e51026e148800680fb089c003405580aa1a2c1118d3d2616114c8f740558d16062c9c0930b09f900ce2e1843f2045001e02a8033000e01b656e81fe80ab00cc03680550676028c66280070136060c3bc807d0436051a051c0b700aa0cec04d816b0e6200cc03681830722156c65093cd062607340e880a327cd02de03687850066001c0c1809b16f205aa04dc033000e01b40c18d1f09ea1e143bb8cc48123237c20e8087887a20b202ac055006700cc05b8f2280ab01540e680b3010e02440368007017e1e140c1809b0b8a2da204dc007010e2d5a048c0070122026c5ab40b78d36001a04dc06d0306171404d8411002a438a04dc00700da060c34d8dd5156a3c0a048c00700da060c0e08b57203a1a6c7818b271e55021e048841100aa021c00a93e2812302cc0038811148a001a043d2fb000d0156003806d0306015466280698b8a024404d8d2080ab13d40038055003e01b40c1816b0b8610fc003806d030605ac02a801f19b50156034806d030605ac2e180b300aa021c3898ab51afa01346e9408780da060c2e18007010e3314048932f01371104850409188862a92043c0070d3e0e440ff807d18ce034c6c0407d9572001a02ac16b016601b40c185c300aa1afc0ff84110479015635f81d3000e01b40c18ab50a761a6c56c8055198901a6036818302d6170c0ca800680ab37546bf8055187608ca028c09102e1001e04d8e9900a205ac03e80071df600cc786808700da060c78880691d960e44398855b279a0c4c05193e703a21e146798c670bf1028e182826303be22748049093028e14cc29c84cc80d3026c74c8069000e3bec20890fa8137001c77d8087067601b40c180331e1a01440b585c300fa001c77d8c350135014603e8f0f00663c3403681830d86071c27a8dd11d321264028407d810e00cc036811d00fa122c0368183000e3bec0198f0d02d6028c0018065216e14cc05f93648147001c77d803300da028c0ac80b701e6374474c817703063c342e286bf0822021c56b8009001e35ec0f5801b1cb2030c590840b13e5030e05b80071df61044004800f1af6006c72c81eb0d7e021c1b5825f04c20a2420581d0816f01b40c180331e1a028c74c85c5000e3bec0798dd10d7e021c3498afd06d62eb400187311e3e097c1308303279a1472051c6bf189e021a03ac4110012003c6bd81eb003601d472c407d800e3bec0798dd10d7e00cc786808700a2313c74c405180da060c2e281770e8620140c688f111ee098c424887f00fa402c0ae836b01464b843c24007810e00cc786806d030614f404e8f0f00a2001c6e8409d8a7a124c60581ad1d31021e0198f0d00da060c05980871ba2023c77d809d0916126478786bf0d1e02dc49d804f1d9605ac2e180e8816f01b40c180331e1a02cc0438dd1011e3bec04e84991e1e1a3c35f848b1d32171407488f317363b2a04ec0331e1a02cc29f806d030600cc786809d0b7e05aa04ec0331e1a02cc0368183208a3a6403480871ba2023c77d83cf072e02740b885af208d027620883bd21f607ba047c53b000d021e05980331e1a01b40c18c351df6021c74c81ad09263c3c010804f0b8605aa043c1830b8a2c9c0828f0e806701b40c1809d006601cc04380fd1ba1021e0388033013a105439e80870d2e00540e5840d060a0c4429980c31d321c6400480650f0a17e40f48b71027d021e0368183013a02dc787849900e23b2c1a4803300e6)))) (q (q (ReplayFast.packedGroup 6 0x29f407380392832022c39e81f900ee075c0b0811d0262060c059804719321a6c0008f031afe2114432896682c302bc53e80e700722c0455c8046823b02bc53e80e700722c0408e8046826318cc057411d80522af206dc73d0cca047423b40af82620b6c39e814702c202bc332802301062a8c06d804b070a2e64192839302ca14cc981941d03c617cc2ea87530c7203dca2584e715564b7a0b2c1470e7a036c0b08083008e371c55180e702ca042c7478daf19d23f4a0b2c1650d3637046738d5c82cb267457340db8d1e005490180da82c3058451c8147203a012a057c0af02c304c416d414f882a1cf435e85b70d05038635e80e10096016449c4131808e1cf434f869b0262051c4e28685154606d405d8db1029e480c00880da829f1c5c7734131808e1a6c34f873d082a051c4e28e0b0d0a2a8c34180bb0d7a00a464c895a816b008c05a8ef481cf017401180e71dea042e34d804681cf011c0118a7d08e1038e0258dc901c50386186820b04420b0c75140db84460abc82986d91a7902d653e8f62808f011c02ec0390319011e02e8a7d01b6011c101895a808f036c02e804714fa038405a8a97255d02d6025805301c6407453e873d0cca008c05a8d370b4a0c9419785d104ae06c43329429110a0e8a071c04b0e7a1994011833501ce34da070c04700ba29f421385011472038206dc05d008e29f439e846701b6109c6988a39017a038655180b481b7119c02e804714fa1cf402580e101c602f406d8109018b0dfc09780c5057606f419287de818b016c06280cd01ca3824a1f41098e7a02f41c28c8081c7038402e80470096016c02980e701fe0cbc0848c8101c60aec583410980ba011c025805301c203fc192832f04ae29f4332873d082a039c011868d00b600241b582f507320ed43b2810904120a9c1388079086a42c2084c05b15561aac9258b0681ff012c39e86650046501c15183ab061e06f41cc8ca9040d039e53e873d0cca008c3ee833502c207643ad840b06260eac085940b0731038602e8047009640742338a7d0e7a199401180e1016a0cd469b40e180ba1cf4070832517310386070805d14fa1cf4023804b203a036c06a85a50baa177c08885a307264c52070c73d00ba012c06d80bd14fa19940238379203a014c02d880d041e30ac12b80e1037a081415140e18e7a03542d285d50bbe04442c5846709ce16bc0a880cd25ea05941d1830503ba227413882db1fea11bc054846d09e61a64385870f09ae34a45828609179902a66cb87171f4101e60119132808f017402380e1198a02a4233804701ce0e8c332836b14fa03fc0398379021201e41538209041e1c44307407980f22ecca368fa88213008c7a58dd91e92053c7a240ff8152119c02380e70096501c1d1866500460cbc1cc83b1076a101439e87dd0b220dac53e80b50d1a01f43b283790a66153407f8209054e04247a58dd91c423ce2084c0a914fa199403c881f17663dca03ccdf30b9201e207fcaab045a1aac37c936d142e032a073c3a30cca008ca03832f07320ec439e87dd14fa109c8b580b481c3017402380a908ce29f439e84150d0a2a8c34180e12406109c11180b51a7a1b640cd40e180ba2a8c18280470152119c53e8665009633141c28a7f063a0cbc57680b506f2020c0ce80e11766355c0c98db881c3008c6ec8e651ac2360a05ac6650f7d011e023832514fd011e39e80a908ce02d402580db082a426453e80e7080a4fe418982a3030e0dfc1db83bb0726038407f8047040a1a1498a8d3d0b46202a023c2fb123a03dc023820881ff119c27387210211039e39e80b50096036c03180bd14fa043c0de80ff074604bc06280e717a904be27f92f5147503fe10480b5009603fc53e82f501c21cf406d80bd0046416c19182ed05f6139c084c66503c6141498188210df103fe39e80db00c629f41d5822513d20bb432a82fb25ea50fa06dc0bd0fba0cd46e481a7281e0a8c74340b58e7a02f455180b4817b0e2406d40b58cca0dec39e81f90d22480c53e81d7043a07b40cd81310b4a03542ea84c50df22e641f98208815302a410180b4815302a453e8cc8815302a405aca7d12b502a601180a914fa44ca054c0a906f21af439e82ae81531cf4332803d14fa019c0548a7b045e02d413886bd00ce04bc45140b58d7a00f403388a30b5e1cf433281d3015229ec9688a7d0212005c02c8a89090a2484153848b019e01e41359141290501e66f98df1116e37b202ec0791d96051c0118eed0cca3c5c05a8dd1024602b444a8e59029620b405e80d1130a3a6402e87c11e2102f603c8ecb0246051c44a814b0d7a099407f8e98816b01e4765814700463bb405a815d026a18cc06840b580f23b2c0a380231dda199478b868f015e02140688bb31d3101e60a386651e2e1a447888b011cb201e40db8319017a07bc6e881f51df6005405a8085039635ec74c83051ac107d672c85451932511c0a5801b0b9235ec1528e9883df051c7888319017a2c0472c8a3908aa454c0ae83051a6635ea097c75b025d07a600180cc83c7198c44d41df86360ea2013c14b004e00aa097c1af0ae629cc011812f0e7a076419a8146825f17442ed81af0ae629cc39a92e5015250cc097833f097d050e011814283b7060c3c280bf004a45ba0e8c273093e06143698447081d071e1fa826f1b12) (q (ReplayFast.packedGroup 6 0x17a434f80d91ea901f603b8025000201c403e80231ea101f600480230d363a9c1f8806b0a360d4434f8f6314a60bd40fd4077893e01dc20e802511be22c403e86a327ba16bc6a18925000201fc343827511b21b5418287d1284901fe0118ac100fe3a5c1bd8e9480ff4f7400480232456179c54f92b480ef009424f8023089a01dc3e880811b0e01fc36a826304ea092c76b408180ee00949ee8009082a1a1c0408a9f0f6e43ba040c02308e101de012802300ee01fc8f2847080ff24d47fa807d8002008c03f4077804a0004011807d1fea01dc03fcea9283a008c2d785e7276a3d4a03bc447093e008c34d869f00ed01f634d802500463d840118447089a227424f868716265094182938f260e008c541800507ea3bd203bcb131ec5016631586350f61009624f8273004a2c64040884b010d009602c849f0002146401289e1126a238c414841c804b1814139849f00ee045c2a08979115a20fc03e841d1352061446f80251096149c8ed407d822e25e44a1883f12e22454447849f115a09cc22482e900fa2cbc8ed884b109e212441688b5126a23c40128029086e10ec58e86d312b20f1c07d85cf033e1c1c469407d84e601f445a88af14d624bc29386d280fb09cc95b82d3014a03744199197126a4374369407784e6127c03e91db00ee26a436980d7126d01f624f884b012101de24f8077083a01f403f8b1c80fb127c03b841d00fa01fe41488b480fb1ea43d5849f00ee10742258273256e01f434d8b3880fb140c40c8605038a465c05580a721ba251c4208a61087218da03bc2dd093e237c47288e31fb6083495b8b1d078e00e486e893f117e298415a405984e6127c2108b8d11be2394471884b23b6083401c808d008f29843a6402794e61734965803f0a6622f406040018d3e011c5518047004e000400480590e7a29f47e88e9304e600a4419914d126a07447744059808e29f439c8047004e002402c8e8d00ee00940568a7304f23a1203bc0091d1a1ce461c836d1d09016639c8047004e00240148833106e22d4472805906da184c7da40598e722b7c61c92b7132a14cc15392cb2666368a023c0470002009c01c816b0e72016403b814b04f205c203bc059004e000401c816b0e722b7c61c85332596060a02cc001004e00e40b5869b0429011e01380090e7a00e40238183160209e479740478002009c01c816b0b7a4302013c0230d4647b4551802706da29f402c80270e721a7c0234059804e1ce400480231e9e399c0148612808f008c7aa813f1cd5009e3518001004605ac53e8f64800300042e481b280031e94011800100b2009c351869f15463bda013c7a50002016401c8027008d016639e8023112a0ce42bd81d8808f002434f8aa31e5d009e1ba80468003000403880090046009c02c849f00ee001472a8029115a46bc6bc844701ea08dc34587e7049501de000802700b2127c01186a31caa334c0b340598012008c5a8402786ea009c023c273093e2c7445a884f1fc1009e01c800918d1000639e8a7d004e00a441988b5008e000494c89a1046a0a9c1318dc70d16088c52340018052000446d882d10961a7c0048023038e3d7c5748ed8808f29f40118a25005220cc45a8a7d00120dd458e8abe804f29f405d4009808e1a6c057807d00ee009c0238a7d084e371c073873d017a08d4427895b01ce01dc0138047084e371c135807300120c5c34686bd0406019c4518a7b00b203840d7848b0eb601fc0678920817b02bc004814f1be902be03b802714fa109c00480471b8e039c0578135196502be03b802714fa01cc16d407d80ee01cc01384270012199418b8047082a038c00b80c521323314416887d015e01f43b08e711b1e21dc2e4887080fb02bc0238077004e29f421380e3018a199418b800900e6005c9688415213220dc472873d00fa14cc6e380e7026a31ec6ae40af804e29f403b8427062e0024039801725a2256a004c027008e29f400480af0216297a004c02714fa01dc213831700a6038c20a805b0012039c0238467017a036c07f832f014207a415382bb19020dac12488b50d3605ea062c01f005235c205ec02714fa01dc213831700a6038c39e8109017a0312013c07700e6039c01c8047015e060c0968145004e04c405f810b1e0620dc474818a8263011c34d80e7007202bc0c1807700e604b40a28027039a19940238e5f1e06000409a88451baa1a7c0298f331afe06b4127412d828a04b403b941718561cf418a8319075104b60738077008e1cf4332802304c604c401f8377052a493c1b583d7048e075c1cc88b5081604b4419413184c6039c01c80af030601dc03981cd028a009c073810d8e7a4532057ca9700ef02bc53e80e7007201dc319818280ef039c01c80af14fa02cc08681d31602011c03b80270216397c781830911fe151441b8fe912a6239410787491aa24c6203bc0e7007202bc53e80b3021a2c0403b83d50a66042c72f8ce713ce35fa08ed01d0295043603b80af14fa039c01c810d14720732086c10d015e039c01c8a7d1486011a086c0af1602039c03b803914fa02cc023869b1b8e2af422a9153060a34cc6bf4077821a01dc08e80e7008e1cf467a8dc6821b02bc53e80e70072042c6ea4077815e29f40738039008e043403b80af023a04c433280e7007229f40b5810b1d3e3a746ad4077815e) (ReplayFast.packedGroup 6 0x2639e800101d20eac011838b214a0a8ca0380090d1231dc3ce81ab0635002600480270046055c00083ab07161cf41518143004a1f5c6e380f118d10096013802302ae0122011c00900460094363873d230e002401180250d8e1cf40138415240e1a8c0138dc70012009401181830d363cac77a8b111e05009601386a3000200240238f2b004a02cc02087a50fa6051c3a38027008e00041d5873d00821e9404d80091e560094059815f1cbe00a40a38aff0abe1e243cd80e900463bd41b5894d129e239c7ed8969163a232c6ea85af085a018413b941d1e06120c2678445089a35fc029886109dd0106012804702d617841e58040804b011c00083ab00e601042f081fb028d004e0b58cbd03f61e44a0a80b2800301740138001004647b40138001001231a40098001027a0004013805b160201c40338025009600a462c8db48097009c0258dc704da0432038c027000215bc013801f0096371c00080090e7a1a6c9478f2a80cf009c35180270002008c8f680010026009c52180010306009c0258dc700122c4463440138e7a009c025800100e60154351801280ab0fec1fe83310666077a009c001028a0004344805502d606a40c18253198a01cc05980090e7a019c00981c9081a0bf40cc83ed06861024615917680cf009c0258dc7000200240118099061242547f2889d0052213c72a8db5163e397202ac0270096371c039800101661a2400480230f4a015402d81410d8e10b404c8067212a009c44c8fdb0d36130457b807080cf08a400481f70d1205041948a2f010a01ac09385e7022206fc3c08e6108ae322a02dc001028d0156000814480970004345804b002a02c40e580550356051a02ac00100a9012e3458001009600440e583110fae015619981468097000400280498082011e34d80268083009c0048f2b1e0600946ea402b87ea13f403e8464800300240118aa314fa0cbc192805500960e14087802b07463094097800100e61a1c5be8081056e08e436392d100ce138c00b80c724f60394102846503c9000653e802b0e7a0cbc192805500960e1408793f9004e371c1c9804900820004107822d0d3e1a6c03b82da8003012c1c28a7d15461cf403f802714fa011c662800105b500ae197832514fa01540258385021e009c0118313009200ac238404994fa0c941c9805500960e141978aa30e7a0024344808300b500ae53e8325065e01540258385021e0c4c1c980271b8e010401582da808f06d4024402b80122a8c39e8a7d01aa1ca42d2802700f200ac35c81b508c60124258804680f3083c116869f0d3601de4e28a191b61010653e8325072601540258385065e2a8c0048077045a01e2013c04114fe009a020c02714fa010203ec2230d16139427e40418082009c00480230e7a2a8c192805500960e1403e81b501064ccc11686a5054e02041c980770092091445a82db097a256c0338a7b01aa50ec39485a30d7102061169333010606d41978325070a043c551873d0012008c3438b7d15da0adc3ca944508c208e436382e314f6044203ec027065e0c9402a804b070a043c5518009004601f4039868716fa073c57682b70f2a028411c86c725a2019c2718017018e039404484b1090501f6013832500aa012c1c2832f15461cf4004839300fa1a2402dd187203a01dc5c9808101ee02140508b0700b6019c598943e810b00240118a3704a61b1a040c6890012198c22b8a3b173a1ac421791a90a2e0bec544407f81aa00ae004872900561ae203ec027064a01540138aa300820de416d8271067a45140548a810012217a02dc0cb019a016c711407987261cf40048077172601e406a8b3c80f3168c23285070a2a198c17d93de80ef34f405186b680ab002434583f5044610cc69e839300aa13f40cd8513005501060138a7d00f100ae2d18464804f008c8f5802700723c42013c147001200e45808f0f1cb20104059802718b63b2c0918b8b0159009e01c8b011cb2002402080b300e605743438f0f0046374410b8273170e02b403b8ecb005622f40688533004e2a7a03bc03916023964004807302ba3c3c17c897d1af614cc00d8ade808300e45808e5900123c3c01180771ba209cc03e8ecb0d1650645c380ad025235ec00d804115be04040ae407d801200e47878dd104e6008c03e815d026e085c06888bd0a66507496585af0bce3c5c08a88b280fb002401c8f0f01e20c7434480851d320c240c98093001e35ea03bc0391602002478780771d9609b4091814b14cd01de00480391e1e2c043458011032a072c18887d70b6a0ccc78b87d30e8e20dc4aa40718ed602d201ec03d0f09011e0128009026a2afa012c0250a8a1a6c351807104e6127c2108b8d011a237c472884b008e476a038c0710b5e01dc2f386a30366008c5128a7d030501de000802300ed01c6000802300e201de34f8eab14fa2aa2038d41d093e14cc34f80710046105403b86571bca2b3c7174077893e14cc21088e1124e239444f8025082e1cfc43988610bfa28ec3da83f90c2a1864299800903e229f42d380770fa61d2c55b80f9166d01de0118ef9000a2b6c1bc4025804600945bb849f00ee14cc21088df11620094397807d276a090c26985af000201c40118e2d1d4e28cc7348029191901f603b80250002105c011807d0a4a01fc2f285e71d7e200a03fc0231292))) (q (ReplayFast.packedGroup 6 0x104478680090306007484c8e990b8a05e46a981a5201633fc0b5401d800a006400e8d7b005a00240c1878501be3c4200ec00500323bec0078007034500660008019190a007401f8c8301dd00666429203001e001c34b80150676088c8298d3d1e520bac09d832f2419003e0008009000a003c0e081831e1a3bec008809d1e1d004601085c30b8a0462007c0010022001400782911e19003e00480050032003c0c140198022001400381c1067602c40598019023a0e940b5838f119a3c441428699003d0066000800503820cec05981e71af610440088fdf03d600641d2816a80330044058838f03e62332007c01114720cec0294009800a001c007801900123bb200cc00f0012006400780050676316c39883151df6374478f853d06d609bc78782171ade2c7200cc001001e0014019400f8002003c002804a801f119c0068005000e0064007806b009a1a2c0228eed1af602cc78a80590c661cdc0458f0f03f23c44083810f046203ac6e8827305421e14028801b1cb20ce404f862680a300140038eed1ba22b7c6ed89fd1df60dac2d7801500a10116642803f1f4e366c73e801b0a7e483418e816313fa01140ba85af031e05b2026c76b001e01ac003804d0a660164901853d2346088c34581a120223ca40cd821118910166002853f016501368cd8467001a00fc026876b04e101362b59191121221bc9a98c830241003e0078467001a001474c8d751d72321475d853f007e393c00d88f4807f0cd49064019801e001436085370e760abc74c400f8002003c00280190067002478640198002003c233800d000a001c19d803f18b6000c0048eed1af63bec6e8853d0e663c5c36081390fb6085c0cb400f800a003c0598c8524f9003e00080050096119c006800f005a00140198d7b00323c5c3458c948067003c29d802d08ce003402d80331b3a1ccc2808d568067003c016805b0032321489a40198a76171c51f8375273e1b84228844f205a41b44858019003620643ea8fdb12d24a6402c83d3038500b600280071dda32143b6400f88ce00340078d991ede001405980330fc6006434b8c851f4e00047c980071e8e08ac64a8fa8801f00040028007005a013479c8efb1ed23dac0078f7300b71b0439d82ae809b001434b804d0826001c02d8eed1e1e003c005816a80b70054029cc8503750136000804b923e3c32016c0010d2205440258f69002a155c016404b809601340008691002a155a026c04b0d221af4209905905b5012e2808151000e00b479c8ddf0a7e1ccc7b9402d800201ba014c0010301003e2e3837502d100360008007001e007402481831e1a3bb477d853d00523b2c006868b049632541318f1711f240e474c4029800200740248f0d001e3bec01681830a7a001c776878519c2337402580b300523c3c5df8fe3060d00a6000801d025600a2025c1d30826001c77686871822325435e8f11028e3c3c5c58172809300e4023c0070b2d00b600e800f005a001c02980d1065a046c00080071e1a3bb466e8ce11ba23bec765853d00ba238c0208420803b0004024400f800e020c007801d25a2034200ec0010106001c00e84791e190076003808301a2046c0c488c1095a001c95c86a50a7214cc344808308223bb40058f1711f2375c74c400b8d8208ca003c007009600740ad80011499001e025800b00b6001c34e8105008e01347cc8d97066e37b2026cc350039011e003869d008e3e92025c01d082251e4005804b003a104434786bf000e011c02d86a1020a243c08f8faa8097007434786bf0016001c0238411020a243c00386a100b60cac6cd839d1f4d0076000804b000e4d9c00080fd000e002c082806700ca044c66285c500d2494c153801d0f4a05640dc804d040207f404a8266803b001c00580fd020a019c0898cc500ca017c29e8a07003a01345cb8d9c80d3001c00580fd020a019c0898cc500d2288c00282aa80d3002c082800701fa019c0898cc50b8a01943d281b9003a01340614067800e1a7436186bf1f3237f47d2406581fa016c0328b9f000d0196003800b020a12540338065020a001c36b8c3d14b633145cb832b18e20aa2033c4950dae075452d405b8002012e4ab800680670004021801525a1007e78a80391e91004e025801f1066254c01980670d123254036805b0d361a7c3518f3301920ce406981531e560c14009403380b61a8c0c1800100da016c351869b0d3e3ccc791806900660ce474f90a502d501b602d814700ce1a2402d804b0d361a8c038818326de000472f8f230e6e01b4564831d016607ec18140718096016c34d86a300e201a4019816b00da455474f407180023c8a019c04b003e00ca036c0011e460da472f40678002016c351869b1e46016c351806c80b7000402189650002010c55380010d361a7c7bf8add1db5012e02586a302fe0004025869b0d463c8c56e80670096016c34d86a300023c0c460845f001e293424590bb03b5019e000804b0d361a8c7918add1e06230429c817d1112122c2998183208a130202ec8b5113a4fdc6718d8d29060d2c1cd83c711a1016e0a3804b80021a6c34f804307ea25946d8404987ea010a023cd1f071901060958216805331646e8402797423312012ca150305008e00080430013109c219400180020eaca0387bb028e000401190a50e7a03a4004868718f1) (q (ReplayFast.packedGroup 5 0x252a007c001001e0014021800700923bb40148003001605ac0048ba3176633143988303063a3c7c189806311124ecc3168d7b0c463962001c001000a010c024802900122e8c0038eed04d600346bd80031e1e005400d8e5900ae051a001c001009200140218183001e00a4005816b000e3bb40048ba30022000c303923b0b5e0a7c74c85d7003200f407684e28033000402480050086001c776802900122e8c006826b026500460008049000a010c0068d7b030600a4005816b00122e8c0038eed04d6281432d81eb13423a62007c001000a010c0248f0d0052002c0b580091746001c77680b304d651b41848ad30a7e42543d5871c8017000400280490052010c0048ba3000e3bb41358f0d001602cca36830915a614fc39d836b0b5e4be482f93cd063601541dc83bb0f924f140b78e988017000400280490052010c0048ba3000e3bb41358f0d001e002c787804f03c2025c74c853306d605dc6c688b5109e21ac440807b0206402c01785c5001a35ea005c001001e00140248029008600245d180071dda09ac786800b06d60e546c680b91d3222d40aa8177109e003403d80311af5002e0008005009200a40218f110d2600245d180071dda09ac78f830519c6227444c8ff51fb6249495b800b03061264384400b8002001402184110015003e00080050086012439680091746001c7768029120a0dac04b928f1e1d00260048039008e00260008009000a010c78680111e1e003c04e8efa801f00040028043000e3bb401480091e1a0044787826d002a003c88580271af500567f2914d06120642007d01d03d5002600080050086001c02480291e1a3bb40c1800902d6003c77d80f308462f8478780b3177e3a62007c001009200140218183001a35ec030800902d6000436080050052010c0038eed1e1a4cec41b80c9028e006c78780571cb100260008049000a010c0c1800901923c3a004c001000a010c02480091df600340c18001000a010c0038eed005209b43648f0d082614f438d88f901663a64608814704d2107c54383050ac5002600080050086012401240058002003c00280091ba2101c6ab8c851be237a401f920d0ee636e2004c0010012003c00a8019003a3e0c24a84071b26088c01f80b7241a2d7c1978f93145610ca00ec015003a125429e80190012003c6428407004600fc00f8d6b1b3630c46cc401f8002105c2ac8407190a480c3458223007e34f40a483eb006e111c2d4841b00562394140883714ae00c45e4401d803200240068d91190a3e2c01f920d0ee639ca00cc001002a002400281831e1a125461e8034802b00040028019005a3bec19d80b3002a) (ReplayFast.packedGroup 3 0x1300020124002804300063bec0048ba31e1a003404780b300160dac0038eed00523c7c182853d0db900360008005009200a4021800300122e8c0038eed04d600340c18d7b0826005c00a90d903d5002e0008005009200a402180031df600245d180071dda09ac6c6800b001a35ec020803a80170004002804300122e8c00380491dda00a46c688b51fea000c77d8f0d092a0532001c001000a010c00380491dda00a40048ba3001605ac00184671766331400880631112003c6bd836b120a01d400d8a131cb100460008049000a010c0038eed0052000c786800b02d600245d184670b8609ac01e80bf024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39713 : (runProg 6 (evenMask 217) (s39713,get4 s39713 0) p39713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h50 h51 h57 h67 h73 h74 h89 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39713 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3222,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u51 Z956 51),Z4761,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u96 Z1646 96),Z5720,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),Z7020,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3447,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1125,Z4926,Z1125,Z1125⟩,⟨Z1918,Z6130,Z1918,Z1918⟩,⟨(R u113 Z2518 113),(R Z7373 u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3679,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5108,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u48 Z2048 48),Z6486,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2793 51),Z7592,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z695,Z3881,Z695,Z695⟩,⟨(R u89 Z1499 89),Z5261,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2237 u99 99),Z6816,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3035,(R Z7765 u119 119),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u112 (R u96 Z3306 96) 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,Z4802,Z1018,Z1018⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5871,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2399,Z7100,Z2399,Z2399⟩⟩,⟨⟨Z300,Z3500,Z300,Z300⟩,⟨Z1145,Z4989,Z1145,Z1145⟩,⟨Z1948,Z6266,Z1948,Z1948⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7421,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z536 u9 9),Z3758,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1383 u25 25),Z5143,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6587 u99 99) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2878 116),Z7613,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z747,Z4220,Z747,Z747⟩,⟨(R u32 Z1523 32),Z5286,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z6860,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u116 Z3093 116),(R (R Z7791 u99 99) u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3337,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4852,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u51 Z1784 51),Z5982,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2432 112),(R Z7144 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z342,Z3564,Z342,Z342⟩,⟨Z1188,Z5056,Z1188,Z1188⟩,⟨Z1970,Z6342,Z1970,Z1970⟩,⟨(R u113 Z2724 113),(R Z7470 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u10 Z581 10),Z3827,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨Z1406,Z5178,Z1406,Z1406⟩,⟨(R u10 Z2151 10),Z6642,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z2958,(R Z7653 u99 99),Z2958,Z2958⟩⟩,⟨⟨Z777,Z4496,Z777,Z777⟩,⟨(R u96 Z1561 96),Z5358,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,(R Z6928 u119 119),Z2311,Z2311⟩,⟨Z3147,Z7824,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3397,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1094 u81 81),Z4878,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u116 Z1863 116),Z6054,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2473 112),Z7330,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z380,Z3637,Z380,Z380⟩,⟨(R u96 Z1232 96),Z5072,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2002,(R Z6415 u99 99),Z2002,Z2002⟩,⟨Z2771,(R (R Z7535 u99 99) u119 119),Z2771,Z2771⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3863,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1451 96),Z5224,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2192,Z6732,Z2192,Z2192⟩,⟨Z2992,(R Z7682 u119 119),Z2992,Z2992⟩⟩,⟨⟨Z920,Z4736,Z920,Z920⟩,⟨(R u96 Z1604 96),Z5482,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,Z6996,Z2335,Z2335⟩,Z3182⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3236,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4766,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5733,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),(R Z7031 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z286,Z3454,Z286,Z286⟩,⟨Z1130,Z4931,Z1130,Z1130⟩,⟨Z1923,Z6142,Z1923,Z1923⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7379 u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z512,Z3699,Z512,Z512⟩,⟨(R u10 Z1327 10),Z5117,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2064 112),Z6542,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2797,Z7596,Z2797,Z2797⟩⟩,⟨⟨(R Z718 u74 74),Z4020,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u89 Z1504 89),Z5265,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2241 u99 99),Z6827,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3047 u115 115),(R Z7773 u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3318,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1023,Z4808,Z1023,Z1023⟩,⟨Z1756,Z5895,Z1756,Z1756⟩,⟨(R u48 Z2404 48),(R Z7109 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z309,Z3512,Z309,Z309⟩,⟨Z1159,Z5007,Z1159,Z1159⟩,⟨Z1954,Z6290,Z1954,Z1954⟩,⟨(R u116 Z2671 116),Z7431,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z557,Z3762,Z557,Z557⟩,⟨(R u89 Z1390 89),Z5147,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2130,(R Z6595 u99 99),Z2130,Z2130⟩,⟨(R Z2890 u119 119),Z7617,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z762,Z4240,Z762,Z762⟩,⟨(R u32 Z1533 32),Z5293,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),(R Z6874 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3109,(R Z7795 u99 99),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z180,Z3372,Z180,Z180⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4860,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1819,Z6002,Z1819,Z1819⟩,⟨(R u112 Z2436 112),(R Z7168 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3596,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1197 u119 119),Z5060,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1974,Z6362,Z1974,Z1974⟩,⟨Z2734,Z7489,Z2734,Z2734⟩⟩,⟨⟨(R Z612 u74 74),Z3832,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1419 32),Z5186,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,(R Z6693 u119 119),Z2165,Z2165⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7658 u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4592,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1575 32),Z5383,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2315,(R Z6950 u99 99),Z2315,Z2315⟩,⟨Z3154,(R Z7829 u119 119),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3417,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1100,Z4896,Z1100,Z1100⟩,⟨Z1873,Z6074,Z1873,Z1873⟩,⟨(R u112 Z2477 112),(R Z7339 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z386,Z3651,Z386,Z386⟩,⟨(R u96 Z1241 96),Z5091,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2025 u99 99),Z6430,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2776,Z7566,Z2776,Z2776⟩⟩,⟨⟨Z660,Z3869,Z660,Z660⟩,⟨(R u96 Z1458 96),Z5231,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2204,Z6766,Z2204,Z2204⟩,⟨Z2997,(R Z7734 u99 99),Z2997,Z2997⟩⟩,⟨⟨Z926,Z4743,Z926,Z926⟩,⟨(R u96 Z1608 96),Z5511,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2340,(R Z7002 u99 99),Z2340,Z2340⟩,Z3191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3260,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,Z4774,Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5746,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2377 112),Z7035,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z291,Z3462,Z291,Z291⟩,⟨Z1137,Z4950,Z1137,Z1137⟩,⟨Z1929,Z6162,Z1929,Z1929⟩,⟨(R u113 Z2555 113),(R Z7393 u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z520,Z3706,Z520,Z520⟩,⟨(R u89 Z1338 89),Z5131,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2071 112),(R Z6569 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2807,(R (R Z7601 u99 99) u119 119),Z2807,Z2807⟩⟩,⟨⟨Z735,Z4100,Z735,Z735⟩,⟨(R u89 Z1509 89),Z5270,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2253 48),(R Z6848 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,(R (R Z7778 u99 99) u119 119),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z147,Z3323,Z147,Z147⟩,⟨(R u116 Z1028 116),Z4817,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1762,Z5943,Z1762,Z1762⟩,⟨(R u48 Z2408 48),(R Z7128 u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z321 u5 5),Z3521,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1164,Z5020,Z1164,Z1164⟩,⟨Z1958,Z6310,Z1958,Z1958⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7453 u99 99),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R Z563 u67 67),Z3813,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u89 Z1398 89),Z5159,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2135 u73 73),Z6602,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7627 u119 119),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z767,Z4344,Z767,Z767⟩,⟨(R u96 Z1547 96),Z5305,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2300,(R Z6879 u119 119),Z2300,Z2300⟩,⟨(R (R Z3131 u53 53) u57 57),Z7802,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3380,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1077,Z4865,Z1077,Z1077⟩,⟨Z1833,Z6022,Z1833,Z1833⟩,⟨(R u48 Z2458 48),(R Z7303 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z354,Z3616,Z354,Z354⟩,⟨(R u32 Z1206 32),Z5064,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1981,(R Z6386 u119 119),Z1981,Z1981⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7497 u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z618,Z3847,Z618,Z618⟩,⟨(R u32 Z1430 32),Z5203,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,(R Z6698 u119 119),Z2176,Z2176⟩,⟨Z2982,(R Z7663 u119 119),Z2982,Z2982⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4640,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1579 32),Z5455,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,(R Z6962 u99 99),Z2326,Z2326⟩,⟨Z3158,Z7848,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z247,Z3427,Z247,Z247⟩,⟨Z1104,Z4906,Z1104,Z1104⟩,⟨Z1899,Z6090,Z1899,Z1899⟩,⟨(R u112 Z2483 112),(R Z7358 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z400,Z3661,Z400,Z400⟩,⟨(R u96 Z1247 96),Z5096,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6446,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2780,Z7571,Z2780,Z2780⟩⟩,⟨⟨(R Z669 u73 73),Z3873,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1480,Z5237,Z1480,Z1480⟩,⟨Z2218,(R Z6775 u119 119),Z2218,Z2218⟩,⟨(R u51 Z3007 51),(R Z7739 u99 99),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z933 u81 81),Z4753,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 Z1632 32),Z5560,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2344,(R Z7007 u99 99),Z2344,Z2344⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u48 (R u32 Z3280 32) 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u52 52),Z4782,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1723,Z5816,Z1723,Z1723⟩,⟨(R u112 Z2387 112),(R Z7064 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z296,Z3491,Z296,Z296⟩,⟨Z1141,Z4961,Z1141,Z1141⟩,⟨Z1934,Z6242,Z1934,Z1934⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7414 u99 99),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z530,Z3741,Z530,Z530⟩,⟨Z1351,Z5139,Z1351,Z1351⟩,⟨Z2083,(R Z6581 u99 99),Z2083,Z2083⟩,⟨Z2844,Z7605,Z2844,Z2844⟩⟩,⟨⟨Z739,Z4156,Z739,Z739⟩,⟨Z1516,Z5277,Z1516,Z1516⟩,⟨(R u48 Z2261 48),(R Z6853 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u116 Z3080 116),(R (R Z7787 u99 99) u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨Z159,Z3328,Z159,Z159⟩,⟨(R u116 Z1034 116),Z4839,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u51 Z1773 51),Z5966,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2428 112),(R Z7140 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z329,Z3528,Z329,Z329⟩,⟨Z1177,Z5030,Z1177,Z1177⟩,⟨Z1963,Z6324,Z1963,Z1963⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7458 u99 99),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u10 Z568 10),Z3823,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u89 Z1402 89),Z5166,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2141,Z6622,Z2141,Z2141⟩,⟨(R u113 Z2936 113),(R Z7643 u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z772,Z4452,Z772,Z772⟩,⟨(R u96 Z1557 96),Z5311,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2306,(R Z6923 u99 99),Z2306,Z2306⟩,⟨Z3140,(R Z7813 u119 119),Z3140,Z3140⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3392,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1089 u81 81),Z4870,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1857,Z6042,Z1857,Z1857⟩,⟨(R u48 Z2467 48),(R Z7323 u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z374,Z3620,Z374,Z374⟩,⟨(R u32 Z1218 32),Z5068,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1992,Z6404,Z1992,Z1992⟩,⟨Z2764,Z7510,Z2764,Z2764⟩⟩,⟨⟨Z634,Z3859,Z634,Z634⟩,⟨(R u96 Z1444 96),Z5217,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2186 u74 74),Z6723,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2988,Z7671,Z2988,Z2988⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4664,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1600 96),Z5476,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2331,(R Z6973 u99 99),Z2331,Z2331⟩,Z3176⟩⟩,⟨⟨⟨Z267,Z3436,Z267,Z267⟩,⟨Z1119,Z4912,Z1119,Z1119⟩,⟨Z1907,Z6110,Z1907,Z1907⟩,⟨(R u113 Z2508 113),(R (R Z7366 u99 99) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u10 Z471 10),Z3668,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u89 Z1293 89),Z5104,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2039 48),Z6466,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2784,Z7577,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z677 10),Z3877,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1489 u25 25),Z5253,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2228,Z6806,Z2228,Z2228⟩,⟨Z3028,(R Z7750 u119 119),Z3028,Z3028⟩⟩,⟨⟨Z942,Z4757,Z942,Z942⟩,⟨(R u32 Z1642 32),Z5638,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z7014,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z957 u17 17),Z4762,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1648 96),Z5723,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),(R Z7027 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z277,Z3449,Z277,Z277⟩,⟨Z1126,Z4927,Z1126,Z1126⟩,⟨Z1919,Z6132,Z1919,Z1919⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7374,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3680,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5110,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u48 Z2050 48),Z6490,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2794 51),(R Z7593 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z705,Z3885,Z705,Z705⟩,⟨Z1500,Z5262,Z1500,Z1500⟩,⟨Z2238,(R Z6820 u99 99),Z2238,Z2238⟩,⟨Z3037,(R Z7769 u99 99),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u112 (R u96 Z3309 96) 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1019 116),Z4804,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1749,Z5875,Z1749,Z1749⟩,⟨Z2401,(R Z7103 u119 119),Z2401,Z2401⟩⟩,⟨⟨Z305,Z3505,Z305,Z305⟩,⟨Z1146,Z4992,Z1146,Z1146⟩,⟨Z1950,Z6274,Z1950,Z1950⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7422,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z538 u9 9),Z3759,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1385,Z5144,Z1385,Z1385⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6588 u99 99) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2879 116),(R Z7614 u119 119),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z748,Z4224,Z748,Z748⟩,⟨(R u32 Z1530 32),Z5287,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),Z6861,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3101,(R (R Z7792 u99 99) u119 119),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3339,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4854,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u51 Z1785 51),Z5990,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2433 112),(R Z7154 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z346,Z3572,Z346,Z346⟩,⟨Z1191,Z5057,Z1191,Z1191⟩,⟨Z1971,Z6346,Z1971,Z1971⟩,⟨(R u113 Z2725 113),Z7472,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z590,Z3829,Z590,Z590⟩,⟨Z1411,Z5183,Z1411,Z1411⟩,⟨(R u10 Z2154 10),Z6646,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z2959,(R Z7655 u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4528,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1572,Z5363,Z1572,Z1572⟩,⟨Z2312,Z6930,Z2312,Z2312⟩,⟨Z3151,Z7825,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3399,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,Z4889,Z1095,Z1095⟩,⟨(R u116 Z1864 116),Z6062,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2474 112),Z7333,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z382,Z3639,Z382,Z382⟩,⟨(R u96 Z1235 96),Z5077,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,(R Z6416 u99 99),Z2007,Z2007⟩,⟨Z2773,(R Z7537 u99 99),Z2773,Z2773⟩⟩,⟨⟨Z647,Z3864,Z647,Z647⟩,⟨(R u96 Z1452 96),Z5225,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2193,Z6735,Z2193,Z2193⟩,⟨Z2993,(R Z7683 u119 119),Z2993,Z2993⟩⟩,⟨⟨Z921,Z4740,Z921,Z921⟩,⟨(R u96 Z1605 96),Z5497,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2337,(R Z6997 u119 119),Z2337,Z2337⟩,Z3184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3253,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4767,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z5743,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),(R Z7032 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z287,Z3455,Z287,Z287⟩,⟨Z1131,Z4932,Z1131,Z1131⟩,⟨Z1924,Z6150,Z1924,Z1924⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7389,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z517,Z3701,Z517,Z517⟩,⟨(R Z1329 u25 25),Z5122,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2065 112),(R Z6554 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z2804 51),(R Z7597 u99 99),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R Z720 u74 74),Z4032,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u89 Z1505 89),Z5266,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2242,(R Z6839 u99 99),Z2242,Z2242⟩,⟨(R Z3049 u115 115),(R Z7774 u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3319,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1024 116),Z4811,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1759,Z5907,Z1759,Z1759⟩,⟨(R u48 Z2405 48),Z7110,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z310,Z3514,Z310,Z310⟩,⟨Z1160,Z5014,Z1160,Z1160⟩,⟨Z1955,Z6294,Z1955,Z1955⟩,⟨(R u116 Z2672 116),Z7432,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3763,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1394,Z5152,Z1394,Z1394⟩,⟨(R Z2131 u73 73),(R Z6596 u99 99),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2921 113),(R Z7623 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z763,Z4284,Z763,Z763⟩,⟨(R u32 Z1534 32),Z5298,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z6875,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3115,(R Z7796 u99 99),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z181,Z3375,Z181,Z181⟩,⟨Z1070,Z4861,Z1070,Z1070⟩,⟨Z1820,Z6010,Z1820,Z1820⟩,⟨(R u112 Z2437 112),Z7172,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3613,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1198 u119 119),Z5061,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1975,(R Z6366 u99 99),Z1975,Z1975⟩,⟨Z2748,(R Z7492 u99 99),Z2748,Z2748⟩⟩,⟨⟨(R Z613 u74 74),Z3842,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1424 32),Z5192,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2167,(R Z6694 u119 119),Z2167,Z2167⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7659 u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4624,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1576 32),Z5422,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2318,(R Z6955 u119 119),Z2318,Z2318⟩,⟨Z3155,Z7832,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3418,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1101,Z4897,Z1101,Z1101⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6076,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2478 112),Z7341,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z389,Z3654,Z389,Z389⟩,⟨(R u96 Z1242 96),Z5093,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z6434 u119 119),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2777,Z7568,Z2777,Z2777⟩⟩,⟨⟨(R Z665 u73 73),Z3870,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1466,Z5233,Z1466,Z1466⟩,⟨Z2205,(R Z6770 u99 99),Z2205,Z2205⟩,⟨Z2999,(R Z7736 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R Z930 u81 81),Z4744,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1627 32),Z5527,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2341,(R Z7004 u99 99),Z2341,Z2341⟩,Z3192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z3261 u119 119),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,Z4775,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5748,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2378 112),Z7036,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z292,Z3464,Z292,Z292⟩,⟨Z1138,Z4955,Z1138,Z1138⟩,⟨Z1930,Z6166,Z1930,Z1930⟩,⟨(R u113 Z2556 113),Z7397,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z521,Z3721,Z521,Z521⟩,⟨(R u89 Z1340 89),Z5132,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2073 112),(R Z6570 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2811 u53 53),(R Z7602 u99 99),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z736,Z4104,Z736,Z736⟩,⟨(R u89 Z1510 89),Z5271,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2255 48),(R Z6849 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3075,(R Z7779 u99 99),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z148,Z3325,Z148,Z148⟩,⟨Z1029,Z4821,Z1029,Z1029⟩,⟨Z1763,Z5951,Z1763,Z1763⟩,⟨(R u48 Z2410 48),(R Z7133 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z322 u5 5),Z3522,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1167,Z5022,Z1167,Z1167⟩,⟨Z1959,(R Z6314 u99 99),Z1959,Z1959⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7454 u99 99),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3814,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u89 Z1399 89),Z5160,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2136,Z6610,Z2136,Z2136⟩,⟨(R u113 Z2930 113),(R Z7628 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z768,Z4352,Z768,Z768⟩,⟨(R u96 Z1548 96),Z5306,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2302,(R Z6892 u99 99),Z2302,Z2302⟩,⟨Z3132,Z7809,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3384,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1082,Z4866,Z1082,Z1082⟩,⟨(R Z1843 u52 52),Z6026,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2461 48),Z7307,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z356,Z3617,Z356,Z356⟩,⟨(R u32 Z1209 32),Z5065,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1989,Z6390,Z1989,Z1989⟩,⟨(R (R Z2757 u50 50) u53 53),Z7499,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z621,Z3848,Z621,Z621⟩,⟨(R u32 Z1431 32),Z5211,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z6702,Z2179,Z2179⟩,⟨Z2983,Z7664,Z2983,Z2983⟩⟩,⟨⟨Z883,Z4648,Z883,Z883⟩,⟨(R u32 Z1580 32),Z5459,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z6966,Z2327,Z2327⟩,⟨Z3163,(R Z7849 u119 119),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z261,Z3432,Z261,Z261⟩,⟨Z1105,Z4909,Z1105,Z1105⟩,⟨Z1900,Z6094,Z1900,Z1900⟩,⟨(R u112 Z2485 112),(R Z7362 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z403,Z3663,Z403,Z403⟩,⟨Z1250,Z5097,Z1250,Z1250⟩,⟨(R u48 Z2032 48),Z6454,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2781,Z7573,Z2781,Z2781⟩⟩,⟨⟨(R Z670 u73 73),Z3874,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1482,Z5242,Z1482,Z1482⟩,⟨Z2219,Z6778,Z2219,Z2219⟩,⟨(R u51 Z3016 51),(R Z7740 u99 99),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z934 u81 81),Z4754,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 Z1633 32),Z5561,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2345,(R Z7008 u99 99),Z2345,Z2345⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R u48 (R u32 Z3283 32) 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1015 u52 52),Z4783,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5842,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2388 112),Z7097,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z297,Z3493,Z297,Z297⟩,⟨Z1142,Z4969,Z1142,Z1142⟩,⟨Z1937,Z6246,Z1937,Z1937⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7415,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z531,Z3750,Z531,Z531⟩,⟨(R Z1359 u74 74),Z5140,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2084,(R Z6582 u99 99),Z2084,Z2084⟩,⟨Z2864,(R Z7608 u119 119),Z2864,Z2864⟩⟩,⟨⟨Z740,Z4164,Z740,Z740⟩,⟨(R u32 Z1520 32),Z5278,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),(R Z6854 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u116 Z3086 116),(R Z7788 u99 99),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨Z160,Z3331,Z160,Z160⟩,⟨Z1036,Z4849,Z1036,Z1036⟩,⟨Z1774,Z5970,Z1774,Z1774⟩,⟨(R u112 Z2429 112),(R (R Z7141 u99 99) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z334,Z3533,Z334,Z334⟩,⟨Z1180,Z5035,Z1180,Z1180⟩,⟨Z1966,Z6330,Z1966,Z1966⟩,⟨(R u113 Z2712 113),(R Z7459 u99 99),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u10 Z569 10),Z3824,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1403,Z5167,Z1403,Z1403⟩,⟨Z2144,Z6626,Z2144,Z2144⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7645,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z773,Z4484,Z773,Z773⟩,⟨(R u96 Z1558 96),Z5312,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2308,Z6924,Z2308,Z2308⟩,⟨Z3141,(R Z7814 u119 119),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3393,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1090 u81 81),Z4871,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u116 Z1858 116),Z6046,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2468 48),Z7325,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z377,Z3632,Z377,Z377⟩,⟨(R u32 Z1219 32),Z5069,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1993,Z6410,Z1993,Z1993⟩,⟨Z2768,(R Z7522 u99 99),Z2768,Z2768⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3860,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1445 96),Z5218,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2187 u74 74),Z6726,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2989,(R Z7678 u119 119),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4676,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1601 96),Z5479,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,(R Z6978 u119 119),Z2332,Z2332⟩,Z3179⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3437,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1121,Z4914,Z1121,Z1121⟩,⟨Z1911,Z6114,Z1911,Z1911⟩,⟨(R u113 Z2509 113),(R Z7367 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u10 Z472 10),Z3670,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5105,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2041 48),Z6474,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2785,(R Z7588 u99 99),Z2785,Z2785⟩⟩,⟨⟨(R u10 Z678 10),Z3878,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1490,Z5258,Z1490,Z1490⟩,⟨Z2231,(R Z6809 u99 99),Z2231,Z2231⟩,⟨Z3029,Z7760,Z3029,Z3029⟩⟩,⟨⟨(R u51 Z943 51),Z4758,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1643 96),Z5658,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),Z7015,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3234,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z4763,Z967,Z967⟩,⟨(R u96 Z1649 96),Z5724,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),Z7028,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z283,Z3451,Z283,Z283⟩,⟨Z1127,Z4928,Z1127,Z1127⟩,⟨Z1920,(R Z6134 u99 99),Z1920,Z1920⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7375,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3684,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1307,Z5114,Z1307,Z1307⟩,⟨(R u112 Z2058 112),(R Z6534 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2795,Z7594,Z2795,Z2795⟩⟩,⟨⟨Z706,Z3886,Z706,Z706⟩,⟨Z1502,Z5263,Z1502,Z1502⟩,⟨(R Z2239 u99 99),(R Z6825 u119 119),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3044,(R Z7771 u99 99),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u112 (R u96 Z3310 96) 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1021,Z4805,Z1021,Z1021⟩,⟨Z1751,Z5879,Z1751,Z1751⟩,⟨(R u48 Z2402 48),Z7105,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z306,Z3508,Z306,Z306⟩,⟨Z1147,Z4996,Z1147,Z1147⟩,⟨Z1951,(R Z6278 u119 119),Z1951,Z1951⟩,⟨(R u116 Z2668 116),(R Z7425 u99 99),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z544,Z3760,Z544,Z544⟩,⟨(R u89 Z1388 89),Z5145,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2110,(R Z6590 u99 99),Z2110,Z2110⟩,⟨Z2882,Z7615,Z2882,Z2882⟩⟩,⟨⟨Z749,Z4232,Z749,Z749⟩,⟨(R u32 Z1531 32),Z5288,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z6862,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3105,(R (R Z7793 u99 99) u119 119),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z178,Z3351,Z178,Z178⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4857,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1787 u33 33),(R Z5994 u99 99),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2434 112),Z7164,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3589,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1195,Z5058,Z1195,Z1195⟩,⟨Z1972,Z6350,Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z7480,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z599,Z3830,Z599,Z599⟩,⟨Z1413,Z5184,Z1413,Z1413⟩,⟨(R u10 Z2156 10),Z6650,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7656 u99 99) u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4536,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1573 32),Z5368,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,(R Z6937 u99 99),Z2313,Z2313⟩,⟨Z3152,(R Z7827 u119 119),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3412,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,Z4892,Z1096,Z1096⟩,⟨(R Z1866 u99 99),(R Z6066 u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2475 112),(R Z7334 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z383,Z3641,Z383,Z383⟩,⟨(R u96 Z1236 96),Z5078,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,Z6418,Z2018,Z2018⟩,⟨Z2774,Z7558,Z2774,Z2774⟩⟩,⟨⟨Z648,Z3866,Z648,Z648⟩,⟨(R u96 Z1456 96),Z5227,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2202,(R Z6739 u99 99),Z2202,Z2202⟩,⟨Z2994,Z7687,Z2994,Z2994⟩⟩,⟨⟨Z922,Z4741,Z922,Z922⟩,⟨(R u96 Z1606 96),Z5501,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,Z6999,Z2338,Z2338⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3258 u119 119),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4769,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5744,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),(R Z7033 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z289,Z3456,Z289,Z289⟩,⟨Z1133,Z4942,Z1133,Z1133⟩,⟨Z1925,(R Z6154 u119 119),Z1925,Z1925⟩,⟨(R u113 Z2553 113),Z7390,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z518,Z3703,Z518,Z518⟩,⟨(R u89 Z1335 89),Z5127,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2067 112),Z6562,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z2805 51),(R Z7598 u99 99),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R Z723 u74 74),Z4092,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1507,Z5267,Z1507,Z1507⟩,⟨(R u48 Z2247 48),Z6843,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3050 u115 115),(R Z7775 u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩⟩,⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨(R u116 Z1025 116),Z4812,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1760,(R Z5919 u99 99),Z1760,Z1760⟩,⟨(R u48 Z2406 48),(R Z7114 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z318,Z3515,Z318,Z318⟩,⟨Z1161,Z5015,Z1161,Z1161⟩,⟨Z1956,Z6298,Z1956,Z1956⟩,⟨(R u116 Z2673 116),(R Z7444 u99 99),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3764,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1395,Z5157,Z1395,Z1395⟩,⟨(R Z2133 u73 73),(R Z6597 u99 99),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2924 113),Z7624,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z764,Z4288,Z764,Z764⟩,⟨(R u32 Z1535 32),Z5303,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z6877,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3121,(R Z7799 u119 119),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z184,Z3376,Z184,Z184⟩,⟨Z1072,Z4862,Z1072,Z1072⟩,⟨Z1822,(R Z6014 u119 119),Z1822,Z1822⟩,⟨(R u48 Z2456 48),Z7294,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3614,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1199 u119 119),Z5062,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1976,Z6370,Z1976,Z1976⟩,⟨Z2749,Z7493,Z2749,Z2749⟩⟩,⟨⟨(R Z614 u74 74),Z3843,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1425 32),Z5197,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,(R Z6695 u119 119),Z2168,Z2168⟩,⟨Z2978,Z7660,Z2978,Z2978⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4628,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1577 32),Z5430,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2319,Z6957,Z2319,Z2319⟩,⟨Z3156,(R Z7844 u119 119),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3420,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,Z4903,Z1102,Z1102⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6082,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2480 112),(R Z7353 u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z391,Z3656,Z391,Z391⟩,⟨(R u96 Z1244 96),Z5094,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2027 u119 119),(R Z6436 u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2778,(R Z7569 u99 99),Z2778,Z2778⟩⟩,⟨⟨(R Z666 u73 73),Z3871,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1474,Z5234,Z1474,Z1474⟩,⟨Z2209,Z6771,Z2209,Z2209⟩,⟨(R u51 Z3004 51),(R (R Z7737 u99 99) u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z931 u81 81),Z4745,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1628 32),Z5543,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2342,(R (R Z7005 u99 99) u119 119),Z2342,Z2342⟩,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z3262 u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1010,Z4776,Z1010,Z1010⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5809,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2385 112),Z7055,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z294,Z3465,Z294,Z294⟩,⟨Z1139,Z4957,Z1139,Z1139⟩,⟨Z1931,Z6234,Z1931,Z1931⟩,⟨(R u113 Z2557 113),Z7399,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,Z3733,Z522,Z522⟩,⟨(R u89 Z1342 89),Z5133,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2074 112),(R Z6571 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,(R Z7603 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z737,Z4124,Z737,Z737⟩,⟨(R u89 Z1511 89),Z5272,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2259 48),(R Z6851 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3077 u52 52),(R Z7780 u99 99),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨Z150,Z3326,Z150,Z150⟩,⟨(R u116 Z1030 116),Z4827,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u48 Z2411 48),(R Z7137 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z323 u5 5),Z3524,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1173,Z5024,Z1173,Z1173⟩,⟨Z1960,Z6318,Z1960,Z1960⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7456 u99 99),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,⟨(R u89 Z1400 89),Z5162,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2138,(R Z6614 u119 119),Z2138,Z2138⟩,⟨(R u113 Z2933 113),(R Z7629 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z769,Z4392,Z769,Z769⟩,⟨(R u96 Z1549 96),Z5308,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2304,Z6919,Z2304,Z2304⟩,⟨Z3133,Z7810,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3385,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1083,Z4868,Z1083,Z1083⟩,⟨(R Z1844 u52 52),Z6030,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2462 48),Z7320,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z357,Z3618,Z357,Z357⟩,⟨(R u32 Z1210 32),Z5066,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1990,Z6394,Z1990,Z1990⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7503 u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z622,Z3849,Z622,Z622⟩,⟨(R u32 Z1432 32),Z5213,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2184 u74 74),Z6710,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2984,Z7665,Z2984,Z2984⟩⟩,⟨⟨Z894,Z4652,Z894,Z894⟩,⟨(R u32 Z1582 32),Z5468,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2328,(R Z6967 u119 119),Z2328,Z2328⟩,⟨Z3164,(R Z7850 u119 119),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z262,Z3433,Z262,Z262⟩,⟨Z1114,Z4910,Z1114,Z1114⟩,⟨Z1905,Z6098,Z1905,Z1905⟩,⟨(R u112 Z2487 112),(R Z7363 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z404,Z3665,Z404,Z404⟩,⟨(R u89 Z1281 89),Z5100,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2035 48),(R Z6458 u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2782,(R Z7574 u119 119),Z2782,Z2782⟩⟩,⟨⟨Z671,Z3875,Z671,Z671⟩,⟨Z1486,Z5247,Z1486,Z1486⟩,⟨Z2225,(R Z6784 u99 99),Z2225,Z2225⟩,⟨Z3018,(R Z7744 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z936,Z4755,Z936,Z936⟩,⟨(R u32 Z1636 32),Z5603,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2346,(R Z7012 u119 119),Z2346,Z2346⟩,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u48 (R u32 Z3284 32) 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,Z4792,Z1016,Z1016⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5864,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R Z7098 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z298,Z3495,Z298,Z298⟩,⟨Z1143,Z4971,Z1143,Z1143⟩,⟨Z1942,Z6254,Z1942,Z1942⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7416,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R Z533 u9 9),Z3756,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1360,Z5141,Z1360,Z1360⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6585 u99 99) u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2865 u52 52),Z7610,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z742,Z4172,Z742,Z742⟩,⟨(R u32 Z1521 32),Z5280,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R Z6855 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u116 Z3087 116),(R Z7789 u99 99),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨Z161,Z3333,Z161,Z161⟩,⟨Z1042,Z4850,Z1042,Z1042⟩,⟨(R u51 Z1775 51),Z5974,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2430 112),(R Z7142 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z335,Z3534,Z335,Z335⟩,⟨Z1185,Z5042,Z1185,Z1185⟩,⟨Z1968,(R Z6334 u119 119),Z1968,Z1968⟩,⟨(R u113 Z2713 113),(R Z7460 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u10 Z579 10),Z3825,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1404,Z5172,Z1404,Z1404⟩,⟨(R u10 Z2145 10),Z6634,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7648 u119 119),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z774,Z4488,Z774,Z774⟩,⟨(R u96 Z1559 96),Z5332,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2309,Z6925,Z2309,Z2309⟩,⟨Z3145,Z7816,Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3394,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1091 u81 81),Z4874,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1859,Z6048,Z1859,Z1859⟩,⟨(R u48 Z2471 48),Z7327,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z378,Z3633,Z378,Z378⟩,⟨(R u32 Z1221 32),Z5070,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1996,(R Z6413 u99 99),Z1996,Z1996⟩,⟨Z2769,Z7526,Z2769,Z2769⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3861,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1446 96),Z5220,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2188 u74 74),(R Z6727 u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2990,Z7679,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4733,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1602 96),Z5480,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,Z6980,Z2333,Z2333⟩,Z3180⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3445,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1122,Z4915,Z1122,Z1122⟩,⟨Z1912,Z6118,Z1912,Z1912⟩,⟨(R u113 Z2515 113),(R Z7368 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u10 Z475 10),Z3675,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5106,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2045 48),(R Z6478 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2786,Z7589,Z2786,Z2786⟩⟩,⟨⟨Z679,Z3879,Z679,Z679⟩,⟨(R u89 Z1497 89),Z5259,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2234,Z6813,Z2234,Z2234⟩,⟨Z3031,(R Z7763 u119 119),Z3031,Z3031⟩⟩,⟨⟨(R u51 Z946 51),Z4759,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1644 96),Z5693,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z7017,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3235,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z4764,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5725,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),Z7029,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z284,Z3452,Z284,Z284⟩,⟨Z1128,Z4929,Z1128,Z1128⟩,⟨Z1922,Z6138,Z1922,Z1922⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7376,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3697,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1325,Z5116,Z1325,Z1325⟩,⟨(R u112 Z2061 112),Z6538,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2796,Z7595,Z2796,Z2796⟩⟩,⟨⟨Z707,Z4016,Z707,Z707⟩,⟨(R u89 Z1503 89),Z5264,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2240 u99 99),Z6826,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3046 u115 115),(R (R Z7772 u99 99) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3317,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u116 Z1022 116),Z4807,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1755,Z5883,Z1755,Z1755⟩,⟨(R u48 Z2403 48),Z7108,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z308,Z3510,Z308,Z308⟩,⟨Z1148,Z5002,Z1148,Z1148⟩,⟨Z1953,Z6282,Z1953,Z1953⟩,⟨(R u116 Z2670 116),(R Z7430 u119 119),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z545,Z3761,Z545,Z545⟩,⟨(R u89 Z1389 89),Z5146,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2115,(R Z6594 u99 99),Z2115,Z2115⟩,⟨(R u116 Z2885 116),Z7616,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z761,Z4236,Z761,Z761⟩,⟨(R u32 Z1532 32),Z5290,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R Z6865 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3108,(R Z7794 u99 99),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z179,Z3352,Z179,Z179⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4858,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R u112 Z2435 112),(R Z7167 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3595,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1196 u119 119),Z5059,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1973,Z6354,Z1973,Z1973⟩,⟨(R Z2731 u119 119),(R Z7484 u119 119),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z600,Z3831,Z600,Z600⟩,⟨(R u32 Z1418 32),Z5185,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,Z6686,Z2164,Z2164⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7657 u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4560,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1574 32),Z5375,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,Z6944,Z2314,Z2314⟩,⟨Z3153,(R Z7828 u119 119),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3415,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,Z4894,Z1098,Z1098⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z7338,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z385,Z3644,Z385,Z385⟩,⟨(R u96 Z1238 96),Z5083,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2024 u99 99) u119 119),Z6422,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2775,(R Z7562 u119 119),Z2775,Z2775⟩⟩,⟨⟨Z654,Z3868,Z654,Z654⟩,⟨(R u96 Z1457 96),Z5230,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,(R Z6744 u119 119),Z2203,Z2203⟩,⟨Z2996,(R Z7733 u99 99),Z2996,Z2996⟩⟩,⟨⟨Z923,Z4742,Z923,Z923⟩,⟨(R u96 Z1607 96),Z5508,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2339,(R Z7001 u99 99),Z2339,Z2339⟩,Z3190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3259 u119 119),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z4773,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5745,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),Z7034,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z290,Z3460,Z290,Z290⟩,⟨Z1134,Z4945,Z1134,Z1134⟩,⟨Z1927,Z6158,Z1927,Z1927⟩,⟨(R u113 Z2554 113),(R Z7392 u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z519,Z3704,Z519,Z519⟩,⟨(R u89 Z1337 89),Z5128,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2070 112),Z6566,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z2806 51),(R Z7600 u99 99),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z724,Z4096,Z724,Z724⟩,⟨Z1508,Z5269,Z1508,Z1508⟩,⟨(R u48 Z2249 48),(R Z6844 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3051 u115 115),(R Z7777 u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩⟩,⟨⟨⟨Z146,Z3322,Z146,Z146⟩,⟨Z1027,Z4816,Z1027,Z1027⟩,⟨Z1761,Z5923,Z1761,Z1761⟩,⟨(R u48 Z2407 48),Z7116,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z320,Z3517,Z320,Z320⟩,⟨Z1162,Z5016,Z1162,Z1162⟩,⟨Z1957,Z6302,Z1957,Z1957⟩,⟨(R u116 Z2674 116),(R Z7449 u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3810,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u89 Z1397 89),Z5158,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2134 u73 73),(R Z6598 u99 99),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2927 113),Z7625,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z765,Z4296,Z765,Z765⟩,⟨(R u96 Z1546 96),Z5304,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R Z6878 u119 119),Z2295,Z2295⟩,⟨(R (R Z3130 u53 53) u57 57),Z7801,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z185,Z3378,Z185,Z185⟩,⟨Z1076,Z4863,Z1076,Z1076⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,⟨(R u48 Z2457 48),(R Z7298 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z353,Z3615,Z353,Z353⟩,⟨(R Z1200 u119 119),Z5063,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1977,Z6382,Z1977,Z1977⟩,⟨Z2754,Z7494,Z2754,Z2754⟩⟩,⟨⟨(R Z617 u74 74),Z3845,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1426 32),Z5198,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,(R Z6696 u119 119),Z2170,Z2170⟩,⟨Z2979,Z7662,Z2979,Z2979⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4632,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1578 32),Z5454,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2320,Z6959,Z2320,Z2320⟩,⟨Z3157,(R Z7845 u119 119),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z244,Z3424,Z244,Z244⟩,⟨Z1103,Z4904,Z1103,Z1103⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6086 u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2481 112),Z7355,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z392,Z3658,Z392,Z392⟩,⟨(R u96 Z1245 96),Z5095,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6442,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2779,Z7570,Z2779,Z2779⟩⟩,⟨⟨(R Z667 u73 73),Z3872,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1476,Z5236,Z1476,Z1476⟩,⟨Z2214,Z6772,Z2214,Z2214⟩,⟨Z3006,(R Z7738 u99 99),Z3006,Z3006⟩⟩,⟨⟨(R Z932 u81 81),Z4751,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1629 32),Z5559,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2343,(R Z7006 u99 99),Z2343,Z2343⟩,Z3201⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R u48 (R u32 Z3274 32) 48),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1012 u52 52),Z4779,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1712,Z5810,Z1712,Z1712⟩,⟨(R u112 Z2386 112),(R Z7059 u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z295,Z3488,Z295,Z295⟩,⟨Z1140,Z4960,Z1140,Z1140⟩,⟨Z1932,Z6238,Z1932,Z1932⟩,⟨(R u113 Z2558 113),Z7411,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z529,Z3735,Z529,Z529⟩,⟨Z1348,Z5138,Z1348,Z1348⟩,⟨(R u112 Z2076 112),(R Z6574 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2843,(R Z7604 u99 99),Z2843,Z2843⟩⟩,⟨⟨Z738,Z4148,Z738,Z738⟩,⟨Z1512,Z5275,Z1512,Z1512⟩,⟨(R u48 Z2260 48),(R (R Z6852 u99 99) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3078 u52 52),(R Z7781 u99 99),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨Z158,Z3327,Z158,Z158⟩,⟨(R u116 Z1031 116),Z4828,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1772,Z5958,Z1772,Z1772⟩,⟨Z2427,(R Z7138 u99 99),Z2427,Z2427⟩⟩,⟨⟨(R Z326 u5 5),Z3525,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1175,Z5027,Z1175,Z1175⟩,⟨Z1962,Z6322,Z1962,Z1962⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z7457 u99 99) u119 119),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u10 Z567 10),Z3817,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u89 Z1401 89),Z5163,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2139,Z6618,Z2139,Z2139⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7630,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z771,Z4396,Z771,Z771⟩,⟨(R u96 Z1556 96),Z5309,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,Z6922,Z2305,Z2305⟩,⟨Z3139,Z7811,Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3388,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1088,Z4869,Z1088,Z1088⟩,⟨(R u116 Z1856 116),Z6038,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2466 48),Z7322,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z365,Z3619,Z365,Z365⟩,⟨(R u32 Z1215 32),Z5067,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1991,Z6402,Z1991,Z1991⟩,⟨Z2763,Z7509,Z2763,Z2763⟩⟩,⟨⟨Z628,Z3854,Z628,Z628⟩,⟨(R u96 Z1440 96),Z5214,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2185 u74 74),(R Z6722 u99 99),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2985,(R Z7669 u119 119),Z2985,Z2985⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4656,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1599 96),Z5473,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2330,Z6969,Z2330,Z2330⟩,⟨Z3175,(R Z7851 u119 119),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z263,Z3434,Z263,Z263⟩,⟨Z1115,Z4911,Z1115,Z1115⟩,⟨Z1906,Z6106,Z1906,Z1906⟩,⟨(R u113 Z2507 113),(R Z7365 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z405,Z3666,Z405,Z405⟩,⟨(R u89 Z1284 89),Z5101,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2038 48),Z6462,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2783,Z7576,Z2783,Z2783⟩⟩,⟨⟨(R u10 Z676 10),Z3876,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1488 u25 25),Z5248,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2227,Z6792,Z2227,Z2227⟩,⟨Z3026,Z7747,Z3026,Z3026⟩⟩,⟨⟨Z941,Z4756,Z941,Z941⟩,⟨(R u32 Z1640 32),Z5632,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2347,Z7013,Z2347,Z2347⟩,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u112 (R u96 Z3300 96) 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1017,Z4799,Z1017,Z1017⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5868,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z7099,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z299,Z3496,Z299,Z299⟩,⟨Z1144,Z4981,Z1144,Z1144⟩,⟨Z1943,(R Z6258 u99 99),Z1943,Z1943⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7419 u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R Z534 u9 9),Z3757,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1380,Z5142,Z1380,Z1380⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6586 u99 99) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2866 u52 52),Z7611,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z745,Z4212,Z745,Z745⟩,⟨(R u32 Z1522 32),Z5281,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z6858,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u116 Z3092 116),(R Z7790 u99 99),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3335,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1044,Z4851,Z1044,Z1044⟩,⟨(R u51 Z1782 51),Z5978,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2431 112),(R Z7143 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z336,Z3536,Z336,Z336⟩,⟨Z1186,Z5050,Z1186,Z1186⟩,⟨Z1969,Z6338,Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z7464 u119 119),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u10 Z580 10),Z3826,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨Z1405,Z5173,Z1405,Z1405⟩,⟨(R u10 Z2146 10),(R Z6638 u119 119),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z2946,(R Z7652 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z775,Z4492,Z775,Z775⟩,⟨(R u96 Z1560 96),Z5342,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2310,Z6927,Z2310,Z2310⟩,⟨Z3146,Z7817,Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3395,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1093 u81 81),Z4877,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u116 Z1860 116),Z6050,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2472 112),(R Z7328 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z379,Z3635,Z379,Z379⟩,⟨(R u96 Z1229 96),Z5071,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1997,(R Z6414 u99 99),Z1997,Z1997⟩,⟨Z2770,(R Z7534 u99 99),Z2770,Z2770⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3862,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1450 96),Z5221,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z6730,Z2189,Z2189⟩,⟨Z2991,Z7680,Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4734,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1603 96),Z5481,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2334,(R Z6992 u99 99),Z2334,Z2334⟩,Z3181⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3446,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1124,Z4916,Z1124,Z1124⟩,⟨Z1917,Z6122,Z1917,Z1917⟩,⟨(R u113 Z2516 113),(R Z7369 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u10 Z478 10),Z3677,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5107,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u48 Z2047 48),Z6482,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z2792 51),Z7590,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z680,Z3880,Z680,Z680⟩,⟨(R u89 Z1498 89),Z5260,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2236 u99 99),(R Z6814 u119 119),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3032,(R Z7764 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u51 Z955 51),Z4760,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u96 Z1645 96),Z5712,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),(R Z7018 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39713 ok39713)
