import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s18947 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1157555957258895398) (lf 1138821) (lf 1138821)) (node (lf 12416639157) (lf 945840589646364698) (lf 12416639157) (lf 12416639157)) (lf 9224362949183415074970) (lf 3277139)) (node (node (lf 82209907429036952849072140) (lf 108856349065224) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 178126521434181) (lf 909835981346619428) (lf 178126521434181) (lf 178126521434181)) (lf 132506789159081) (lf 9372026932528314974224)) (node (node (lf 6936696433977169445004) (lf 9002704739286475030540) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 121509793849485) (lf 8781541999571487998020) (lf 121509793849485) (lf 121509793849485)) (lf 66528440148023) (lf 9372026949020989390894)) (node (node (lf 61026049810447) (lf 7453367389375915655182) (lf 61026049810447) (lf 61026049810447)) (lf 134704470319301) (lf 3514795) (lf 9298276025712291807322))) (node (node (node (lf 40133852274697) (lf 17248977012) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094124085) (lf 7748515301152875118618) (lf 4094124085) (lf 4094124085)) (lf 6376087583) (lf 3309923)) (node (node (lf 117108525703317) (lf 127550328487944) (lf 117108525703317) (lf 117108525703317)) (node (lf 113263121064130) (lf 1126015363751493668) (lf 113263121064130) (lf 113263121064130)) (lf 137454927306954) (lf 9372026940224896368670)) (node (node (lf 270361) (lf 108861046964236) (lf 270361) (lf 270361)) (node (lf 122609439695047) (lf 111063962566726) (lf 122609439695047) (lf 122609439695047)) (lf 9445854496202495295672) (lf 9372080996614564446262)) (node (node (lf 7583703085) (lf 9076842997451894620174) (lf 7583703085) (lf 7583703085)) (lf 14564384979) (lf 3244315) (lf 141298384551944))) (node (node (node (lf 86321394720907) (lf 1107962482066030600) (lf 86321394720907) (lf 86321394720907)) (node (lf 12819325087) (lf 9076743924857162055706) (lf 12819325087) (lf 12819325087)) (lf 1827037) (lf 3375481)) (node (node (lf 14362591384) (lf 1126008766681628680) (lf 14362591384) (lf 14362591384)) (node (lf 128107668906183) (lf 891820483057057834) (lf 128107668906183) (lf 128107668906183)) (lf 1974385) (lf 9372026945722454507560)) (node (node (lf 12215189671) (lf 7305577264003856629774) (lf 12215189671) (lf 12215189671)) (node (lf 5436448785) (lf 8781596046065551425610) (lf 5436448785) (lf 5436448785)) (lf 9298289549712696230074) (lf 8855392028460266979400)) (node (node (lf 16241836212) (lf 747678904554389524) (lf 16241836212) (lf 16241836212)) (lf 14564384981) (lf 3244331) (lf 1157509776159227918))) (node (node (node (lf 43432789811215) (lf 909808493555515400) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548473) (lf 1098969576328445988) (lf 1548473) (lf 1548473)) (lf 1925315) (lf 1144021519950659638)) (node (node (lf 837756402579759242) (lf 16778215432) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8634058124478226456770) (lf 1098989367538040874) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2007157) (lf 7600896323561772761134)) (node (node (lf 1342130966965354539) (lf 909805195020763150) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 120410953392339) (lf 135255903092846) (lf 120410953392339) (lf 120410953392339)) (lf 9445881521099197104318) (lf 9150666037728258162766)) (node (node (lf 1396149973103861798) (lf 9224263830953043476500) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 67626072629275) (lf 3195205) (lf 1157540563290570778)))) (node (node (node (node (lf 13221601413) (lf 1157552660737228868) (lf 13221601413) (lf 13221601413)) (node (lf 12416524441) (lf 1098962979258662938) (lf 12416524441) (lf 12416524441)) (lf 8389369941) (lf 3359063)) (node (node (lf 7674638256168252850316) (lf 130849265975304) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 117111478853765) (lf 1071965570347876388) (lf 117111478853765) (lf 117111478853765)) (lf 1117020815994978472) (lf 9371864807339775852568)) (node (node (lf 8117414157133615890572) (lf 945832893064970252) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 990906280989720716) (lf 8781560013969997512772) (lf 990906280989720716) (lf 990906280989720716)) (lf 1684412239320891446) (lf 9371783757939645825076)) (node (node (lf 105015105872015) (lf 9224254820455253835790) (lf 105015105872015) (lf 105015105872015)) (lf 134705007206597) (lf 3293453) (lf 9372063014101892137072))) (node (node (node (lf 10403029131) (lf 666609712007053320) (lf 10403029131) (lf 10403029131)) (node (lf 8389107741) (lf 7453376403172240179226) (lf 8389107741) (lf 8389107741)) (lf 6375989279) (lf 3211631)) (node (node (lf 99516339626117) (lf 135247849406472) (lf 99516339626117) (lf 99516339626117)) (node (lf 57729259987013) (lf 1126035154961088548) (lf 57729259987013) (lf 57729259987013)) (lf 62129856700463) (lf 8043618178033072422952)) (node (node (lf 1319065) (lf 7748542315054057996300) (lf 1319065) (lf 1319065)) (node (lf 131405532717199) (lf 115462009143366) (lf 131405532717199) (lf 131405532717199)) (lf 68727731871803) (lf 9371900854828492554298)) (node (node (lf 11879702697) (lf 9003083042754686468110) (lf 11879702697) (lf 11879702697)) (lf 135804116164807) (lf 3391773) (lf 141301337702408))) (node (node (node (lf 86321394720901) (lf 891790796242665480) (lf 86321394720901) (lf 86321394720901)) (node (lf 17114325175) (lf 137449289236506) (lf 17114325175) (lf 17114325175)) (lf 1810649) (lf 3506553)) (node (node (lf 10330573028833030774792) (lf 1071967769371164680) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1044953874766045380) (lf 1071964470836232234) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 132507191877809) (lf 9297942734051098345516)) (node (node (lf 57727112241189) (lf 693632410759413774) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448521) (lf 137452510462026) (lf 14027448521) (lf 14027448521)) (lf 1153060609606975676) (lf 9298239987019668127816)) (node (node (lf 64325255864357) (lf 1107966880112738324) (lf 64325255864357) (lf 64325255864357)) (lf 14564368585) (lf 3391789) (lf 17248141326))) (node (node (node (lf 113810124955787) (lf 84664811470856) (lf 113810124955787) (lf 113810124955787)) (node (lf 2105529) (lf 108856349114404) (lf 2105529) (lf 2105529)) (lf 15638241477) (lf 6346382602065745772560)) (node (node (lf 981886983952621706) (lf 1126034055449444360) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8634058124478159274122) (lf 14093533226) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727329169461) (lf 8855337970971087274030)) (node (node (lf 33538124898341) (lf 1107963581577854990) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970954113218) (lf 9224480053213180903534) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1056889) (lf 9372081009808703979598)) (node (node (lf 12819292327) (lf 9224281845351552991252) (lf 12819292327) (lf 12819292327)) (lf 138003542139035) (lf 3342661) (lf 141302814277668)))) (node (node (node (node (lf 319497) (lf 17248600134) (lf 319497) (lf 319497)) (node (lf 67624059232299) (lf 891797393312661530) (lf 67624059232299) (lf 67624059232299)) (lf 14832853205) (lf 3440993)) (node (node (lf 29139004497941) (lf 891803990382395400) (lf 29139004497941) (lf 29139004497941)) (node (lf 7822338331541218279556) (lf 945866977925742628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449960523) (lf 9371720694350722990108)) (node (node (lf 86441664369572614550798350) (lf 945832893065019404) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 61028197556295) (lf 115461874925636) (lf 61028197556295) (lf 61028197556295)) (lf 1144050661371822262) (lf 9372026952319524274228)) (node (node (lf 1071961176731410598) (lf 8781541969884674048014) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 8117540287063797563540) (lf 3490065) (lf 76968028635144))) (node (node (node (lf 13624369291) (lf 882782497342062600) (lf 13624369291) (lf 13624369291)) (node (lf 16980091061) (lf 9002902905366661087258) (lf 16980091061) (lf 16980091061)) (lf 14967070879) (lf 3441009)) (node (node (lf 954848893111279748) (lf 945863679390810120) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 57730333745221) (lf 108862791794726) (lf 57730333745221) (lf 57730333745221)) (lf 132507192090831) (lf 8855337967672552390696)) (node (node (lf 160532187643941) (lf 115458116829196) (lf 160532187643941) (lf 160532187643941)) (node (lf 8781650092566125297862) (lf 130855172161606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13946306040904549089338) (lf 9298239979323086733370)) (node (node (lf 11879686289) (lf 9224480000436622770190) (lf 11879686289) (lf 11879686289)) (lf 16577650887) (lf 3359007) (lf 141303619682312))) (node (node (node (lf 6346382602072256233604) (lf 9529573384) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516153) (lf 9224470999834437779482) (lf 516153) (lf 516153)) (lf 2105561) (lf 3277179)) (node (node (lf 1269787) (lf 1044950569250865160) (lf 1269787) (lf 1269787)) (node (lf 1486246157188956235) (lf 945864778902454314) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 16846332147) (lf 9298077842039919706156)) (node (node (lf 57727112224777) (lf 8781343811501069385742) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948553) (lf 9224471026222716846154) (lf 16174948553) (lf 16174948553)) (lf 69827243728959) (lf 9372081006510169096264)) (node (node (lf 16443187381) (lf 909808493555695636) (lf 16443187381) (lf 16443187381)) (lf 1794139) (lf 3350935) (lf 1157540562887917588))) (node (node (node (lf 927837190414786698) (lf 945840589646282760) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1614019) (lf 130849266024484) (lf 1614019) (lf 1614019)) (lf 66528037642313) (lf 7822194185559232315408)) (node (node (lf 85835946946058649289785356) (lf 7305550241306580729868) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 51132458688525) (lf 1126015363751493674) (lf 51132458688525) (lf 51132458688525)) (lf 139104664330421) (lf 9371873826633658515502)) (node (node (lf 12617908397) (lf 891790796242894862) (lf 12617908397) (lf 12617908397)) (lf 64327135158341) (lf 2105593) (lf 9150666041026793046100)) (node (node (lf 2023607) (lf 9224317874148572020756) (lf 2023607) (lf 2023607)) (lf 138003407855819) (lf 3244363) (lf 141298384584742)))) (node (node (node (node (lf 581671) (lf 1157552661676752978) (lf 581671) (lf 581671)) (node (lf 16845873339) (lf 1107970178647670810) (lf 16845873339) (lf 16845873339)) (lf 16980353237) (lf 3162467)) (node (node (lf 1243039680132481045) (lf 107756703268872) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1630279) (lf 1126010965704917028) (lf 1630279) (lf 1630279)) (lf 7181262891) (lf 9371927859933582409756)) (node (node (lf 12819095695) (lf 8781532961585907662860) (lf 12819095695) (lf 12819095695)) (node (lf 114912858300615) (lf 135253084520516) (lf 114912858300615) (lf 114912858300615)) (lf 66528440393833) (lf 9371873831031705026614)) (node (node (lf 3288719405) (lf 111060204470286) (lf 3288719405) (lf 3288719405)) (lf 65426915254355) (lf 3375385) (lf 81366075211784))) (node (node (node (lf 42334217707533) (lf 1044912086343319560) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228309023) (lf 9076707896060143026202) (lf 4228309023) (lf 4228309023)) (lf 17114587343) (lf 3178869)) (node (node (lf 14429708441) (lf 1126007667169984520) (lf 14429708441) (lf 14429708441)) (node (lf 114912455614661) (lf 130853024677926) (lf 114912455614661) (lf 114912455614661)) (lf 1144046262788374702) (lf 9150539916047970631720)) (node (node (lf 1324087980348211239) (lf 9003083041655174840332) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8781650092016033906830) (lf 9224444002425929318470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372081034555501134042) (lf 9372080998813587701818)) (node (node (lf 12550856885) (lf 8559982885914686996500) (lf 12550856885) (lf 12550856885)) (lf 8120901719) (lf 3309861) (lf 17248124940))) (node (node (node (lf 7527046286980775231620) (lf 693635708220506120) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564861) (lf 891803990382395428) (lf 1564861) (lf 1564861)) (lf 1925349) (lf 3391869)) (node (node (lf 1270064576834273307) (lf 1126015363751493640) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 120410282221707) (lf 1107994367903711274) (lf 120410282221707) (lf 120410282221707)) (lf 2023667) (lf 9372062976718496792620)) (node (node (lf 1044936280432255142) (lf 747675606019506190) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1522266157846528083) (lf 135254024044626) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204578824415) (lf 9372026965513663807564)) (node (node (lf 1098981675520925844) (lf 107762072190996) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 52232909840411) (lf 3473729) (lf 1157562553120800788))) (node (node (node (lf 26939175854093) (lf 1125984577425457160) (lf 26939175854093) (lf 26939175854093)) (node (lf 1613893) (lf 945863679390810148) (lf 1613893) (lf 1613893)) (lf 1621361844068098120) (lf 9371783738148436525072)) (node (node (lf 103914386186389) (lf 6125012663782550487052) (lf 103914386186389) (lf 103914386186389)) (node (lf 114912724082885) (lf 1108016358136594474) (lf 114912724082885) (lf 114912724082885)) (lf 9298276040563618382004) (lf 9298140893534214635566)) (node (node (lf 103365905588364) (lf 1071934784022069262) (lf 103365905588364) (lf 103365905588364)) (lf 102762974726248130400632852) (lf 3318163) (lf 9372026971011221946454)) (node (node (lf 3825639465) (lf 747682203089272858) (lf 3825639465) (lf 3825639465)) (lf 9224371956933029675210) (lf 3490125) (lf 11141128230))))) (node (node (node (node (node (lf 1597579) (lf 1157559255793827878) (lf 1597579) (lf 1597579)) (node (lf 12416639129) (lf 1044919782924910618) (lf 12416639129) (lf 12416639129)) (lf 9224371956382669815962) (lf 3293523)) (node (node (lf 82209907429036952849055752) (lf 111055640756232) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 178126521466949) (lf 945864778902454308) (lf 178126521466949) (lf 178126521466949)) (lf 1117024664621449416) (lf 9372062961325334003728)) (node (node (lf 8117288054694580748428) (lf 9224065668171392303116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 990906280989769924) (lf 9076689904751377694788) (lf 990906280989769924) (lf 990906280989769924)) (lf 69826975031351) (lf 9372062977818008420398)) (node (node (lf 91277957943850287122137102) (lf 7748515294555805351950) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 117112149942421) (lf 3547567) (lf 9372063002007264231514))) (node (node (node (lf 40134926016521) (lf 17248993398) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094124077) (lf 107762474844186) (lf 4094124077) (lf 4094124077)) (lf 6376054863) (lf 3342691)) (node (node (lf 99516071190661) (lf 344072) (lf 99516071190661) (lf 99516071190661)) (node (lf 117661167575234) (lf 1126030756914511908) (lf 117661167575234) (lf 117661167575234)) (lf 1957999) (lf 9372080983420424912926)) (node (node (lf 270353) (lf 8781541968785162420236) (lf 270353) (lf 270353)) (node (lf 131405532717255) (lf 8781560015069509140550) (lf 131405532717255) (lf 131405532717255)) (lf 2056315) (lf 9371864826031473524794)) (node (node (lf 3288670225) (lf 130851414065166) (lf 3288670225) (lf 3288670225)) (lf 14564384967) (lf 3277083) (lf 141300398063624))) (node (node (node (lf 95117487743115) (lf 1125976880843948040) (lf 95117487743115) (lf 95117487743115)) (node (lf 17114325179) (lf 9003056027753991962650) (lf 17114325179) (lf 17114325179)) (lf 1827033) (lf 3408249)) (node (node (lf 14362787992) (lf 945866977925742600) (lf 14362787992) (lf 14362787992)) (node (lf 8560262142083443769540) (lf 909834881834975274) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13577380161132323012656) (lf 9298275998224501112872)) (node (node (lf 12215238823) (lf 81373390077966) (lf 12215238823) (lf 12215238823)) (node (lf 7583965257) (lf 9224317903835385970762) (lf 7583965257) (lf 7583965257)) (lf 2072701) (lf 9150539933640156676168)) (node (node (lf 16241868980) (lf 891794094777729044) (lf 16241868980) (lf 16241868980)) (lf 14564384969) (lf 3260715) (lf 1157516373229092878))) (node (node (node (lf 3154370575) (lf 9932275720) (lf 3154370575) (lf 3154370575)) (node (lf 1548465) (lf 1107976775717404708) (lf 1548465) (lf 1548465)) (lf 1990851) (lf 1144026468625399884)) (node (node (lf 981871590655615114) (lf 1108016358136594440) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8043708269824413548682) (lf 1107996566926999594) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 68727597867093) (lf 8855274920576303972398)) (node (node (lf 1342130966965370923) (lf 945833992576598030) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 981902380739748034) (lf 137454926381166) (lf 981902380739748034) (lf 981902380739748034)) (lf 9445881518900173848766) (lf 9298239990318203011150)) (node (node (lf 12416639143) (lf 7748542319452104507412) (lf 12416639143) (lf 12416639143)) (lf 121510733439179) (lf 3227973) (lf 17248239642)))) (node (node (node (node (lf 13221666949) (lf 17248583748) (lf 13221666949) (lf 13221666949)) (node (lf 16711622825) (lf 1107970178647621658) (lf 16711622825) (lf 16711622825)) (lf 8389369933) (lf 3318163)) (node (node (lf 936845490254913678) (lf 134148203511816) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 117111747289221) (lf 1098987168514752548) (lf 117111747289221) (lf 117111747289221)) (lf 1117024664621220008) (lf 9372026936926361485336)) (node (node (lf 1302559) (lf 9395535884) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 9002920942854914785348) (lf 1695823) (lf 1695823)) (lf 1684415537855774774) (lf 9371864822732938641460)) (node (node (lf 131404458746023) (lf 7748524301755060109326) (lf 131404458746023) (lf 131404458746023)) (lf 121510330671253) (lf 3375377) (lf 9372081028500401651824))) (node (node (node (lf 13624254603) (lf 693631310173929480) (lf 13624254603) (lf 13624254603)) (node (lf 12685107381) (lf 7748524308352129875994) (lf 12685107381) (lf 12685107381)) (lf 14967070935) (lf 3244399)) (node (node (lf 117108525670533) (lf 137447141097480) (lf 117108525670533) (lf 117108525670533)) (node (lf 40136939708425) (lf 891803990382428198) (lf 40136939708425) (lf 40136939708425)) (lf 69826438094895) (lf 9297996775047603634216)) (node (node (lf 1319057) (lf 9002920912068589207564) (lf 1319057) (lf 1319057)) (node (lf 131406606491847) (lf 8781596043866528170054) (lf 131406606491847) (lf 131406606491847)) (lf 69827243499579) (lf 8855419042361449857082)) (node (node (lf 11879702673) (lf 9224443971639603740686) (lf 11879702673) (lf 11879702673)) (lf 14430134471) (lf 3440925) (lf 141302814277640))) (node (node (node (lf 95117487743109) (lf 909805195020582920) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226783) (lf 9003083049351756234778) (lf 12819226783) (lf 12819226783)) (lf 1810641) (lf 3187075)) (node (node (lf 84628054252200188107194376) (lf 1098989367538040840) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1663051) (lf 1107993268392067114) (lf 1663051) (lf 1663051)) (lf 1153054011731607728) (lf 9371729710346070769708)) (node (node (lf 57727112241161) (lf 7305604285601620901902) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 9003083075740035301450) (lf 16174948559) (lf 16174948559)) (lf 1153060609204125884) (lf 9372026963314640552008)) (node (node (lf 64324987297813) (lf 1125981278890655764) (lf 64324987297813) (lf 64324987297813)) (lf 14564368537) (lf 3359023) (lf 1157555955648282638))) (node (node (node (lf 113811198828687) (lf 84665214124040) (lf 113811198828687) (lf 113811198828687)) (node (lf 2105521) (lf 111055640805412) (lf 2105521) (lf 2105521)) (lf 16443547845) (lf 7822122127965194256400)) (node (node (lf 1286173) (lf 1126035154961088520) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 1071972167417741354) (lf 1679437) (lf 1679437)) (lf 1675407239156768820) (lf 9371846805035894243374)) (node (node (lf 24741897609229) (lf 1125977980355772430) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 9224480056511715786868) (lf 1744981) (lf 1744981)) (lf 1056881) (lf 9150566961834990714964)) (node (node (lf 1564855) (lf 115458653700116) (lf 1564855) (lf 1564855)) (lf 122610245066955) (lf 3539273) (lf 2105380)))) (node (node (node (node (lf 581641) (lf 1157559257941311558) (lf 581641) (lf 581641)) (node (lf 67624193450027) (lf 945840589646413850) (lf 67624193450027) (lf 67624193450027)) (lf 14832853197) (lf 3490145)) (node (node (lf 46731190542357) (lf 945847186716147720) (lf 46731190542357) (lf 46731190542357)) (node (lf 8412634141899923931268) (lf 13556596772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449960491) (lf 9371729701549977747484)) (node (node (lf 10551960982613844549646) (lf 7305793435686459179020) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 43435743043599) (lf 9224317900536851087428) (lf 43435743043599) (lf 43435743043599)) (lf 1117028513516011702) (lf 9372080995515052818484)) (node (node (lf 1071953480082833550) (lf 9002902898769591320590) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 9003002018649834406036) (lf 3522833) (lf 76974471086088))) (node (node (node (lf 1155085) (lf 891789696731021320) (lf 1155085) (lf 1155085)) (node (lf 4228341815) (lf 9076689881661633511450) (lf 4228341815) (lf 4228341815)) (lf 14967038159) (lf 3457393)) (node (node (lf 954862087250813060) (lf 13153894408) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 48933166948361) (lf 111061815083046) (lf 48933166948361) (lf 48933166948361)) (lf 132507191861423) (lf 9298059825442386935848)) (node (node (lf 160532187676709) (lf 8781596011980690964492) (lf 160532187676709) (lf 160532187676709)) (node (lf 8191291231262545068174) (lf 135253218738246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204578857179) (lf 9372026955618059157562)) (node (node (lf 11879653521) (lf 693635708891643924) (lf 11879653521) (lf 11879653521)) (lf 9076798002144061571270) (lf 3408159) (lf 141303753916424))) (node (node (node (lf 7526974222789667537028) (lf 1071934784021839880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 516145) (lf 9224480007033692536858) (lf 516145) (lf 516145)) (lf 2105553) (lf 3309947)) (node (node (lf 32437673631771) (lf 14093533192) (lf 32437673631771) (lf 32437673631771)) (node (lf 1486246157188972619) (lf 13288128554) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16443662547) (lf 9371864818334892130348)) (node (node (lf 128104984289447) (lf 9002704740385986658318) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399313) (lf 127557442535506) (lf 14027399313) (lf 14027399313)) (lf 69827243663455) (lf 9371927886321861476428)) (node (node (lf 12685058197) (lf 945837291111530516) (lf 12685058197) (lf 12685058197)) (lf 67626206978131) (lf 3375425) (lf 1157552657516003348))) (node (node (node (lf 927837191354318991) (lf 10334978056) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1630403) (lf 137447141097508) (lf 1630403) (lf 1630403)) (lf 66528037642281) (lf 9371720687753653223440)) (node (node (lf 85837127663781805736280076) (lf 78074720927756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100344237589254090412032012) (lf 15570108458) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134705544077493) (lf 9371900848231422787630)) (node (node (lf 11812577420) (lf 909805195020812302) (lf 11812577420) (lf 11812577420)) (lf 46734814781461) (lf 2105585) (lf 9372026969911710318676)) (node (node (lf 12819292327) (lf 134150351650836) (lf 12819292327) (lf 12819292327)) (lf 120410684874907) (lf 3293515) (lf 1157552658723962918)))) (node (node (node (node (lf 1677860873) (lf 17248698450) (lf 1677860873) (lf 1677860873)) (node (lf 12819325083) (lf 1125984577425588250) (lf 12819325083) (lf 12819325083)) (lf 14832803997) (lf 3195235)) (node (node (lf 1243039680132513813) (lf 108856349114376) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 5839118407) (lf 14093533220) (lf 5839118407) (lf 5839118407)) (lf 16846282987) (lf 9372026939125384740892)) (node (node (lf 8191210140627843104910) (lf 9076680866765797359628) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912858300559) (lf 9224444001326417690692) (lf 114912858300559) (lf 114912858300559)) (lf 113643749955258445950812216) (lf 9371900852629469298742)) (node (node (lf 3288719401) (lf 8781559984283183562766) (lf 3288719401) (lf 3288719401)) (lf 65426781003847) (lf 3408153) (lf 81372517662728))) (node (node (node (lf 42334217805837) (lf 9395339272) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341871) (lf 8560235090792355086362) (lf 8523341871) (lf 8523341871)) (lf 14966972575) (lf 3211639)) (node (node (lf 14429905049) (lf 909835981346619400) (lf 14429905049) (lf 14429905049)) (node (lf 119310502125765) (lf 134151559610406) (lf 119310502125765) (lf 119310502125765)) (lf 1080995317913600174) (lf 9298140890235679752232)) (node (node (lf 100617059377319) (lf 9076870017950147264524) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965263) (lf 9224471024023693590598) (lf 7583965263) (lf 7583965263)) (lf 9372081034555501134010) (lf 8855365006862502707272)) (node (node (lf 16308953269) (lf 8781343814799604269076) (lf 16308953269) (lf 16308953269)) (lf 8120901717) (lf 3326245) (lf 1157559254048997388))) (node (node (node (lf 7527046286980976582788) (lf 81366679191560) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1564857) (lf 909818389160312868) (lf 1564857) (lf 1564857)) (lf 1990885) (lf 3416479)) (node (node (lf 1270064576834289691) (lf 15570108424) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 129206375243915) (lf 1126008766681628714) (lf 129206375243915) (lf 129206375243915)) (lf 16846315731) (lf 9372080991117006307372)) (node (node (lf 127555698294953) (lf 78068144439310) (lf 127555698294953) (lf 127555698294953)) (node (lf 185823237144659) (lf 137453047332946) (lf 185823237144659) (lf 185823237144659)) (lf 9445881521099734106334) (lf 9372062994310682837068)) (node (node (lf 1499191) (lf 108861583835156) (lf 1499191) (lf 1499191)) (lf 67626072694859) (lf 3522881) (lf 1157516374034399258))) (node (node (node (lf 44531361898509) (lf 91262015537160) (lf 44531361898509) (lf 44531361898509)) (node (lf 46734412161093) (lf 1071964470836232228) (lf 46734412161093) (lf 46734412161093)) (lf 1621361843598065704) (lf 7822338300747308433424)) (node (node (lf 103914386186381) (lf 7305604284502109274124) (lf 103914386186381) (lf 103914386186381)) (node (lf 114912724082829) (lf 1126030756914511914) (lf 114912724082829) (lf 114912724082829)) (lf 9298276040562678857908) (lf 9371927869829187059758)) (node (node (lf 1433647) (lf 1098956382188945422) (lf 1433647) (lf 1433647)) (lf 102762974726248130400518164) (lf 3350935) (lf 9372081014206750490710)) (node (node (lf 8120639541) (lf 882790193923653658) (lf 8120639541) (lf 8120639541)) (lf 8191345281055680184474) (lf 3162451) (lf 17248337958))))) (node (node (node (node (node (lf 13020250244) (lf 2105386) (lf 13020250244) (lf 13020250244)) (node (lf 12416622761) (lf 10335059994) (lf 12416622761) (lf 12416622761)) (lf 6241869901) (lf 3342675)) (node (node (lf 97316511015053) (lf 115454224138248) (lf 97316511015053) (lf 97316511015053)) (node (lf 117111747322053) (lf 1044943972181000228) (lf 117111747322053) (lf 117111747322053)) (lf 1117024664621449384) (lf 9372080975723843518480)) (node (node (lf 8117414157133615939732) (lf 747674506507878412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8117504253868195217548) (lf 9224263857341322543172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1684415537923154006) (lf 9372080992216517935150)) (node (node (lf 97318524477583) (lf 107761669537806) (lf 97318524477583) (lf 97318524477583)) (lf 134704738771141) (lf 3383707) (lf 9372081016405773746266))) (node (node (node (lf 40134926082057) (lf 17249026170) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107771) (lf 8781532969282489057306) (lf 8389107771) (lf 8389107771)) (lf 8523604055) (lf 3211625)) (node (node (lf 117108257235077) (lf 130849266024456) (lf 117108257235077) (lf 117108257235077)) (node (lf 117661570228418) (lf 1108019656671526948) (lf 117661570228418) (lf 117661570228418)) (lf 69826572574799) (lf 7379481348182792060968)) (node (node (lf 1319071) (lf 9076689873965052117004) (lf 1319071) (lf 1319071)) (node (lf 113813078204559) (lf 9076707920249398837318) (lf 113813078204559) (lf 113813078204559)) (lf 69827377979483) (lf 8855364999165921312826)) (node (node (lf 7583703081) (lf 135249460641806) (lf 7583703081) (lf 7583703081)) (lf 122609976631495) (lf 3293467) (lf 141300532297736))) (node (node (node (lf 95118293049483) (lf 78067741605896) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819292335) (lf 9076843004048964386842) (lf 12819292335) (lf 12819292335)) (lf 1827025) (lf 3424633)) (node (node (lf 14362787998) (lf 1044946171204288520) (lf 14362787998) (lf 14362787998)) (node (lf 972891882211819716) (lf 945863679390810154) (lf 972891882211819716) (lf 972891882211819716)) (lf 111225898279995991730552880) (lf 9372062974519473537064)) (node (node (lf 1384489) (lf 9076464695083194810382) (lf 1384489) (lf 1384489)) (node (lf 7583965201) (lf 9224416983027188301898) (lf 7583965201) (lf 7583965201)) (lf 114852675792889672658288700) (lf 9150566955237920948296)) (node (node (lf 16241868982) (lf 9932406804) (lf 16241868982) (lf 16241868982)) (lf 16711885015) (lf 3309867) (lf 1157533965415399438))) (node (node (node (lf 5301854223) (lf 1071938082556772360) (lf 5301854223) (lf 5301854223)) (node (lf 2105533) (lf 1125991174495322148) (lf 2105533) (lf 2105533)) (lf 133056612303042) (lf 1144046259834699888)) (node (node (lf 981886983952629915) (lf 1126030756914511880) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8634004080183119200394) (lf 1126010965704917034) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727597867061) (lf 9371783754641110941742)) (node (node (lf 1417261) (lf 9529753614) (lf 1417261) (lf 1417261)) (node (lf 1089988771796639938) (lf 135256305746036) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 2105473) (lf 9372026966613175435342)) (node (node (lf 1515703) (lf 8781559987581718446100) (lf 1515703) (lf 1515703)) (lf 138003542139091) (lf 3260741) (lf 1157559254988521498)))) (node (node (node (node (lf 107762072780933) (lf 1157559257807093828) (lf 107762072780933) (lf 107762072780933)) (node (lf 16711622809) (lf 1125984577425539098) (lf 16711622809) (lf 16711622809)) (lf 6241755165) (lf 3375457)) (node (node (lf 936845490254913676) (lf 135247849357320) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 125908377182341) (lf 1107994367903711268) (lf 125908377182341) (lf 125908377182341)) (lf 1925227) (lf 9372080980121890029592)) (node (node (lf 34636696870927) (lf 91268860657676) (lf 34636696870927) (lf 34636696870927)) (node (lf 61028331806795) (lf 9076707919149887209540) (lf 61028331806795) (lf 61028331806795)) (lf 140204310192311) (lf 9298113875234985246772)) (node (node (lf 131403384938639) (lf 8560181040999756775438) (lf 131403384938639) (lf 131403384938639)) (lf 134704470204565) (lf 3440913) (lf 9372081032898448162936))) (node (node (node (lf 10403045515) (lf 76968229961736) (lf 10403045515) (lf 10403045515)) (node (lf 12685107357) (lf 108861986488346) (lf 12685107357) (lf 12685107357)) (lf 14967070927) (lf 3285391)) (node (node (lf 117110136348821) (lf 891820483057057800) (lf 117110136348821) (lf 117110136348821)) (node (lf 57729259986953) (lf 11140415526) (lf 57729259986953) (lf 57729259986953)) (lf 13503584177088541573166) (lf 9371783751342576058408)) (node (node (lf 29140078370853) (lf 9076707888363561631756) (lf 29140078370853) (lf 29140078370853)) (node (lf 122609439662223) (lf 9076743949046417866822) (lf 122609439662223) (lf 122609439662223)) (lf 13946306041455445885018) (lf 9150566947541339553850)) (node (node (lf 16174686383) (lf 9076897040647423164430) (lf 16174686383) (lf 16174686383)) (lf 16577650899) (lf 3473693) (lf 1318920))) (node (node (node (lf 112709673787525) (lf 945833992576417800) (lf 112709673787525) (lf 112709673787525)) (node (lf 17114325167) (lf 9076870025646728658970) (lf 17114325167) (lf 17114325167)) (lf 2105565) (lf 3219847)) (node (node (lf 14563877013) (lf 1107996566926999560) (lf 14563877013) (lf 14563877013)) (node (lf 12175328519692063703115) (lf 1126007667169984554) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 9445818464106941382832) (lf 9371765739143089799212)) (node (node (lf 57727649128485) (lf 7748326143371455447054) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432137) (lf 9224444004624952574026) (lf 14027432137) (lf 14027432137)) (lf 2089087) (lf 9298276015816687157320)) (node (node (lf 93091568025198314593222676) (lf 91269397528596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14564270233) (lf 3424565) (lf 1157559254183215118))) (node (node (node (lf 783713206245908618) (lf 882790193923571720) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2105505) (lf 115454224187428) (lf 2105505) (lf 2105505)) (lf 134155989721284) (lf 9371648630159615164432)) (node (node (lf 15944730714125) (lf 5682236762817187397644) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388921925) (lf 1098993765584617514) (lf 44535388921925) (lf 44535388921925)) (lf 1675405039931916340) (lf 9150512897748741242926)) (node (node (lf 11068316686594672459788) (lf 91268994875406) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 48933972369429) (lf 2105599) (lf 9298140914424935563348)) (node (node (lf 1499303) (lf 8781596016378737475604) (lf 1499303) (lf 1499303)) (lf 138003676356819) (lf 3162443) (lf 135248588226596)))) (node (node (node (node (lf 319503) (lf 17248632906) (lf 319503) (lf 319503)) (node (lf 67623924883483) (lf 10335109146) (lf 67623924883483) (lf 67623924883483)) (lf 14832853149) (lf 3514795)) (node (node (lf 46732801155093) (lf 11140382728) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412670170696942895236) (lf 1071967769371164708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8255266891) (lf 7822338307344378200092)) (node (node (lf 10671579279) (lf 7453367388276404027404) (lf 10671579279) (lf 10671579279)) (node (lf 61029271330891) (lf 127556503011396) (lf 61029271330891) (lf 61029271330891)) (lf 1144050661371592886) (lf 9371846809433940754486)) (node (node (lf 1071961176731410574) (lf 9076689875064563744782) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 9003002018649834291348) (lf 3293461) (lf 141296639508488))) (node (node (node (lf 24740957921293) (lf 909804095508938760) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341807) (lf 9224263834251578359834) (lf 4228341807) (lf 4228341807)) (lf 17114587351) (lf 3482023)) (node (node (lf 954862087519248516) (lf 1071964470836232200) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 57729259970569) (lf 115459861659686) (lf 57729259970569) (lf 57729259970569)) (lf 140203773485263) (lf 9371846801737359360040)) (node (node (lf 1368103) (lf 9076743917160580661260) (lf 1368103) (lf 1368103)) (node (lf 8781587041621250719886) (lf 137452242026566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204578791611) (lf 9298276008120105762874)) (node (node (lf 16174686377) (lf 7305604288900155785236) (lf 16174686377) (lf 16174686377)) (lf 5973401685) (lf 3178789) (lf 1157532865769537548))) (node (node (node (lf 7527046280383705464964) (lf 1107963581577674760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 466993) (lf 91262283989028) (lf 466993) (lf 466993)) (lf 9445732885817342951584) (lf 3342715)) (node (node (lf 50029859676187) (lf 1071972167417741320) (lf 50029859676187) (lf 50029859676187)) (node (lf 129206509478091) (lf 1071965570347876394) (lf 129206509478091) (lf 129206509478091)) (lf 2007283) (lf 9371927868729675431980)) (node (node (lf 128105521160359) (lf 9076491716680959082510) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174948497) (lf 130855977467986) (lf 16174948497) (lf 16174948497)) (lf 69827243663423) (lf 9150666036628746534988)) (node (node (lf 16443220149) (lf 1125981278890704916) (lf 16443220149) (lf 16443220149)) (lf 52232909905995) (lf 3408193) (lf 17248190484))) (node (node (node (lf 927837191354310794) (lf 1098962979258581000) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1663171) (lf 891820483057057828) (lf 1663171) (lf 1663171)) (lf 62129453998121) (lf 9371729694952907980816)) (node (node (lf 85837127663781805736230924) (lf 9224038646573628030988) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12249052440094493458444) (lf 15972810794) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 9298276040563618513108) (lf 9150548926545760272430)) (node (node (lf 103365905588364) (lf 945833992576647182) (lf 103365905588364) (lf 103365905588364)) (lf 64327135158293) (lf 3187075) (lf 9372062998708729348180)) (node (node (lf 16577388711) (lf 9224443974938138624020) (lf 16577388711) (lf 16577388711)) (lf 138003407855771) (lf 3342667) (lf 11140382753)))) (node (node (node (node (lf 4899151881) (lf 17248878696) (lf 4899151881) (lf 4899151881)) (node (lf 16845856923) (lf 7305793443383040573466) (lf 16845856923) (lf 16845856923)) (lf 14832738461) (lf 3228003)) (node (node (lf 86321931657349) (lf 111055640805384) (lf 86321931657349) (lf 86321931657349)) (node (lf 118211393167559) (lf 1071972167417741348) (lf 118211393167559) (lf 118211393167559)) (lf 16040943819) (lf 9372080982320913285148)) (node (node (lf 270367) (lf 9224254819355742208012) (lf 270367) (lf 270367)) (node (lf 131405666967751) (lf 9224480030123436720196) (lf 131405666967751) (lf 131405666967751)) (lf 113643749955257345633878072) (lf 9372026953419035902006)) (node (node (lf 3288719377) (lf 9224281842053018107918) (lf 3288719377) (lf 3288719377)) (lf 12617996333166656897094) (lf 3424537) (lf 141297176444936))) (node (node (node (lf 1207006483456327693) (lf 1071933684510195720) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12819325111) (lf 115459056353306) (lf 12819325111) (lf 12819325111)) (lf 778329) (lf 3252619)) (node (node (lf 14429905055) (lf 13288128520) (lf 14429905055) (lf 14429905055)) (node (lf 128106595147973) (lf 135251071254566) (lf 128106595147973) (lf 128106595147973)) (lf 1144046262788145326) (lf 9371927866530652176424)) (node (node (lf 100067236446375) (lf 9224470992137856385036) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436448841) (lf 9224480031222948347974) (lf 5436448841) (lf 5436448841)) (lf 9372081034555501002938) (lf 9298086864632337252424)) (node (node (lf 16308986039) (lf 9076491719979493965844) (lf 16308986039) (lf 16308986039)) (lf 8120901705) (lf 3211559) (lf 1157560353560641548))) (node (node (node (lf 1171471) (lf 882786895388639240) (lf 1171471) (lf 1171471)) (node (lf 1564849) (lf 945847186716147748) (lf 1564849) (lf 1564849)) (lf 1876163) (lf 3506557)) (node (node (lf 102815008792731) (lf 15972810760) (lf 102815008792731) (lf 102815008792731)) (node (lf 129207314800843) (lf 945866977925742634) (lf 129207314800843) (lf 129207314800843)) (lf 2056435) (lf 7896026214343152943150)) (node (node (lf 32438747504683) (lf 882783596853886990) (lf 32438747504683) (lf 32438747504683)) (node (lf 185823505580115) (lf 9076870056433054236754) (lf 185823505580115) (lf 185823505580115)) (lf 9445881521099734106302) (lf 9372081008709192351820)) (node (node (lf 65424767508519) (lf 8781541973183208931348) (lf 65424767508519) (lf 65424767508519)) (lf 50033349713947) (lf 3547567) (lf 1157533966220705818))) (node (node (node (lf 26939175854089) (lf 2818867208) (lf 26939175854089) (lf 26939175854089)) (node (lf 1459212463857270853) (lf 1107993268392067108) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 136904835899593) (lf 9371864802941729341456)) (node (node (lf 121506572230797) (lf 7748326142271943819276) (lf 121506572230797) (lf 121506572230797)) (node (lf 121509793849541) (lf 1126034055449444394) (lf 121509793849541) (lf 121509793849541)) (lf 69827109511255) (lf 9150666020136072118318)) (node (node (lf 25841409253391) (lf 1107963581577904142) (lf 25841409253391) (lf 25841409253391)) (lf 119311307530389) (lf 3416479) (lf 9298239996915272777818)) (node (node (lf 8120639529) (lf 891797393312612378) (lf 8120639529) (lf 8120639529)) (lf 9224371956933029675162) (lf 3195219) (lf 1071947978161569825))))) (node (node (node (node (node (lf 10000375941) (lf 1157533969039278148) (lf 10000375941) (lf 10000375941)) (node (lf 12416622745) (lf 1071941381091786778) (lf 12416622745) (lf 12416622745)) (lf 6241820749) (lf 3391829)) (node (node (lf 114910844559501) (lf 294920) (lf 114910844559501) (lf 114910844559501)) (node (lf 125907840344261) (lf 13288128548) (lf 125907840344261) (lf 125907840344261)) (lf 1080992018976014504) (lf 9371765728147973521432)) (node (node (lf 8117414157133615939724) (lf 891789696731217932) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 990906280989769868) (lf 7748542345840383574084) (lf 990906280989769868) (lf 990906280989769868)) (lf 1684415537923153974) (lf 9371765743541136310324)) (node (node (lf 131403519221927) (lf 8781532962685419290638) (lf 131403519221927) (lf 131403519221927)) (lf 119311307415701) (lf 3244301) (lf 9298276037806919712880))) (node (node (node (lf 9597722763) (lf 639588113840177160) (lf 9597722763) (lf 9597722763)) (node (lf 8389107757) (lf 9224254827052323602458) (lf 8389107757) (lf 8389107757)) (lf 6376054815) (lf 3309929)) (node (node (lf 117110136316053) (lf 134148203560968) (lf 117110136316053) (lf 117110136316053)) (node (lf 1646665) (lf 1126034055449444388) (lf 1646665) (lf 1646665)) (lf 69826572574767) (lf 9371765736944066543656)) (node (node (lf 1319069) (lf 9224263826554996965388) (lf 1319069) (lf 1319069)) (node (lf 122609439694991) (lf 9224281872839343685702) (lf 122609439694991) (lf 122609439694991)) (lf 69827377979451) (lf 9371873833230728282170)) (node (node (lf 7583703057) (lf 137448483930126) (lf 7583703057) (lf 7583703057)) (lf 14967038163) (lf 3375389) (lf 111059332055048))) (node (node (node (lf 112710479093899) (lf 78068144259080) (lf 112710479093899) (lf 112710479093899)) (node (lf 12819292319) (lf 9224416956638909235226) (lf 12819292319) (lf 12819292319)) (lf 2105567) (lf 3449251)) (node (node (lf 10330573028833030774804) (lf 13556596744) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1044953874766045382) (lf 13153894442) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 13577380161131920359472) (lf 9372080988917983051816)) (node (node (lf 22542605918217) (lf 693632410356760590) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448525) (lf 130855440597066) (lf 14027448525) (lf 14027448525)) (lf 14020102025498824769596) (lf 9150666034429723279432)) (node (node (lf 1482805) (lf 1071938082556903444) (lf 1482805) (lf 1482805)) (lf 14564384921) (lf 3326251) (lf 1157536164438687758))) (node (node (node (lf 113811198713999) (lf 1125981278890524680) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515697) (lf 107756703268900) (lf 1515697) (lf 1515697)) (lf 16443580645) (lf 1144052856904466556)) (node (node (lf 981886983818403978) (lf 1108019656671526920) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8634058123378647646346) (lf 1044950569250865194) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 66528305913909) (lf 7600959373956556062766)) (node (node (lf 26941055131685) (lf 1071934784022020110) (lf 26941055131685) (lf 26941055131685)) (node (lf 1089990970819895490) (lf 9224471046013926146158) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 1056895) (lf 9372062995410194464846)) (node (node (lf 12416639143) (lf 9076707892761608142868) (lf 12416639143) (lf 12416639143)) (lf 138003542139083) (lf 3293509) (lf 141298384551972)))) (node (node (node (node (lf 122889) (lf 1157552660871446598) (lf 122889) (lf 122889)) (node (lf 1531963) (lf 91269800181786) (lf 1531963) (lf 1531963)) (lf 8389369885) (lf 3408225)) (node (node (lf 1220629) (lf 137447141048328) (lf 1220629) (lf 1220629)) (node (lf 8412670172896167502018) (lf 1126008766681628708) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8255299691) (lf 7822194192156302082076)) (node (node (lf 10551960982613844549658) (lf 891789696731267084) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 44535523139599) (lf 9224281871739832057924) (lf 44535523139599) (lf 44535523139599)) (lf 1144050661371822294) (lf 9371900851529957670964)) (node (node (lf 855780697969049742) (lf 108861181181966) (lf 855780697969049742) (lf 855780697969049742)) (lf 9003002018649834406084) (lf 3457297) (lf 2105377))) (node (node (node (lf 13624270987) (lf 76968632614920) (lf 13624270987) (lf 13624270987)) (node (lf 12685058205) (lf 8781541976481743814682) (lf 12685058205) (lf 12685058205)) (lf 17114587355) (lf 3408241)) (node (node (lf 810733705035423876) (lf 909834881834975240) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 44535120437257) (lf 107763280150566) (lf 44535120437257) (lf 44535120437257)) (lf 13503584176538449985582) (lf 7822320299542938452008)) (node (node (lf 160531650773029) (lf 9224281840953506480140) (lf 160531650773029) (lf 160531650773029)) (node (lf 131405532684431) (lf 9224317901636362715206) (lf 131405532684431) (lf 131405532684431)) (lf 13946297033705294348346) (lf 9371927876426256826426)) (node (node (lf 11879686313) (lf 9224470993237368012814) (lf 11879686313) (lf 11879686313)) (lf 14967038151) (lf 3490077) (lf 2105352))) (node (node (node (lf 112710479093893) (lf 1044913185854963720) (lf 112710479093893) (lf 112710479093893)) (node (lf 516157) (lf 9076897047244492931098) (lf 516157) (lf 516157)) (lf 1777873) (lf 3244411)) (node (node (lf 972878685320454292) (lf 1126010965704917000) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1486246156383649867) (lf 909835981346619434) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1153054011328954544) (lf 9150503889449974857772)) (node (node (lf 57728185999397) (lf 84671925010446) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027432081) (lf 9076897073632771997770) (lf 14027432081) (lf 14027432081)) (lf 69827243729007) (lf 9372062992111659581512)) (node (node (lf 12416622741) (lf 891794094777778196) (lf 12416622741) (lf 12416622741)) (lf 16711884953) (lf 3359031) (lf 1157536164841340948))) (node (node (node (lf 927828394321764490) (lf 891797393312530440) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9445588753034933305504) (lf 344100) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1908841) (lf 6346436645261274316816)) (node (node (lf 51129237069845) (lf 639588115316588556) (lf 51129237069845) (lf 51129237069845)) (node (lf 42336231399437) (lf 1108000964973576234) (lf 42336231399437) (lf 42336231399437)) (lf 136905641205941) (lf 9298086850338686091310)) (node (node (lf 103365905588364) (lf 882783596853936142) (lf 103365905588364) (lf 103365905588364)) (lf 51132995625029) (lf 2105597) (lf 9371927890719907987540)) (node (node (lf 16577388711) (lf 9076743921558627172372) (lf 16577388711) (lf 16577388711)) (lf 138003676356811) (lf 3195211) (lf 91270269976614)))) (node (node (node (node (lf 581647) (lf 1157559258209747018) (lf 581647) (lf 581647)) (node (lf 12685107355) (lf 1071941381091835930) (lf 12685107355) (lf 12685107355)) (lf 14832804045) (lf 3539297)) (node (node (lf 1243039678521868309) (lf 1125991174495322120) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8412670172895966150788) (lf 1107996566926999588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8255266859) (lf 9371864809538799108124)) (node (node (lf 14966579355) (lf 107761535320076) (lf 14966579355) (lf 14966579355)) (node (lf 61028197556239) (lf 134153572876356) (lf 61028197556239) (lf 61028197556239)) (lf 1144050111280234678) (lf 9371864823832450269238)) (node (node (lf 1071961176664227982) (lf 9224263827654508593166) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1761367) (lf 3326229) (lf 141296773742600))) (node (node (node (lf 42333143965709) (lf 945832893064773640) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341791) (lf 111061009776666) (lf 4228341791) (lf 4228341791)) (lf 14967038111) (lf 3506545)) (node (node (lf 12282224793) (lf 1107993268392067080) (lf 12282224793) (lf 12282224793)) (node (lf 99135754527527676485861384) (lf 127554489745446) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1144046262788374734) (lf 9371864816135868874792)) (node (node (lf 3154452519) (lf 9224317869750525509644) (lf 3154452519) (lf 3154452519)) (node (lf 8781650092566125297806) (lf 9076870049835984470086) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 138004481663163) (lf 9372062984415078187066)) (node (node (lf 16174686353) (lf 7748326146669990330388) (lf 16174686353) (lf 16174686353)) (lf 5973401673) (lf 3227941) (lf 1157540562351046668))) (node (node (node (lf 7527046286980976582794) (lf 1125977980355592200) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96718788214909369626001440) (lf 882796790993436708) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2900074) (lf 3375485)) (node (node (lf 50031738724379) (lf 1108000964973576200) (lf 50031738724379) (lf 50031738724379)) (node (lf 113813212455051) (lf 1098987168514752554) (lf 113813212455051) (lf 113813212455051)) (lf 16577880275) (lf 9372026947921477763116)) (node (node (lf 101166882300070) (lf 9224065669270903930894) (lf 101166882300070) (lf 101166882300070)) (node (lf 1728595) (lf 134154512400466) (lf 1728595) (lf 1728595)) (lf 140204578889967) (lf 9298239989218691383372)) (node (node (lf 16443154581) (lf 7453367392674450538516) (lf 16443154581) (lf 16443154581)) (lf 67626341195851) (lf 3440961) (lf 1157559254585868308))) (node (node (node (lf 9346855575561) (lf 1107970178647539720) (lf 9346855575561) (lf 9346855575561)) (node (lf 1728707) (lf 909834881834975268) (lf 1728707) (lf 1728707)) (lf 66527500509225) (lf 9371765723749927010320)) (node (node (lf 86322065875085) (lf 693631310845132812) (lf 86322065875085) (lf 86322065875085)) (node (lf 12249052440094493409292) (lf 16778215466) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 9298276040563618513076) (lf 9371909855430677545006)) (node (node (lf 12617883788) (lf 9529802766) (lf 12617883788) (lf 12617883788)) (lf 64327135043605) (lf 3252619) (lf 9372081013107238862932)) (node (node (lf 8120639543) (lf 9224470996535902896148) (lf 8120639543) (lf 8120639543)) (lf 138003407790235) (lf 3391821) (lf 11141390374)))) (node (node (node (node (lf 22541666230281) (lf 17248927854) (lf 22541666230281) (lf 22541666230281)) (node (lf 1126004373065261210) (lf 7453367395972985421850) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6376087639) (lf 3260771)) (node (node (lf 99516339658901) (lf 115454224187400) (lf 99516339658901) (lf 99516339658901)) (node (lf 963883583378350274) (lf 1108000964973576228) (lf 963883583378350274) (lf 963883583378350274)) (lf 16846250187) (lf 9371765731446508404766)) (node (node (lf 270365) (lf 7748524300655548481548) (lf 270365) (lf 270365)) (node (lf 114912858267791) (lf 7748542346939895201862) (lf 114912858267791) (lf 114912858267791)) (lf 9445854497302812229816) (lf 9372062982216054931510)) (node (node (lf 3288702993) (lf 115458251046926) (lf 3288702993) (lf 3288702993)) (lf 12618104422856315822150) (lf 3490073) (lf 17247272968))) (node (node (node (lf 1207006484530167821) (lf 1098955282677071880) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12819325103) (lf 9002956948562189631514) (lf 12819325103) (lf 12819325103)) (lf 106390194915959185433296928) (lf 3277175)) (node (node (lf 12215107736) (lf 1098987168514752520) (lf 12215107736) (lf 12215107736)) (node (lf 128107132035271) (lf 137450094542886) (lf 128107132035271) (lf 128107132035271)) (lf 1144045712696787118) (lf 9298239969427482083368)) (node (node (lf 11678318759) (lf 5682263785514463297550) (lf 11678318759) (lf 11678318759)) (node (lf 7583965261) (lf 115462277578826) (lf 7583965261) (lf 7583965261)) (lf 9372081034554964132026) (lf 9371873840927309676616)) (node (node (lf 12483739828) (lf 9224065672569438814228) (lf 12483739828) (lf 12483739828)) (lf 8120901657) (lf 3162411) (lf 1157506477624295438))) (node (node (node (lf 25840603766799) (lf 891794094777597960) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105535) (lf 11140382756) (lf 2105535) (lf 2105535)) (lf 1990891) (lf 3383707)) (node (node (lf 120407060603019) (lf 16375513096) (lf 120407060603019) (lf 120407060603019)) (node (lf 120410416439435) (lf 13556596778) (lf 120410416439435) (lf 120410416439435)) (lf 1990867) (lf 9150404811357684154414)) (node (node (lf 1342130966160048171) (lf 891790796242845710) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 185823505596499) (lf 9224444009022999085138) (lf 185823505596499) (lf 185823505596499)) (lf 9445881521099733975230) (lf 9150539936938691559502)) (node (node (lf 65425170161703) (lf 9076689878363098628116) (lf 65425170161703) (lf 65425170161703)) (lf 67626072694811) (lf 3178821) (lf 1157536165243994138))) (node (node (node (lf 44531361898505) (lf 107756703219720) (lf 44531361898505) (lf 44531361898505)) (node (lf 178125984563269) (lf 1126007667169984548) (lf 178125984563269) (lf 178125984563269)) (lf 128108474212521) (lf 9371900831738748370960)) (node (node (lf 121508719730837) (lf 84671790792716) (lf 121508719730837) (lf 121508719730837)) (node (lf 112713566560397) (lf 7453376426261984362564) (lf 112713566560397) (lf 112713566560397)) (lf 69827109511223) (lf 9298239972726016966702)) (node (node (lf 61026049810471) (lf 1125977980355821582) (lf 61026049810471) (lf 61026049810471)) (lf 121510330785989) (lf 3449251) (lf 9372026973210245202010)) (node (node (lf 8120639513) (lf 909811792090529818) (lf 8120639513) (lf 8120639513)) (lf 9224371956933029609626) (lf 3227987) (lf 1071947979437228070))))))
set_option maxRecDepth 524288 in
private def p18947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e63d787eb0ada09ac13481570ff6051c35b416d8f5e172423785710ada1d6c2b7875d0aca1144136826904ca1c8c00380cf0d120efc0ff816d0cfa012434b87d50a8e024427081d90e1505b62b8856d0eb609b413484510e46001c067868903fe0efc00480330b921c7c237856f0eba15cc3ac81a7068a00840b687170da505b62b2816d098e202c318827f0afe179c32285790a3a16e427281308e4709ac2b6826502f2302c369471f8ada114c228826d04d609a4132871f02f20234369867d003e1fac3dc8689025a00d4067870b01521a5a38fc5710ada1d6c0fe81450b9211bc2b7875d0ae61594228826d04d2099400380cf0d1212141df801f08ce19f40ec80490e161a5c27285468e3b007c3d5471b84d609a40ad45c98ada15c43ad85730eb209ac134881d08e6056c35b45778aee2e12113c5710ade114422684f709f2134c1c8416d8342089c0b684c717b2172238ac45304da09ac02d8059004e022a0e6c11f03991c1e2ef82828c33186422b46cd88ae2e8c167468784fe304c09746778b52196c2cd46618a4615b42b7875d089a111c132825f043e0ffc39185290ea513ee3d287a305521eaa27cc4fb08b613e216ac56d0ae61c7416a8715068615c438f84710ade1c8438b86cd0aca068426386310afe1674330882109ca1c1c33b868703fe04841de826904ca076404780c68e2f09ac13281708cef198433b856d0ae21c7c2b7872108a209b4134882109ca2f9c38346618ae615c416a86610e2d19de2b7856d0e4215c438f871b09c60b5438b867710411c5e2b685730e3a0b5438a85710e3e1a7e238881c8cef15cc2b8866188ce120a16ac56d0ae21c7c2b7872108a6114416a871b09c6208431782c908ce2fc2317c5710ade11ac5f842d588a6114434f82c708de308c13c856d0ae61c7416a8717067e15bc390840b0cc21594136826b183a00cc17b85f70afa18bc26381a70cee307e5c9808a8d3f308c1448c1d0d3e307a60ec56d05aa1c5c229826d04d63072611c56d05aa1c5c229826d04d6308c60ec08d183a19da611cc2308a2114c162869f184d308e2288453058a11341368269019e1c661c886a78756030a34fc56d08a609b41358029004e2fcc04587c90d3e19dc0308719053a031216ac56d0cc215cc2b8845308a2113416a86a7050a0c0c18482c9005612142338c2507291a9e2b7856d0e4215c438f871b09c615cc38e82d50d4e11cc40e882108ce30a216ac26b04d20b54237815a85ab308c4108453089a207423f8c29050a0b541844c298ae215bc5f8c4d509e90b5640e847f184620842b6866108a61144226828517e20c0c0158c270722134c23282d517f1309e2b68661184b001c0024c238ada15c438f856f0e4219842298451089a1384271871b050a0e541818309000e30860158004983f15b43308004983b15b413582650f7200e40ba86cc9837041c32cc0310009151e114840f0a3a151c321865b0cb12f9e05380ce86f3138c1dd84090a3a0de45f38642983330541414c178ae215cc242457588ae15d430c4c158bd216ec0994c138b72304630585e6981f09fc2efc4570bbe30363258618981720143dc816b0fd5302626e821d0389301e22d81c4980b201440f817f0ff5300e01680e8980308740704bff822a038a5fec45308a200241644bfb803220425fcc3ab17e92fde016800481bf105406f810697eb09cc1524bf1869a2fc25f9c25f088e046a02ac02900a92fc614282c497df00a400244cf8ae60d442674bed8ae6133a5bcc45716f2057a5f5c36306ca136c1ff429584e20a525f4c4630009185e01480508b07160c30b4be78cb6181a309c5810c2610fa2fcc6150bf11fc655083dd1531168606d85ff0c7a16822e6c4490591073607a81cd0b56191c2e647ef8fde1fc41374bdb84e22f6a5cccb9902c12f9626e846497c7105c1ca4be18be217fa5efc5a50ca7182c3294bdd8936119214fc273053d18ce2b584c50bb3095c31986350bb12f6e1c1836697b3196c3174bd78bfe2f5631e864e97a7197c304461b8c36115a3b1c5730ade15b43b484a70ec52f46135825f093a06425e7c17d02c52f361858b8e8af715ec2e34bcb89322f261698b9902c52f1e24d8bc58ae615b425b45f18c7a17c22e0c5c1025e15dc2db4bc386e22eba2ddc57b0b752f062498b828aeb15d42da8132977f09ac132802b00120bfc0b880588b7f2e942df4bbd86e20d745ddc28317732e2c2fd4bb7801600125dac0ed01b12ece1cb835e8c07182c3014bb180721ee230fc61f08ad2ebe22b835d0c3f187c300c62d0c012eb615e84828b7b04e422b85bd0c9a186a5d5c0150f912ea604a87d6974f187c22b4ba58c9616d25d1cb770be12e865bd8160973f009c0384b9d85d62e52281c5030e052e3e5c782d29737115c1888621172e0b4a5ccc5c5172f182c2f94b95971e0b425c9c009170d2dc62498b70972315d42ef8280971f2dfc2f84b8d80221eba5c5c64b0bbd0ea62b8856d0752143a034c45308a2111c136826907560d9415280c3018a0cdc0348005014a033a5c4c0ed007d2e1e0138004970b17040b04b8388ae2de40b14b818c7a17025bfc5770c3b187422b4b7d87560da25b8cb7116f7115c5bcc5c116ef18f430e4b758c9a16f25b9c17f0926058a5b8c17f02c52dbe249880496db114c228829d0585) (ReplayFast.packedGroup 6 0x43616c8004819711bc2b685710ae61e240e380eb0082114c136826b04d2023434080370e46032c0ad870a8197114c22882c900160a1405a40a188de15b42b885730f1207ec2b7878b09ca08a4207804104d609a40e6879502b60544360404b83f6047c1df8091018d01062b7856d0ae61e2c2b88789006602843458121077e07fc02087110cae11341368265019604142b68573009619945f740cb8ade15b42b9878b0ae21e24020871109ca198441040418ada15cc1328041089a09b402586650a8a032c0028029020a1a6c01584e103321a84019842103da0b52065c041009615b42b98665019600142b68573089a09b41328027005200ac082810d0d35032e020804b0ada15cc2b7878b0cca15c43c48451089a09b413284e30ee60e540028b93005200ac08283610d3501162b8856d03de1364288404186f2012c2b685710ae61e24050868b03fe0efc09080330ade1e2c332808f0702001401384090196166c2ce857d0afe16a42c687530d36011402080470dae1a040b6819f0682020a204c5730ada114c136826b04d2056c04586c1003e1a021bcc04b0ada15c42b9878901421a2c0ff866504d20994237840903b2023c002802900560de42a3877286f315bc2b685730f1615c43c48565089a111c27183790fca205c1ab83dd07f61dfa2a3c5710ae615b4204826904ca07641c0808f0f12028434581ff077e0484019856f0f1602b4318869a881313840eb846f009615b42b885730f12028434581ff077e15bc3c586650aca11341368265000a00a408285470d350e062b7856d0ae61e2c20784090d3602b43b942258ae215bc1c084d309e90676229826d04d6019c045404b8ada15c42b9878901421a2c0038009033a13840ff83bf0aca09ac13485e702b611bc28e86450afe175c32085850b9e119c11381990d42151409a804b05aa08e40f0419d8ade15b42b9878b0ae21e24228844d04d209942d741998ae615b433285a7000a001c2d3856d0ae61994002800901421a2c2b7878b0ae21e24228844d04d209942d7867709aa13842b685710ae61e24050868b03fe0efc2b7856508a2113413582690012179c0ad846f08ce147427a86630c8a0e442bf85d70d4e012e2a2856d0ae215cc3c480a10d1607fc090856f0f1615940dc813b0e661c04112823504ae06740cc868100961b5a2f3c0a10ae615c433e85e717f919de26a85a7014215cc2b686650ae215bc135826909ee119c0028bfd02b619f232ec80d1025195e34d840f012218c63a98677018d169e13680270d1115162b9856d0cca18c400285a7100a15143fd46318ada15cc050868b0ade1e2c2b8878908a21134135826904ca001c00481570cfa2ff424284670b5f0e540ec87730c621c422d3c027171a1f0a2c0c469090515162b9856d04d6097c02e817d031e1c02079c773015a1c42050c3050ae615b4332800501e6009c014802b01421a6c08786610219043e2b7856d0ae61e2c2b8878909c613943b980a70e2103ce18280330ae615b4332844d088e09b4135826904ca097c0028027005200ac0508bf30d361a841b0842105aa02ec3bc842701e60354069877f0e660ffc5c6853703da063c3e187ef0e0212e40c0880081e715bc2b685730f1608a4207811f0aca099412f80f30b4e16bc2c285810b6219740878545046e148c10f8732884315bc2b685730f1608a4207811f0aca113422382390cae03cc2d385af0b0a16042d8865d021e1514210852307fe1dfa32bc2390ada15c42b9878903ee15bc3c58229081e1594226844701aa1dfc1ff8523171a15140f086570cbe173a086c56f0ada15cc3c58229081e09b45f986a10ae21e242b2844d088e1f943e680d5021a1dfc1ff8523171a1514401865703da161416a85cf03ee07821b0c56d0ae609b45f986a10ade1e2c2b8878908a2113427084e309ca1dcc388839306c203140f681b90e662e3406987da86c315b42b9826d17e61a84229844706c20eac3bf833301aa1d943e087df06261f72182c45104da09a400380ce814315bc2b685730f1615c43c4844d04da099401481050cc202843b984e310410b662b9856d08a61134136826b04ca0c1416c802f00620b5c3bf8089020e2fcc3b286810d361a8403080d50f81192632486150b3d20363d882ab10192fc60178004900f07d42884753845203d227dc4fb100d1c2e2b9856d0e1611c43a9470b8ae615b4385874a8e3b11cc38e4bd997b218325f3c44d04da099460d80b097b3197c2d84807900e202415687a2975315bc2b6877708a61144405827b058a1d4238fc00b052d1986330871e97470eac1b2463b8c9a18ea5c2c4d503ae203e0f681c08d1300a45f944fb89f60ad434447a59022206c1cd88228e3f1c7c233875b8ae215bc26a81d709ed1d6604686808e3f1c6c2298451059215cc2b8856d0e3e20743c4874b0ea711dc360471f88a6114416485710ada207440587af056a1d3c385c4730d691b4e2b8856f0142027c27c46b78ae215bc2b6878d0a021dea34bcbb10db51a26155880e8cfb15cc2b8848b0ada1e2434586c10e9611dc01287aa8cc715cc2b8845308a20b142414661871a18ba318c4e51751179e23384848b930a0c2bccc13026105b6391816d0ada198c226826d04ca15e40f680050e2e00ac01480270e2a19840828bf3104a02fc26e809f0381)) (q (ReplayFast.packedGroup 6 0x7b438c84f4809715bc2b685710f1a09b4134866108a2033c34683bf03fe1384012846f0aca147409080430c8a191c30886430cb617dc229844d04d6099413c819900960324142875d020a0424046869d0d0a00dc3dc410580820cfc2b7856d0cce1594136844d088e09940198bef020a1a74206843f05e60b2c1fd878507aa0f643f040c98ade15b4333804300961594270802508de09b4134866108a2033c34685710f1a05e4096844d04ca1ddc14b80930d3a042402381cc80970a2431740438ae20094096857309050096330856f0ada15c43c68667008209b4228844d04d209940128105021200a4067868d00861d4423887ab00421a140248004808715bc2b6826d0cc20994226802502120414014866717fa0012012c56d0ade19842b8878d008209b4229845104d609a402180cf05921a343a884710f56009406440438ada15bc33080430ea201042b7856d0ae21e34238866704da114c228826b04d2033c3d5868d00421a1460f808c808715b42b7869d0cc215c43c68667008209b4229845104d2033c163868d0096002411b87150e361b1c38e86850086001211bc199025a19842b8856f0ada1134223828505fe1ddc27a809309a21f443ec87cf07f20f6c3c2412d8ade15b409687170db504b62b6856f046e13cc389846708d615bc2b685710f1a114c228826b04d2056c16486c70e1604b43f442378ade15c4233846b0ada1e34020845308a208dc161869f0ea108de22d82370ade15b43338ba2846f119c23586610ade15b42b8878d0082114c228844d07221ddc11b847105921d4211bc7d310120dcc40c422981460012112c46708c904460918061085202042c5858f0cbe18d42d885ad0222093c07841fd8ade15b40fdc6670009068e40e856f0ada15c43c6804104d609a423980c982b61b1a050c0291849012e33080a1009609cc2b68453089a09b413582650212068c0b687b9011a03220d1c1a3039b11ac2b8856f09aa13d414580048347114c0cfc44d06110666235822482f304840ff83bf018e192428e410f88d6119203dc27309a62df2025c07b089a0994136804b020e00bc229844d04da09ac183808d019501ee226826504da012c083845304d60224050807b01960b5c16d8bc504d6097c0ca845304da02242b688050f721f2440f81810cea1a4c01a86ca80f7114c135826d0112113413281070ada0c1c0b68661021e1ee403d866c821f1f8c3dc80ed0fa9043623981fd0bb2131a07ac0410ae215b439b84730d5903ce10a81608097114c226826d04d6099401680890cc2042402580cb82da15b413582650f7205d4064c07b0cda00ec339407b806e00e4348404b889a00c42298306808303cc020804b00f61eea025c0c9008215b42b9804b0d360994226826d021215bc332857101ea043406584f8821b15b42b9804b0d360994020844d04da042407a86d30192199422980ad17ce0c1a07ac5710ade02a405584f880f703242b6857308a609ac1368041011a1a04079844d04ca012c34d81090f6201dc3e6807b00160c2203dc56d0ae609b4020844d04ca012c34d8107005a01ea079c26500821134136856d0ae6012c34d81090ade1e2c2b8878909c6139407940c98ada15cc229826b04da010404686810192010405040c982da01042b9856d17621b5a050c26b04ca05ba03fc0610f9101ee332800480f3099412f849f043d012e03d804b0afa16a402085730ada114c2268309014201e403f8773050a1d2a050c56d0ae60104132826b02f21b5c229826d006a1d6203dc0410ae615b4135826502da05e436b803b0f7101e62b6857308a609ac1368041011a1a0430385a90ade1e2c207811f0ae21e2422684e3077601ec3a9837b006e09e403c407b8ae615b4228826d04d2023c049807a80ff15b42b9845304d609b4020808d0d0215bc3c58229081e047c228826901ea1e54047802100f7033c345407986121c8a025c56d0ae6047c02085710f12114c136826b0b36190c025871100f21a2c1df81ff0192031c047808d0d02007c360856504d609a413281d902b61384237851c80f301042b6857308a609b413587590ada15c42b9878901421de41dc860f0b6615bc3c5840f023e01042b2807904a207dc16a80b70d42109c21f811300fe01ec3ca40798c8615b42b9804b0e2215c43c480a10ef20ee408685d50ade1e2c114811f0aca095c03c810f0a36140416a80b70d4208dc0dc8732821b15cc2b6845104da09a412a81a30d82033c2b685710ae61e242b2810f00fa1472050c56d0ae6012c38886430baa15bc3c58229023e01042b887890aca114c136826b017202ec35082d503ee08e412b8079021e029c04687730d020eec0d1851d0d8201f6237871a80f311441368269019d012e2ea85b30b3615bc2b685730f1608a408f80410ae21e242b2845304da09ac0fd804b0d16028421e83b90ef202e405d86a105aa08e412b811300ba0224340807900f9032e1c6810c80f315cc2b6825300f2044c05c86a080fb15b42b985710f1202841dc8779087a166c025868b03f617542d9856f0f1608a408f80410aca02e405d86a105aa08e412b811300fa1e52050c56d0ae615c43c4859b00961a2c228826d04d2028404780ce814315b42b885730f1207ec2b7878b09ca1594321851d0b36012c345845104da09a406780cb0141) (ReplayFast.packedGroup 6 0x14762e982568a3700444424515822a01ba152c273065e0a92281c15f026e04ba27fc495092e2b7a19cc49315ed05e60168178866b0e6c1ed82d317c20d7a12ec45716ee18aa0cbc339088a0cd20c9c19304ba065a27ec49110290666247819889a7197c2e544c5868a04ba23bc013002e1e5a21ec3d1171d10be2b8856d00821d9c238873e88532e343fd44278a62194c2f944098ae215b4204409d822a001404e80e288430454601440f891e207a206c5730ae2114c228826b04d2055c162848a82b309ac1348158881313641ecc1f10a21027604e80be87ab15c42b7874d0a4a1d121dfc4730d650ee61f982e8875315bc2b683f10a710e76316863e870318b4328437b800a0294060437987ee14e21b0c49117350d1622b8c0d0b690d062b8856d00821e0c23986bc85e70f7c39742db8ae615bc020877d0a4e1caa16cc3d106bd031e2b9856d018d0b5e31e862a856f123c2a783df04a90a2e247854f04a90a262a7853084f312541f082d284db0f4412ac53116fe193a04ec30504da1134132809c84a70f7c0f042518ece1bb42538760849f05ac0b0423982f62e0a11bc30b046705ec25e41138ae615c42b78112833f15c42b680410e16067c23a874e844714c45eb835e82130454062409d813a04220ffc4a7170507f606985730ada1c94253872683f7171c29885d10ca907de1cd81e18c3e0d7a0e6c6e30a4e1bfa0d3c4990ade15b437886ef0347149c2928bc8833f15c42b6870b0d8906662a784ae812b15c42b68095033213fc27e86dc833315b42b8809505aa140437b4179822a01d20bac64d0c5105be1078b82825b188c22b41138f0e1afc23b8748822314ac294801e820b207c188881081e308545c140dd8ada007c37d85290dc903560be8b7881a712ac254804081970f8424a8b94818f1b9c39f84a70e7502e62178562812b1b7c28186f4812312b4239850681030d34209845480ff049c084406189b20da202fc441088a0c1a012c3c308660d2422a4021887e2f64089401f804a15b42b78021003e009c0fd40218042001c04040258ade15b4136845304d609940468685004a05d42b6856f0d2e1d72012c453033e008600f826d08a611341358265004207f4013802d005e041c0468453089a0c1c0654021804a15bc2b685710f1a09b42298451089a09ac13482650012002c084808d03b2033c34e86850e261a3404887d70f3a139c010877705121d42011c5730ae20af42c0401f8f9201fc2b7856d0cce15c41368453088e09ac12f802303460af404586850102007c02f811b017202dc39085150d6e1ecc03b80a10f79017e136856d0ade114c135808b0d0a097c351805f0e0a063c2b7856d0d46008c03f845304d609b4045868500c21da414e809383da031200fc26904d601fc01181a30ada15bc346845304da022c34282bd012a024c00f86c702ae04d403b85710f1a0efc0ff8081011e048c223825f03da031c39080bf0b32167408d865f0c8e03442e785ab03c2093c11980f10e72037434e40958ade15b42b8878d0d1a0efc0ff807f0046068c15e8081011e0104229826b04da022c3428345034e048c23782990aca111c12f835707562fe4063877b018216642cf811b0cbe18543048637073a131420f84a30f0a0fcc19b4081804a15bc2b6826d08a21134134826503b2033c08283950e261a343eb80950eed008e2b6856f008215c43c6875108e2008c3d585710ae601fc24184690ade15b433382a30756024a011c56f0ada1d4403f80250ae21e3433380410ae609b42298451089a09ac134808b0d0a048c0d380770042008c040868d0d8e056c15182a109060eac05c80bb08b2116c23486a30e420e3c0fb82390eee034c3da87bb06e21eda069c0410ade15b42b8878d08e20d0c3338453089a111c132825f000e2fbc002871700561b6c19b83fb094614e4319821f04461ce2049c7a3004a1ec42b7856d08a211343d4838f06e21dda041c4d7075102062b6856f04da09a422880cf0d1a00942b8878d0082008404187b101021e7203fc56d0ade09ac03f826502de302c36d407f8ade15b4333826d088e097c03f86a30236169c5f78c25025901fe2b7856d0cce024c0038c210126023c2b7856d00fe1a74019804108a609ac136808b0d0a0d140d38573089a111c199876900c204443e380d101aa034c3c2873907fe1f141888537096e1f2a049c56f0ada01fc34e845304d609b4045868508a2111c13480cf0d1a024c0bc87bf00c21da45df833281070efc1a281a7024611c40108083056e164c2ee85ea812715b42b7826d04d21144067868d004a114c22682c5072a1d443bb802101261e72096c0250ade15b4229845100120b14082865d0ea101fe012856f0ada199c228844d03321a8c03f80050012001c0964199804a15bc2b6866704da1144226844704be046c2d38bef184a0024096c04f072a04b203fc56d0ade114c135826d01161a14223802b066601fc3b44179811e00942b7856d04d2099434e809103b21c4a096c56d0ade2ea43ae4081804a15bc2b68451089a09e41bb8080820b00942b7856d0ae21e34228844d04d209940ec83950e26139c3bb40c990421fac0e587d481030e543bb404b8c2a1642021c1a7068a0202012c025025a19842b7857104da114c228844d04d609a4067804300960b1460b815709aa))) (q (q (ReplayFast.packedGroup 6 0xa9c40a82a106162014089817b034312642b7856d025a115c2bd8b9702c61a441694113902a10a415382a1100a126418582a30286076c1cb85710ade15b402284dd104610f429e81b909ee1304410407d83420ab4153807d02250ab640a81a100822014119c5250a4e12542b9856d077a04b430e830b0af6034c0b18233103d068640a82a708e220143c784950686159422b8b970dce0bac205842f103e08dc0d084c30c6e0ab440884a110160ac430983d70c9512861498009181510be24a852308a6111c25184a10b6a041419883bd085d16d624a82730b6a0b4c1ed846509be206a373c49508ae2e5c096857b0d9a0fb4361c30b05420412282c54f0a090fb624a85730ada0b3c2ad830b02220fb425e46a790220ab615687ae88e311bc38d8470846f1254096861d0af617c435385730ada057c11b82d28d77158430c46af893215bc2b685390a760f441078bc888e30a9c2b8856f022611d423886c28397072c09844738ae615c43a186af08e61d02355c1ed02811aa629d8539043a0fea07ac6a901ea04441a046a98ae615c42b786a902221494398873508e61aaa354c56f05b61b9c23986bb0a4e1aa2373c5710ade1e04293872c8dcb09740cc418f8ae615b4135825f0322063c19484b68dc7146428243a989b60ea2055c275089a09941f980e306ce0014055807e8dc3123c22b46df982a09fa36ec5730ada0c8c25b41fb83f6058a36dc3810b851b5e1b8859a8c9b180c608864c8d5b0dc41ac464d86e20a04326835881a72e042f8816301a60b4a2dbc12f0b721ab42db41cd8ae615bc0e646d3872e0782365c5df05010eee35b850a84a30eec2b985710ada0942363c3db06bd07861ed81e08d83129437f46bf8a32153c35ec5070d6f0e745d346ad972e2e0416986a78222058234fc69f0dc11a8e1d88bf48d3f15cc2b6869f0dc91a861d882a28d3f1294371469d8c36158c23d4073817a01ca34dc17f16f11a5e0b585dc8d2704fc5c688008d230f44107853c877b14945c743bb81a615cc2b8856d0dfa129438140c78ae615b406380d30dd21294375433f82d613120a5c13f067e1e7c3f3814b0fd10cfe19f87ab02921e8219fc14702a21fca17bc40b0aca14941eb8041067e0bdc30983bd07760a02346c103020e08bc059468b80d61a12344c1ad0995064e0c9819503520502342c24b02351a061e483c1053d19f626d83f506cd19de03a867580de06ac0464673802222c2336c2a70545199e05f8665878e033a330c01310a518f61fa863c84ef09dc5f74543802220e2275c54309d5197e28c847a8cbb1344278854089d71464275465b843a108232bc4cb0cab0d2c150465387ba187422b85f10c06176a075c39717e900fe075803e8ca3003c448464f86b6193615383970545192e2da82d280b70eac5fc82a30692016a1f6c17b02c5016e151863d05820fb202bc05b0002015a324c31d0c49191e2a0853b049202e2322c31d0c870afc15045778aee16da320c011111118fe1858bf888f3146423c459f854e167a1f6c3e507da115231ec4db06d1014604280508c73126c112415582aa079c0a046358696132a318c2d317c20d7216cc2d90a7918be0c3815382a604fa316c37506b5089626882248bb30f742ec462b97c20b4a314c01110fd189615c82a08a7f0af4150453d8a7e117c29e4623828e04ba310c18102bd1856300835a8c2313742fb460f802222020efc1df03ba095a306c2bd0545182e1b5859a8c132964009887a8c0f0f1428f45f784e211a4232417d82fa057a2f9c1db028a0502276c51909d9166e2cd84568bd7075c2ce45e78696179a2cfc59f0541179e0da8bec8bbb18745c0815f02f618645d2813f028a04ba2edc58b05a6168e1cb85a28bb30b4c5f0858a8baf075c23645d582c2174e09985d1841e16322e7c6030b71172e0c6813e8b8f0cbc15045b3828605040bd81450b65170615385b586160a822d9c5c102bd16c60f681428b5f083c2d6c4dd03da07122d5c1ed181116a6097815f0b4f05140bd813e8b4b00a400482710009043e13884d1021d130628c861b0c76142223cc50508f2153426084b68b470c2c5fa459f86160b3a2cec4dd043a070a2cdc60306b5166630f858a8b2f2eec1ad4595805203dc073459384e62fba2c8c4dd0385163e1ee82d28b1b071c0e1458b87ba0d7a0d2c1ab011501a613b8068821b0694086456b84ee2faa1dcc0310771131e2b584c6898715ac26145898ba2165a2c3c60b0b49161630585948b07182c2c445818cb617da2bfc62d0b4515f631e85868ac7193431245618c9618e222bc62108ad10fe307843e8abf183421f433984e22e4a091c48f067102e62b680b880c309dc03040438246010a093c2710e3d037e09380de8abb034c3b1408d82560232045c12b01150a4e1388292811304ac0444103824e040a080c1270201041e093810685cb09d417244cd8ae61332265c57309950a461388290852f09c414b436584ee0d921b1c27706c5156e24c82d0851f09c414742a384e60a8a150c27305410d9e13b836686d309dc1b442e184ea0b82174c27505d1033e09480ce85c709d417142e784ea0b9a2a5c56f0a9514862b885208a9315b42b1451f8ae2147a08dc1250235151e2b685608a8b15b42af45378ada1572298c56d0ab514a62b7854884af095c21f85830bb5) (ReplayFast.packedGroup 6 0x2012033c825100a302c11b804280bb202c17787b88087010c082847f0e35012e0f680be8087025440a8095022604140a287eb03fa0a74361881f08ce11a404a856f08a6111c402804300960cc406f873c8097007c4058821012a15bc228844d088e034c412854f1046020c1c7881b07f20dc41ed876c80870254089881f100a04140a2829d08a61134234830308ce2084405830507520de43f58345006611bc22e85710ada1144132825f00860dec3a786d904f605743ba8737072a034c050821e80870254089881f100a0de4176878f020a051422d84590d5e20942db8167098e18dc02585f90086139409885b918222e5c17b82d2808715c42b6826b04be1c0c3b3819500ba019c021868286f3116c22c84a7094a068c1bc43a9820a051404a811308a6113414e84690606207c3f584671042202c402834508ba15cc2b88451088e0dec3a3827b0ee2037c1ca82a1000e2e1c19b437b89ca0b6a1a2c5730ae215bc0b6837b0eae0d143aa437b88b6116425384a507ae0de63578824868b139427185c8860b1fac2b8856f18161ee409782ef0b721b443678c1109c60a0a16dc34502610a7638d8104834f0f741ae411389fa207a069c56d0ade116422d853b041e14e41e8809509fa034c30e4105812a207c27e845b08b2114c223826b04be20540898331020a20140ff86af104a069c0c886e5051b011441141ff82f604fc6024113903e044c412809509fa0b6c30e4113903e044c41181ff012a205422d856d08a2113422385230a9e007c146829d060a0fe41a0881d08d2119c1c7882109c61dba182c1131046025440a845b053a0a2c10784fd0c322e2c2b9857104d209941b2836b038a070c0ed84f31042076435f8383103a202c24582a705010a761e883db06d2206a146c81f012a205414e83db05190a7604a84fd174e0e5c300835f051b0eac40d4113812a205427e845b0ae215b42878083072e206c08981e11049044e04a8459022507fe3f58095102a207c27e845b08b215c42b7856d051a11a440e8ba70c3a180414e81ff1046143c041839710360d7c1e883db0a7220920ffc2db03fd0a762b8856d0d8a05443d7428d8fd6025440f84fd0ae215b41468467103a0a744118ba70c3a0e7416d88250a9e141c36281db029205043fd42db812a205427e845b08b215bc2b685390a760f4410780d310090b5631f82d285871adc282429d88ce025427e845b0ae215b42878083072e206c305881d101615c42b784f9053a0dcc0eb87d4853b15cc2b8856d0ee21dd435c84a508ea1d7c5b68472851b202c40f845b0ae615c42b68451089a11b4410848b051a208c2878083053a0e3c40d83710ee21d7c2528774851b0a9c04a881509fa117422d825f0c322e9c5c5839d050209fc1b5837106ee0bbc40d87d50f720d940038397053a1424002825103b6009c0c941ff8a9e209202cc02901ee01620fec1650989025604a845903fa1b7440f41fd9022025440f856d08b215cc25b832908ed063e00f85730ade1b043774159800e03dc05a40d1838e0dac27c40a5805e01d204ac45b0ae215b45c687fb100e029404a8825031e15b42b7845b08b214e45b7881b171a1fec1e8844704be2e9c300835f072e1e945fa83250236024a04ac0a5103602543f180d11009025601880a508ba116c0fe88230a9e02541cb83bd17ea001419287c903fe07b40ac41ff872e15c42b6826b04ca0b540618501060a05c460586d8812b116c04a81fd8ae215b41ec40958946103c22d88230a9e02540e281db077502562238451014a206c251840f1046153c04a83b3006211641078223100a0f44174861b06160c940ba84af03021f2204ac823094609ac12f861b0c76142c0ed8109032a1f2440281810129063e22d84590ade15b41bc4159802a1fea0a5c54f0445034624980d10ada1134223826504be148c1ef821507fa087c39781ff05b5031e0fe869e814b052c22c83a904be117405283b904ca087c229844d018e301c01781ed05ca00140c78309009a2e7a0a5c4590752097c22e80a50772099410f845b089a09a423580ab020e070c06381d9005e002c1c18229016102ae01582ff05c9029605580a481bf204440582ab0f5d029622e845b06d20d9416f8005051a029422d836509e60da41f984590752099412f821f0385029622e845b06d20b7c00283f306ca1144226844704be0e541bd80a5023611b4061832503da1032055c45d08b609a413280ab029611ac06f81d9014e102c114414b81560eac22c83a908b615cc2b6826504be102423384f306ce0fcc10f8c0703da063c0ac84b90ae6114c22882c30ada052c27d86930d621ad425386a4815711641d4845d08b6099412f81c30382087c05e803107e602ac0718005009e0b9a205c2df06cd102622c83a908ba114c226826904ca097c0ec846d081a07b4603821f07e60284018830905cd031e22c83a908ba116c223826504be0ee45fc811b043e070c603840903da02ec06f840d04d6097c22c8bc5032a114c22882c302b213ec063869281bf117422d826904ca11ac0ec800b070600141b380b10056037a204c45b04d209941b280c109e6029c0ec43d78c3a2e545c0811102c50ef620487a486870e6c2cd42b182f60684402407d80fa1a9a089c4dd0ade15b422684470d5101f603e811310490ab61398bdc8227)) (q (ReplayFast.packedGroup 6 0x63e1508bf5008710ac021416d886e1a120aec3db0c61055e1ed835c8277107403f412986a21332089c18d028504461d880c2820b144428b83c50a4103d610480be81bb0e6c2ec40438786010a069c2fd05760102068c43b032e0cdc1a480bd0545031e1bb828080970494094804a815b137c1b2409d897212fc2f3813e812b13740e04083875a135c1b2403d886a092428685448037006c01e408187860f340614079800e02ba02dc3cf0a410116209841706cd007e00f805a8087007c0404025803e0092020c01f08a9008e137801f8046007c24f827500862f9200fc0230082117c00f8bc506521b7404a401f80821354412840f0082117c011826504be207c00f820f043e06f426c80311046011414586e507a20c2c174404582f6050c602401f9042209440f807901060d5c2078041004609ac12f8805042a1f8c26c80311046011400f8191013a207428c86e505860c2c1cb8bf50779027602185730ae212140a2813b0fd606fc0e382da803f209404e801f103e020c1ab840f0082117c01180430ae615c42b68451089a1c0c27185190dca1bcc40e830b071e120c14282e480f320842b8856d013a1cdc00f808306ae2094207802308a2113427184e500f21ca43848031072602b413680e6813b010426c881f104a153c41140839036137c020c02304ea010c020807d893a119203cc7e3104a15b4226844710360ff41794041808201160bd85b118090106041881f104a201424b878f0ada1594135825f008a083c1098211038a076c0f681910ff60944020807d0a4e1bc419d810d0b790116041881f104a201424b80c7008a208c2a781fb07a2010c011827508ca09ac12f81ed038a050c03c819500620272063c043004609d4232881f04d6097c0c887fb018e01e40bc8baa8193097425740838046010c13a846505ba207c412856f04d609940b88083003e153c411804517a2301437c86c902220342041c023008609d4232826504d605c416e8825010603240688bd1180a083c29380dc81a3008c4128805092e2dec06487fb179e1f241928bfa8193008c185881f100a125c1358269008a208c372818103fe1f24192815d02b5020e4128805092e03245bd8082819315b408885270da9020e0b0880480fb15740c74041839a0102034c5790501019e1ba8bae804710a40218023104a019c03e881b09b60ab403381ed00d101f60118825102a01f4041811308ae180c2c587e30ade15b410e82d88107008c41288150ae615b45e3849b06160ac425c407d8852201440a8023104a019c1cb8bf50616068403dc17b0b6101762b1863b08f617cc284402380ce2054229844d092a01f4011830301ea01740b6854f1046020c40d83db01a50176033807d0046202c02185730ae2120c1538485028a205424a852304e615bc226844700ba01ec1ff80a10fd6115c30c8c11174a0a04098836b038e13e4064407b902a019c03e802300ba010c2b98571090a051424a827301a20f6c1f0881b0fc602843f58619174a04c403d80c881a3019c03e80231016010c2b98571090603d41538485028a205424a81050fd60a342b8856f0ada153c22b8619003e1e0c6088ba506f60a0409880d11041041603e80430ae615c4242826b04d2055a07ac81f01ea205440d83db089a148c22383f900ce01f4011880b008615cc2b88485028a15bc22887eb020a16e409881c7034620841c783710eda13943b541a3808601f403380230eb6089a082c8150ae215cc021807d0906019c011880b07b60a9c24a856f18222e5c326828105a620841b5830b09ea117c5e240f5902a01f40338023008615cc2b884830106207c402882310161e3c1538485028a11bc24a856f0c3a115c30c8237170217c46088ba507da0a04176836b0fd6059c0b48131038e13e441084e909ce072400f87870aa218ca03ec07d1009034e30e85f1174e18040fe82cc80fb20540d183db02220f8424a807d0c3a2e040b08c0b0012034a03ec1a3102a12542b9856f08a61134181807d00ba05b429287570c3a1b345c085f1094a0fb440f407d84d609a40ad881d03460f44021807d0a46019c13985730ade099412f80f5043e00a40028bfd020a0f5429283bf0e91068e40a84950a46019c226844703460fe430e85f105a907f61858bb317e9068e40e81a30e360d020d1c81d102a09ac13481a3041e056c07a41a3892a18741198bd50a5d067e1cb8bcd17e9067610a816282bb010c33183391815025623b881080cf1ebc009881080ab00b428a4043812a205422c85730ada010c25c817b096e0c2c22d88050d5e126402a82eb059e20942fa857b02c604445ca4055900a11642b68573008612dc185845b097205ec357882500aa119c235856d08b215cc02184b7061612e40bd880501be1264033856f04d609a4405881d0fd61f8c0ae8bfd020a1ebc0ad81a302a20ad4359415d88ba2fba082c26b04d22ff40ad819e80ab15b422c8573008612dc18584b902f6201406f849900ce11742b78451089a09a4132805508d2202c41087e3014203241ca87d503b20ddc38681a30e1d01562b684590ae6010c25b830b097205ec40280df00ce11b402a87e281bf0f8410a8bca81a71f8c13b881a80ab09941358171001211642b9856d008612e425b819d00a9019e22c85730ada010c25c817b096e0c2c22d80670d5e) (q (ReplayFast.packedGroup 6 0x10ec34281428bdf137c1b3434b869612cc34441998bde05d40cc424781c2091c0e241f9844207e228ec4d9038907e60fc851c8a5b07b409e4089836e02221e0c411078210ac020404380860a52168c2ef05a114861ed84950a590cde07b80e280870a5c0218366827710cc19b404f809e02a409d432d86921482190c321065903ce24b80f2833b125c0ce42e780620b9a239c03108e50a7e1e6829e8d4b03dc070469f84e62e1a34ec02b07e51a6e24c8b2083e706d40f94693801e229a348c27517e1049601781248ae30c2c2b8461586e218521d4c49307511a0e00988a88cc7004c44a4655801e226a328c0111179193e24c8a928c0b124427e42a98552138e1cd823683fb18142f4837103f90b9e24f82e688e7127c2714121838e11ca08fc4931661025e08f8121012d132e1b98402891312240da84ca8c9b004c472463f802622aa31bc9ab09222672095c39b025518ce1ef8bc28c63125c56946278c4e2c9c24c8ada8c4f125c24a8ace8c3f187c59c849315b5187e24b848f15a9184e1ef83dd164d182e1cd83110bb117f61ef8b268bf32a642478a94811706cc04545f3886a14c22edc3dd0c0a17d42ed45e78a9e07ea2efc61f05b5173600a884c8b97003c46945bd892a04b22dbc495033d0d6e2fe835a8513123c14445b5897a259a2d0c00f11190df6247837c8b3f256c2c5c00f10f9160600a89768ae30dcc17282e905d60f442b84579929e003c43945739146003c4bb432d865a2b7a2b8cbbb05b515be177890c8adb123c45545698aca2bc42478aea8acb125c2498b5e8abb157456e849515e1157624b84991685156e24b849316c513fe29c84ff15ed155e29d8551892a12445b1453b9692123c5a34539892e12645a442b185de05ac158447b86e211ea1cfcbd3073d067e1ed819f03c114d600a899e8a5f004446945278022231a292c3df0a470854145450f864a2fd2039c32f0b9601cc287848105410df65d3839d06f914862258445069a0ff4171451589ba2f72288c00f1109143e197818d007a044a141c49f05050fce24e83f28a1b116c1d885128a17126432945059286003c43144cf92ea003c44f44bd801e2222196c493168d0c7e196831f00810fb623f845686bb0c5c5c743218922126457a42e787ee0b9a15ac3df175d0a0e14183ef07ce0c82039c2a5065e063408985cb097a01ca141c2e9056a0b9a0c7c5a106b90496092818e83fb0a0c1f6835c831f07f4192818e89930dd41ae41978466065c26484ce80eb0c2c03a45018552134e1b986ca8307134c0c144fd87ba115c5c7860305370a6c2c544fb956e119c55d44f982920d0227bc16b0b6513d61b989c489e70dcc1b889f289cb052457944e387ee0ba226bc01311a513360098898897b06cc25e44c787a22eba261c12309832d8c24b8af4897b04fc0a181e702b512e60098886895f173c0e540c78556031a253c12d0b76072a1bbc37716ad12964ee828b13bd1286598849315a5065e22c8557032e08ca1c8c3c10721122e1758706890b16e423fcc11172e167c13f447d9822180c23dc64f050111de0a48147109d11d607b80b0864300ac180804106320b9215ac321060101a615a806887ab177c1ea406982a201a2239c145026111c60f88c0888df0f34164446d892604b222ac01310990c0617d8300847b08f422a41ff82a207fa07ac1e701ea050222ac23f0285114e24789a688a312645d7444d88fa144a223c21516e5110616083a3054510fe00c898e887b12641694437933212644bb442f86462fd2214c32317f1063e0c782e8881f0a9c365440d872e166a205c2a90d9510264d384951331100e1ed8495175d100619186a286030c0402043f386460a845fa82e500860ba214fc3c7053d0fb61e882eb05cd0b0e24782c283f7125c0fd410d8ad20432069c2b901a50f6626f83688483005c1204233893608ca166c02f059901660038058859f12641674125805e049202dc20d00b50f5e26f81c487ab0ad414043c984e611921dfc28d03810ef6201844108010ee60c38142876707d40a142f5887e160417a43ad8a32054434e405d8a3201721d4c16b0ae90e56249869a871305ec1c2c48f0dc90df62a7850a86f70f6c5ca406189b20714286806086f30e6c3164345842e070a1a0c16b025d0cee20a810686630e141c48040860b0a8c1a48bf485ef104c18342f380022ffa00dc01b012d0b7624984568403070c10081c485b70dcc1ae42d986fa0e841b142d5857a11a424342338aae12da0a5c37104661ab2095c48f029504960958125059b0c9403742b18ab612645cc42ad89aa070214ec5350a8d0a361028201028102661bb81fe803b16146088099003a0a020ffc2b50a320a040ff847a84f70f7c1af426f805a045421080e104db105403f426b818a02fc1e383b309be05de0e0822b038905ce0b9826302ed090600a86508237137c13681c50482046c1d3826a84db137c12380bd023609ae218836884d30f7c1ae426588be097e0a181410382071411f81a9040a0754011425d87920f04151425186e208de1ad823397720a02113c249086a14342a441ff9822189a0fec02f064a0b9201ecbf5097612f424d803c83e7133c32a8bec839b0a845fa83c30591072624e832905c906f60f98142835b0d342e683088347080c0a041a1896e065e25f81ad17d9) (ReplayFast.packedGroup 6 0x610c8000812b172c4cf402b85420a1414f4001800202cc1918681005610bc23980af017602521e0c00f11310a7e150834d053d0cee191849d0a8219141e0829f882e0c22000c00107e502ce1918473093a02cc05a829f0056041c19d841d05c119ae45985a9801e26122d3c931153605ac36f42c185820102219c49d086610ba2a0c3230a7d14f6236850d82d616ec2bd85a8878b0af42e3426583da0992106c1d70d5100ee28f820d078900e6007889c806b00d433580390d2900d601a803b0cf5032624880c889c70ebc362405b83e2016a088c4db02210fde1b884e287b30044419411182222432173c00f10750446008883a80b7044402d850c844f13740e285410a7a126c113423187b208c410c404f800208742ce82e707ee013c07342538736094a1a2c1d3068913ee189833489d711ec22b446788ce136c27d44858b4e181a1a0c2ef09320d0423f81450b8a04fc0bd860688cf0044233434189320bbc242834088cf237c23388da89b707b412f41bb838e13ac0dd422989b60702103c2070452033a00dc58901da006a352c0290d491bd613a8c208d7b0c5c0c08bca877f146435e425f8352116c1df825e807b0c8c01e429385420a4c15146f3843202540f180228de32954377c01110f91bb65328011111d1bae00788868b9f072c2e7862c834708240d146dd801e22f22ecc3170bb11b6612d815a8d77003c45a46b9801e22ba35bc49709322c3a346c00f116112be25784c88c5718ac26444898af6176a241c489090519f61f1804080bb2fd4153805c89b708ac0e2405f8826017c1ff437b892a0dea0aec49502b90cc62348330848f086c1234335892a0cd2212c0070849098e26d82628c8f11a432345bf88da15ec2df465d83da030a30bc271176d157e1258245017d10d64bb896502d623ca219c433086a12da28ec16b07290d4e1e18353008113c62278302873f004c471428380222232124c39f0abd04f621580c48087002c1c184df008503e613981f109b21474141846480db07b4016811501ea02fc07c80a30436008c09e8185036601b2051c1bf01461ae207cc0f9042e038205cc1d103aa008a030c3f50cfa167410e8c0909e2197429e82490936018405c43f1893e0fc41704567805e0fca23dcc110c0611ea079c0f3042a1b62063c0c71826072a212c0f70c2d08ee2b3823b084a095a027c22f009d144e26f81ed0a250be617c804087830b841e08bf486ab002c1aa4685863218922b6c56d1149144e0e083d7045708ac11e81a90a2501e607b807889db1aec2764513851a008a1a4c019113501be1a4835300dd13be22d851309de070218dc31b05c9145e14a836588b60d92179c2f3084208b403f432b892a1ada18ec32b06390e2e005838b016512d610f81be885b0a9c1b88b9081ff03fc011441183ae0ab21b4c27504e622ea154c37105510a7646381bd8932228a0c5c189037902760c5809d0492050a028c02700a107960f281cf037d09761b4836517ea0c14216841104ba0102141c45f17ea145c21c8243096a0a72015c02b0505043e24f810e827b061409e464b8bfe17c432546478c1a14fc15e829388660a4a303c16b0c4106ee0dc81bb0c8d0aee1508bf505761b72149c00b05260a541a383868a8b0f9c299804106a212da1bfc685018901761cb805c86cf1a34058426387e20d9a12cc25904c60652198c2bd0a7e1834220843306320cc402082fd051d0936126854485ab0dfc2f7420b88d22eb416a820b0c0e1832361c6c307e504a60da848102510f3e0038b8685e70bcc5fb420d879e083428f46e982d62482025c1ed00951b9e14681ed03a60f9405f46e58af611b21e2c3c501851b761d78040863b0c7402046d98b8a161c06c44f393b213cc4f546d582d62432368c96d001e2252367c01510a11b3650288ff02d62852364c00b0706010a362c42d17e91b0e0018bdc8183045406042d382d604ca0ccc48f062e066416941fb8a9e08540bf81fa8d8308540fd46bf9206009c4ab46b997d20712102c261040a02ba35bc3db171d1ad624f81248087010c1b2423386920d4411946b387ce010212fc1c5038208f411580228097012c12f40438096010a1c3c04b070d0f0602583c087cb012c1f2431f80960c7a141c04b05050c0602583008d3b012c34e43f380960fca198c04b06610996025826481a7012c069401f8096007a012c04b0049010602580408047012c011451d83e21472358c1150212030410180ce839300bc0e4457782d615dc1a0468f841e071c354467186e608da311c3170b1f12442c740378d1e00dc33845c982d62e82025c04b0b91188624c815e8a2b09cc28a45c98fee00443d645bf892618822a5c20f0b2115261b885c882fb188c2df817c870f0e1c1c580408a53090c10f441988960b1a1f2c1a90286092c01143d98a52152c1f284190bdd06a60a081a9028500f60c3813f036a00f205cc549017210d41ec43cb878e0f2c1b246af848a08fc12d825903b21ab626a81c4843308642c845fd8d5a28a42fe8b1e8d5b196459783e1145519661ee83db14690d5613a865881130d54044425f89aa097a20dc18b037902be05780b30836041a354c4d503851a9e35386a907ba0f7c58746a996260f8458346a7944e28841ed8a1e8d131a245068a0107b627fa344c7f107c20f7c54840d181a2))))) (q (q (q (ReplayFast.packedGroup 6 0x251c503815183da044a069c045146e0c2414382c104fe0cec2898a13145618745c081ed0286005c0bd894d0c0e0ce447e405d858209c413f846b09aa09942324045946e0c2414382c104fe0114529851314820f6c17e8a4f00ba291452983db141621dc0a884af03ca26f202ec6470a7e26f4185862a808b09fc51b8309050e0b04022805d01a628541a382ab04fe0b040698347061207960f681410352056c12d8261043e07921a3c20b0a7e0d2c2d8405d84fe034c26d805c81a70b0417e827e808b28dc1848287058209fc17e833b01a601141a9834681a70bf4234820b0a7e0d2c09f80d309620f2426f8a3c808b011451e42fd88d60bf2155c2ab08ae04b430185bb069e0f6c0ba8067054e26e41d68858869f21e44df834f148d0a4e22b832b0c0618b44df405d86ae09fc51b8287058228343448a0906b6280c033832b0c3626cc185805d05250d6e15e86471366192c2644353825a16ec2898871136e28ec1a7c15103950d1e2898a3e867709fc2898a0085fb135413283c8855721d4521800f02a2254c19f82aa85830b0417e4153830a054a17eca2d05fa288a19ac31706550bf617e8309146e15e414384570c0611fc177847d06e603ac48181f3137d0c8e011831b83a606fa16ac619174a07b42d881410326051411e82d4861309fc083c4dd03da041c2d642fd859208ac51e42398472050a17cc46d05cf2e0c2dd82e1841e0b5609881c7037d0b2651682c1802621ca15fc495084e10f215cc37107b612540ab85fb085a192a151c3110655020e1c1808280b70a8c02d42ab8672240207cc4d903e20ec4350844d01f10a8e1d881f109de03e20f9c0070d3d049e5ce8296807b00f4093404589be07cc1c18bdb008a02b41d283fe853f0c4419a40eb86560c2c07586c68273125409c417582ea0a8a0f0c2ef08fd05d61cb86c682730e6c0f040c982fe12545c18b8f0a560322086c61b0c7605d45ba854f02fe0e5428384ad1706043409c428f9422004c4354287892a126450d410d82d2084c08642858736126436b4281802221a213fc8730022283a12fc25f17c905b605f816d018507be26c81ef045108b609f814102f6076c1c285a306f902460a2813f028205ec0ed8090816b0af4350405b8762016c07c4047801609c423581d7041a0e3405a822d024e011c002427d85560fda12ec1c7101d08ae26f83ab04b9041e11581c0808f1074023810684db18c456d4263887214c2126ca33167a0f7c596424392aa0c4c51c4237881e0a82119c23f0321089644988d102922212062c3b10189088e1218546804b002c0da8383004a0a420f9c3ab036b002c1c18365052d06b61f182d48343002c1c18516809b06cc1a7804d0119065e1a781a482fb03b4079417387060d8a087c93102d62a6a081c0090de9034e0da81290cad02be225844f07260ae414783470c49027615e84690905025617e82f8811300bc18d4041805a19d40bc403d85d60dea01bc215008100d608a80bf005a108407081bf014608bc136402b860a0b0415140018ace12741918001006a2fd41cb802b0ae600f44d3800f11c100ae00083f300622924191869d05421004015803707e600c43668567011205cc3558095092e281404e88ed11f205f4415409d929e21cc5078077028e19ba04ac0311429010624b83df044500f61ef8497042a09ec11185ff0a9a2e0425f817b033900de24081f2806b10a42b3809480570004191849d097612dc219824c80370fac33e40018056010419182a1085e0e5c1538001003619c457440018002159c282402b8d3a0c8c131802b07e1006e34e8275093a006c2688465022201040b9810f06460a84217800108e6159c01e82eb07e20b841f783e70722040c1a98035006e0dcc4698a3d133e01dc0768668806b05ac01a8373153500f634e8275093a006c26884650222159c01e843502d6005426d8a5e807b09d424e801b09a2119434e832305420a9c020827f0bd216ec2f1857d09c2119c088863908e62e2450286df0d0e13e40e38145141e050404e803d0de5010600d810f0ace19aa00dc567015e15043358001015e1a7419d82630a82052c24e832308e610bc15083c30c8a01041f382e105d60e5c153827d0bc617a42be859711a628f44f5801b12610106020830908560b82057c323054210bc1e1849d015e034c342828703420b842ac86b281a70c8c150842f07860004069826317c60fc2069c323054202bc0cb842f072e0a9c000849d01a6052c0d6827f044a17945ac861516c906b60a58b11162e2c5458c81ad06b5089613f85e10b2e2d5c5a981ad8c76158c23c40d386460a8421783c3072e0a9c000849d0ace0bac17083d107de0f9c0208351046612dc2a680d3029616a414085e10bca18ec300835916ae2d4c3718b58829713cc0a58b1106ea2c5a0a5c37306ed034e45988d30296237a057c3230542127436181ad05c20d3405781a10ab2034a0d6c323054210bc1e1849d07de1512057c32305421a740d640018646127413a8001015e0b841f783e7054210bc1e1804106a20ae415f84b70a66175c23240af85d60004191849d0ace09d41508bf5075e0e8c34e834d01a60b2411282a117ea0a9c5fc8397038e19ac05782850b3e1b7c21a823706e21a4a142c2190dbe10d40b582e684331bac4b240b3801e21ea057c5a7099d) (ReplayFast.packedGroup 6 0x29d41b98a8f03de29a4546810913fa08541ef82fb85f609a215fc4b904b629a454189c3151e07bc19c8a8d120e04244fe821507be0cc20fac2bf03e901d60138074839b0a8419681cc86632ed45ef828885f717fc5ea8288857f003c008895883cf12e454340c383460e8c0f380c2855b27041b98a56813b14fc3428331016a110404e425b92be003c440424587c20d82119c2fb0111086e441801114b503861fc825a806f29e453f839514fa00dc4fd40b98a9e0f8415f40a597be2ed2042c0b9055900d608a80a500aa06ac0c8821b048a00d2024c27517ee045401880a500aa0124042823301c10e5653c839b14f90afe10a82be821301b40f68115021203d433341d9801609c45f841d182aa07b402581d1028606a412c819503b2086c0df41d182aa07b408a8667021102fe08a84d50382042405f81d10cc90e4e13a80a0806f153c01b439187222a8c2498a728723125c2478a70871b2e040ce437d850e18221bcc60301d50dde24c849511550da6210802d022a138c1b44375867624721b4c3f9082a03821b1c011045617321abc22b04e602844f5419987b6066219dc12d067e15ec242432384562d4a18cc49509222d7a032cba7171e15fc03280da80eb2e0c5c7817b00e90c4e24984970d6e000458d43058a7200042ad4209841217e2131c5f304c62fd216bc4990a750b4610a8b7085872e0c5d3857f00c6036a137c00f1199099e18c864284bf125c34b422f8352050436c8192844b126424a8a7283870b2c0e142098922125455141c3892a18da0d7c1af027d06ee0e181bb0389081617783ec8123187416b85190a9e0b0c04883970cda197a100c27304bd0476104820480430474010409d8416027431a82670a3d07c600788b882270f8429140b381662562060c0a1127901fe03f8224815300b4060407f893209cc089818309ba09bc01e802d0b3a302410e8bf7040207c408a81eb084230041f4822f015201fc0118085179a0152137c50b0225089600c80050c1d044e002851a8223004444140d38022001444340c187621a840608305079a11bc30b86b0800b0064002806f84561942002c0050a5d01060378040807f034c5d74005803200fc1898113044a00141378149024e0ce424c80110c3204445d28515026220f40e3854b16e109be0a4826e800b049c19c8005026e150a02ec61d0c322e045d2805c84df126419f4225824e0ce409b83d88227044c5698183024e023c137803d00220892089c1130022060c093827110b6002c5fb803d044b06f4329403f868e00fc093818305fa0c4c19d81f187a20f7432d803c807f00fc18981f1044a00440938323115907c6008885c807f00fc18982d106ae0044002805b08e2060c01e83dd093207c42088bc3117d0d5e008800500b6226a168c011000a016c42f403f80220c4c01f886283f3052419f403f800a049c01f83630b3a08740e381d705a212641ab8841107e07e441c42d185a20d5c487436386c6126445e818306cb194c01e4363807e049c44d82d183e620ba01fc005024e0bbc168802d0b3a00fc0e381d709ca152445342d1830600f41ee82d11145094624c84911591018600c8650803f05ac1778c18800b0014030801e800b049c00f802d000a185c128800484df0ce41374251803e1694093826f003d00160938183000a00441288899115e0d8c191c1f3026e20c2128c2510032228c09b832284a3230c44e801911760da40f9883502d60e5446482a50b8e18e41cb82a704a2232a1b1c0191159010608a804086b711ec4954357822a1a92191c8bd03e620ea18fc37118310016297834700320c4c00282fc852700444314005824e007c016831f04e60014149800c863f049c1918373093208741ab4293843a00b408a8441084230041f48049063e015201fc16b043a0bbc168829307a2160c01f80e684df08742ce802d022a09bc1178c0086af131c210434b82d624e2149c5c50b720a4a00fc0190ca2007c1a5852e86a716ec2bd8502869f0e6c2cc434b85fa060c01e85270032004424c865311790d1e00888b286770dcc22843238022217a168c49905a217b42fa8ba50af60172189c0110306231a184c2ef17790bf600888a28463209c09bc16b093204b419f857b026e1882113c00704ed018631e83f500c20874118822685e70c442c742c98932058a112c0111131051e09a8147044903560b580d485830054008884a8527126402e42878032183a13fc8370a3a235212dc61705e5013e0188275009e0012121c011110d07e61b884ec83eb005442241e5802620da0c1c0190ca2127c092812780221b3a090c0070de9044e008889a81a70dac09340c5830607e202ec16b02c204cc10781c70b2101160bd880f024214b201ec03d04fe0b241d981f50d46031421d868a807b0c2413f8a37008a034c02e803d141628645198a53149e0f6c1518a4d146e07b420d8143028206a4089817b028a090c0b684af1796068c4de820f064500f651b82c104fe079414381ed028605040a2825b007a0cec1cd82fd08ae0a4c301831106260de44dd8113127d0cee32c89b5095e28c201ec1ed028205140a1817b09b6185c5168b83067e083c00b81bf0d7e1b9c053803c85fb294427d829f12a6063452542ab83da08a212dca11143613ec14f8949031a285a0f2ca3704fe27f450684fb053e)) (q (ReplayFast.packedGroup 6 0x7bc036800d04ea1a440178c250016013408c8037024604a41ef8497042a04ac58089131606057612786db051104ae0ae89190256246a0aec497049e170c0098381116a0a2445b4037801a1a44005803714cd04fe564829f1595037610a824f01ba1712094c4cd1581048e4368013143904665828013117100de036800d0d22002c0268a75006e29ea036c06d001904262b4855d0203013434840f9892e05ac09685bb0af61752077c02d0142001c07b8463048e08a41a281e3004606140d7805081db0c645a1848f168101ae0358ad080ab015459740d1821e16ca05ccaeb05162bba03dc4b9150500ee2ab8ae5125e14f45a6400d801a01cc01d81ef01be098c03d89f113a627b44f789e3021200f41de807480f70034039803b0ad201ec53685b103da062c0c28141010a05142538aec80f7003403980df007615a403d8b5f0212034401e407b801a01cc01d8569016a008203ac3e1042a153c05c85e7061612a40bd82a10efe04a409f4067867624da01dc00d00e6037c084803d0076019c03889d080cf07bc16b865313ce27944f4854f07be03ba01dc00d01be042401e8073007601d4038853b15ca0f7c033804b15c101d601e807305ae194c03a821507be07bc2d881ed031605ec0c28141010a06740a285c3095e0e045a78289169501d605a8b4c80e31544329403b801a01cc010839114e22a8c06f8a95021200f42ed857b00f60672006c1ef001a01c401d8b2f15a22cb4084803d0bfa08541458151165500ee00680710c4e00ec5678109007a0ef40a88adb07b62b644e78ad50a9e132c0338ac115ae0ce426a890f01da0cc410786a9038a07540f481010a6e1a6201dc151001a01c45438075021200f42fe8215094a085401d80f3042a132c07c828b12460ce458040f9924a0ce458140f396460a2c5924075801a01c43138a8716722c9c4f081090bfa019c59d84d503da203c0e28177038e083c10f83a9023201d4493407183de01c206ecb970c060a6c13c40a595ca181457d407182120034038803d014a2b74578824502a22baa052c00d021201c401e855d01ba054405240b583da050c0a0817b028a0be2052c055014a02d4070c311017103765a180d1842a07b411c4071801a0424038803d01a205442a8868301ba0c4406bc01311490346009889c80e30544006810900e102fe1b08b6880e30b5c038803d069e115c5cb82f3073d01c651b807100262332038c39b08ae180c13d8013119d00360f7800c807705ac0be400d82121a44026800d00e22ca4348804d0c3e02fc59c8ad513ba28bc1ef803b175e0dcc58040bf8d22013430f80bf15b628444e78ad90a9e0f7c12a8067041e2b5c0f686ac817f1a44026861f017e09344ef803b175e0dcc58140bf966a1494516403b86721ba401d40b580262352052c01311ad003600684d681371a5c47e406b8026227a02ac01311b1003602a8691009a042400684c116c201ac1a183731636094c512406b93ea094c4dd400d80aa0034035408183da05040a181a902b60624130828d096901ae09180131166236c280886280ab0424006833903da08a40a181410352117c0ad805500d603d203fc2b715b500ee4ed8ad3124228b459a80ed013500360848691009a00bc0aa80a503da136c02582290076003422f82330906020403f40b387be08542f340a582aa054c084833903da050c114818908be008c02a832700d609aa04dc3df01e501c615f8a88809b00bc194818d009a072202ac02f05d20b9420983fd08620152026c071009a04fa03fc32d058901560178445064e19da010c4b9004208ac02a8a59004208ac14340558a260082027cbf501a2024a010c055026a07d402a86ef09460084027805500fe044202ac0a514bd013e251802109ba079c02781830d6a0154052895914aa29744fc89c1055a0604249846d175e2e0c2c480d7041e163404d40a58946041c01040558946079c01086b5030602cc25181e700421ad424f84dd0bee08ba024c3850b821b2a010c021153500d62b8838480430e5401080b300420e540fa4021872a079c01a80490de20b2c344803d00421bb402d821505a2298c15682fa80430b2c344803d0dda015410a80a503f61fb401089c8814b27045318339051202944824049806a0e541c886f103ce012405a805b81f2016a05ac0b501c2057405f89b30bbe27ea0aec3d10d12143c192802f0d220ebc1d182e306020032070c9cb153229fc054c373015102d653282ad056a27e2024c1e70092015605a805a80931bb40248055050202fe0fd828280ab0f7c502404994c614944fc4035872a1bc40f38049006a0e4410d80e103ce0e441ca803500aa0f6c165817f06d2083c2f3828280ab0f6c1568a5702ba2f0c1858a6100aa05e405f81ab03d60642070c1e706720b2c13980e10da61ac2070c02d0892110c070421b872a1bb2054c40d0a1d012607c80a8806b079c1ca821b064a012401a4395872a0e920ccc18103310e561ca82cb0722079c0848364872b0e541d2c1ed0b62064c11e86af037d08be0f6822f0b610e560f3810906db07bc06f8a9914d62a5c01e86890a9e03be03d86c081bf049422f82aa81b30f742d786bc80430f6c0bf8215088e1b0406f86bd0b8a15542a9830d0b0e180c06c80db04d203bc1b68020857f0afc25c825a857f12e44e18a83057e) (q (ReplayFast.packedGroup 6 0x3fc011407186ee233c24b889c806f00dc038898e81bb125c061c1ed0282050c046c14502f603b2038c03700e202344c18107131200042db8980811b267c08381ef01ba16c40f681870282056c0f6828d037e083c0d1865d072e16c40bd800108122e9c5c1860112fe1b1c4b94071806e00fc0838987131225bc24780b4807f08bc04e8070806f1b740f7803f006e023406e868c811b00dc000803f020e15740468b13160e2b142de85bb0b6207b40bd814117060514170408d811a00042ae80e0811b1924000855d0c322e942d881ed0836061c0a08085028a056c57681cb0186068c14689d307160232070c0e10b61033e10781be807f00dc01f80dd020e03cc07a849507b60f04000862f0b6207b420d8155088205ec0a08023028a033c0df820f042e0b24244803c819f055402581c703a604c406785b90cba180c1cb814b06b103fe10b831a81eb000435c40f383e2037629f85b1009612cc105403f807e16dc06e40ed8c322e0c5d282e081c307b40bd81870282056c146816f037d037601f8037000209cc08380dd15860c4c30c861d174a2e042d881ed083605ec0c3814109ee06740428145122a00f458581cb0142275a06ec0dd092e000400780df007a16940f684f71069037e24b821507be0b0a06ec649000216c40f6841b030e0504042815b028a2b8406181a3051a023432e838b072e173c4e8403f806e041c06e81f10c9216c40f6841b02f6061c0a0808502b6051406181a3051a03d4046865d02da06fc08b803f072e169410780df0932058c2d985c502d6180c49e862d11e9037e57e85cf13a903760008b0f0c9216c40f6841b030e0504042815b028a2d4406181a301ea023432e816d022e00fc1cb85cf13d100de36e80dd045e01c4346810701ba08bc038803701c2037c58d80b51599038601b8b09016a2b0a06fc3350d7501c6025807081bb041c117809d09862b1c2ee816b122e04841d240db8c9e29ba06bc1c30c6e123c4cd403b88a625e424b89aa806f00dc01d4081810225da068c10f15d1032e13880a0817f125c47240b9802602c600b8850815f004c423407d84ea01f2052c45908be1b2204dc013109502460a1816d0346033c22183c706fd023618e82ba8103124c4d1407b85de242a03ac49311b901c6115864708d2183429f80af027501b601089c680d704740ad406780422a2202ac493092e2d9a026c48b05c900fe0058387071602c414680fe80770944561400d820e003201bc49909262c22017c16b12650036006806d006e00ec0f98073005e00fc076803d03de01345788aeb15ba244457783e100aa2bb4106820f017101560658ba70c360bbc1ce8563158a02443238ae6809b07bc13180ed077a013410a8055067624cc03a893480ab03b402a404d81da019c5a1403f80da00dc017803d077a00ec0398aa1153a2a440f78263153e01d4536402f807600340f9803700da0494348802f064a143c246800b054207341968153011a0b3405e8a9b01a22ba201dc03f00da00dc01d803d001a0544026806b15a22bac1228adc80d70134084810b042a07bc0358b2b123e17f40ae8b2c80d708540f7805500e201ac12740719266038449a406b8af616f202ac5c9125101360848af102161a5c49b403f806e01ea01dc03700da003403d8691009a09d41e7810900aa00ec0358215007e2cac040891e807f1a5c0f2403b8136284a01bc06d001a00dc05281f300e602fc01e803f0aae00ec32981f307be16c40f6817b028210440a2807117862b82038c215033a15dc1ad85c4807701c401d403f814a01cc05f820900da00f4329806d014a01cc01f80bf81be02960a881ef00da035c01b800d0256155c052803d07be02fc08c810b0aae036a05fc55703de094c079810b0aae0372052c037001a01b409580d70aae00f405285fd17862e1459d40a5814a02fc085c123079d02fe2ab81ef017d035e01b806d001a1a44003804d03de04ac085812907be044c06b861f02332b6456a828b1786083c1068ad681af035c08c411387be07bc10a811304be248c14589248227085424b811282530a3c24b81290d2e23ea094c4970d2e004c415410b82161a440268007027e04a430f413f83de04fc34b8926827f004c47581ed0736104436b88e882570e4425c89fd151e0f7c5e181ed08222a2a094c4930c99035e24780d68233094c341411384a617240098840821718fc56d40818dca093a01bc06d001a07bc01b81f300e6037c01e85570216020435381130ca62b0c5868b09122a08540ae41138aae2c3c1ba8acc8103191c040410b80da00dc06f810b00e6155c1b2410b806e037c039806d007f0db454a403780da003401b8119007a05440f78557007e042c0948aff15822c040898b02825307bc0918129079e0372094c13f1585048e23182aa82172c145878b1b0c162c7201fc55703de002c19c812307be036c085803f159d042e12980f395c60a8c57c40db87be07bc10a80dd01e6036c2e4892481b7036c089892281b708541ef824f0b8a161c30180db04f6042c1cb809281bb07bc09480dd04a60a8c49d4129842a094c2e4892c8247155c09180bf0149048e5938613007f136c01f40bf82460f741a780be82471a5c497411980da00dc0f786890232054401e81ef09722a245348a8d02262a0208cca9915522a3c11281f6806f) (ReplayFast.packedGroup 6 0xc44b08491006a028410288ee806b124400e8034806300744b384b912be00c400e896912b6251c00e85b1020e05ec059896a806f00740178967004212e44af8647045d00d63298946805f007425c825b003a12f400e802f006a00842d5820903da16c41178259032605541f2823d0abe06fc04f80e507a20d745494035805e00c6018827301fd00be00e8511003a00dc01e802f03da02442d88107082205ec0b682090d12068c12c83e501260e5c1af85ff0be216d42d080350c4629aa01bc02f003a07b404881210b6208bc0838141082205ec0c9816d04ce098c045823d049606fc04980a7072e00dc54e8a01153e24245368885154201dc2a782150cf100de1c8858b007200dc25e403994fa2aa45058633154900de01a89fb10d223dc5068a0900ee153c1b8867e806b02cc53f86d7154d00be017801d097200fc5418a8d151200d454085ab14d206645474035803a12e41aa8066805f0074017803f09722a0c4fe8a8d1512019c0c08047151602cc547803501b22a0201ac4dd097200d424f85f7150900d625c8a8909262a3430c8bc10ac2083c10a8a8f09ba127c0dd402f803a12e412d802f007a013c00e839714da29c453583210bb100be04e810300d50076289802f133e005c017801d03de2d6200ec02f1652012c01a8037003a00bc0838b3f0aba2d6c0f685b108360ee40a0817b028a00e457483410b6601240b2847f05d600ec0aa86450046069449880fb00ad00ee017803703da05040a28ae906822d5c498832306ae026446940398b6205ec017801d0aba00f4078802f15d100d600e802f020e2cfc5aa8b5b0b620c5c1c4402f806a041c0178037007200ec04281ef07b612540f684cb1786251420889ac807704e44bf828500b900e601a802f003a026a01ac02f020e00d44cb80dd12e100d601b801d005e041c01a803b093200e201dc02f020e00ec4bf8037003a00d415c804c80770074017810701ae00dc01a8039833e13ac02e4035881216c44b981ed00fd00be00b81ef006e00bc01d8039020e00d4599804506f207b42d8814102f60152022c1ed0b6201140a0817b08f601560a28048806b00bc01d8107006a00dc017803b0072126402584eb001e239a01dc02f003a07bc137402f802e041c01c802f01ba2cd2017c04b006e00740838039005e015401d837103da16c40a0817b028a018a01dc34103da16c40a0817b028a00ec1b9806388fa01262dc85c502620124164403b84e6037401d405589320d92017c039006e0074017810700c6012c02a847b0b7217140f685b1028205ec0a281cb026201f40e38497017101f61b889e901c22d140ff88ce80c700e401b801d020e00f4007806300960152031c47b0b8a16c40bd819d119d015606e8b508073195401b81070072012c00788a7057222aa01cc01d007100ee06089f6806b07bc59b8335167900be00e81070aae0b5200ec01d005e00ec00080348077005c017801d00022ca201ac455131500be00e899f002e00bc00e803503de2d7424981ed074a16cc09080ec806b07bc577402f803a00d40838565007607b41d285b3024200ba01dc035020e00742b280b4806b0074575801d006a15a45688af1045a0e940968145024216ec068812e806b127c56881ed0401007601b801d020e00d401d805500c601f41b88085092e102c0f681ef028218cc4d0814512aa038442a80c7128902160f789b080fb07b40f7841b077202144d640638736018c13e8857092e1b5a031c0dd00bb012c4d7405580aa07bc4be4055809a09f4423404d83da106c1dc808512f501160f681ef08360ee40428b6a8077005c01ac107003a12740008037006a265c4b8849703da106c1dc8141010a05144c98633129600c40fe80010b7614340e588f10242250201ac107003a00dc01a849d000200ec022800f1182125c0f68143028205ec0a2886f00620b9c0fe4049838e033a022c001001e07b420d83b9010a22fa01dc00100760dc400788c1042a0f7c134818f0bfe018c1c6403b800200ec26a84db00f900ee06f8b3a806b00740008654803b007400b8661006a041c00e801700a900d600e80af002e00760f78037008a00ec4c8801d132e1b842478603006a1a5c4788121109225041b9826907aa252c0e8898c806b011401d8037132a264400e80350099007626e897109260b7402e88f1024221244a0837304ba007201dc9a5006e041c024803b00aa26ac2d881ed074a064c025823d0abe26a405186330062254202ac03b0169012601b810712f216c40bd803b12fe01241b8804b12f501160838055008a2cf459b81ed091e2b640d481430b6606540b5823f124a06fc09086ae808b041c02a80450c3e030a03fc08d028101160838055006e03d456a803589aa07b41328411038a01fc30f8adb01e6273c0968031006a16ec022407f841e01fa07ac10700aa2b54026c03701ea07b4155814308be05ec30f8adb15ae28441c2837100620c2c02640f58c3e2b6c3198ad680ab00dc08380f50096042402a8b63092e13aa02ac05503da0e942d981210695042624980b481eb012c08380f481ff16c40f6822f0882064c11e855f040e06fa07ac0370d2611ec00788a50dc222aa079ca1109b60f22070c1ed0836055407040ed82d624d205cc0cf02c501ae0f6809103520504005806a806f02e401b40e18c5e)))) (q (q (ReplayFast.packedGroup 6 0x89c165802100d603dc01c83450052091c0e7802300a60bac00283d1009d0016017800b00720d1401480f7048e073c0118425010e03340038593058a003c0eb8051000a06dc0d98053032e165407181b9022e0ccc612846108ba12ec2438223020a0044019402f80720d1401480f7048e073c0118053038e01bc6048073082600ba039c02901ee002c181844507f200be0718115005e0862037c1b9016e1a92029c0f70052001c029406b805203dc01c8247068a001c0e080790406008c035805380a606c402c406b82b20dac175805e8087070405b80788043002c1a3401781de005a00cc0210c760064301850900de139c2958358802b01ac021400f801e0052021c00f008501c60078ba080df003c1dd406d801e093a035c00f03c10196007806480cf003c19f4063801e0efa030c00f1785017e007870680bb003c5d74057801e2e3a02ac00f0b35013e0078b94809b003c5d3404b801e1872024c00f02c1011e007815e808b1b545564041801e134a01dc5bf12d900e623180a0806f003c096400380060cda01ac00f09f900be0b280128043003c30d401b801e186200cc00f08ad004e0078574800b001410c400f8032004c010801b00321234017800f023d00be010801b000200dc0c18ab1020200d44c74021803600642468021005e1284007c125001e0202017c01b004200bc0c1801900022aac080800f12e100be00d84c3000209b200dc019064200bc01a843700e6004c00d402f805e00e424c8aac807300bc5594035801e0062017c011003100860098019807200640c18005037a220a00cc071003200e401780010691006624b8039006a155c00c80210c4d00d624b8039005e000401a4039853a00ec01c8001016222f201dc29d112a040401cc075114500ce45488a11136229c44f82a9113100be2b68493017d00b6289800c804f003452a4021802208ac0068001112e01c400a88aa803b198c5584015824e008400a806104e600b40138c25007200740548292803b00441398027184a00ec22b8603000a007443388cf11ca0dcc16d8b71034e0f44107842110f100761398027184a00ec0198299025a15ec22b8603005e2194430879b0f3205fc06486c705920dec2018621061a0c541da82110426101c0b3824904ae077400e402f88ae180c2c284cb06e6025c16d87a70e0e1b2c017859a8077171c15282a7072e19c4149402d80c2008400a822b025a011c0088837005a20d400080a9064a20f4414803b02fe20fc0b7820c805b04b402380110f2200144218793045620dc22b860305321b1c0ab837b06560d4c1cb83b508460dbc176816902ce0a9412481df003a20f200ac02100c200b402283470082001400a80110206215c2db884a808b0184010802d008a00440248830808b0114008800508ae04b4301804700960054413404b908620e415e853f02ea0c9441a4045808a002c0088149025a07e42dd883d1052072c098817f17821a3c41f4045800201140258015002208c4160404b80020f140088839026e2312022c045002a00440fc8826808b000400282a5072e004422b81f90c06210c3638834805b01841b18061004200b4115867300c2008419c8011045609fa016c22b0a6a08ac0168673008309cc5c9402d805a00441158044805b004411588b1106e0f140fc88d080430184016821900960084192804d00760104106820f16e20004320404d84320004054806c804301340008020805b0864030802d009e07cc010404f8222013c00882051059013e010804d801618a2010c0210c8100b6026821900c2171c153802d009e07cc27a86ca809f2a4c10c85c7054e01ec607402d84320184026802d009e0ce453b404f805a08641398653007a2fdc0048628805b044410c8653005a00f2026c061009708ac54d4049825a011e0b58352808b213406a8836808717142dc816b0ba6093a020c011111500fe1ed8308806f0c1401b403b86e208da017c41f076e0f4c19e82f4805b00b40174039804a14ba01bc497166900be08a85c7065e0102012c01900dd002e069800a80371a6c569400b84e200dc1e780370072010c00d8469001600bc1388bf6803700e41c180ad0bde10ac26f80a5001606b41aa802506ce00ec1e5803f003500960d680a5004900ee01c8355023604d4021846904560df40d68383015a17bc21584df014a002c1b383cb0c2e006c04a82df0522020c05d835104d60f5c29484b7098600ec2c0402f808a0e0c115800b005e0e9c1d0845b17b6017c1ff8419052101160d081b5069a0112012c2ff004a02aa022c1b505ee05ca017c3830456002c14b8295069a0b1c224844305b203341e18307006200ba01fc095011100de01c822b006d00e60308039007e07642c0403f8486191c01c80010986040c0ec803a807300e457484ff001609c42c08bf715be194c50a40398072090c32384ff007e03440a384c4807f00e4121864709fe002c138803b17ee00f432985268077005423b833f11e500e6005869f0a6a13fc005869f0b2600f40088653002a212a01bc015087d00d600c8b348063001c23a400d801a005a017c56b07f50076247810c802f144c0f78017003a259200bc02f003a005c12d402f803a144400e802f0002036c083800108ae003c301888f01d6220a017c01d097200bc4af896312ce09cc010803712ba) (ReplayFast.packedGroup 4 0xac448681f300ca25b2002c021009d000e16589cd006a00f40018004800f00741b982cb000e0f441ee803d1812167410e81c7003e243401480e901ce225407e8069156e02f408b802a80730cac55f403381f22afa018c5b90b8a04cc2e8804880471944005800d1561006601b85bb00962e04033806d00460b4c0a6814f041e071c1108591037e1aa455f81db15760cac1bd801900c60c3c178839904750016002859c805f2acc04783dd07b600f455f80030bd6167455d81c7008a008418f402589ba135455f803f1575002e01285130015008e0b58046804315bc00189cc802f0f74030401380162ad2008c3db157d002e115801c800b0114002400786e60172001c003002e0e4c2938ab2800b071c00940038072000c002807901ee00a41a282470382080c0114003800e09dc01c82cb000a056402984170b3a00a430b8c250086000c1fc84450605001607b8029039e074c01c82470046014c07b80290016038c08a8017000a001c4b685930481002e165800b044e004421886a5037204f2008c41307f201bc604400b844e00c400581d3082e01640298170801700c416580cb03ae074c0e780f7005200e41c78247089e008c1818052800b0b2c07b80290016089c0108039068a091c03581cf03ae008c02980050062105c278838e800b)) (q (ReplayFast.packedGroup 3 0x83c0e380470b220044003401580b6128c0008ab30026006c00b8015004a14fc557401580022acc29f8015155d005e55e87f90fea05ac0098ab7006e00642bd8017008d006e55e87f500022acc0b5801306160cbc4b6801b00622e5c21e82cf07b60bbc55f8aaf0936184400c8ab68037004c26e8038800f00045598057000e1ff43ff801782d6006c0388067174a08d40cd80c505a5001e1858001156605ac00984ab009a01c41d486010702083c0e386a90b222aec55f8bf50a420e5c2748358800300040b58ab90076049435a845f0065000e0098aaf000e000c002c023059627340178005007a005c55d820d041e) (q (ReplayFast.packedGroup 2 0x400989cd112a1fe43fa82cb009a18040818aaf06e6010416d805f00aa0abc1598405083e0bd2002c0030002048448640038532004c5598007155a000c002400780022434004869f0da1000e5598aad00062afc00984cb155d00160028aae80032ab40008ab302d6004c00a8ab90b7e11b403883a90af6) (ReplayFast.packedGroup 1 0x2003c0014001805a00040058243001a297a001c00b00061bbc01340038016003417e8001803a00044868003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18947 : (runProg 6 (evenMask 217) (s18947,get4 s18947 0) p18947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h73 h75 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s18947 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z6436,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1440 96),(R Z7404 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2346,Z3703⟩,⟨⟨Z377,(R (R Z6797 u68 68) u82 82),Z377,Z377⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7531 u82 82),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2673,Z4900⟩,⟨⟨Z718,Z6943,Z718,Z718⟩,⟨Z1959,Z7737,Z1959,Z1959⟩,Z3009,Z5583⟩,⟨⟨Z1164,Z7129,Z1164,Z1164⟩,Z2170,Z3337,Z5866⟩⟩,⟨⟨⟨Z159,(R (R Z6680 u54 54) u118 118),Z159,Z159⟩,⟨(R u32 Z1520 32),Z7446,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2405 48),Z3773⟩,⟨⟨Z498,(R (R Z6823 u68 68) u85 85),Z498,Z498⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7551 u82 82),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z2731 u85 85) u118 118),Z5309⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7004 u54 54) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2014,(R (R Z7771 u54 54) u118 118),Z2014,Z2014⟩,Z3104,Z5707⟩,⟨⟨(R u32 Z1216 32),Z7161,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u75 Z2219 75),Z3445,(R Z5980 u68 68)⟩⟩,⟨⟨⟨Z275,(R Z6729 u68 68),Z275,Z275⟩,⟨(R u96 Z1601 96),Z7472,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2472 112),Z3858⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6855 u68 68),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1852,(R Z7643 u85 85),Z1852,Z1852⟩,Z2840,Z5414⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7044,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2045 48),Z7799,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3156,Z5770⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R Z7202 u82 82),(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,(R u112 Z2269 112),Z3521,Z6112⟩⟩,⟨⟨⟨Z309,(R Z6756 u68 68),Z309,Z309⟩,⟨(R u96 Z1648 96),(R Z7498 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2516 113),Z4512⟩,⟨⟨(R Z665 u73 73),(R (R (R Z6877 u54 54) u68 68) u118 118),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1918,(R Z7664 u85 85),Z1918,Z1918⟩,Z2946,Z5534⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7087 u82 82),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2110,(R (R Z7844 u54 54) u118 118),Z2110,Z2110⟩,Z3261,Z5832⟩,⟨⟨(R (R Z1381 u11 11) u25 25),Z7264,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,Z2315,Z3633,Z6324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6548,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1456 96),(R Z7408 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2360 48),Z3716⟩,⟨⟨Z403,(R (R Z6802 u68 68) u82 82),Z403,Z403⟩,⟨Z1753,(R Z7535 u82 82),Z1753,Z1753⟩,(R Z2678 u115 115),Z5028⟩,⟨⟨Z723,(R Z6952 u82 82),Z723,Z723⟩,⟨(R Z1976 u118 118),Z7744,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z3023 u51 51) u57 57),Z5607⟩,⟨⟨Z1191,Z7136,Z1191,Z1191⟩,Z2179,Z3378,Z5870⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6714 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1535 32),Z7453,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2410 48),Z3820⟩,⟨⟨Z502,(R (R Z6827 u68 68) u85 85),Z502,Z502⟩,⟨Z1821,(R Z7566 u82 82),Z1821,Z1821⟩,Z2797,Z5368⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7009,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2019,(R (R Z7777 u54 54) u118 118),Z2019,Z2019⟩,Z3115,Z5737⟩,⟨⟨(R u96 Z1232 96),Z7167,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2229,Z3452,(R Z6004 u68 68)⟩⟩,⟨⟨⟨Z284,(R Z6739 u68 68),Z284,Z284⟩,⟨(R u96 Z1605 96),(R (R Z7482 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2477 112),Z3863⟩,⟨⟨(R Z590 u11 11),(R Z6859 u68 68),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R Z1870 u68 68),(R Z7648 u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2876,Z5429⟩,⟨⟨Z993,(R Z7070 u85 85),Z993,Z993⟩,⟨(R u112 Z2061 112),(R (R Z7811 u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3206 u118 118),Z5784⟩,⟨⟨Z1322,(R Z7213 u82 82),Z1322,Z1322⟩,(R u112 Z2279 112),Z3528,(R (R Z6152 u54 54) u118 118)⟩⟩,⟨⟨⟨Z341,(R (R Z6779 u68 68) u82 82),Z341,Z341⟩,⟨(R u96 Z1654 96),(R (R Z7503 u82 82) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2551 113),Z4753⟩,⟨⟨(R Z670 u73 73),(R Z6882 u68 68),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1923,(R (R (R Z7668 u54 54) u85 85) u118 118),Z1923,Z1923⟩,Z2965,Z5547⟩,⟨⟨Z1100,(R Z7093 u82 82),Z1100,Z1100⟩,⟨(R Z2135 u73 73),Z7851,(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u48 (R u32 Z3283 32) 48),Z5837⟩,⟨⟨(R u89 Z1397 89),Z7271,(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2331,Z3641,(R Z6380 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R Z6584 u54 54) u118 118),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1475,(R Z7425 u85 85),Z1475,Z1475⟩,(R u112 Z2375 112),Z3760⟩,⟨⟨Z471,(R Z6809 u68 68),Z471,Z471⟩,⟨Z1760,(R Z7539 u82 82),Z1760,Z1760⟩,(R u49 Z2693 49),Z5101⟩,⟨⟨Z748,(R Z6975 u85 85),Z748,Z748⟩,⟨Z1989,(R (R Z7749 u54 54) u118 118),Z1989,Z1989⟩,(R Z3047 u115 115),Z5649⟩,⟨⟨(R Z1196 u85 85),Z7141,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2184,Z3397,(R Z5953 u68 68)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6721 u68 68),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1558 96),Z7458,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2431 112),Z3828⟩,⟨⟨(R Z507 u73 73),(R Z6841 u68 68),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1832,(R (R Z7600 u54 54) u118 118),Z1832,Z1832⟩,Z2816,Z5378⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7017 u54 54) u118 118),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2024,(R (R Z7787 u54 54) u118 118),Z2024,Z2024⟩,(R Z3131 u57 57),Z5748⟩,⟨⟨(R u96 Z1241 96),Z7172,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u75 Z2235 75),Z3460,(R Z6020 u68 68)⟩⟩,⟨⟨⟨Z294,(R (R (R Z6743 u54 54) u68 68) u118 118),Z294,Z294⟩,⟨(R u32 Z1628 32),Z7487,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2482 112),Z3870⟩,⟨⟨Z618,(R Z6863 u68 68),Z618,Z618⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7653 u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u113 Z2924 113),Z5479⟩,⟨⟨Z1005,Z7078,Z1005,Z1005⟩,⟨(R u112 Z2073 112),Z7816,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3224,Z5788⟩,⟨⟨(R u89 Z1337 89),(R Z7230 u85 85),(R u89 Z1337 89),(R u89 Z1337 89)⟩,Z2295,Z3613,Z6208⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6786 u68 68),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7508 u82 82) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2645,Z4806⟩,⟨⟨Z692,Z6892,Z692,Z692⟩,⟨Z1933,(R Z7672 u85 85),Z1933,Z1933⟩,Z2991,Z5565⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7109 u85 85),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2144,(R u112 (R u96 Z3309 96) 112),Z5847⟩,⟨⟨(R u89 (R u75 Z1402 75) 89),Z7277,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,Z2338,Z3665,(R Z6404 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z6632,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u89 Z1499 89),(R Z7432 u85 85),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2386 112),Z3765⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6819 u68 68) u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1765,(R Z7545 u82 82),Z1765,Z1765⟩,(R u49 Z2700 49),Z5186⟩,⟨⟨(R u75 Z767 75),Z6997,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z2004,(R (R Z7761 u54 54) u118 118),Z2004,Z2004⟩,Z3054,Z5686⟩,⟨⟨(R u32 Z1203 32),(R (R Z7147 u54 54) u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2192,Z3432,(R Z5961 u68 68)⟩⟩,⟨⟨⟨Z263,(R Z6725 u68 68),Z263,Z263⟩,⟨(R u32 Z1578 32),Z7466,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2435 112),Z3842⟩,⟨⟨(R u75 Z545 75),(R Z6847 u68 68),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1845,(R (R Z7623 u54 54) u118 118),Z1845,Z1845⟩,(R Z2835 u115 115),Z5400⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7031,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2029,Z7793,Z2029,Z2029⟩,Z3152,Z5752⟩,⟨⟨(R u89 Z1281 89),Z7196,(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2248 48),Z3495,(R (R Z6084 u54 54) u118 118)⟩⟩,⟨⟨⟨Z298,(R Z6749 u68 68),Z298,Z298⟩,⟨(R u96 Z1643 96),(R Z7492 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2507 113),Z3874⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6868 u68 68),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1906,(R Z7658 u85 85),Z1906,Z1906⟩,(R u113 (R u89 Z2934 89) 113),Z5507⟩,⟨⟨(R Z1037 u82 82),(R Z7082 u82 82),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7825 u54 54) u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3251,Z5813⟩,⟨⟨(R Z1359 u82 82),(R (R Z7252 u54 54) u118 118),(R Z1359 u82 82),(R Z1359 u82 82)⟩,Z2310,Z3617,Z6232⟩⟩,⟨⟨⟨Z356,(R Z6792 u68 68),Z356,Z356⟩,⟨Z1712,(R Z7524 u82 82),Z1712,Z1712⟩,(R (R Z2649 u50 50) u51 51),Z4858⟩,⟨⟨Z703,Z6933,Z703,Z703⟩,⟨Z1951,(R Z7683 u85 85),Z1951,Z1951⟩,Z2995,Z5579⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z7114 u85 85),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2159,Z3326,Z5859⟩,⟨⟨(R u32 Z1424 32),(R Z7398 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2342,Z3677,(R (R Z6431 u54 54) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6440,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1445 96),(R Z7405 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2347,Z3704⟩,⟨⟨Z379,(R (R Z6798 u68 68) u82 82),Z379,Z379⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7532 u82 82),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z2675 u115 115),Z4902⟩,⟨⟨Z719,Z6945,Z719,Z719⟩,⟨(R Z1971 u118 118),Z7739,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3018,Z5585⟩,⟨⟨Z1173,Z7130,Z1173,Z1173⟩,Z2171,Z3339,Z5867⟩⟩,⟨⟨⟨Z160,(R (R Z6684 u54 54) u118 118),Z160,Z160⟩,⟨(R u32 Z1521 32),(R (R Z7448 u54 54) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2406 48),Z3774⟩,⟨⟨Z499,(R (R (R (R Z6824 u54 54) u68 68) u85 85) u118 118),Z499,Z499⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7563 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2787,Z5312⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7005,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2015,Z7772,Z2015,Z2015⟩,Z3105,Z5724⟩,⟨⟨(R u32 Z1218 32),(R (R Z7163 u54 54) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u75 Z2224 75),Z3446,(R Z5992 u68 68)⟩⟩,⟨⟨⟨Z276,(R Z6730 u68 68),Z276,Z276⟩,⟨(R u96 Z1602 96),Z7476,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2473 112),Z3859⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6856 u68 68),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1865,(R Z7644 u85 85),Z1865,Z1865⟩,(R Z2864 u54 54),Z5415⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7048 u54 54) u118 118),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2047 48),Z7802,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3158,Z5771⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R Z7206 u82 82),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,(R u112 Z2273 112),Z3522,Z6120⟩⟩,⟨⟨⟨(R u3 Z317 3),(R (R (R Z6759 u54 54) u68 68) u118 118),(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u96 Z1649 96),(R Z7499 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2518 113),Z4620⟩,⟨⟨(R Z666 u73 73),(R Z6879 u68 68),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1919,(R Z7665 u85 85),Z1919,Z1919⟩,Z2958,Z5538⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z7088 u82 82),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z2131 u73 73),(R (R Z7845 u54 54) u118 118),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3262,Z5833⟩,⟨⟨(R u89 Z1388 89),Z7265,(R u89 Z1388 89),(R u89 Z1388 89)⟩,Z2326,Z3635,(R (R Z6332 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R Z6552 u54 54) u118 118),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1457 96),(R Z7409 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2362 48),Z3756⟩,⟨⟨(R Z404 u68 68),(R (R Z6803 u68 68) u82 82),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1756,(R Z7536 u82 82),Z1756,Z1756⟩,(R Z2679 u115 115),Z5053⟩,⟨⟨Z724,(R (R (R Z6954 u54 54) u82 82) u118 118),Z724,Z724⟩,⟨Z1977,Z7745,Z1977,Z1977⟩,(R (R Z3025 u51 51) u57 57),Z5624⟩,⟨⟨Z1192,Z7138,Z1192,Z1192⟩,Z2180,Z3392,Z5871⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6716 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1546 96),Z7454,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2428 112),Z3821⟩,⟨⟨Z503,(R (R Z6828 u68 68) u85 85),Z503,Z503⟩,⟨Z1822,(R Z7569 u85 85),Z1822,Z1822⟩,Z2807,Z5371⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7013,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2020,Z7778,Z2020,Z2020⟩,Z3121,Z5743⟩,⟨⟨(R u96 Z1235 96),Z7169,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u75 Z2230 75),Z3454,(R Z6008 u68 68)⟩⟩,⟨⟨⟨Z285,(R Z6740 u68 68),Z285,Z285⟩,⟨(R u96 Z1606 96),Z7483,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2478 112),Z3866⟩,⟨⟨Z591,(R Z6860 u68 68),Z591,Z591⟩,⟨Z1871,(R Z7650 u85 85),Z1871,Z1871⟩,(R Z2890 u118 118),Z5430⟩,⟨⟨Z999,Z7073,Z999,Z999⟩,⟨(R u112 Z2064 112),Z7812,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3210 u118 118),Z5785⟩,⟨⟨Z1327,(R Z7214 u82 82),Z1327,Z1327⟩,(R u112 Z2281 112),Z3536,Z6156⟩⟩,⟨⟨⟨Z346,(R (R Z6781 u68 68) u85 85),Z346,Z346⟩,⟨(R u96 Z1656 96),(R (R Z7504 u82 82) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2556 113),Z4761⟩,⟨⟨Z671,(R Z6883 u68 68),Z671,Z671⟩,⟨Z1924,(R Z7669 u85 85),Z1924,Z1924⟩,(R (R Z2968 u50 50) u57 57),Z5550⟩,⟨⟨Z1101,(R Z7094 u82 82),Z1101,Z1101⟩,⟨Z2136,Z7852,Z2136,Z2136⟩,(R u48 (R u32 Z3284 32) 48),Z5844⟩,⟨⟨(R u89 (R u75 Z1398 75) 89),(R (R Z7273 u54 54) u118 118),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,Z2332,Z3660,(R (R (R Z6384 u54 54) u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z6592,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1481,(R Z7427 u85 85),Z1481,Z1481⟩,(R u112 Z2376 112),Z3762⟩,⟨⟨Z472,(R Z6811 u68 68),Z472,Z472⟩,⟨Z1761,(R (R (R Z7541 u54 54) u82 82) u118 118),Z1761,Z1761⟩,(R u49 Z2694 49),Z5114⟩,⟨⟨(R Z749 u11 11),Z6992,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1990,Z7753,Z1990,Z1990⟩,(R Z3049 u115 115),Z5652⟩,⟨⟨(R Z1197 u85 85),Z7142,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2185,Z3399,(R Z5955 u68 68)⟩⟩,⟨⟨⟨Z247,(R Z6722 u68 68),Z247,Z247⟩,⟨(R u32 Z1573 32),Z7459,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2432 112),Z3829⟩,⟨⟨(R Z509 u73 73),(R (R (R Z6843 u54 54) u68 68) u118 118),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1833,(R (R Z7607 u54 54) u118 118),Z1833,Z1833⟩,Z2823,Z5380⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7018,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2025,(R (R Z7789 u54 54) u118 118),Z2025,Z2025⟩,Z3143,Z5749⟩,⟨⟨(R u96 Z1244 96),(R Z7188 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2236,Z3462,(R Z6024 u68 68)⟩⟩,⟨⟨⟨Z295,(R Z6744 u68 68),Z295,Z295⟩,⟨(R u32 Z1629 32),Z7488,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2484 112),Z3871⟩,⟨⟨Z621,(R (R (R Z6864 u54 54) u68 68) u118 118),Z621,Z621⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7655 u54 54) u85 85) u118 118),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u113 Z2927 113),Z5480⟩,⟨⟨Z1022,Z7079,Z1022,Z1022⟩,⟨(R u112 Z2074 112),(R (R Z7818 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3225,Z5810⟩,⟨⟨(R u89 Z1339 89),(R Z7231 u85 85),(R u89 Z1339 89),(R u89 Z1339 89)⟩,Z2301,Z3614,Z6212⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R (R Z6788 u54 54) u68 68) u118 118),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7511 u82 82) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2646,Z4812⟩,⟨⟨Z695,(R (R Z6896 u54 54) u118 118),Z695,Z695⟩,⟨Z1946,(R (R (R Z7673 u54 54) u85 85) u118 118),Z1946,Z1946⟩,Z2992,Z5571⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z7110 u85 85),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2145,(R u112 (R u96 Z3310 96) 112),Z5849⟩,⟨⟨(R u75 Z1403 75),(R (R Z7284 u54 54) u118 118),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2339,Z3668,Z6428⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),(R (R Z6636 u54 54) u118 118),(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u89 Z1504 89),(R Z7433 u85 85),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2387 112),Z3767⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6820 u68 68) u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u3 Z1783 3),(R (R (R Z7547 u54 54) u82 82) u118 118),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R u113 Z2718 113),Z5189⟩,⟨⟨Z774,Z6999,Z774,Z774⟩,⟨Z2007,Z7765,Z2007,Z2007⟩,Z3075,Z5692⟩,⟨⟨(R u32 Z1206 32),Z7148,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2203,Z3433,(R Z5963 u68 68)⟩⟩,⟨⟨⟨Z267,(R (R (R Z6726 u54 54) u68 68) u118 118),Z267,Z267⟩,⟨(R u32 Z1581 32),Z7468,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2436 112),Z3852⟩,⟨⟨(R u75 Z548 75),(R Z6848 u68 68),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1846,(R (R Z7624 u54 54) u118 118),Z1846,Z1846⟩,(R Z2836 u115 115),Z5410⟩,⟨⟨Z967,Z7032,Z967,Z967⟩,⟨(R u48 Z2038 48),Z7795,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3153,Z5764⟩,⟨⟨(R u89 Z1284 89),Z7198,(R u89 Z1284 89),(R u89 Z1284 89)⟩,(R u48 Z2254 48),Z3496,Z6092⟩⟩,⟨⟨⟨Z299,(R (R Z6752 u68 68) u85 85),Z299,Z299⟩,⟨(R u96 Z1644 96),(R Z7493 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2508 113),Z3875⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z6869 u54 54) u68 68) u118 118),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1907,(R Z7659 u85 85),Z1907,Z1907⟩,(R u113 Z2936 113),Z5508⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R (R Z7083 u82 82) u85 85),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7826 u54 54) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3258,Z5815⟩,⟨⟨Z1360,(R (R Z7260 u54 54) u118 118),Z1360,Z1360⟩,Z2312,Z3619,Z6300⟩⟩,⟨⟨⟨Z357,(R (R Z6793 u68 68) u82 82),Z357,Z357⟩,⟨Z1723,(R Z7527 u82 82),Z1723,Z1723⟩,(R (R Z2652 u50 50) u51 51),Z4869⟩,⟨⟨Z705,Z6937,Z705,Z705⟩,⟨Z1954,(R Z7684 u85 85),Z1954,Z1954⟩,Z2998,Z5580⟩,⟨⟨Z1148,(R Z7115 u85 85),Z1148,Z1148⟩,Z2162,Z3328,Z5862⟩,⟨⟨(R u32 Z1426 32),(R Z7401 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2343,Z3697,(R (R Z6432 u54 54) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R Z6476 u54 54) u85 85) u118 118),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1450 96),(R (R (R Z7406 u54 54) u82 82) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2350 48),Z3706⟩,⟨⟨Z382,(R (R Z6799 u68 68) u82 82),Z382,Z382⟩,⟨Z1749,(R Z7533 u82 82),Z1749,Z1749⟩,(R Z2676 u115 115),Z4903⟩,⟨⟨Z720,(R Z6946 u82 82),Z720,Z720⟩,⟨Z1972,Z7740,Z1972,Z1972⟩,(R (R Z3020 u51 51) u57 57),Z5586⟩,⟨⟨Z1180,(R (R Z7132 u54 54) u118 118),Z1180,Z1180⟩,Z2176,Z3341,Z5868⟩⟩,⟨⟨⟨Z161,(R (R Z6688 u54 54) u118 118),Z161,Z161⟩,⟨(R u32 Z1523 32),Z7449,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2407 48),Z3794⟩,⟨⟨Z500,(R (R Z6825 u68 68) u85 85),Z500,Z500⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7564 u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2795,Z5330⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7007,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2016,Z7774,Z2016,Z2016⟩,Z3108,Z5728⟩,⟨⟨(R u32 Z1219 32),(R (R Z7165 u54 54) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2226,Z3447,(R Z5996 u68 68)⟩⟩,⟨⟨⟨Z281,(R (R Z6734 u68 68) u82 82),Z281,Z281⟩,⟨(R u96 Z1603 96),Z7477,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2474 112),Z3860⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z6857 u68 68),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R Z1866 u68 68),(R Z7645 u85 85),(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z2865,Z5416⟩,⟨⟨Z989,Z7051,Z989,Z989⟩,⟨(R u48 Z2050 48),Z7807,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3181,Z5780⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),(R (R (R Z7210 u54 54) u82 82) u118 118),(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,(R u112 Z2274 112),Z3524,Z6136⟩⟩,⟨⟨⟨(R u3 Z318 3),(R Z6760 u68 68),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1651 96),(R Z7500 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z4720⟩,⟨⟨(R Z667 u73 73),(R Z6880 u68 68),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1920,(R Z7666 u85 85),Z1920,Z1920⟩,Z2959,Z5541⟩,⟨⟨Z1095,(R (R (R Z7090 u54 54) u82 82) u118 118),Z1095,Z1095⟩,⟨(R Z2133 u73 73),(R (R Z7846 u54 54) u118 118),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3264,Z5834⟩,⟨⟨(R u89 (R u75 Z1389 75) 89),Z7268,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,Z2327,Z3637,Z6340⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z6560,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u96 Z1458 96),(R Z7410 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2363 48),Z3758⟩,⟨⟨(R Z405 u68 68),(R (R Z6804 u68 68) u82 82),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1758,(R Z7537 u82 82),Z1758,Z1758⟩,Z2681,Z5056⟩,⟨⟨Z738,(R (R Z6966 u54 54) u118 118),Z738,Z738⟩,⟨Z1980,Z7746,Z1980,Z1980⟩,Z3044,Z5636⟩,⟨⟨Z1193,Z7139,Z1193,Z1193⟩,Z2182,Z3394,Z5872⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6717 u68 68) u82 82),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1548 96),(R (R Z7456 u54 54) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2429 112),Z3823⟩,⟨⟨Z504,(R Z6839 u68 68),Z504,Z504⟩,⟨Z1828,(R (R (R Z7573 u54 54) u85 85) u118 118),Z1828,Z1828⟩,(R Z2809 u51 51),Z5372⟩,⟨⟨Z894,Z7014,Z894,Z894⟩,⟨Z2021,Z7780,Z2021,Z2021⟩,(R Z3126 u57 57),Z5744⟩,⟨⟨(R u96 Z1236 96),Z7170,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u75 Z2231 75),Z3455,(R (R (R Z6010 u54 54) u68 68) u118 118)⟩⟩,⟨⟨⟨Z286,(R Z6741 u68 68),Z286,Z286⟩,⟨(R u96 Z1607 96),Z7484,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2479 112),Z3868⟩,⟨⟨(R u75 Z595 75),(R Z6861 u68 68),(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R Z1892 u33 33),(R Z7651 u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2891,Z5453⟩,⟨⟨Z1002,Z7075,Z1002,Z1002⟩,⟨(R u112 Z2067 112),Z7814,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3211,Z5786⟩,⟨⟨Z1333,(R (R Z7222 u54 54) u118 118),Z1333,Z1333⟩,(R u112 Z2286 112),Z3566,Z6160⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6783 u68 68),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1657 96),(R (R Z7505 u82 82) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2574 u82 82) u118 118),Z4767⟩,⟨⟨Z676,Z6886,Z676,Z676⟩,⟨Z1925,(R Z7670 u85 85),Z1925,Z1925⟩,(R (R Z2970 u50 50) u57 57),Z5563⟩,⟨⟨(R Z1121 u54 54),(R (R Z7102 u54 54) u118 118),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2140,(R u112 (R u96 Z3300 96) 112),Z5845⟩,⟨⟨(R u89 (R u75 Z1400 75) 89),Z7274,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,Z2333,Z3661,(R Z6395 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z6612 u54 54) u118 118),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1486,(R (R (R Z7429 u54 54) u85 85) u118 118),Z1486,Z1486⟩,(R u112 Z2378 112),Z3763⟩,⟨⟨Z475,(R (R (R Z6813 u54 54) u68 68) u118 118),Z475,Z475⟩,⟨Z1762,(R Z7542 u82 82),Z1762,Z1762⟩,(R u49 Z2698 49),Z5158⟩,⟨⟨(R u75 Z761 75),Z6993,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1991,(R (R Z7754 u54 54) u118 118),Z1991,Z1991⟩,(R Z3050 u115 115),Z5671⟩,⟨⟨(R Z1198 u85 85),Z7143,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2188,Z3418,(R Z5956 u68 68)⟩⟩,⟨⟨⟨Z261,(R Z6723 u68 68),Z261,Z261⟩,⟨(R u32 Z1574 32),Z7460,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2433 112),Z3830⟩,⟨⟨(R Z510 u73 73),(R Z6844 u68 68),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1834,(R (R Z7613 u54 54) u118 118),Z1834,Z1834⟩,Z2827,Z5381⟩,⟨⟨Z936,Z7020,Z936,Z936⟩,⟨Z2026,(R (R Z7790 u54 54) u118 118),Z2026,Z2026⟩,Z3146,Z5750⟩,⟨⟨(R u96 Z1245 96),Z7193,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2243 48),Z3488,Z6064⟩⟩,⟨⟨⟨Z296,(R Z6746 u68 68),Z296,Z296⟩,⟨(R u32 Z1636 32),(R (R Z7489 u82 82) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2487 112),Z3872⟩,⟨⟨Z622,(R Z6865 u68 68),Z622,Z622⟩,⟨Z1900,(R Z7656 u85 85),Z1900,Z1900⟩,(R u113 (R u89 Z2928 89) 113),Z5502⟩,⟨⟨Z1024,Z7080,Z1024,Z1024⟩,⟨(R u112 Z2076 112),(R (R Z7823 u54 54) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3226,Z5811⟩,⟨⟨(R u89 Z1340 89),(R Z7237 u85 85),(R u89 Z1340 89),(R u89 Z1340 89)⟩,Z2306,Z3615,(R (R Z6216 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6790 u68 68),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7522 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2647,Z4825⟩,⟨⟨Z697,Z6916,Z697,Z697⟩,⟨(R Z1948 u54 54),(R (R (R Z7678 u54 54) u85 85) u118 118),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2993,Z5574⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7111 u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2146,Z3318,Z5851⟩,⟨⟨(R u75 Z1406 75),Z7289,(R u75 Z1406 75),(R u75 Z1406 75)⟩,Z2340,Z3670,(R (R Z6429 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),(R (R Z6656 u54 54) u118 118),(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u89 Z1511 89),Z7444,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u112 Z2389 112),Z3769⟩,⟨⟨Z496,(R (R Z6821 u68 68) u85 85),Z496,Z496⟩,⟨Z1796,(R Z7548 u82 82),Z1796,Z1796⟩,(R u113 Z2719 113),Z5192⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7000,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2009,Z7768,Z2009,Z2009⟩,Z3078,Z5704⟩,⟨⟨(R u32 Z1209 32),Z7151,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2211 u11 11),Z3434,(R Z5964 u68 68)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z6727 u68 68),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1599 96),(R (R Z7469 u54 54) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2457 48),Z3854⟩,⟨⟨(R u75 Z557 75),(R (R (R Z6851 u54 54) u68 68) u118 118),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1847,(R (R Z7625 u54 54) u118 118),Z1847,Z1847⟩,(R Z2838 u115 115),Z5411⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7035,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u48 Z2041 48),Z7796,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3154,Z5766⟩,⟨⟨(R u89 Z1293 89),Z7200,(R u89 Z1293 89),(R u89 Z1293 89)⟩,(R u48 Z2259 48),Z3500,Z6096⟩⟩,⟨⟨⟨Z300,(R Z6754 u68 68),Z300,Z300⟩,⟨(R u96 Z1645 96),(R Z7494 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2509 113),Z3878⟩,⟨⟨Z647,(R (R (R Z6874 u54 54) u68 68) u118 118),Z647,Z647⟩,⟨Z1911,(R Z7660 u85 85),Z1911,Z1911⟩,(R u113 (R u89 Z2937 89) 113),Z5526⟩,⟨⟨Z1044,(R Z7085 u82 82),Z1044,Z1044⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7828,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3259,Z5816⟩,⟨⟨Z1369,Z7261,Z1369,Z1369⟩,Z2313,Z3620,Z6316⟩⟩,⟨⟨⟨Z359,(R (R (R Z6794 u68 68) u82 82) u85 85),Z359,Z359⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7529 u82 82),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z2668,Z4875⟩,⟨⟨Z706,Z6939,Z706,Z706⟩,⟨Z1955,(R Z7686 u85 85),Z1955,Z1955⟩,Z3005,Z5581⟩,⟨⟨Z1160,(R Z7116 u85 85),Z1160,Z1160⟩,Z2166,Z3331,Z5864⟩,⟨⟨(R u32 Z1431 32),(R Z7402 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2344,Z3699,Z6433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),Z6536,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1451 96),(R Z7407 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2359 48),Z3708⟩,⟨⟨Z395,(R (R (R (R Z6801 u54 54) u68 68) u82 82) u118 118),Z395,Z395⟩,⟨Z1750,(R (R (R Z7534 u54 54) u82 82) u118 118),Z1750,Z1750⟩,(R Z2677 u115 115),Z5001⟩,⟨⟨Z721,(R Z6950 u82 82),Z721,Z721⟩,⟨(R Z1974 u118 118),Z7741,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3021 u51 51) u57 57),Z5597⟩,⟨⟨Z1181,Z7133,Z1181,Z1181⟩,Z2177,Z3375,Z5869⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6713 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1534 32),Z7452,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2408 48),Z3799⟩,⟨⟨Z501,(R (R Z6826 u68 68) u85 85),Z501,Z501⟩,⟨Z1818,(R Z7565 u82 82),Z1818,Z1818⟩,Z2796,Z5362⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7008,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2018,Z7775,Z2018,Z2018⟩,Z3109,Z5731⟩,⟨⟨(R u32 Z1221 32),(R (R Z7166 u54 54) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u75 Z2228 75),Z3451,(R Z5999 u68 68)⟩⟩,⟨⟨⟨Z282,(R (R Z6736 u68 68) u85 85),Z282,Z282⟩,⟨(R u96 Z1604 96),Z7478,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2475 112),Z3861⟩,⟨⟨(R Z588 u11 11),(R (R (R Z6858 u54 54) u68 68) u118 118),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R Z1869 u68 68),(R (R (R Z7647 u54 54) u85 85) u118 118),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R Z2866 u54 54),Z5417⟩,⟨⟨Z992,(R Z7068 u82 82),Z992,Z992⟩,⟨(R u112 Z2058 112),(R (R Z7808 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3184 u54 54),Z5783⟩,⟨⟨Z1307,(R Z7211 u82 82),Z1307,Z1307⟩,(R u112 Z2275 112),Z3525,Z6140⟩⟩,⟨⟨⟨Z336,(R Z6763 u68 68),Z336,Z336⟩,⟨(R u96 Z1652 96),(R (R Z7502 u82 82) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2550 113),Z4732⟩,⟨⟨(R Z669 u73 73),(R Z6881 u68 68),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1922,(R Z7667 u85 85),Z1922,Z1922⟩,Z2962,Z5543⟩,⟨⟨Z1096,(R Z7091 u82 82),Z1096,Z1096⟩,⟨(R Z2134 u73 73),Z7850,(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R u48 (R u32 Z3274 32) 48),Z5836⟩,⟨⟨(R u75 Z1394 75),Z7270,(R u75 Z1394 75),(R u75 Z1394 75)⟩,Z2329,Z3639,(R Z6352 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z6580,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1466,(R (R Z7418 u54 54) u118 118),Z1466,Z1466⟩,(R u48 Z2364 48),Z3759⟩,⟨⟨Z459,(R (R Z6805 u68 68) u82 82),Z459,Z459⟩,⟨Z1759,(R Z7538 u82 82),Z1759,Z1759⟩,(R u49 Z2692 49),Z5095⟩,⟨⟨(R Z747 u11 11),(R Z6973 u85 85),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1981,Z7747,Z1981,Z1981⟩,(R Z3046 u115 115),Z5637⟩,⟨⟨(R Z1195 u85 85),(R (R Z7140 u54 54) u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2183,Z3395,(R (R Z5934 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6719 u68 68) u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1557 96),Z7457,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2430 112),Z3827⟩,⟨⟨(R Z506 u73 73),(R Z6840 u68 68),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1831,(R (R Z7592 u54 54) u118 118),Z1831,Z1831⟩,(R Z2813 u51 51),Z5375⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7015,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2022,Z7781,Z2022,Z2022⟩,(R Z3130 u57 57),Z5746⟩,⟨⟨(R u96 Z1238 96),Z7171,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u75 Z2233 75),Z3456,(R (R (R Z6012 u54 54) u68 68) u118 118)⟩⟩,⟨⟨⟨Z291,(R Z6742 u68 68),Z291,Z291⟩,⟨(R u32 Z1627 32),Z7486,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2481 112),Z3869⟩,⟨⟨(R Z617 u68 68),(R Z6862 u68 68),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7652 u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2892 u118 118),Z5478⟩,⟨⟨Z1004,(R (R Z7077 u54 54) u118 118),Z1004,Z1004⟩,⟨(R u112 Z2071 112),Z7815,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3222,Z5787⟩,⟨⟨(R u89 Z1336 89),(R Z7229 u85 85),(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R u112 Z2287 112),Z3572,Z6204⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6784 u68 68),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1658 96),(R (R (R (R Z7507 u54 54) u82 82) u85 85) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2628,Z4784⟩,⟨⟨Z678,(R Z6887 u82 82),Z678,Z678⟩,⟨Z1931,(R Z7671 u85 85),Z1931,Z1931⟩,Z2987,Z5564⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7108 u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2141,(R u112 (R u96 Z3306 96) 112),Z5846⟩,⟨⟨(R u89 Z1401 89),Z7276,(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2335,Z3663,(R Z6402 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z6620,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u89 Z1498 89),(R Z7430 u85 85),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2385 112),Z3764⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z6817 u68 68),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1763,(R Z7544 u82 82),Z1763,Z1763⟩,(R u49 Z2699 49),Z5164⟩,⟨⟨(R u75 Z763 75),(R (R Z6996 u54 54) u118 118),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1993,(R (R Z7760 u54 54) u118 118),Z1993,Z1993⟩,(R Z3051 u115 115),Z5679⟩,⟨⟨(R Z1200 u85 85),Z7144,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2189,Z3420,(R Z5960 u68 68)⟩⟩,⟨⟨⟨Z262,(R Z6724 u68 68),Z262,Z262⟩,⟨(R u32 Z1575 32),(R (R Z7463 u54 54) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2434 112),Z3831⟩,⟨⟨(R u75 Z544 75),(R Z6846 u68 68),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1844,(R (R Z7618 u54 54) u118 118),Z1844,Z1844⟩,(R Z2834 u115 115),Z5389⟩,⟨⟨(R u3 Z942 3),Z7021,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z2027,Z7792,Z2027,Z2027⟩,Z3151,Z5751⟩,⟨⟨(R u96 Z1247 96),Z7195,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2247 48),Z3491,Z6076⟩⟩,⟨⟨⟨Z297,(R Z6747 u68 68),Z297,Z297⟩,⟨(R u32 Z1642 32),(R Z7491 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3873⟩,⟨⟨Z628,(R Z6867 u68 68),Z628,Z628⟩,⟨Z1901,(R Z7657 u85 85),Z1901,Z1901⟩,(R u113 Z2933 113),Z5505⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z7081,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2083,(R (R Z7824 u54 54) u118 118),Z2083,Z2083⟩,Z3248,Z5812⟩,⟨⟨(R u89 Z1343 89),Z7249,(R u89 Z1343 89),(R u89 Z1343 89)⟩,Z2309,Z3616,Z6224⟩⟩,⟨⟨⟨Z354,(R Z6791 u68 68),Z354,Z354⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7523 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2648,Z4848⟩,⟨⟨Z702,(R Z6932 u82 82),Z702,Z702⟩,⟨(R Z1950 u54 54),(R (R (R Z7681 u54 54) u85 85) u118 118),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z2994,Z5576⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z7113 u54 54) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2156,Z3322,Z5852⟩,⟨⟨(R u32 Z1420 32),Z7291,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2341,Z3672,(R (R Z6430 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6676 u54 54) u118 118),Z158,Z158⟩,⟨(R Z1516 u85 85),Z7445,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2402 48),Z3771⟩,⟨⟨Z497,(R (R Z6822 u68 68) u85 85),Z497,Z497⟩,⟨(R Z1812 u115 115),(R Z7550 u82 82),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u113 Z2724 113),Z5257⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7002,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2010,Z7769,Z2010,Z2010⟩,Z3101,Z5706⟩,⟨⟨(R u32 Z1215 32),(R (R Z7153 u54 54) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2214 u11 11),Z3437,(R (R Z5976 u68 68) u82 82)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6728 u68 68),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1600 96),Z7471,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2471 48),Z3855⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6853 u68 68),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1850,(R (R Z7626 u54 54) u118 118),Z1850,Z1850⟩,(R Z2839 u115 115),Z5413⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7038,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2044 48),(R (R Z7798 u54 54) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3155,Z5767⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7201,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u48 Z2261 48),Z3517,Z6104⟩⟩,⟨⟨⟨Z308,(R Z6755 u68 68),Z308,Z308⟩,⟨(R u96 Z1647 96),(R (R (R Z7496 u54 54) u82 82) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2515 113),Z3881⟩,⟨⟨Z653,(R (R (R Z6875 u54 54) u68 68) u118 118),Z653,Z653⟩,⟨Z1912,(R (R (R Z7662 u54 54) u85 85) u118 118),Z1912,Z1912⟩,(R u113 (R u89 Z2939 89) 113),Z5529⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7086 u82 82),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7829,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3260,Z5820⟩,⟨⟨Z1378,Z7263,Z1378,Z1378⟩,Z2314,Z3632,Z6320⟩⟩,⟨⟨⟨Z360,(R (R Z6796 u68 68) u82 82),Z360,Z360⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7530 u82 82),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2670,Z4888⟩,⟨⟨Z716,(R (R Z6941 u54 54) u118 118),Z716,Z716⟩,⟨Z1957,Z7733,Z1957,Z1957⟩,Z3006,Z5582⟩,⟨⟨Z1161,(R Z7117 u85 85),Z1161,Z1161⟩,Z2167,Z3333,Z5865⟩,⟨⟨(R u32 Z1432 32),(R Z7403 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2345,Z3701,Z6435⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18947 ok18947)
