import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211639) (lf 16778559610) (lf 57349)) (node (lf 100617059360903) (lf 6346391615862070296604) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300559) (lf 7600869301964008489006) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818464107209818288) (lf 141300801503306) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15944059559947) (lf 954873085252239432) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288702993) (lf 7822338307344378200092) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269854716052) (lf 927851486615552072) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140204713140411) (lf 1157555959674814538) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1812127763) (lf 7379481334988652527632) (lf 1812127763) (lf 1812127763)) (node (lf 137451705696443) (lf 8043744273325080887326) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967399051466) (lf 9371909873022863589454) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3416479) (lf 129751767531532) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957988797898440714) (lf 9297915701458217795608) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9445588753034933305504) (lf 9371873823335123632168) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 10805690382) (lf 2105565) (lf 2105565)) (node (lf 3195187) (lf 1062964970713137172) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 1126035157779693686) (lf 4764803079)) (node (lf 828759099802173604) (lf 6862945485923151052828) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465229) (lf 9371846805035894243374) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 141303083221030) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112161730035853) (lf 6641512492847125954576) (lf 112161730035853) (lf 112161730035853)) (node (lf 168229171781650) (lf 7527028273677414498334) (lf 168229171781650) (lf 168229171781650)) (node (lf 135804116164807) (lf 1080981570527821910) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227422780) (lf 141303620681838) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 99516071190675) (lf 7600959357463881646096) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058221) (lf 819750800967712808) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 9298276037806919712880) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 135249326424076) (lf 3490065) (lf 3490065))) (node (node (lf 990879889489035404) (lf 7527055291976643887128) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7896134315035445444742) (lf 7822203208151649861676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 17248190484) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 11140382742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271621) (lf 918841536031588368) (lf 16509747250) (lf 13745036271621)) (node (lf 15906250925) (lf 6862972507520915324956) (lf 15906250925) (lf 15906250925)) (node (lf 16174948553) (lf 837769598329110580) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672183) (lf 13288874054) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198713999) (lf 8043483056850111528976) (lf 113811198713999) (lf 113811198713999)) (node (lf 104465954168998) (lf 837769596852715550) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973286937) (lf 9150485882748046737466) (lf 5973286937) (lf 5973286937)) (node (lf 69827243729007) (lf 9127018504) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 47830836387863) (lf 7600761203478323494936) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 837769597523804200) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 891801246032773128) (lf 8523604047) (lf 8523604047)) (node (lf 3244315) (lf 134151425605646) (lf 3244315) (lf 3244315))) (node (node (lf 104464343359630) (lf 900819991233363992) (lf 104464343359630) (lf 104464343359630)) (node (lf 1486230763086635018) (lf 981884785868357676) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 138554573168844) (lf 141304022384662) (lf 138554573168844) (lf 138554573168844)) (node (lf 3457359) (lf 16375906330) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92919001391241) (lf 981891931754414110) (lf 137453047332946) (lf 92919001391241)) (node (lf 12819226791) (lf 981884784794615836) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 7600977391653600460852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554777) (lf 17248993398) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82209907356971112272592904) (lf 7600815242275805528080) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622839) (lf 9297996769550045495326) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 8855365006862502707272) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056889) (lf 1062958372837965832) (lf 1056889) (lf 1056889))) (node (node (lf 972878685320454280) (lf 8855148807692109463576) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 96718788214909369626001440) (lf 7822320299542938452008) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778273) (lf 10805673996) (lf 778273) (lf 778273)) (node (lf 3162407) (lf 81367216111636) (lf 3162407) (lf 3162407))) (node (node (lf 98967590600869) (lf 9371846792941266337816) (lf 98967590600869) (lf 98967590600869)) (node (lf 121509793849485) (lf 9371846803936382615596) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 130852689133594) (lf 140203907735727) (lf 140203907735727)) (node (lf 3490139) (lf 129756465610778) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1161938600137375748) (lf 3342711) (lf 129755929411658) (lf 1161938600137375748)) (node (lf 1035927981128999046) (lf 6862900449926877265948) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131406606491851) (lf 1116992774823936046) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846332147) (lf 17248977060) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 954875284275494988) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 8043744272225569259548) (lf 11879702697) (lf 11879702697)) (node (lf 65426915254295) (lf 1080973873946427464) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204578857179) (lf 1157562556744679498) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 5570256915) (lf 7527082309176361648144) (lf 5570256915) (lf 5570256915)) (node (lf 4094124061) (lf 9298140884738121613342) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 9371927887421373104206) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 11007000588) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 819749700382326808) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 8043744278822639026216) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 1157540562485264398) (lf 1777825) (lf 1777825)) (node (lf 3326259) (lf 91262015455254) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 115459861659686) (lf 2617434119)) (node (lf 828759099802157192) (lf 7895963154052764991516) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436448841) (lf 8043708253324154880046) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513849524) (lf 1125991177113255974) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 25840603766799) (lf 7822104113566684741648) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 7379472335485979164702) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 1080983769551077466) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067245757) (lf 1157562559697469558) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117110136283283) (lf 8043744265628499492880) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 7822203205952626606120) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 88520619204628) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 1108015260101427212) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 8043564126041450856472) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 7379508371979579588652) (lf 1646665) (lf 1646665)) (node (lf 925769) (lf 1157562553120800788) (lf 925769) (lf 925769)) (node (lf 3293511) (lf 13556596758) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852274697) (lf 878297595049787416) (lf 130855172161606) (lf 40133852274697)) (node (lf 12684992653) (lf 7379508363183486566428) (lf 12684992653) (lf 12684992653)) (node (lf 1728595) (lf 1144014372990861364) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 13557047370) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 927828394321764486) (lf 6862900443329807499280) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1107989974287311014) (lf 963870386419318814) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885015) (lf 9298086856935755857978) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 1071946880395362312) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10256777031044682629126) (lf 6198817661073102192664) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819226783) (lf 954863187835650088) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 1107974028146950152) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 111060204470286) (lf 3375389) (lf 3375389))) (node (node (lf 999903581619609742) (lf 963870386016665624) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 981897982156300482) (lf 7600896322462261133356) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1957999) (lf 91270269943834) (lf 1957999) (lf 1957999)) (node (lf 3227987) (lf 409626) (lf 3227987) (lf 3227987)))) (node (node (node (lf 756688309946753158) (lf 954870334661230632) (lf 16779149434) (lf 756688309946753158)) (node (lf 16040583343) (lf 7527109337371195686940) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 7822347327737772490804) (lf 1744981) (lf 1744981)) (node (lf 1153058410315055288) (lf 945864784204152902) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 79724190736521) (lf 6420241635954756255760) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 7822320294045380313118) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 8855401035659521736776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105593) (lf 78074720927756) (lf 2105593) (lf 2105593))) (node (node (lf 32437673631771) (lf 6346436649659320827928) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 9150485872852442087464) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 909815644810723340) (lf 729169) (lf 729169)) (node (lf 3309863) (lf 90169885999124) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 7896134288639582126104) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 9371864818334892130348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407143362735) (lf 141304022384666) (lf 131407143362735) (lf 131407143362735)) (node (lf 3408225) (lf 11141414950) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 13020315782) (lf 3506553) (lf 1071972171041849426) (lf 13020315782)) (node (lf 10920724719606218145800) (lf 7822131141761518780444) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405532684431) (lf 9371783754641110941742) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 141298384650278) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000833945388945089052676) (lf 1144034165206794330) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 9150566931048665137180) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 1144026467752984652) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663513274) (lf 1157560358258262098) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1220629) (lf 900819990696493072) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 6641602578033813061672) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 9298122900026426048596) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 1125990076192342028) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569883) (lf 7600833261072361553944) (lf 51131384569883) (lf 51131384569883)) (node (lf 1468220762355195910) (lf 9371909852132142661672) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1990887) (lf 1157560353694859278) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 130849265893398) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 135251071254566) (lf 11208302727)) (node (lf 1523884) (lf 6862963500321660567580) (lf 1523884) (lf 1523884)) (node (lf 7583965201) (lf 9371873826633658515502) (lf 7583965201) (lf 7583965201)) (node (lf 205617131094135) (lf 141300532297778) (lf 205617131094135) (lf 205617131094135))) (node (node (lf 43433863667727) (lf 9150269686876188377104) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 7379481342685233922078) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401685) (lf 1117024661198012528) (lf 5973401685) (lf 5973401685)) (node (lf 139104664527037) (lf 738668413341253640) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117110136348821) (lf 5829873772398985314328) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341791) (lf 9371729708147047514152) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 1157503178686709768) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 891790796242731022) (lf 3326231) (lf 3326231))) (node (node (lf 34636696870927) (lf 819754098428903448) (lf 34636696870927) (lf 34636696870927)) (node (lf 118761216090310) (lf 7896017206044386557996) (lf 118761216090310) (lf 118761216090310)) (node (lf 8121098313) (lf 1318934) (lf 8121098313) (lf 8121098313)) (node (lf 3244363) (lf 1998870) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760605864921497911300) (lf 878294296783290396) (lf 115462277578826) (lf 79791760605864921497911300)) (node (lf 8707709976289488437388) (lf 7896017197248293535772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1522266157846519826) (lf 7822257255745224917044) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 135805189939383) (lf 1933345) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1187857) (lf 8043492064049366286352) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 1144014371514466334) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 8855419042361449857082) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824415) (lf 108860778528776) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 48932092846101) (lf 819742003800817688) (lf 48932092846101) (lf 48932092846101)) (node (lf 516153) (lf 1116992774421282856) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 666609719321985036) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 16375726094) (lf 3490077) (lf 3490077))) (node (node (lf 270361) (lf 1144014371111813144) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 8855274919476792344620) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 1056794) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375445) (lf 13288128538) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900812294652559497) (lf 900827139535339566) (lf 16779214970) (lf 900812294652559497)) (node (lf 131403384938639) (lf 8855274910680699322396) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531274456747122708) (lf 900822192269885498) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 69827377979451) (lf 1157555959406379078) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850316) (lf 7527046280379342618640) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 9298059819944828796958) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139083) (lf 9298239987019668127816) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 6124985642184786214924) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 7379454317788934766616) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548449) (lf 7822338313941447966760) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 141303619878924) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391789) (lf 1125990076729212948) (lf 3391789) (lf 3391789))) (node (node (lf 161630893957126) (lf 9371873814539030609944) (lf 161630893957126) (lf 161630893957126)) (node (lf 43435743043599) (lf 9371900847131911159852) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080995317645164718) (lf 17248321586) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3514795) (lf 135250937036850) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1105927) (lf 3244411) (lf 134156391841902) (lf 1105927)) (node (lf 101716168335497) (lf 9150296715071022415900) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297806) (lf 7896107279136445759534) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576181) (lf 1157536166049300518) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552966797) (lf 5829855753602429288464) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 9372062967922403770396) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 1117005969500340302) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 141303754883190) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 8043618164838932889616) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 7822194198753371848744) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 9372026971011221946454) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 115458116829196) (lf 3293455) (lf 3293455))) (node (node (lf 85837127663781805736230924) (lf 6641611576436974796824) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113812943986823) (lf 6641611587432091074604) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577847527) (lf 747686058761961492) (lf 16577847527) (lf 16577847527)) (node (lf 3440961) (lf 115459727441942) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 14093533234) (lf 13356032135)) (node (lf 1351112876781576204) (lf 7895981168451274506268) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027448465) (lf 9150548926545760272430) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538391) (lf 141303216980018) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 81605370723245044522893318) (lf 6641530507245635469328) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1098981675520925860) (lf 8855220868584682405918) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973385289) (lf 1144050657008795768) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 81372987424776) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 954862087519248530) (lf 819740904289173528) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341855) (lf 7822230227550390878248) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 747686057956655112) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 909817294212382734) (lf 3473689) (lf 3473689))) (node (node (lf 52228882882575) (lf 7822230218754297856024) (lf 52228882882575) (lf 52228882882575)) (node (lf 972891882211819656) (lf 9371756731943835041836) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104396091597) (lf 141303216979990) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391821) (lf 1343514) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110510650499207) (lf 981891931620196380) (lf 135253487173706) (lf 110510650499207)) (node (lf 91277957943850287122137102) (lf 900819991501799452) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361377491) (lf 7600959377255090946100) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372063017957162926262) (lf 1998881) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 26939175854089) (lf 6641584550441164013584) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 7896044219945569435678) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9150666026733141884986) (lf 1794139) (lf 1794139)) (node (lf 9445881518900173848766) (lf 130851011411976) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101715094446217) (lf 7600770210677578252312) (lf 101715094446217) (lf 101715094446217)) (node (lf 466977) (lf 8855274917277769089064) (lf 466977) (lf 466977)) (node (lf 17114587295) (lf 90170759151628) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 81365605466132) (lf 3440927) (lf 3440927))) (node (node (lf 1319065) (lf 7527172385566955733016) (lf 1319065) (lf 1319065)) (node (lf 1495245659191222284) (lf 7896107278036934131756) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 140203907735783) (lf 111059332055066) (lf 140203907735783) (lf 140203907735783)) (node (lf 3539285) (lf 15972810778) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1812062219) (lf 981891933230809140) (lf 137455329968250) (lf 1812062219)) (node (lf 3288719401) (lf 7527172387765978988572) (lf 3288719401) (lf 3288719401)) (node (lf 134704470319253) (lf 981886985562701882) (lf 134704470319253) (lf 134704470319253)) (node (lf 1702428837122097210) (lf 1126008769299300422) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1543675923) (lf 8855211853688846254096) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 8855364983772758523934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 8043744299713359953998) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 90169348898828) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 7895963151853741735960) (lf 50031738707987) (lf 50031738707987)) (node (lf 2105529) (lf 7822347321140702724136) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 90169483206670) (lf 2105567) (lf 2105567)) (node (lf 3359023) (lf 115458653700116) (lf 3359023) (lf 3359023))) (node (node (lf 127005338443943) (lf 9371909843336049639448) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929465358) (lf 9150666019036560490540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 2105508) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3285391) (lf 1933476) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 909835987386449990) (lf 90117)) (node (lf 127005875364007) (lf 6420178592157042720796) (lf 127005875364007) (lf 127005875364007)) (node (lf 122609439695047) (lf 7822230230848925761582) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731607728) (lf 115459727441953) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 42332338626571) (lf 963880284506996808) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288670225) (lf 8043699236229295472668) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 954873084379824200) (lf 1761367) (lf 1761367)) (node (lf 139105067229403) (lf 134153975185441) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 3422740499) (lf 7895990169053459496976) (lf 3422740499) (lf 3422740499)) (node (lf 1548349) (lf 9298122870339612098590) (lf 1548349) (lf 1548349)) (node (lf 1126020867820241098) (lf 8855419053356566134862) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3449251) (lf 1107962482066145292) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 9371702677753190219800) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1630403) (lf 7896161319033439420456) (lf 1630403) (lf 1630403)) (node (lf 1810593) (lf 17248141326) (lf 1810593) (lf 1810593)) (node (lf 3227955) (lf 1071986463619268628) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 11140481062) (lf 1543626759)) (node (lf 792726454291169416) (lf 7379454319987958022172) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465225) (lf 7822338317239982850094) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863572) (lf 1157555957258895398) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 918828892453732493) (lf 7379382255796850196496) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 8043537107742221467678) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1117010367546851414) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711438235534327868) (lf 1157560360137310318) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 117108257235091) (lf 7822320286348798918672) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058205) (lf 7379481348182792060968) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 9372063014101892137072) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 137448349712396) (lf 3522833) (lf 3522833))) (node (node (lf 990895282853224596) (lf 7600842268271616311320) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8486430125394151096454) (lf 9371729710346070769708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 909815645347594260) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 409622) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541129293829) (lf 954870333050617872) (lf 16778215474) (lf 22541129293829)) (node (lf 12684992677) (lf 7822203199355556839452) (lf 12684992677) (lf 12684992677)) (node (lf 14027399313) (lf 900819993112412212) (lf 14027399313) (lf 14027399313)) (node (lf 136905775308983) (lf 13288611910) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113811198697607) (lf 6198817656675055681552) (lf 113811198697607) (lf 113811198697607)) (node (lf 1107989974287311014) (lf 900819991636017182) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901657) (lf 8043699252721969889338) (lf 8120901657) (lf 8120901657)) (node (lf 69826975227999) (lf 11006967816) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 47830836371475) (lf 7895909108658213191704) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819292335) (lf 900819992307105832) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 909815644542287880) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 1125990076326559758) (lf 3277083) (lf 3277083))) (node (node (lf 122056529404046) (lf 918834389742878744) (lf 122056529404046) (lf 122056529404046)) (node (lf 1486237360156401674) (lf 1144014372453990444) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 138554573168812) (lf 11006124058) (lf 138554573168812) (lf 138554573168812)) (node (lf 3490127) (lf 135250937036826) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110511187435657) (lf 878300894658461736) (lf 15973843054) (lf 110511187435657)) (node (lf 11745419407) (lf 1116992773615976476) (lf 11745419407) (lf 11745419407)) (node (lf 8929188018558074372242) (lf 7822338320538517733428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410315284696) (lf 16778535034) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 82209907429036952849072140) (lf 7822176171160722800656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9371783745845017919518) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 9150512912042392404040) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056881) (lf 1062964969907830792) (lf 1056881) (lf 1056881))) (node (node (lf 7969822190145161560200) (lf 9150296712871999160344) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564861) (lf 7896107275837910876200) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 9396297740) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 9932324884) (lf 3211559) (lf 3211559))) (node (node (lf 11544101029) (lf 7822338305145354944536) (lf 11544101029) (lf 11544101029)) (node (lf 130305886871693) (lf 7600977387255553949740) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507191861423) (lf 141303216979994) (lf 132507191861423) (lf 132507191861423)) (node (lf 3539291) (lf 1108000964973576218) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1071967772995338314) (lf 1204359)) (node (lf 1035927981531652230) (lf 7379409283991684235292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 122609439694991) (lf 7822257252446690033710) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662547) (lf 137449960325153) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 981896882039767116) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 9298122869240100470812) (lf 11879702673) (lf 11879702673)) (node (lf 52232641470487) (lf 1117002670965456968) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204578857147) (lf 141303083581522) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 5570453523) (lf 7822230214356251344912) (lf 5570453523) (lf 5570453523)) (node (lf 8389107771) (lf 9371927861033094037534) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 9150666037728258162766) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 909817294078165004) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069845) (lf 6862963498122637312024) (lf 51129237069845) (lf 51129237069845)) (node (lf 47834058006599) (lf 8855401018067335692328) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 141303083024398) (lf 2105553) (lf 2105553)) (node (lf 3391797) (lf 3355656214) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 15839051814) (lf 4764917767)) (node (lf 12550791341) (lf 9371702679952213475356) (lf 12550791341) (lf 12550791341)) (node (lf 5436448785) (lf 8855364992568851546158) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982617780) (lf 1157562554328760358) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 43432789811215) (lf 7895891089861657165840) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025317) (lf 7527046288075924013086) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101254) (lf 1117012566570106970) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067180253) (lf 5460866824533992112136) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99516339658901) (lf 9298122862643030704144) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091037) (lf 7895990182247599030312) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 17248976929) (lf 16980353229) (lf 16980353229)) (node (lf 3227927) (lf 81373390077966) (lf 3227927) (lf 3227927))) (node (node (lf 17044242358287) (lf 9150368770466037219352) (lf 17044242358287) (lf 17044242358287)) (node (lf 4899528713) (lf 7527082324569524437036) (lf 4899528713) (lf 4899528713)) (node (lf 925737) (lf 17247191062) (lf 925737) (lf 925737)) (node (lf 3342663) (lf 14093533206) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926016521) (lf 900827138058944536) (lf 16376184902) (lf 40134926016521)) (node (lf 15906349229) (lf 7527082315773431414812) (lf 15906349229) (lf 15906349229)) (node (lf 50033618231379) (lf 7379535397975390371892) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310323415) (lf 14094180434) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 927837190414786694) (lf 7379409277394614468624) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135252682399910) (lf 981884784928833566) (lf 135252682399910) (lf 135252682399910)) (node (lf 14564384921) (lf 9371873833230728282170) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 1125990075923906568) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1253401) (lf 6346391613663047041048) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 963870387090407464) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 725157614727577612) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 115458251046926) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 981884784526180376) (lf 1318945) (lf 1318945)) (node (lf 113263389532354) (lf 7822257251347178405932) (lf 113263389532354) (lf 113263389532354)) (node (lf 69826572574799) (lf 141298384551962) (lf 69826572574799) (lf 69826572574799)) (node (lf 3277139) (lf 111055640870938) (lf 3277139) (lf 3277139)))) (node (node (node (lf 900803498022609030) (lf 1144021519011135528) (lf 16376512622) (lf 900803498022609030)) (node (lf 16040452239) (lf 7600896313666168111132) (lf 16040452239) (lf 16040452239)) (node (lf 12544200349672429731860) (lf 9371900851529957670964) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1153058410180837560) (lf 1157540566243360838) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 97316511015049) (lf 6641602564839673528336) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622825) (lf 7896107270340352737310) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 9298122893429356281928) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105585) (lf 7453124193896525578252) (lf 2105585) (lf 2105585))) (node (node (lf 50029859676187) (lf 6420223625954293252120) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 9298059825442386935848) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 945844441829752844) (lf 1056857) (lf 1056857)) (node (lf 3326247) (lf 11007066132) (lf 3326247) (lf 3326247))) (node (node (lf 1324083581899038726) (lf 8043708241229526974488) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1062970472298815628) (lf 7822347323339725979692) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203773255855) (lf 91270471270433) (lf 140203773255855) (lf 140203773255855)) (node (lf 3440993) (lf 945847192219435046) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 872488965) (lf 3539321) (lf 134154512793682) (lf 872488965)) (node (lf 97318121824421) (lf 7895918118056491204636) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297862) (lf 7527172397661583638574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028083) (lf 11141390374) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95118293082253) (lf 1144046259834699888) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 9298140883638609985564) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907479) (lf 963883582169464910) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144052860663316666) (lf 1157562557281550418) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 29139004497941) (lf 963870385479794704) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 7379472340983537303592) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 9371909876321398472788) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 91268860657676) (lf 3293453) (lf 3293453))) (node (node (lf 85835946946058649289785356) (lf 7822194189957278826520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1468220762757849094) (lf 9298239969427482083368) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1892547) (lf 1157562552718147598) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 91270471270422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 137450094542886) (lf 13355786375)) (node (lf 1523886) (lf 7379472334386467536924) (lf 1523886) (lf 1523886)) (node (lf 14027448525) (lf 7896161322331974303790) (lf 14027448525) (lf 14027448525)) (node (lf 205616728432726) (lf 141300800766002) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 81604190059559036492267526) (lf 9297843639466133225488) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702859460757) (lf 7600842271570151194654) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401673) (lf 1135039059707527280) (lf 5973401673) (lf 5973401673)) (node (lf 139104664395965) (lf 78074452492296) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 810733705035423890) (lf 6198808653873847435288) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8523341883) (lf 7379508369780556333096) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 88519813021704) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 78068681228302) (lf 3375385) (lf 3375385))) (node (node (lf 52228882915343) (lf 7379508360984463310872) (lf 52228882915343) (lf 52228882915343)) (node (lf 972891882211819656) (lf 8043591158634331406380) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098281) (lf 108862456250390) (lf 8121098281) (lf 8121098281)) (node (lf 3260747) (lf 16509747222) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79791760605869319544422404) (lf 878300893853155356) (lf 15839346762) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 8043591149838238384156) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 7896044232040197341236) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363734) (lf 1933473) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9346855575561) (lf 8855148803294062952464) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639541) (lf 7527109338470707314718) (lf 8120639541) (lf 8120639541)) (node (lf 16711885001) (lf 9150566947541339553850) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099734106334) (lf 111059801817096) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84628054252200188107210772) (lf 6862900447727854010392) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 1144014372185554984) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 1157506477490077708) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 135249460641806) (lf 3522845) (lf 3522845))) (node (node (lf 270353) (lf 7600896311467144855576) (lf 270353) (lf 270353)) (node (lf 1495245659191222346) (lf 7527172396562072010796) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1648386740367253550) (lf 108862456250394) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3391829) (lf 13556596762) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1006739467) (lf 900827139937992756) (lf 134156257902662) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 9150422815860589019164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704738771155) (lf 918836590779400250) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727731871803) (lf 141303620354118) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252850312) (lf 7822194185559232315408) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638576115739) (lf 8043699237328807100446) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 9372026963314640552008) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 81373255860236) (lf 3252619) (lf 3252619))) (node (node (lf 50029859659795) (lf 7527028270378879615000) (lf 50029859659795) (lf 50029859659795)) (node (lf 2105533) (lf 7896125290236420390952) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 1157506477624295438) (lf 1827037) (lf 1827037)) (node (lf 3440941) (lf 91269397528596) (lf 3440941) (lf 3440941))) (node (node (lf 161631296610310) (lf 7896161310237346398232) (lf 161631296610310) (lf 161631296610310)) (node (lf 61028197556239) (lf 8043744281021662281772) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788145326) (lf 1343521) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3539297) (lf 13288898630) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1006706695) (lf 3277179) (lf 1108016361223667822) (lf 1006706695)) (node (lf 97318121808009) (lf 9297870667660967264284) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125265038) (lf 8043681231726390607918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028053) (lf 945847192018108454) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 94568470151309) (lf 6198790635077291409424) (lf 94568470151309) (lf 94568470151309)) (node (lf 1378133375302656018) (lf 9372080982320913285148) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 135804250415315) (lf 963886880704348244) (lf 135804250415315) (lf 135804250415315)) (node (lf 1711438235534573660) (lf 137454792163361) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 46732801187861) (lf 9297996761853464100880) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 7895981175048344272936) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 9372081014206750490710) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 15838838796) (lf 3408145) (lf 3408145))) (node (node (lf 103914386137229) (lf 819750799893970968) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023060679) (lf 7379481350381815316524) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1157516373631746068) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 130852890460182) (lf 3473729) (lf 3473729)))) (node (node (node (lf 891803995215036551) (lf 878288798419763216) (lf 1933362) (lf 891803995215036551)) (node (lf 1351112876781576204) (lf 8043555121041219354652) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027432137) (lf 9150666020136072118318) (lf 14027432137) (lf 14027432137)) (node (lf 136905775538359) (lf 141303753916466) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 113809185431687) (lf 6862891436130552741904) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098981675520925844) (lf 6862999530218191224862) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8120901717) (lf 1144052856032051324) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513899808129212) (lf 90169080463368) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 954862087519273109) (lf 6862891440528599253016) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819325111) (lf 7896017203845363302440) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 88519813251080) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 945846091231412238) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614550798358) (lf 7896017195049270280216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118761216090248) (lf 900819992575541292) (lf 118761216090248) (lf 118761216090248)) (node (lf 139104396091565) (lf 17248976918) (lf 139104396091565) (lf 139104396091565)) (node (lf 3457357) (lf 111061680865306) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92919001325703) (lf 878300893987373086) (lf 137452510462026) (lf 92919001325703)) (node (lf 11879702695) (lf 918834390011314204) (lf 11879702695) (lf 11879702695)) (node (lf 120410953375891) (lf 7822320306140008218676) (lf 120410953375891) (lf 120410953375891)) (node (lf 9372058511608756486326) (lf 1999009) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 44531361898505) (lf 819747500822167568) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639157) (lf 8043618172535514284062) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978075) (lf 9372026955618059157562) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105473) (lf 16375676936) (lf 2105473) (lf 2105473))) (node (node (lf 828750302635262088) (lf 7822131139562495524888) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1056825) (lf 9150422822457658785832) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 141298251169804) (lf 778333) (lf 778333)) (node (lf 3473695) (lf 90169885769748) (lf 3473695) (lf 3473695))) (node (node (lf 1319057) (lf 7600959361861928157208) (lf 1319057) (lf 1319057)) (node (lf 130306155323595) (lf 8043681230626878980140) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192058063) (lf 141300800765978) (lf 132507192058063) (lf 132507192058063)) (node (lf 3424599) (lf 1998874) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033287691) (lf 1144021519816441908) (lf 5033287691) (lf 5033287691)) (node (lf 3288719377) (lf 7822320292945868685340) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716114) (lf 1080966177365033018) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1702429936633724986) (lf 1157562556476244038) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1812111379) (lf 9150359758868735950864) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751533025091610) (lf 9371873817837565493278) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029675210) (lf 8855401038958056620110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 9395421196) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707979) (lf 8043537104443686584344) (lf 50031738707979) (lf 50031738707979)) (node (lf 1450145) (lf 7896134297435675148328) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 141298251186190) (lf 1826977) (lf 1826977)) (node (lf 3457327) (lf 15838904340) (lf 3457327) (lf 3457327))) (node (node (lf 100616656707719) (lf 9372026936926361485336) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 9372026947921477763116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107185) (lf 108862657576993) (lf 132507192107185) (lf 132507192107185)) (node (lf 3342703) (lf 15973253230) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3277175) (lf 1071965573972082758) (lf 155653)) (node (lf 819750800968704134) (lf 6641539521041959993372) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405532717255) (lf 9371756733043346669614) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011597390000) (lf 141303217422446) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 42333143932939) (lf 981894683016511560) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583703057) (lf 7896161312436369653788) (lf 7583703057) (lf 7583703057)) (node (lf 65426915254355) (lf 963880283634581576) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105067229371) (lf 1107996569813041226) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 5570224147) (lf 8855220860888101011472) (lf 5570224147) (lf 5570224147)) (node (lf 4094124085) (lf 8855419026968287068190) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967331868874) (lf 9150566958536455831630) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3482023) (lf 747687707492532236) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 6420241640352802766872) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 8043735271623384268840) (lf 1663171) (lf 1663171)) (node (lf 1777873) (lf 1157533965415399438) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 134156257493012) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 108862791794726) (lf 2617368583)) (node (lf 828755251310133384) (lf 7527028272577902870556) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7583965263) (lf 7822347324439237607470) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863540) (lf 141303620091942) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1171471) (lf 7526956208386795044880) (lf 1171471) (lf 1171471)) (node (lf 11363464596172608782356) (lf 6641602572536254922782) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 999917878962176198) (lf 1135024766056366166) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105067245805) (lf 1157562559160598638) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516339626131) (lf 9371846788543219826704) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091061) (lf 7527055300772736909352) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 9372081028500401651824) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 9076707888363561631756) (lf 3277077) (lf 3277077))) (node (node (lf 990895282853224588) (lf 7822203197156533583896) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8486466154191170060422) (lf 819754099771080748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720617126) (lf 141303619944468) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227975) (lf 130849266090006) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133315338245) (lf 878288798956634136) (lf 115462009143366) (lf 40133315338245)) (node (lf 11611185293) (lf 7895990175650529263644) (lf 11611185293) (lf 11611185293)) (node (lf 16174948497) (lf 918834391621926964) (lf 16174948497) (lf 16174948497)) (node (lf 140204310421719) (lf 17248600134) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 113811198828687) (lf 6346391609265000529936) (lf 113811198828687) (lf 113811198828687)) (node (lf 135252682408119) (lf 927841589400289310) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384981) (lf 7896134307331279798330) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747998) (lf 909817293809729544) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10256524826167014998022) (lf 8043483061248158040088) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819292319) (lf 918834390816620584) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 945844441561317384) (lf 8523603999) (lf 8523603999)) (node (lf 3293467) (lf 91268994875406) (lf 3293467) (lf 3293467))) (node (node (lf 122058542678175) (lf 927841588997636120) (lf 122058542678175) (lf 122058542678175)) (node (lf 1486237360290619402) (lf 7379535393577343860780) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 131957301805228) (lf 11007172634) (lf 131957301805228) (lf 131957301805228)) (node (lf 3539279) (lf 137449960325146) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110512261177481) (lf 107214598897704) (lf 1999084) (lf 110512261177481)) (node (lf 16040452263) (lf 1144014371380248604) (lf 16040452263) (lf 16040452263)) (node (lf 8929206032956583854226) (lf 7896125296833490157620) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153058410315284664) (lf 17249026170) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907429036952849072136) (lf 7895963147455695224848) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 7527172388865490616350) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 9371873840927309676616) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105599) (lf 639588114645499916) (lf 2105599) (lf 2105599))) (node (node (lf 17044376608787) (lf 9297870665461944008728) (lf 17044376608787) (lf 17044376608787)) (node (lf 1564857) (lf 8043681228427855724584) (lf 1564857) (lf 1564857)) (node (lf 1056861) (lf 17248124940) (lf 1056861) (lf 1056861)) (node (lf 3227943) (lf 945837291111399444) (lf 3227943) (lf 3227943))) (node (node (lf 12080971941) (lf 9371864807339775852568) (lf 12080971941) (lf 12080971941)) (node (lf 1062970472298815690) (lf 7822338316140471222316) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773452495) (lf 17248976922) (lf 140203773452495) (lf 140203773452495)) (node (lf 3318163) (lf 16376496154) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1107996570014367818) (lf 1597575)) (node (lf 1384489) (lf 7526983236581629083676) (lf 1384489) (lf 1384489)) (node (lf 131405532717199) (lf 8043618181331607306286) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846348531) (lf 137449960644730) (lf 16846348531) (lf 16846348531))) (node (node (lf 42334217707533) (lf 981897981551394894) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 9371909845535072895004) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 1144024268729729096) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578660539) (lf 1157555960211685458) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14161191059) (lf 7896017190651223769104) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 9372026940224896368670) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 9372026966613175435342) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 945846091097194508) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025421) (lf 7379472332187444281368) (lf 33537051025421) (lf 33537051025421)) (node (lf 1468220762757857351) (lf 9150548923247225389096) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 1157555955648282638) (lf 1712289) (lf 1712289)) (node (lf 3424565) (lf 213014) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 130853024677926) (lf 4765048839)) (node (lf 12483674284) (lf 6641602571436743295004) (lf 12483674284) (lf 12483674284)) (node (lf 7583965257) (lf 9150512897748741242926) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 1318962) (lf 2023543) (lf 2023543))) (node (node (lf 43433863553039) (lf 8043465042451602014224) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025301) (lf 8043555122140730982430) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951430) (lf 1135026965079621722) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067180221) (lf 76974940848136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 117108525703317) (lf 9372026932528314974224) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564735) (lf 8855220874082240544808) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 137449759055994) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 78068681195534) (lf 3277079) (lf 3277079))) (node (node (lf 34636696870935) (lf 9297942723055982067736) (lf 34636696870935) (lf 34636696870935)) (node (lf 12101460473106039095304) (lf 7600869300864496861228) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 991305) (lf 11007172630) (lf 991305) (lf 991305)) (node (lf 3424585) (lf 1933334) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40134926082057) (lf 954870333587488792) (lf 135253218738246) (lf 40134926082057)) (node (lf 15906218125) (lf 7600869292068403839004) (lf 15906218125) (lf 15906218125)) (node (lf 1522263958689046546) (lf 7527109350565335220276) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 140204310323383) (lf 14093918290) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 927837191354318991) (lf 7526983229984559317008) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1515577) (lf 1116992773750194206) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 8043735281518988918842) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889967) (lf 91268592222216) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 13745439023113) (lf 6420178589958019465240) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 981884785599922216) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 1157503178955145228) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 15838855182) (lf 3440925) (lf 3440925))) (node (node (lf 270367) (lf 1116992773347541016) (lf 270367) (lf 270367)) (node (lf 119860459299010) (lf 7896044227642150830124) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574767) (lf 17247387674) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293523) (lf 115454224252954) (lf 3293523) (lf 3293523)))) (node (node (node (lf 900812294115631238) (lf 878300894926897196) (lf 137454926381166) (lf 900812294115631238)) (node (lf 105015105872015) (lf 7822257242551085383708) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544200349672429731860) (lf 8043744285419708792884) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056315) (lf 129755660951622) (lf 2056315) (lf 2056315))) (node (node (lf 97316510998665) (lf 6862963493724590800912) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 8043681222930297585694) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 9371909869724328706120) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 666609712409772044) (lf 3195139) (lf 3195139))) (node (node (lf 32437539397643) (lf 6641584554839210524696) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548473) (lf 9371846801737359360040) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 1157540562351046668) (lf 729121) (lf 729121)) (node (lf 3424553) (lf 945846091634065428) (lf 3424553) (lf 3424553))) (node (node (lf 161631296618535) (lf 9150512885654113337368) (lf 161631296618535) (lf 161631296618535)) (node (lf 1695823) (lf 8043708252224643252268) (lf 1695823) (lf 1695823)) (node (lf 1144046262788341966) (lf 91270472278054) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3473761) (lf 1343538) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1108000968060878930) (lf 1409359877)) (node (lf 101716168335525) (lf 8043492070646436053020) (lf 101716168335525) (lf 101716168335525)) (node (lf 8191291231262545068174) (lf 7600959373956556062766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320629) (lf 17248337958) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112710479126669) (lf 1144052856904466556) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653521) (lf 9371927859933582409756) (lf 11879653521) (lf 11879653521)) (node (lf 65426780905495) (lf 981897980678979662) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135045111048782010) (lf 141303218012270) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 46731190542357) (lf 1116992772810670096) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107757) (lf 7527046293573482151976) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 9372026969911710318676) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 9395650572) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663781805736280084) (lf 7895981166252251250712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 9372026945722454507560) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 81372517711892) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 1343510) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 13288128562) (lf 11208351879)) (node (lf 1351112876781576204) (lf 7527046286976412385308) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027448521) (lf 9371900848231422787630) (lf 14027448521) (lf 14027448521)) (node (lf 205617131085910) (lf 15839010866) (lf 205617131085910) (lf 205617131085910))) (node (node (lf 81605370651179753903570950) (lf 9371630615761105649680) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 134702322458773) (lf 7895990176750040891422) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901719) (lf 1144046258962284656) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345131228) (lf 7305550239107557474312) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 954848893111279762) (lf 6346382606463792283672) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243487) (lf 7527082322370501181480) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 88519813054472) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 9529671694) (lf 3408153) (lf 3408153))) (node (node (lf 52231030431771) (lf 7527082313574408159256) (lf 52231030431771) (lf 52231030431771)) (node (lf 114362699792520) (lf 8855247897879028072492) (lf 114362699792520) (lf 114362699792520)) (node (lf 7583899689) (lf 141300532297750) (lf 7583899689) (lf 7583899689)) (node (lf 3293515) (lf 16778215446) (lf 3293515) (lf 3293515)))) (node (node (node (lf 84122371432583) (lf 878304192388087836) (lf 130855440597066) (lf 84122371432583)) (node (lf 61026049777679) (lf 9371756723147742019612) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211795902611) (lf 8043618184630142189620) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372063017957968363702) (lf 2105580) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26939175854093) (lf 9150296708473952649232) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825541145) (lf 7600896314765679738910) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 9298140900131284402234) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099733975230) (lf 115457848393736) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84628054252200188107210760) (lf 7379409281792660979736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516129) (lf 7379535391378320605224) (lf 516129) (lf 516129)) (node (lf 17114587343) (lf 88520081489932) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 137448483930126) (lf 3359007) (lf 3359007))) (node (node (lf 1319071) (lf 7822257240352062128152) (lf 1319071) (lf 1319071)) (node (lf 12249052440094493458444) (lf 7600959372857044434988) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648379043718479918) (lf 141300532297754) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3424597) (lf 14093533210) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1812045835) (lf 918841538447507508) (lf 134156392431726) (lf 1812045835)) (node (lf 1450033) (lf 9297996768450533867548) (lf 1450033) (lf 1450033)) (node (lf 134705007206611) (lf 954865387798429754) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827243499579) (lf 1107994370789785670) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252833928) (lf 7895981161854204739600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450011) (lf 7896134291938117009438) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356819) (lf 9372062992111659581512) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 1062930885315297292) (lf 3260675) (lf 3260675))) (node (node (lf 50029859659787) (lf 7600815246673852039192) (lf 50029859659787) (lf 50029859659787)) (node (lf 1515697) (lf 8043699242826365239336) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 88520215707662) (lf 1827033) (lf 1827033)) (node (lf 3457325) (lf 9932521492) (lf 3457325) (lf 3457325))) (node (node (lf 100617059377319) (lf 9371900836136794882072) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197523471) (lf 9298122878036193493036) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712428351662) (lf 1343649) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3211631) (lf 13557334090) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1543577607) (lf 3309947) (lf 1126030759733182574) (lf 1543577607)) (node (lf 101716168319113) (lf 9371657643955939688476) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 8855337970971087274030) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 1157540564095877158) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112160656195725) (lf 6346364587667236257808) (lf 112160656195725) (lf 112160656195725)) (node (lf 168228769128466) (lf 819747501761691678) (lf 168228769128466) (lf 168228769128466)) (node (lf 122609976631495) (lf 1144030865799495764) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711438235534573628) (lf 137454792482938) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 83417800140907063963435012) (lf 9371783738148436525072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685107357) (lf 9371720700947792756776) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 9298239996915272777818) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 130851279847436) (lf 3440913) (lf 3440913))) (node (node (lf 121506572181645) (lf 6862972505321892069400) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 7527055302971760164908) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 88520618557460) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 16375906326) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 878294295977984016) (lf 15972810802) (lf 1122313)) (node (lf 11879686309) (lf 9297933718055750565916) (lf 11879686309) (lf 11879686309)) (node (lf 16174948557) (lf 9372026949020989390894) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672231) (lf 141304022384690) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 96217938927759) (lf 7379400270195359711248) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 7379508364282998194206) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 8043681238323460374586) (lf 5973385241) (lf 5973385241)) (node (lf 9445872510601273245884) (lf 9126985736) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 17044108140563) (lf 7379400274593406222360) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819325103) (lf 8043591156435308150824) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 10805641224) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 129753379094542) (lf 3522841) (lf 3522841))) (node (node (lf 86441664369572614550798350) (lf 9371756720948718764056) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663051) (lf 918834391085056044) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 135250735710230) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490125) (lf 115459727441946) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110511187370119) (lf 878304192522305566) (lf 15839412306) (lf 110511187370119)) (node (lf 11879702671) (lf 954863187030343708) (lf 11879702671) (lf 11879702671)) (node (lf 133605092909203) (lf 7896107282434980642868) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 2105588) (lf 2039929) (lf 2039929))) (node (node (lf 26939175837705) (lf 7379454313390888255504) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639145) (lf 8855274911780210950174) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905995) (lf 7822338331533634011208) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056895) (lf 135249057988616) (lf 1056895) (lf 1056895))) (node (node (lf 972865490711117960) (lf 7895918115857467949080) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 401441) (lf 7527172394363048755240) (lf 401441) (lf 401441)) (node (lf 778329) (lf 747686058225090572) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 81367216078868) (lf 3490079) (lf 3490079))) (node (node (lf 99517413531813) (lf 7822320290746845429784) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082829) (lf 8855337969871575646252) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058031) (lf 141301337702426) (lf 132507192058031) (lf 132507192058031)) (node (lf 3359067) (lf 16509747226) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033385995) (lf 981891933633462330) (lf 5033385995) (lf 5033385995)) (node (lf 7583703087) (lf 7896107269240841109532) (lf 7583703087) (lf 7583703087)) (node (lf 990910679573217428) (lf 1116994974384062522) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140204713140467) (lf 1157540566511796298) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 3422724115) (lf 9371720687753653223440) (lf 3422724115) (lf 3422724115)) (node (lf 16845873339) (lf 7896161313535881281566) (lf 16845873339) (lf 16845873339)) (node (lf 999920078253867210) (lf 9150548944137946316878) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326211) (lf 90169348931596) (lf 3326211) (lf 3326211))) (node (node (lf 85231410240267290920763402) (lf 8855193843688383250456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2105521) (lf 8855364989270316662824) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 1157516373229092878) (lf 1810649) (lf 1810649)) (node (lf 3506479) (lf 16375775252) (lf 3506479) (lf 3506479))) (node (node (lf 127005875314855) (lf 9372062965723380514840) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300615) (lf 7379508373079091216430) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 141300533067846) (lf 132507191877809) (lf 132507191877809)) (node (lf 3457393) (lf 1999012) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3309943) (lf 945866983428735050) (lf 90119)) (node (lf 1035923583082487942) (lf 819742004069253148) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113813078204559) (lf 963870387493060654) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 16375906337) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559941) (lf 1144024269602144328) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879702701) (lf 8043735265026314502172) (lf 11879702701) (lf 11879702701)) (node (lf 48934106587159) (lf 981894682144096328) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067032763) (lf 1157560357721391178) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3422773267) (lf 7379508356586416799760) (lf 3422773267) (lf 3422773267)) (node (lf 4094124077) (lf 9150566932148176764958) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 9298140911126400680014) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 90169349128204) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 6641602569237720039448) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 9371900844932887904296) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 1157536164438687758) (lf 2105561) (lf 2105561)) (node (lf 3309875) (lf 1108015260638298132) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 111061815083046) (lf 4764852231)) (node (lf 828759099802173576) (lf 7822176177757792567324) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465169) (lf 7896134300734210031662) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004367540) (lf 1157560355305472038) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 43431850270727) (lf 7600743184681767469072) (lf 43431850270727) (lf 43431850270727)) (node (lf 1387141674337476628) (lf 6862963501421172195358) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1108007568621101266) (lf 1144031965311123542) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067245789) (lf 141303754948726) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 117108525670547) (lf 7896134284241535614992) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 7600842277067709333544) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 88520216551438) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 1071986463082397708) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615890572) (lf 7895990173451506008088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 6862999537914772619308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 991345) (lf 1125988427461771284) (lf 991345) (lf 991345)) (node (lf 3260743) (lf 13288128534) (lf 3260743) (lf 3260743)))) (node (node (node (lf 22541666230281) (lf 878294296514854936) (lf 15839313990) (lf 22541666230281)) (node (lf 15906218149) (lf 6862999529118679597084) (lf 15906218149) (lf 15906218149)) (node (lf 8855378520966094717072) (lf 954863188640956468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310421687) (lf 13556596769) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 783713206245908614) (lf 819742003263946768) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135252279746726) (lf 954863187164561438) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564384969) (lf 8043708259921224646714) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 945846090828759048) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10256777027746147745798) (lf 9371648634557661675544) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325175) (lf 927841590071377960) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 1071945231127920648) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 9529868302) (lf 3326235) (lf 3326235))) (node (node (lf 999903581619609742) (lf 954863186761908248) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 120410416455883) (lf 7527109346167288709164) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554371571884) (lf 17248321562) (lf 138554371571884) (lf 138554371571884)) (node (lf 3195219) (lf 11140382746) (lf 3195219) (lf 3195219)))) (node (node (node (lf 110512261243017) (lf 900827139132686376) (lf 16510713974) (lf 110512261243017)) (node (lf 12819226767) (lf 7379535384781250838556) (lf 12819226767) (lf 12819226767)) (node (lf 8929206034056095482002) (lf 9371864822732938641460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812229816) (lf 1157536168196784198) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849055752) (lf 9371702673355143708688) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 7600959365160463040542) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 9371900862525073948744) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105597) (lf 738668413609689100) (lf 2105597) (lf 2105597))) (node (node (lf 17044376608779) (lf 9371657641756916432920) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564849) (lf 8855337967672552390696) (lf 1564849) (lf 1564849)) (node (lf 761889) (lf 891801246301208588) (lf 761889) (lf 761889)) (node (lf 3260711) (lf 747687708029403156) (lf 3260711) (lf 3260711))) (node (node (lf 12081004709) (lf 7822347312344609701912) (lf 12081004709) (lf 12081004709)) (node (lf 990906280989769868) (lf 7896125292435443646508) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452463) (lf 141303753916442) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375457) (lf 137455329034266) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1126010968523882570) (lf 1597587)) (node (lf 2751782921) (lf 7600770212876601507868) (lf 2751782921) (lf 2751782921)) (node (lf 122609439662223) (lf 9297996778346138517550) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880275) (lf 141304022728826) (lf 16577880275) (lf 16577880275))) (node (node (lf 42334217805837) (lf 981902379597906006) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 8855419025868775440412) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 954875283403079756) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663513306) (lf 1108000967859552338) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 14094074003) (lf 9371756716550672252944) (lf 14094074003) (lf 14094074003)) (node (lf 4094074909) (lf 6420241649148895789096) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 9372062995410194464846) (lf 6241869853) (lf 6241869853)) (node (lf 3260681) (lf 134151425589260) (lf 3260681) (lf 3260681))) (node (node (lf 51129237069837) (lf 7527046284777389129752) (lf 51129237069837) (lf 51129237069837)) (node (lf 1468216364308684806) (lf 9298122875837170237480) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 9445732885817342951584) (lf 141303619895310) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506491) (lf 15837904918) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 16375922726) (lf 9597689991)) (node (lf 1425580) (lf 819749700650762268) (lf 1425580) (lf 1425580)) (node (lf 5436416017) (lf 9298086850338686091310) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 2105394) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43432789794823) (lf 8855121781696298680336) (lf 43432789794823) (lf 43432789794823)) (node (lf 103915996881045) (lf 6862972508620426952734) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1144034164334379098) (lf 1777753) (lf 1777753)) (node (lf 139104664527069) (lf 639585915353808904) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 117110136316053) (lf 9372080975723843518480) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341807) (lf 9150368779262130241576) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 725156514947497992) (lf 16980353181) (lf 16980353181)) (node (lf 3293463) (lf 9529638926) (lf 3293463) (lf 3293463))) (node (node (lf 52228882915351) (lf 9371729699350954491928) (lf 52228882915351) (lf 52228882915351)) (node (lf 119310502125705) (lf 7822230229749414133804) (lf 119310502125705) (lf 119310502125705)) (node (lf 598057) (lf 141298384551958) (lf 598057) (lf 598057)) (node (lf 3195211) (lf 15972810774) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79790579942186610048679940) (lf 878288799225069596) (lf 137452242026566) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 7822230220953321111580) (lf 130303739076749) (lf 130303739076749)) (node (lf 1522266157712302098) (lf 7600896326860307644468) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140204310192311) (lf 17248698450) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 927837191354310790) (lf 7895918111459421437968) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825639465) (lf 1135007172259708958) (lf 3825639465) (lf 3825639465)) (node (lf 16711885013) (lf 8043744288718243676218) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889951) (lf 9127215112) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 31337759301641) (lf 6641539518842936737816) (lf 31337759301641) (lf 31337759301641)) (node (lf 9371806279240076607646) (lf 1080963977402253352) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038159) (lf 725160913262510092) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 130851414065166) (lf 3473693) (lf 3473693))) (node (node (lf 270365) (lf 1135007171857055768) (lf 270365) (lf 270365)) (node (lf 119860593516738) (lf 8043618180232095678508) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129856700463) (lf 1318938) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342675) (lf 130849266090010) (lf 3342675) (lf 3342675)))) (node (node (node (lf 900812294652502150) (lf 900827139401121836) (lf 16510779510) (lf 900812294652502150)) (node (lf 131404458746023) (lf 8043618171436002656284) (lf 131404458746023) (lf 131404458746023)) (node (lf 1531274456545771540) (lf 9372026952319524274228) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 69827377979483) (lf 141303083483206) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6493974569610265067656) (lf 7379472327789397770256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 9150485867354883948574) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 9150666034429723279432) (lf 138003542139091) (lf 138003542139091)) (node (lf 3219847) (lf 738671712144621580) (lf 3219847) (lf 3219847))) (node (node (lf 50029725442059) (lf 819747501359038488) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548465) (lf 7600977385056530694184) (lf 1548465) (lf 1548465)) (node (lf 663585) (lf 1071945231396356108) (lf 663585) (lf 663585)) (node (lf 3375405) (lf 1071946881200668692) (lf 3375405) (lf 3375405))) (node (node (lf 1324083581899038726) (lf 9298086838244058185752) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 61028197556295) (lf 7896161321232462676012) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788341934) (lf 11006263329) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3490145) (lf 115459727441970) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 1126015366570393682) (lf 1409392645)) (node (lf 92919941079177) (lf 8855148809891132719132) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781587041621250719886) (lf 7822320302841473335342) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104664576213) (lf 1157533967026012198) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112711552868493) (lf 5756068777307456864272) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686377) (lf 9372026939125384740892) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215052822) (lf 1080977172481310798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052310303523002) (lf 17248977132) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 29138736029701) (lf 7896044212248988041232) (lf 29138736029701) (lf 29138736029701)) (node (lf 8389107741) (lf 7600833269868454576168) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 9150666042126304673878) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 111060070252556) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280076) (lf 9371720692151699734552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 9372062974519473537064) (lf 127007486189767) (lf 127007486189767)) (node (lf 16242229442) (lf 141297176494100) (lf 16242229442) (lf 16242229442)) (node (lf 3408193) (lf 111061680865302) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13556596786) (lf 13355835527)) (node (lf 164930771091501) (lf 7822194192156302082076) (lf 164930771091501) (lf 164930771091501)) (node (lf 16174948559) (lf 8855401021365870575662) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672243) (lf 17248911410) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 81605370723237347941498886) (lf 5829873768000938803216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 846777897163456660) (lf 8043564129339985739806) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5973401625) (lf 1135043457754038392) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131196) (lf 738671711876186120) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 954862087250813074) (lf 6420169582758764707864) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341871) (lf 7600869298665473605672) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 90169080553480) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 11007016974) (lf 3424537) (lf 3424537))) (node (node (lf 34636696838159) (lf 7600869289869380583448) (lf 34636696838159) (lf 34636696838159)) (node (lf 118760746303624) (lf 9150395803058917769260) (lf 118760746303624) (lf 118760746303624)) (node (lf 8120770601) (lf 115459526115350) (lf 8120770601) (lf 8120770601)) (node (lf 3342667) (lf 135255768875030) (lf 3342667) (lf 3342667)))) (node (node (node (lf 92918464454791) (lf 954870333855924252) (lf 16376217674) (lf 92918464454791)) (node (lf 11142328850567662002190) (lf 837769596718497820) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 120410819158163) (lf 7527172400960118521908) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957968232630) (lf 17248927854) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 44531361898509) (lf 6346436645261274316816) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639529) (lf 7822257243650597011486) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 9371927876426256826426) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099197104318) (lf 15838806024) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 84628054252200188107194376) (lf 7526983234382605828120) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499745) (lf 8043618178033072422952) (lf 499745) (lf 499745)) (node (lf 14966972575) (lf 141296639623180) (lf 14966972575) (lf 14966972575)) (node (lf 3408159) (lf 1062964970310483982) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 8043618169236979400728) (lf 1319069) (lf 1319069)) (node (lf 12249052440094493458444) (lf 7822320301741961707564) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648386740299874350) (lf 111061479538714) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3490133) (lf 1933338) (lf 3490133) (lf 3490133)))) (node (node (node (lf 5033271307) (lf 954870335466537012) (lf 1108016366055506030) (lf 5033271307)) (node (lf 3288719405) (lf 9371783744745506291740) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785941) (lf 963872587053187130) (lf 121510330785941) (lf 121510330785941)) (node (lf 1702429936701104218) (lf 1157560357452955718) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1204243) (lf 8043555114444149587984) (lf 1204243) (lf 1204243)) (node (lf 67623924949019) (lf 8043708244528061857822) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356811) (lf 8043735291414593568844) (lf 138003676356811) (lf 138003676356811)) (node (lf 3285391) (lf 9224038646573628030988) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 7822176175558769311768) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515681) (lf 9371864816135868874792) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 141296773840910) (lf 1827025) (lf 1827025)) (node (lf 3506477) (lf 945837291111596052) (lf 3506477) (lf 3506477))) (node (node (lf 96218610196615) (lf 9298122867041077215256) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465414) (lf 8855419034664868462636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 1343617) (lf 1974385) (lf 1974385)) (node (lf 3244399) (lf 14094205010) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 2617319431) (lf 3342715) (lf 137455329378426) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 6641584557038233780252) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712209) (lf 9150485876150976970798) (lf 1712209) (lf 1712209)) (node (lf 136905641074869) (lf 129753513467942) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112161729937549) (lf 6420151563962208682000) (lf 112161729937549) (lf 112161729937549)) (node (lf 1378133375302656018) (lf 7379454321087469649950) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 135804653068499) (lf 981902378725490774) (lf 135804653068499) (lf 135804653068499)) (node (lf 14020102025499227422780) (lf 141304023318650) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86321931657363) (lf 7527172381168909221904) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980091067) (lf 6641611585233067819048) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 9372026973210245202010) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 16375709708) (lf 3457297) (lf 3457297))) (node (node (lf 846764701413179532) (lf 7379481339386699038744) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8486466157489772093634) (lf 7600842279266732589100) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 10805739540) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 91262820859926) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271623) (lf 900827137522073616) (lf 1998898) (lf 13745036271623)) (node (lf 11879686285) (lf 6641611578635998052380) (lf 11879686285) (lf 11879686285)) (node (lf 14027432081) (lf 9372062977818008420398) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672215) (lf 13288128545) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113810124972175) (lf 7822122127965194256400) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 8043591150937750011934) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 8855337977568157040698) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 90169080496136) (lf 2089087) (lf 2089087))) (node (node (lf 17044108140551) (lf 7526974227183351070744) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819325087) (lf 9371756729744811786280) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 17248092168) (lf 6376054815) (lf 6376054815)) (node (lf 3195163) (lf 1071946880798015502) (lf 3195163) (lf 3195163))) (node (node (lf 86441664369572614550765582) (lf 837769596450062360) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 50033081294923) (lf 954863188104085548) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127393965) (lf 141303753916438) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359055) (lf 130852890460186) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110512261111943) (lf 900827138461597726) (lf 16376283218) (lf 110512261111943)) (node (lf 16040468655) (lf 963870386285101084) (lf 16040468655) (lf 16040468655)) (node (lf 8929206034056162730178) (lf 9371846808334429126708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259286072) (lf 16510099574) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 44531361882121) (lf 7527028265980833103888) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639129) (lf 9150422816960100646942) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195803) (lf 9371864833728054919240) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056893) (lf 137448081276936) (lf 1056893) (lf 1056893))) (node (node (lf 972878685320454292) (lf 8043492068447412797464) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1056817) (lf 7600959370658021179432) (lf 1056817) (lf 1056817)) (node (lf 778321) (lf 1157516373094875148) (lf 778321) (lf 778321)) (node (lf 3522847) (lf 9932292116) (lf 3522847) (lf 3522847))) (node (node (lf 98967590600869) (lf 7896107267041817853976) (lf 98967590600869) (lf 98967590600869)) (node (lf 130306960629963) (lf 9150485875051465343020) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203907735759) (lf 17248911386) (lf 140203907735759) (lf 140203907735759)) (node (lf 3391835) (lf 16778215450) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155085) (lf 918844288233209928) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 8043681221830785957916) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406036) (lf 1135009372893577274) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204713140443) (lf 141303083515978) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 5570207763) (lf 6641611572038928285712) (lf 5570207763) (lf 5570207763)) (node (lf 16845889723) (lf 8043735266125826129950) (lf 16845889723) (lf 16845889723)) (node (lf 1126021967399051474) (lf 9298122896727891165262) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3350935) (lf 9395453964) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 9150341748868272947224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2105505) (lf 9150512894450206359592) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 141296774037518) (lf 1810641) (lf 1810641)) (node (lf 3522863) (lf 137448886583316) (lf 3522863) (lf 3522863))) (node (node (lf 127004935774343) (lf 6198817663272125448220) (lf 127004935774343) (lf 127004935774343)) (node (lf 131405666967755) (lf 7527082325669036064814) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837136) (lf 111061681578058) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3482023) (lf 16510124150) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p27868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61409a84cd046a1dd4382874f0332146488589569c1f04cc0f38eee9ab70a3c6ac81331aa63bbc6a7824307013566147832103ba356c6ac83809b37061487c8d9b095e134426a84d709962aa45758ae915de0c4c28a86e1090f06643a5874d0e021c0c3f487d5090e11aa42fc1ab008a010402180a5002a004c01e885f224203440c2809d0136074c05289eb1c1e0da4884894912aa449c08784491ed607744a7830f221a256c28a81990e9a1c0c3ea846ea24f0d9c0c29128a213056c87c9127024213541878abc9c1f08fc1248245221138367068e0f070144b60ec90f90b0e0e02894d129225707741145129887604ec26683baa24f07640ad90f90242048c26a84d7157a2ba457782d30a2a44960cc82a70e9a448e407878c90bf06ac02280410086029401e885f22430d94887911b1292447e16e8950a22f18342cb511587320eca42fc18501a2026c1228249047e02944f5910906d2445c0c2809b048a08fc87c911f09aa217c54f8011043e07fc2cb5109845244226cdc1d9222a056a4f5c0a503aa07046cd817113d5447e0c2815b21f215d426884d5038604e454f809b03ba44743049000a23b077419082b8a2370ba416f8a9ca233168c2cb51178452252288ac1d921f2161c26884d502722a7c190828f0701444e0cc874d0ea21c0c38387d5105611c434f84bb12ca18744b1511183b2056a4f5c369014a070c1a485750a9a155c87c89a9015a27aa887c1d503814436266910b88760eea6cdc369014a070c19f83490aea155c87c89d3015a26726cccd991b360e025b5c52b0d7926064c090fb16d5442688481c1070225242c390f8a21307540ec8948a20f0aa4882c21503c9440609991010271253655890fb1299440e2d1820aa203134487c50ff8b3a165a87ec213070143ee0ec84d502c143e60ec8160a1ef075419f81c08e2b1c5440b87aea14b42943b150f59d4e1f2240ec7e5103943ce84187aea1e3166c2cb50ef870a3c5a876c0b921d71d94874c8030e2d122e1c283ce890f122c2438570a1cf16642cb50e58d9a166432d50e3821a00421cfc383073d43863dd90df8ffe1d3a365c6dd0a821b2a86ec6dd0d95436e412874a8e5b06ac0208043000a000439650d98f9220664018818a1af091404d472d828a1cb437b876703e11efe41887bea1ab0ad40f350d38ece43463fc872c96b7139485d4b598b160dfc1be809701e12d5637586e916b62d542d88b588cab183c32a4dab9b560e3a3b5c7e50f511bfe3b584510dfe1f3a867c02f01914336008802f044d39ce07d8e729a2f1bac3748d16a197002437dc6fb0df1431637f876a8de71dac1c986ff0f550f0e1e181e90de618342cc8654a15704040d5818301721cfc40b87149c5f42ac0f946f387861bac37386e51c5e1bcc2f685f30b22166c129869105de08ac2e18e6f005a07cc3b186ef0f020a840838dde8de738bc1e186eb0dce1b9437986930d1e0bbc2c886090c2217bc83e825304d60a843c086ef0ec607cc0128d8e9b571ea43f287688de70fb471781e906d60de416183c30dd61b9c37984f9080a0f1c83e85c11cde398401686eb0dce1b946d586ef0f020a8417786910b2217bc12981f30ed21bec3d483931c9f12347274dab805a4312379c4d907da38bc0f4836b06f20b0c1e186e70dca16042bc84fd070e184434882ef0b2e166c6d58dd51cce041c03e82a10f061bcc3d883c49b5700b48658de7219a0e4c24a8daaa19b1e8c37787811be20a82865c107005a0a843c086ef218b1d8c3d181f1071e32c637586e90b6a16dc65850b588a242d41c94d178b6a16dc68b50bb891a0e4c83f90b58f46429640b87c69d4f200c3d843c38dce1b941e18ea1a1861a3a3e6c6eb0dce43121e1ce2f0b0215e41e184fd09b21b9c372907d2176164434882ef1d421f347274e73830e06023e6c59103d21ba437386e506f20dac3e68451089e120c234862305421e0437787632166363c85281e90dd61b941bc836b05863a9c2468e73080e43043178cb58b4e32d23e6c5910dd21b9c3e686fb0f0e0a7c15186251cb93a8637486e71d1a3a84311862508d20a8c14f90b5089d43263f287cca18f1fe43e550c5848e170a85dd0bb2187182472e50c18dd61ba43728cb91962172c64c50bf8b96324a85ec02d03e142ee1e185810af213f485cc3850b2d41f6085907ca16f114415090b58f9a1f943c350b3804a09540f950b1902e1e026f8c103020e36aa32ac6e90dca0de41b582c10ca90f0e37386eb078638dc2e182471be142be22b80108787184427c86e70dca1a4426c83c2a15b07c4855c7630dde1e0415050a98f02429e40b80290ec607c2852c2c10cad380614d81f321061e026abc025005a36121e1c6eb0dce0f0c73f85c3048e38021e1c2ef0dd61b9c6ab83c307a2170472a4d578dd61b9c03e80771bbe355c12685c287871bac37486e707861ec43798783214a17046ef81071d2e1894151829ea14b1bac373858b0b02428c2c5858107c9428e2e190a1849a0f9a84fc7f90f09427600487b12137200c378509980b203ca84bc3870b2d42563f287b4a12701f41e25091806e0042847c3ef211b0f141c990890f5d422e0178010a113205c3d150879bc63a042718e8ca10b00a40168db4a107205c3b150818dd61b9413285eea0ff0424228507d820e377283dc02d03e5) (q (ReplayFast.packedGroup 6 0x75c1a7895b033a069428385230a5a14bc4af83d592ae259488186df1e0a19cc34f882710521c0c38287d50f7611bc27183d4833b06ac02081c1007a004c00a81d301b603640218045090e1cb41a7895b12aa1dbc87e894d015a256421a836b1262075c00280030002067404c89570a2244244b386dd028a1ca4377873f02fe14dc88a895d098e153c2c751158962112c2b8846b22271fa43e9c8250fa544261a389508fdf1c1c3f78570a2071dbc0e0803d002600540e980db01b2010c02080450356121c39683051e0b254c19d8950869f1dbc1b581ab008200f4009801503a6036c06c8043008a121c39681c11262075c4aa8949108a029429484cd024e004478282ef21fa25340568959086a437c2c781fb0aaa0d3a87ec34312a13c1601e8013002a074c06d80d90086010402281ab090e1cb40e08955099a1dbc4a9833d129a02b44ac843522291dbe0d58041007a004c00a81d301b603640218045090e1cb40e0893103ae25243b7832321fa068c296852f15de255c4b2894b062a3c1287ec1ab008200f4009801503a6036c06c8043008a121c39681c112621dbc19181d712aa252442281250262256c577894b1ab60e04144894d015a43f44ac4ef78a223bda87ec43500220e641da50df873200ea6adc6e70dd225944b18513062a12ec238823b0faa203c3b94aef86460a3c0ee8d5a8edf00f4009801503a6036c06c8043008201140d584870e5a07044a48931129e2bbc3b790df03ae068c1c0852d0a5e0a3c4ab896512960c44782476f8356010401e8013002a074c06d80d900860114243872d03822524498876f21bf0dbc78fc327224d3c1e25784c709a613344ae896312b60b4c28984929e0b145c77bc23b07b21ddc3dec7f10f791dbe0e980d9008206ac243803d0026005406d8043008a1cb40e0894f15de24c40eb8955129203441c0828f052e0a244a58961129a0c3437180ad12b21dbc6a881a50a0e14bc4b2823b0d461dd43ff88289aa3075c0ce8d508edf1b8c1868013000a000c00085310a9215544af8967066e17340a287290dde1cfc0be8675046a1b246b2876e9deb0d8486e8eef8f2a3596418882e9aa310d44a7858f095e131c26984cd12ba258c09b895b05a60434249809f0a12257c578c3c709f92bbe00a80050006000436d86e50dce1ba44b3896512c60c4416982a70f161c043cb8361066605f40a2873f15d7205c3944ae98db61b9437386e912ce25944b18337157b0c44169878c838300f4009801503a6036c06c8043008201140d584870e5a02940ea81c103860d242ba85770aae2af44cf80ad13b52b9680b84e3201d2af601e83ba955320943c549eb933602b44e2485f844e00e41dc472d814a07640ad90f9095e15d42be858709a2135426b84cb03862a7c5758ae915de282c370812b157a0b4c39684930a22144c5728af106560e040d2832d01322aa43e4c30d0f1b0a9c1b0878b104a1e5a249c6e108e21f4c38087e9101615c4249865e8e5b0a3c554830d054e1e3438187730469121e0d5804100860294890885f0e5a06ac02280410086036406d81d301a20054009803d13d6121c4a48d510f923bca6a9c4d30cd11f264aa8015002600f43e483670452354c0c281dd12963bd409a84cd1e2a3c4c17b8953076e0cec19e8d598072440a6a9c66d030a04cc09d810d099a3c6427283bb12be15dc2bf84fe8f93005400987c91aa60c64157895305ee3c1a6a9cd591aa51f260c28015002600140018133027604342348d651b363c1c78682f709ca113c3a0c1830f92200c3a04d9b8486079a6b2cd651aa743f44a54d51807a01044f581ab008a004c00a80d103a6036c021885f090e354401e80d10082010c4a483671aa608a26a8c03d008227ac0c28d509ab737e46fa83809aa7061486b4d518082010c4a480d121ae026c1478df91bea3fb41c082f70636254a243c18503b2056c87c910909a213546cd8139153e0d9c243822903ba026a42fc72d0356010402180a50026217c6a88365221e446c4a48f13042a3c226a8c85f0e5a06ac02280410086036406d81d3002a004c01e89eb1aa60d9c6a88d5b12923bbc4a591271de63bd6189812912b6145486f4ef18e0a1dd411d4eef9dde0774788912f1e093bbe0d58d5b12aa3bc40078185021a04ec2668f231e260edc1dd85a30afe165c304847a9c1f11043024d51807a004c00a81d301b603640218041008a1cb442f89eb1aa60d8c0c281ab090e2554777894b1c1e0c4c77b8d5105763bd44ad851522253bd688686210b8e3bd277bc1851c1e3c2415a8f1e9ddf010401e89eb0356010c009801503a6036c022885f01b21cb46a9848712923bbc01e804113d606ac009801503a6036c021804510be03643968d53090e06140998ef19dee3bc4897c26122530bfc119448786d206140ad90f9095e134426a84d7099604e454f8aeb15d22bbc28a86e11dde2aa418984869ddf07747844d538356354c6ad89491dde252c18990fd06de44a4893c1e7045143f618982350eea1c143a781990a3625943738f091ac243f47894eef9ab635644a7830f1aca0ca44b286df0a3606643a8870710561a7a6b2cd65051e35841c04d5b83b244226a9c1851b3625246ad894b0626383c8938d531dde353c7788213070244a619289650a36437e11a819921be1dd2893c31312aa) (ReplayFast.packedGroup 6 0x7044b7897b06862d4c1c0828708c1211610090de88c3075c23081a5078e027a0fbc96d03ee1b6c37386e913022af44bf472d92ee10d44a683b312f607044bc4615886a1b74371898312fa17ac146860283ef075c4b7834303ee0e0414381de83ef0c9c0efc1df1f71056e0eb81d302b643e487d812b025a047c25785750afa135c2658a9f10ce2ccc5b08b6916c602ac37082d303822d7c2498b650a2244845ae403b95ce070c02280410086036406d8015002600f4396803b12aa02a44cf876f138100ee01e8013002a036c06c8043008201140e18ae70e5a075c0ce81f70646211430a857d0b0e131c269803b05120e041a189c906960d0c32b89ac807702a4052895910923bbc5a9803a8c2b02ac0dc81b703a6269c30a86db0dce1ba44d489d3076627b44f789e713fb12ec6a849d39e0e1ba4372865713921ba437289ad93a227343178fdc935304c46cb461585120c8c0eb8381068618541d989c48c2b0c8c0eb828907020d2c19e83430c2a27f48938435129a07ec4e4882f938e07044e546158cd6187c30a86690c3a0ecc31689ef13e2274c4f386df105d269e0dc80a903a625641d989a703f6269425889a90db61b9c4d68d518a2626ae2b8911308e126a621a894d1352070436f86e1135a26ac30e866a908b3c7c42249518ae22544363482f861619c4289882e95df15c486e89519aca1f9a30ac2890cd61854334822703f2196a422c84503a602944ac8aef0afa2d4c01d895096a70c8c0eb812503452bbe21a83b312ba35444b186e103f6256c0e0895f129a0dac6ad8aef129507ee19181d716a500ee1cc801103f600ea6a8c4350dd219ac30f894d0c3a256c4af89650dbe07025a9c5290262068a4a6c1d7216107de01e8013002a036c06c8043008201140e18ae70e5a06740e980a503ee06dc0dc80ab1aa225342578587098e134c2668b53224e3c1c4e4828903ae27344e386e105a644c40e083810926272c2888ef7138525361448b53224e10d44a683b31e0e27244e6913122661b944e886570c5e379a899c1d707020d2c19e89d1137e18bc4f589cb2163148c858513185a61b84181878ca24f3c1c4e24b539e0e26c24a6c43505121ba4335894d076619a41dc860706960d0c5a94d518152074c4ac8999086a3544257857d098e134c26689a71356269437082d30382124c4d4851113420f1c1f3809903ce3ee24f5c2d30dc227aa0fbc03d0026005406d80d90086010402281c315ce1cb40fb8f1f92a23c1e14481f5044d25360eb86e91e3e0e020fbc94f03ae074c0688959129a07dc6a8857d1e0e259419581a29aa310d41dd482f8d8e1a7c41788311041306e18e8ae983ae068a0fbc94f15d2075c60d896305a607dc25785750afa131c2668f0712ba256c4b2832b034a124c6a88511069e255a0fbc1d7129e2ba460d89630dc210d41d9895d12a2449c0fb858ea24f0b4c37085310a9215544af89670c5e0cdc893912f12a627ae182867513d544be0eb831d06760e02893c33705a61b8414782971296258418685cd1de90ece21a83b2983710d426983ba8e5b075c0e9815b21f243ec095812d023e12bc2ba857d09ae132c39680a9036e306c144912f0ede310c89382d319151dbe1a1876ea24f310c63891270dc2322a897c31d067a44b2893c3050f19306e0e98ab1182e30644388bfd183e0b4c37084930382144460d8c1322430f1c230c46109f91cb60c2872ca22b10d41bc83750dba1b8c4c1897d0bd6180a884c6090b2d0ece1ca83b2a16315242c74959a1622562707c6eb1c1d440e30682c4a1fb14941f34ef78a9210d41e38ef68c0b1bac30250b1815a02ac4a6495992b202a44d147978f2e0d8277bc22704de1062777c9510152266a573c19d00262b9a230c46108c618442804ae79f72034486b8efe95632b9c05680ab15612b9e57380a9182927ae363846f9dde0d820e1c1d5014a070c77b8349068a11bc02089ea8387155c0e14f0583aa070a1ccc3830732004277bc0a5221d195e32b85910cb12d4e2cf865a93fb1b7437089fc96431c243f9476f83ea0b02237c0a5007a11bc1b2910e8e5342c4394473f8e062032377c5710e9620943f4448796a60cdc590446f83aa43e42ba81c2838314240e043d5904a1dc20cec041008602940d59121033907de28385230a52257c4ad81c18a6644520cec48703560114020804301b2036c0e98015002600f439681c1126225240eb876f06c606740fb81a30a5214b4297895b12ae25947b581dd12960c5477b41f7833a1dbc1b383630356010401e8013002a074c06d80d900860114243872d038224c40eb89490262256c895894b03ee255c77b831507aa259429781a487ab03440fb803d00260104022801503a6036c06c80430356121c39681c112921dbc1b3819d2256027a0fbc1ab008200f4009801503a6036c06c8043008a121c39681c1126225243b7819d024a2554422801103ee25641cc803d08760ed20fbc367015a25340fb8226869f075c2968099034906763b783630356010401e8013002a074c06d80d900860114243872d038224c40eb894f033a068c28385230a5214b4297895f07aa256a0cec03d002600540e980db01b2010c02080450356121c39681c10ede253c1b38949224e1dbc1b181ab008200f4009801503a6036c06c8043008a121c39681c11262))) (q (q (ReplayFast.packedGroup 6 0x35ec017803501ea44b410f892d13f60e645ca412f8b020f9a093c6e70dca1bac6928317024e1c04411851b0db61a8a093c6e50dd6073c09286e91a46162c2c3837f06fa1cd409389fb09860b640aa803d01ea24b402483bb19e5049e37286eb024e31bc37486e70b0e0dfc1bc836b02be04bc6dd861502630b143038622824f1b9437586e91a461cd409389fb0b0e0dfc1bc81310222057a098c6e50dd21bac6918735024e27ec151813112fe3692098c6e70dca1bac37482a311260de41b58dbb0c56048c008861513ce0b02093c2d3039e130c0898152824b1b9c37286eb1a4a1ba4691813118de34ac4fd82d9098601fc36d837906d61854162862d0cbe202c380874b024e049454b412783a2146c0898cb8824b1b9437486eb1a4634ac4fd82d909861b6c3738d25026231bc30a837906d60b14316865f10161c04411878b062208d4449858106fe0dcc0d18111054a004409281271bca3454289869f0cda0bdc38d4131826226b44c082350b16161c1bc837307760ec401e85a304121e6415b885f848a078a406c1d115cd1e6637286e90dd6348c69589fb0986074436d837906d6044442f8d5082630de4098911d0f3104c640686e50dd61ba46918d2b13f60b6426186e71a4a1b6c1bc836b0c2a0b1431686070cbe202c3808131152e146c18b8d5a901b0de41b982b703ba1e6637386e50dd634945fd831516ca2c344c086e91a4634ac4fd82d90986074436d837906d618540fa8c3d066a09dc1b087990e06203432f885f8c5a0b1239bc80f0e6d1dc63cc83608e370c0466d4235846a368437286e90dd6348c2c5837f06fa03cc02c8057139908d637286eb125a343442f805f19e610bc018803d06fa0de411086e50dd634ac4fd81d100fe1b9c692824517f60c54140823501ce1dc4412871a90bf343437286eb12b2365c42f8d0c92b30df41bc89589a1b1b94375892d1a5627ec5ca8e4f073326b4023858b0b0e0ee400586eb0dca15e41bf836b073200dc6868d31039202ac5864e4f9a56162c2c38033076201c2722c1d102ae039c38ec737101e1c726d0c037005e00d42c5858706fa0de411383b913591f5e38387d69b2f2e346794d2b86fa0de41b9836b225a01fc37586e511261ba46918d2b0022016c02e89cc9a570dfc1bc858702be044437386e50dd6349437486db0b0215e41b5810d0246048408f81c51a2a31bc3158a97161a144c1888d2b197237943a8816b0e0e347c41584ff0cda1a7a377c6ef032d356e36d88230d45354616c865f02ae204439dc7f10e7534fe7278e6099db04a40084cb9862e066265ac10d08c52e3669f83ab1c892e262b8871f8e6e203c3f547058e0a1c7a5b2c57906fe0dac0e2475590621d525a6c011005e0ee25a3c4e509c2376a573c1571092066255ec6350f02200640b880093a7181c4e94a3d842e0792518c767213e0a724fec5790b0e128c3728ced13df39bc745848d1d31274e1bc836b13a525361bc836b129927b60ce8e5482631ba437386250262188a4f5c00b056a04cc02d81e493cf0df41bc837306d600c489649d3858a18524e6c9ad0dca16c42d98b6c935b1bac37486e51a462e542db8cf293030de41b589809353162c2c383b0824b1ba43738127024a18aa4d3c3010465260616086148e471c24391497f8dd21b9c2c385810c4a18ac305847c92fb073c892497b854e2aa439a485f8b16161c1be837900be217a4acc039044d2536161861490931d2c41287348ffb1c143fe4845805e01ba417c035002120561be837921991f2e2738e7c8ec30c44351473d904a208a396c7090e791c2e37486e706fa0de42cb86250b46077411046158dca1ba465c86eb1969124e1b9836b07860c021e0c07b0781118673d83ef1d490ece08590b6874f11440fdc0090f961fe437a41f78b3217b20efc6eb0dce1b942f685910d21070e2cd80d8837301443b088150e1506de0ce86eb0dca39fc74a85ed0be6166c1358e6f07e2362a0cec6eb0dce17020aec6e50aaa163a0adc523034904b628785330089036e06d830b060e28f206dca31062a29d206cc383074d0116377819880870dac2bc81c680770114020804301b2036c0e980a5002a00f40ce81c315ce00ec1668379025a056c4a48971015202ac4b58975222a10d40ae89770e5a12bc2be84c709a625e44bf81c112de25ec16d84930a2225cc1e383e70132077a0aec84712de2114294836d03ae068c093801082b704b40e980d1014a0b740ae911f036e06e405589c105d60b7417182cd03ee0ecc0fd815b13910ece24189c7138a273425d8493086a1b842838511105e270c2a483c708320f9c2f580990cae27440f3862f1f8507de16e84cd03ee07ec1d989c883f70b744e241f7899a14a417582dd05c60de40eb89c51362273421a894d0b1e272c2aa89d10c5e27ac4df852906da075c0d2910d0456027a0aec2dd025a3bba0adc4c7076504b60e982e905be446c0dc80ab16860bb416f82e906f20b340eb84d502ba04b45a38435129a056c1d98b8d17062e2437084bb0a1226aa0adcb4d16922d4428484bb092500ee57381c3033a0114020804301b2036c0e980d1002a00f401d815b129225c405481b7037202ac4b5897503ee07ec36d86e70dd226044bf846113fa25da230c1311b4107ee191884703ae18540fd89770e5a15d42be84c712f2) (ReplayFast.packedGroup 6 0x32ce27383c498f716dc6854651997e33243288126987b0df41bc82210f9a3a7a596c5a719a5049e37486e50b0e15e409346518ca239ec7188e1706e60dac1808dd50466041c17b8253210a38ba3d4c6eb0dd22cb2328c6e90dca194461e46fb80121bec3b4465186e60dac180823304a6166432887a919b52e4e2d98cc08f530dcc1b583010dd61ba43d48e2b1c22372c17b8b928f531854241823304a6164c37586e7005a07cc3b487e50f520e4c1c883ed07de172c1d48c7b196619c47448b4f0916116c40a4cdb9d4a388c71c8de3005a37c466d4cc99992169257dc02d15f5322e1b58379058639c473d8c8b1ced33b67548e271c76379c0168ce9820e336e17b8e2e99b339c4665cea3092a36e2664c36b197e0dcc13589a6996334fc6588e76997f35ec3e68d8a997717346854b4d8dd61b945a68c268caf094c7174127824e129432b4ca18dd63282658ce6b092236d25c5c6eb171532260158c089877164c8484b9587863852573c9cd0dd61ba4573867116aa33642db8cbe95cf1bac37486e715cd2e2e5c58d1719d1273637486e5024627345ca85b519e9307e37586e9191130762d985b5183d2cb661d8b2d0b6e3072651c36b06f20b0c6c68d9119171b0430a4c8998722cac2d98c3698ff00ac24a8c0898df116c61ec1270cad30261c98bfb80121e8c40b86ec969f1bac3748b4f196232242d98c8a8dff00b47548e3d1d26123408586ff03e52e5e24683b296d337a471e81071c5d2d462d48b68969f1bac3748b4f16a216c45a14b7f99422d2c2d98ca296fb2df45bf85b116bd2e5637486e5139a2e5a5c9cc7b0b4e31f22ebc6c10bad2c363748b0c96cb1bac3748c2d185616c460a4b4d9a02173467d4b0d981218543178c068feb205c3fa4afb8de607ca57cc48307252b9e6908b930b6e33c255cc5930b16161c5a64ab38dce185463c866f18fd1b6e33a86730db52a6e37486e5024616ac2d38b9695332a5c68486711a0d2a5e37386e5198e332c3378cc8920b172c48280ab15712a562c585790b3a168c20945cf8ba2173c0914a779bc6139c7524a2b815602b455b49fb8dd61b9457d8af90b9a2aca4f6cc1519ca17346704717820206ac01180b90012426c38b49eb839e045416a815693cf012414080891c89274e30b8596935b0a4407849818a961b621dbc159026d058602d8160876b0ed42c283b692ff0cac35d49598876147c2c7492d83b2072244ac44301e1069e0eb81a691270c5c35043e98ae615dc1f44849898e153c21a858e904710a41ec479989720eb23c5c1cf061205c40ca4785896e05040a9475f83a6022c28c81988ea3073c189808903311d2e3058387021a11e4232471f85b2130c2b8871f02a51c86265815e8e37098c11946db8db63972385c37f00851c2608a851510191c1e3f887208e070dfc2c5837d21311c06142843101c51bde1bf858b06fa03d401780f08db71b9c372889513a6165c37386e5024e32ea090c12100211a7e3f887508733181c2cb423586e60dac1cc830107060f0c30482350b2e1bac37385a30c93170c71042358c120e0c2cb81230786182437486e70c461894324858106e60dfc0d283830dca0df41bc836b0b461c2c6af8ced1b32061c11a4649870619241e186092232372a324c36b06e60c041ccc58106e60dfc0d286e70dca19241cc823116ca04bc6f48dc7048e1a7c54d8a950ce629da097c12f152a29dc0bb8a1c8d3f19241cc89ed0dca162c2c0837f07d20c440218ddf025f04bc571816b19ad192637386e50c121a421ccc5810af213fc30583830dd21b9c857862286230e0c20383ce85a71c243af4235953216cc515412f82e205a458541258b3617b2091c6eb0dca16041bf8373024a048c0d28a96824727b42c58125024604ba10fc127040904a60e78128827b12ec0e782d9022a04a60ab88490329049e1bc836b0582168416241238dd61b9c372857906fe0de41b581c5161a048c68f816b0c2a049c6f491030d1d049e37386e50dd634941b9836b0cda19cc38d41238dce1b943758d25062e146c0e786db0b0e0dfc1bc8123024e27ec0af8111032a1d44383882b0d45049e09186e50dd60dac2bc812706fe071458686e71a4a1ba469185870b02050468c8615025204f468a845309fe129c3248690827b0b6426183170a36073c36d837906d604540ca874b07320b12094c1270dca1bac1b5857906fe07145868141027a1ba469184c3024613643738d25062e146c0e782ef0252345408a81950e9a373438190b70faa11b2091c1230dca1bac449821f002104a637286eb06d615e4093837f038a2c3444985870282346430a8453094e194411a41238dca1bac1b58579024e0dfc0e28b0d02d2336c3738d25062e146c3748d230db6161c1b983010cda13e4087811106223454094812318de27ec16984c302821a7c68c8823094e0e66380862d1016197a188c6e70dca1bac69283170a361ba469186db09761a7c413829b8e061f54238421f8dca1bac1b5857906fe0714586821f024e06ac0c281250b0e0de46d08d4d030e35cc14d90f913d6363a14dc0190dd61b94093810102ce162c1be837f024a03c449681ab1a9a021c00486f50dee1e140c38d73001605a40c2813305460a6c6bf42358c92165a10fc6e50dd60dac2bc812706fe071458681ab024a162c1be837906e6)) (q (ReplayFast.packedGroup 6 0x2bc2c986e906fe15e41b9800b021a12ac0af83011226185403482310c5e2d6464c83cb036d24163758a9b120a16dc2d98ce0920b1bac3748d0b0b6a338a481c59b1351173e08b80a50b261bac37486e506fe08bc2e789030b36167c7138ea304aa1ea41cb89ef07e63a1c1e58b59008624144f649038b9e045c052858b0af2273457a8e270b32106c48189ee939b173c08b858b0b0e2bd4713859907622732467c20f03e1173e2e788cf161a18b44fe4b0d961a0e6c3d448cf8b9e162c2c388ce95eb124c11949278b1616043e6824507d5173e3168233022e02941bf8af50b36124c71185cf124e010c6e589fb035636ba493c397124d2bd63168233022e029437586e50b1615e41b9836b0b4a17cc20a8301159302bc2c886e70dca2ae627c868e956b02bc2c9859106e60dac23384f9060120163fc880490371fe440d49fd86f20dac16149ef8dd61ba45938c2d0b6630aa4f6c123187e16cc59840af822e029405785a306d60df42cd89ec924f0de41b582c3169d233e1d887a88ec71bac3748cfb19fa16cc64981fd16f502be2bc8117014a02bc37285910dce27bc2c0868f09fa16842c384a306fe010c65885930af2162c08b80a50b3a106c1e585870ec607e41d88b508ec7045c052822f0ec62d644678af50152249a4f7c0af0b4227f437b89ef0af2162c08b80a50b3a106c37386e50b0213fc24582290df22a624fec0af13de08cc10185870af21684251859d0b0213fc2bc858b022e029420d848b0452324a467c0ad0162233a4f7c5870af202bc2d084a30b16045c052859d08361bac373858109fe122c1148ab9156a08ac2e189ef13fa3a7a55ac5870af2128c37386e5156a30c46178c290cde1bda55cc5790b0213fc2c384a30dd61ba43728253156a1bdc37c8d051a06342431785cd1d452ad65a689fd1d4902be08b80a506d60df4057859913db09cc11984931c291ea637487a8939b02941b5837d04e615e42c5841b0dd61ba4711890313da273454d85cd18f52a6e37586e916f902be05785a492271bac3748b7e90071ba45c98b548def39ec37b8ea88f63200c71341df86e60dac18040af8f620dac1bc82c30b0e15e42518117014a0dfc0e48cb10c2a045c05286e706fe162c1be8c07194a2b242f48c93015602bc48980f1153608c40ef8c77049a19c474f4a9b980e1b9c37582ef0456170c71b8e211d16042c71747b186d61bac372837304a617cc11983ed0602045c2c886e70dca1a3c26c84931c2e1ec471349039c2e0fd47114763814a1bac374837f0b160df46138c3718722ad40558903183e16c40798065183108a63b182291ce11ea63d48c1d165e16c45914a9589fe0f3a4fec5810af213fc67c48039c2e123470e47b19c3a372c01390ba8ec70fcc1fa8e668def123474946519ce21234746422987e23a0208bc5910dd21b9c37281170b3a168c32886910d1e0bbc26c82291b0a35fc6c68d77020e1bdc27c8d8707de01f41e287b110061e0c14f82a30ec51bde32886e50b221b9c34882291afe045c2d08d910b46361434784d905de2e5c6c44229822e00d413186510dca1644373868f06fe15e41b5822909f22a540e280ce8453045c2d0837906d60b1411481170b423982114c11704c600d4102859d0b46168437285910dce194434882ef0d1e13643e585790b0e128c37586e90b162c3411487cd042e0ee45c689fd0b9a32843178cee84531b942c886e70ca21a3c2bc858109fa0dfc1be837906d608a40e2811704c608bc01a86e50b221b9c328868f0d220df41b980c70dee03a412847cb9d4639c471c8b971d1919463288cbe8ec718946c74651822e049e1b9836b04c6269a08bcb95022e049c2c987cb0ca21d8a3e5c127022e167c2c990911b2119463288127022e0df41bc86c11876362c3e6822115351d8e8488d928df32d1c3e58ddc8ca3045c093859b0b2642446c64117824e167c2cd837906d60b0c32881170df2101c3b1845b0c2a395c8608e610c5e42fc65047638b0215e427f46f98b0215e428041178622045a328cca31b25045e2cf836b06f20b0c07b859b06e6194455c810d060208cc30a8253102a38ac7548de91d1238f46d48dc100fa00a461e81f3169e1da43b183970fca205c86086f90e5e1e043178009028e045c14e4ab986e60dac180859b0b3e19441bc82c30dd61ba455c8de91d263a242718615195632a42e585b1192a0e5c6434ab98b3e2ace1b583790586205640a86e70c2a2acc3388cac902b1b6c559465186d60de416183731d4a38e41808de305ee2aca324c6eb0dce048c68e867119a1049e2c886e70dca1944348868f09b20f0c6be8e111b96041c40a859918de2ae432484f9024d19267118e1705de1bac373858b0af2104c70c83ef00fa0f143d987f90e86060c0d48b8b04561922637c1270dd21b94637481599ea0dac1bc82c30b26205455c8b4e99eb1b942c886e707861a3c2c886eb0dd21b9c37285810af2169413585f3081a13f422b86231c491bde37586e70b82170c12683c70456033c37b80cc971733d44f64b518dd22d445c549ed8dd61b944f64cf98dce1b9467f8d010cde33e267ac0cf005e2e32678c02d1b5641ea3fbc8030fed118667884611d1133ce84e83c499e338ac7548e931bd23a2401684e32175336e0c38a5e999301d47394b518b4e16ac5a84cc180fa) (ReplayFast.packedGroup 6 0x3aa437b837319fa2d3467d85b303ea2dea114c34f03be0de402180571d4a18540218ea31c721944746810b0db636340138229210e42d236dc04304c608cc84382ef0f950de62c580430af2104c02b858706f20dac7118e271c3238ac1f782c306e6128c30ac3870b6b18442cb43738b6a324a0efc0430b1615e41b9836b0cda077c30a83010466098c20d85870b160ec436d83f51b051b6e09186558d823982091c6e90dca048c68785b119c91926013908c8b53015c1bc836b058a116a249c67b103a1ed222cc24d04610dfe11483ef1b0d077e0ef83870cda0d3c02180570b1615e41b9836b1c46124c180823304c6106c1e7837f08b2165a1bfc34f0086388c0ef84930cda0dcc1b583010466098c11883870af2162c20d83cb16b20dfc0e38d8d1c72378c17b8ccb15b2331405589168927010c71c866d0dd216042bc837306d63a0428083011bc629dc17b8b2d0c910f0e37586e90f5e205c3d1838f0b5a16a468541df892619b4021858b0b0215e41e183850c2a077c119826308362a5230ac34f1c4e1b044a643c3892619b41b9836b0785124e0218e950f9a3812230c6f50011116e131803504150d3e0f4834f00ae195422d43c3860216042bc866d09f6162c021841307860fbc71985810af219b427d86e50df2376c32482f70b96335a1e1ca970db60f0a0efc66d03bd0f0e37386e515310d3e1a7838700ae165c3058614869f010c2c58587069e0ec40f483c30b0215e41c284fb0dca11847388e771cf61b0437c889088c316042bc838509f6162c20985870946118437c8885111a0e2c447434f892607a41b583790586161c2bc84a3008616041b983c309fe322c016823304a608c43b184611bd22da437b86ff079a05c41a78a5e8ec715e42c083c309fe07a4559471981a602da385cdfd0f9a39ba381d0890f01196630386159c121f3474b445b80ae1ba437285870af20de41b582c108b517ce70b86e70dca38743d8810b07261e8c40b87810f8e114422684d90be60a7c17786db0d2638aa2f9c4690dd21b9c151862b1c49010e372805721021ba437380430caa17cc7088e1d20fa185430686530d1e1a4424184d905de42da30ac0570caa384470e8dcb0dd2162c2c385810af20dcc1b583011c5613fc17b84e50c92334c2d883b1197917ce02b86e50dd617bc1359081008619542c585ed0af210542498231070a15e42c083c309fe0f344938df88bd31394227445b894a19620fec4e508a1010e2c586e500ae1bac2f685790bde09ac20a83ed2102010c6be8e171c4e009c0fc81fd03ff182471241fd9b9638ac5ad8e1d0c1638920fcc385036f015c2cb404380ae1b9437585ef04d6094c6ab83c3008639ec7188ce91ba9010e730805721021b9437585ef0b1609ac249823106d60de4161837f0086161c2c0837d06e607e40fe81a5048a08840db41fd89260f0c37486e70c2a18bc63e8acd196e298c33881691bd107e602b86e50dd617bc12985ed07da2bea0dbc3b1169d068e87681f282c31f9438c4117892a0e4a057c4e520fd015e02b83790b4606dc1be822106d6045c052859b04e60584119405780ae06dc0fc8233022e015c2ce81b703fe164c2c886e70dca0dcc1b583010d1e2b2411480110af2162c08b80a500ae167420d81b703fa07e42d080af08b61d8c3818cd880af045c052836b06fa015c1398233036e0de411081618f9a124c71040578b3217a438587a90dd61b942f9825306fa06dc1bc8221044e0dac16180af022e164c2c886e90dce0dfc2c3857906e6200c00884ab02c2015c233881507962b2455a8231048a07741a786250266068a40ac1170b0215e446983c30a01200e2cc85e90e161ea437586e50be6094c1b5837905860df40db8221015e045c05285930b221ba437385870af20dcc08684ab10060f2c1e78ac908ae0c043118231048a2d640d1c1a319da39da0d1c1a30c29200e2bc85990b0e02bc255810d0bd21c2c3d4836b06f20b0c1be81b70442045c2c088d30786124c2808231102a200c75448d39c2e0fc470c48038c2a06dc08b80a50b221ba4373837f0b160df412281dd01e218940d1470b822e029438547a986fa06dc1bc822706d60b0c2c986eb0dd21ea4008805f1932325c2d88c808f530dac1bc82c3015e0dfc2c38579021a12ac0af8ac5138a324c0a085b51b7d17a608b80a50b1615e41b9836b082a17a456489a68e070dfc052804313f616d46f381ab1b7d1bc6019801083470dcc1bf858103461ba448a862f1b4a379466d8d708b6b1ba430a862f1931087e3788008836f06dc10f82030b6a2d3a2e7c3f51cad16d60db85a31351087e0db85a30b16161c2da83b90062087a2dac37f022e02942c981b70b4615e42c5859d08362414114804307961bac11787a916b202b405888d3119616d446141c9806200420dbc117014a0df41b9836b0b9e09cc2f4859b036e385c70881c9120a0fc470c8ac91c560c046e58ae705ee2d542da88028393045c052836b06fa173c4818272836f045c052836b06fa173c13985991cc2045c052836b06fa173c139859906f20b0c1e18b4f022e02941b5837d0b9e09cc2cc83790586166c2f485930dd20dfc2c38579036e004425581c90e06244c30a862f1932245656680ab122906de2c38117014a0dac1be85cf04e6166c2c583b90b320de416185c90bd2)))) (q (q (ReplayFast.packedGroup 6 0xdf61c1859686d7073c189808f0ddd08d60dd82d30ae1010e72a86eb0dce162c2c08043214617020fcc21703c506de106892c80af06ac05c4043836e3974021866d03f2182c37386eb0b8215e43dc848a80871b9c37585c107c607e402b837d06d6010c202840704e600e411a86551cad06de1c28e5d1cca18240db4b2d88a611ea590c255004a07ba02bc05700860e0c0db4b0d849a08ba4a6c73d0e01015e02b8e5d161a181c32a894c961b015c02180390dd61b9c2e18b0d0cab182430386551cc92c36126823495cf085c573405780ae395a57ac3e307952b9e01882068f3b1e7441a46e5804229da02bc0570dd61b942f74acd85c219a2564c1a1034a0c8c09b4ab98a522ad618e81a495670d240e34a9b80ce0ba40b14a99899a13141cf4a979b02360c2c74a95803e00a475e4a7797f60e3a531c28b01e927f61dd8577094d27ee1a182c493df042c14e49ed8d4227ae39e879693cf040c150417f88c21c940bf49cd838a033a4d6c321050e0e024d4c59b0745269e34b86910a4222324c0cd6d1ad60e024bfc43d0c0925f6268815e925b0a8c0f24927900a1d9a48bc02903e120760828491103924562468802922710dc1d14905866e11be23786c892070b8c11348d388d2113a44ac3ef022d224e84f846091233b0c00a8f6a911f1a5c347831f0d6d223619286b685970b8433342c785960d941634477821a11dc232488589b2120c41844f589de13d42c748318c22119a412c01d002a1182411c01b1e5d1f7627187dc903b00a40a44817805207ca40ac2d9082d203e3e38aeb02911eee40287ba8f1f1d743c74803805a0e42319c6330b6e07c23ffc3ab07211ff6865878705391fe616e82c48fe70aac88247f1887e03ca3f6c4d7026d1fae15781e68fd314bc19581a68fcf10dc14b86048fcb37cc20b47e189060fb406c47df89c60e8c1d283ed09061f761e290f50f851f6e1c1859b22111f563f788368f9b1c0c1c847c1804e1f02394c29d0e52051a3e5c2a10f121eda3e1c4e320fd1f061f883928bf317e43fe87168f7718d422886bf09b21a5a3dcc51f09fd01160e78044825b073c09647b5885e279a38fc1d10e3d1ec6187897c8edf0b743b741178056045a384c4bd0e1104f628a813c8f5b12f44f5479988521e623c2c1d10f091ea628888228f471b7c44947618dc21d823d0c1cf1971065e0e78196832b073c0ca4193839e064a0ccc1cf03311b1e36e86c68d931b7436446c58dba1b12070c1d301c1197e370865e8d3b1b7c34e40e783a6039a071c1d301c5055e0e8815682a707440a9415583a20552351c6df0d451a6e36f869a8d431b7c35045f98dc617e23c8c7a10f211dfe3d0877e8ea71e843a9479f8fe21f823c9c7f10f851d763f8875c80131e4c00447898f261e223a3c7930e8d1cc63c987308e4f1e4c39347458fca1d12397c7e50e5d1c4e3f287128e231f94388479d8ffe1f023cdc7ff0f751dee3ff877a8eeb1ffc3ba4795901e1f6a3c5c80f0fa91de640787ac8edb20943ef4763904a1ee23a1c8310fb91c963fc87428e431fe4392470d902e1c322b8c7f30ae11c5e3f685708e171fac2b847018fd215c237fc7e70ae10d863ce83608dfb1e6c1b040098dfa0022376c6ed001106ee0e681ba837b07340de40e583a603920dfc1cd037d1be62a9892c8def1b944c046e98dd2354a37ac6e712fd1b6e0ed89ac8db3076c44a46d783b21c8236ac1d30e011b4e287878a8d7b0e1c65a415b83ae056a35dc43b21f91ae63738b6a81eb076c07a40ef83b603ba079c1db01e503c60ed80f08343075c0d0419f83ae067a0d2c1d703490f2e1c283ca838b07540e246038dd6180a300c6eb0c0117fe37585fe88c70e1c231445f870e117a1d2c38307490e861c183a087470e0c1d14465870e1192233c38708cd058e0ec816282bf07640af43c9870a0f221e6c38507991ade37386bc8cd71ba433546b58dca1b62334c6e90cd1199e37486668ccb1ba433246638dd2198a0e3c1d5038d196637286d68ca31b9436a45f38dca1b4a2e7c6e70d7516a637386b88b0f1b9c35b45238dce1ad2251c52316a51076407876c882f0d842b88b210f3d0f3e3ca836087870d843d0879e86ff166c2088379806e03621b9c0e9013d0d3e1e290f508a108a620e8577082d07fe03c871683bf182c2cb419d90621de2093c10b0899010e021870a8247098c01a80ce8087015c02181230c1e425a091c5870af2129402180570dd21b9432c865280871b9c372819d0086048c3088ab88247077c7324043808606741c28373079e136409381df03fe08a41a7805702460fd48848d8e8247010c0ce838506e60f3c26c812703fe0d3c2bc85870946048c71d8e911b2241f40138cb12169048e2c585870762048a1a7cea31d1a378c6c680270b9e42ea114c2291d4907fe0ef834f03fe38aa093c1df069e049c2d481ff833a0e141a7805703fe165a093c1271c550dce2bc858b0086106c1f68373024e430c0fc819c86e70d3c70885f3005636ba114cd9307ea19420cec1df069e010c02b858b0af2104c1bc82290db60e1c2d4837f0b6a0672091c3730dd61ba4482812303ea2d345b2862f197506767448d93004e0f0c1e083d1033a3a7a36dc1df0b16010c2bc8413069e0de411485a906fe194437286e70b0213f475046518b0e15e425186eb0dd2) (q (ReplayFast.packedGroup 6 0x75c33a867116b532ce0ea81d70cde2d665ac8ae0892701f417b84e719661b042494d1d9a5e34726c7c1cf03a6073445b8063141536362a384a49b17098c1034d898aa60712674c4b30a7615c204cc09919d1361e173861f0cd5361614880f49aeb01e408380089adf09ac1194d6782160e9a6aec1c3196e26a26aac02d00111f7603e87dc9a970ff42454d2f874a10d406c4741800a00040d5814483fb07f42728740986f0f34219848a96cf18243528694953f176c21b8602952f006c1f98cf294f3099c12e8380944715d42bb83bb074126b62198611135a18444188c3708c9260607f84e1089e436433c478f86620bec3c781bc800f160c2bd8007089213f44c083c7013a358403a8dce83ef1b340fb49818b12001c22489811b0615ec0ed81d5019212941bd808306ee00d4113858d077239047098d3d1b62123c1d5820f16c526064c08a9700e635824c0c1db03ae2bd486b8ff8923f12342478dbc8fbf123c1d9408383b6075486740079afe35a42c4857b06ee076c0ea858d06f607640038d5500e635d46c18c8b1b0a1f7c11383b91ba6247c04183c71302386c6a284a51b6e083c5b1897102822a7a4c0c37b06ee089c2c686030af60da427c86591b92378469a820f16cd247e1d58d348107076c0eb8083123e020453c47df83b635a40038d7f1aaa01cc6ba8d8302cf16242c681d9018700bc1d8806a800f35fc6b4857b06ee076c0ea83710b1a0dec1b481d9000e01e403a8d4b1302360c64584f91ace35746c28d6f0cb2180c6c383ed0186031c12981670b8208340f7876900d61dac3ef45c183b60764034416780ea35746b3858906ee07540eb858d06f634bc11383b9041e0eac5118167153d030e6ae8d670b120ddc2c6837b005e030c69782270772083c1d585c09b0f35746b3858906ee076c0ea858d06f603240178d2f044e0ee410783ab16cf2db45af85cb16cd36160ed81d504d610340664d8383b6075401b8407019135fe0ed81d721ae37d26bec1db03ae026a54bc5890af616342c18a96813b076c0eb809c9ad3076c0eb8d6900ee01f46aa90d71b8935a60ed81d71bae01d46b490d71bfd35ee2cc8d778c1e165a6b9c7370ee135c62a28339037935b607e87fc92230cbc1b048bd91260a82042c1db03b22d0c4e080471221020e0ed81d70106021445e4d6b85c60b6c104471d849e079a256c2d90986055438e80e4895312b42ba84a89abf02a419a81be9ab710ac288870a9aaf0b7478345e9821217a26a9c5730afe10626a8c4070795244e66d89130c05353670789130c0934fe2d1803918fa036426383ba9a63336c301844500d934ae2d091169a4b10341e5444d891e1132691c549083534862978ae88af300c42bc82e503c9347e12282308af301a436c85789a3b0eec1d24d19869a15640e34d178a42173a3f3c59d0fcd34562e786289a1f08c41198243047a34361308380972709145c94d0b886e178c117823d048e18125c9c22f04622e4c6704d09848a091c1f54d078ae60faa346c54b0d1a1942682c34b068208ca64bc343192d340e3498d018d2e182435b4cff8aaa0d1c32845ed8bda17d467ec28d0c0933ee1e5848b0746036465bc547196d33e616f82c099db091c2e34ce1848a217c6708ced03cd33d64a686a099df08c411781e303ce338c18c8cee99db0c646764cef867a33b6144838099d314b40d34ce383ce0b8c0f1421d843a0792670c24510be0b8c0f34c7d807231f266dc4410c05336610b8cd884e300d42ce8271041533660f1832103c9335e01c80d8999713842284053829a014a1a7c4e1069d32a613180350b3a32a438d4cc5891a1f7265fc233063608ba65dc265045d32e62ce85f4996f131c4ac4cb587e60f12658c24b195b0bf41184cab8b4600e41198ca9840e08bc19d82dd194132961198ca1045d1c561a28553038d02e61f983c50e2a02e2651c5570ab217d2650c28f06360e0264cc205192f0cec1194c8b806a322a64ac1db03b200c410b80689927076c0ea8c8b84c6031a640c5c30b8a0c9429585a88bc710dc2f1828d0c0531f62d183a298f7171c637c5c3187f10f43014c3d8aa63c1261dc149072630e639887aa986f13142a7858e8ca7166436686528fcf17bc2fa87e7040d30c627c83cc985f0cfc616c54d038930ae84190bc9853040c37d81f086e703a41b9809d064e2ba2613c28b045d27b626486688adb158c2b5856d0ce20ccc4f64c1f85d619aa327c5510c9d30762a983450389193e1a3864f0ca1306626b82ed02c5304626b815e981f442435b4a1f89ae19aa4b6c96d1672045450f4c078c32165a5fdc60d21cd2e561328b0c972708bc19e8230935b147c29284648087010c4d644f5808613d24acc04312b121260218848971b010c897458f8086163a1c0c04307012e2e30185ff051a2dfe120822e96fb13641f6848a96d713642454b6980522d9612a8e2e96b71ee45844b5982d629d25aacc0f182219bc6064b53841a07924a8c545067225425a8c3390d912d3e86881449273281c0a08938969b35943644b478576079a553ca01155a05c45534b3181d201aa597c19715c71b54496c7050e9d1f7e1d4838e8f7333540b48a928ddf06a412980ce8dd701e401190aa8dcf19bc5714655809239122e0cb6716da1734591458b80720e922c0c07d0fbd15e6018821700dd) (ReplayFast.packedGroup 6 0x38a43668d9683170bd42c6837b03161f520c6c54516a1062e0ec82f513ae0d4466984c305b22a440eb8a6f03b624640ea8adb06ee072c1bd82850862062c0a9830f062606240c68c55179e391401e804722562d5a0c5c1d913ae076c48c81d515b606c40d68335095a303463c803d008e355c5ab4153835e10c4142841706c2062c0c787070e761b540d58152835f0a140da81b3035e0d84383873b16a90d4654882f503b2275c0eb81db1232075456d814f0b122bb41a882d505a22d5c63c8c5502ca3664668812f0862151460f81d913ae075c53781d515b6072c30f861d199a1ee428a84bd19e92a4617a887d03aa2b6c0a781d706e216342c1837b0dc61b7436f8d2d19a204bc3dc86010bb2303a1a8c2f5160e2bb41a881d913ae075c53781db1232075456d814f0b120ddc0e583610f2e1cec39e8aa316ae011c3d68ccd152219aa551c2f5160e2bb41a881db1232053c0b28aa308623342583c1d515b6075c19c812f1b3231e2576c1d705ea29bc0ea8adb06e2160c187831718aa36943dc4aa383b2275c0eb8a6f03aa2b6c2c481cb06c21e5c39d873d183e2a446668515097a045420b81af02a52a4630d87b90a361a821a8c1db12320a140b28cd085eb053c0ed81d50396075c0df82f502d20c2446883510aba15ac2b184bd096e130c57f8b01160e157c515812f15222a8c57683c2954716240ea82d505a22a8c55f861f183d2a462c4837703aa20e441686c70c5a199c30d8b08945716241bb863f0cd1157e0ea81d706662b2c6cc812e86a3075417a816903b6234418481bf029e075c1a88aa3008e0a0c16a855f025e28ac5828acb1b3216cc5834a2b83b6075446881cb0b1a0dec30085df1a522bdc0668ab7084e28ac1978d271b25157e0df82d503b607540b488d10506011c18481cb0b1a0dec36e8333199e0f0c1b0818710721c1c073855f08621b2458285c90c010d460ea82f502d2076c46881bf029e072c0eb83710b063404548835105b20b445658b07157e059458284311b3204bc6d0862d0c862c0429e86c7106e1fbc2e68da58c3a1ada6d0c58906ee19a26ccc58906ee19043344a9185ea05a40ea8861029e075c548832f06662adc565812f03ea32f46b98d871b2f0ddc1b482c29b0f1b3474e4d738af60da46b94cbd8af60dc42c183690b9e1adc65e86b50c9a44226b9c6b50cb2183434a4d298b1a0dec2f0860095230bd40b481db03aa23445488aed850a2bb2548c2f502d234040ea8309029e16240e583c3105a2a4455f8d29160e307c30e85cd16131a845844d2985ea05a40ea81650b4e2c12548c1cb05ea05a468083090ee21cdc0df81131522055a680c1d50dc62bb60b28b0495230bd40ea8169037e076c468804915da00f42c4858d07751e3603f83ea85eb06fc0ed81d50396075c1b8858303b22854460833105ea2a4c35b8a910c3a186c529813b150e0c1416881191a52059454782850f19333e0238283198f35cc0ab4a9183ae2a42164c1e9059132f62f3910895bf34042e742f583ae0bd4548ca9103ae0dec2c686050b4e2a3a17ac699029e0bd4530c6931d390bd634c85890af60ddc1b482f50ca2199c304869485eb075c3208a60829f15ec0eb83690cda053c32886590b320bd431b864115be31e465e816910b2165a65ec1d510c2165a56fc66d0b060dc42e781d515be32f40b58ac0997b075c52b4adf83aa075c65e42f5829e160c1b8866d0b9e07540eb82f515be32f60bb81710ce6286a56fc66d0af60da4328862d0cb2076c0eb8a7315be32f40b588bb0862109c53885df14d52b7e49d84c305b2160c1b8866d0b9e2d6436f84df09b6204e0e5881294e707540eb8adf02d629ca5acc1d503ae2d6265ec1db03aa2324218842715ba177c56a493b83aa075c0ec893b02d6254a409c7ef1022197a17ac66d0af60da40a786510c5a160c1b885cf03b607540e5858d06f607643028cbd05ea2b6c48c8cd513ae334c66886df062e0b64261828510261c8c39683c3036206b45aac6d5030e054a17ac1db03aa072c17882f5037e05a45838b0911a22d545824cbd83b6072c0eb81d914de2a4c54888c1128a2a3c17882f516ab1b7c16c84c3050a0f0c409c8130cbd257e5488169160d17360b4851b161106fe0ea81d703b2257c0b48944829f160c1b8866d0b9e076c0ea81d70b1a0dec0978d91196624640a781bf050a1f520dfc1d714de160c1b8866d0b9e335428d831703aa2b6c2a283390dba072c2c6837b037e0f0c41c90dd0c5a17343eac60519a117360e581d913ae076c48c858906ee10c420b84c30cd2334a0dfc1d515b6151419c81d913ae076c48c86dd0b120ddc0e582d905a231e46698c5502ca334421886691b0e18b43218ccd21ba333c25887d482cb16341bd8604829f160c1b8866d0b9e07540eb812f1b2232cc5378cd50a360c5c56d8545067207644eb81db12321b742bd81cb0b1a0dec2e4860119a2173414284310b962d546638165082610640528cbd0e2e1bfc20b87050eaa03940a781be997b12dc2608ccf072a32f26c9c0e50e0a1bf20b2c58306e219b42e78d91196616341bd85c90c0233440ed89190b9a075456d81d714de059466a851b062e0ce40ec89d70dba072c1b48d9304e6365c5ab81f518f1365e14282d5078620b43514d939b06098c7368e1f005a38bc71a4d9183aa))) (q (q (ReplayFast.packedGroup 6 0x1724328812f008214dc36487ef066e109c55785e315a90a9601f8e5b16ce373c0ea81d7054a0bc42af816b10ba17ac097861f1966398a30fc1d503ae373c01f8b6705e2157c0b5885d0bd604bc29b86dd03b62324287893b0396076430d861d02762b5c55d84bd022a0b4430f455f9b9e0bc449d803f16ce076c0ea81cb03ae076442a88bb141217ac29c812f0dba157c30d861d027629b45238509097a0b4408c861f9b4e139c2728da308da062c3ec87d31a9e1cb438080df02ad157e0ea81d714120ce429c858906ee2d64659850d0abe1a6a178c03f16ce373c2c4837703aa075c0b88177109e17ac09786750a6e0ccc1788a1b06161a742afc8211aca1b1c1c6c62d0cd10bc60ea81d903ae24c430d861d0276284450281191b4d0a962c483770cd2373c1c6861f0b561b8c0df803f1cb62d9c0ed81d50396075c178816906122344430855f050a17ac09786431b220bdc30d861d15fe2afc08a82d10549190e0ea81d71b9e00fc5b3816910c217ac097855f061218b40df86730bce173435188211aca1b1c29e8acb0c862c02339c1d503ae076430d861d02762bfc08a8da685e3396c3168dcf071a187c2d586e3037e00fc5b3837703b607540eb837106f60da442c88c1142a17ac1428331025e151417886c7106620e4706873d0ce60c1c1238a3a8ce7072c0eb869d07862a4c168861d14a50bc60ea81d71b9e00fc5b388590bd604bc50a8331037e072c1788d9105ee186c30e8a8714a60b4408c82a58f2e2aa4152461f871a396c6e781d71b4219cc0b488590c3d19ce0ea88610c3d16ae0ea81d7151e05a4582438d871a16aa322c59f07610e361c6803e8b57396c43e8da10c0e16ac2cb461f8b1a0dec2fcc60721ce180a2d5c37b0b1a396c43e860721ce180c66883770b4208842d58b568bd715ec1b486510c7a0e6219acdcf066a334a2f3cdcf03aa075c5ad456d86661b1a256c07d09c6359a1c6c24704610d4e123822c86a305a4529433583aa075c4af42f5891e1f72165c5a10b2d07ae2cc8398836b183c25084668367103424541b1850a10c42fc41ad898620520c7c6c10c69062e1f183cc82f705ec339866f123905ee48d8675125d059608190ca829f24b4073413f80922f1202fc2d5199d010602086730ce22c2a020c6e715b500fe6e781d503ae0dc42c1814f031600fc0bb817100be04fc2e48165025e010419985cf0d92286c419850d06161cf43504165831600fc0bb8171027e075c0ea8165142e053c6c381d703aa16241bb86690b4e286209fc1d503ae062c01f817702e215ec1b4813f02f61ad43268a0682f7053c1b885831a063a7209fc05f03ae062c01f817703b607540b888b702ca285c21882850dc6213c0ec8931029e16241bb83710b0604fc35b8a1b0a1a0c2c0bd812f0666063c25b84c31426286433386390b2d063e0ea81d903ae24c42c481cb0dfe105c6b282d90d8e281c50c862d059505ee2c183710d6e35ca0bcc1d703aa076449884b70986284c5158a18827f017c0eb818b007e05dc0ed81d502e222dc0b28a1708620a1437181d91262053c0e5813f1436143418586a110561fbc25e84b7098628445098a190c3e28ac502812f05a215b209fc18b007e05dc0b881d703aa160c1b885cf0c12213c2cb405f831600fc0bb81d703aa05c4427857b06d214cc29b8a13025e063c0eb818b007e05c40bb81d50a6a283c29b812f109e0dc42c185e500be0c2c1828a1b140a301c35b405f807e062c0bb817103aa075c29b812f0a6a283c2f58a03065e17940ec89310a66284c5158a1905b215740ed88b702ca285c21882850dc605e40bd814f0b12072c2c683610b6216cc383873b141627fc1ca83b9035a00f402f864f1cf2039c0ab820b071a005c7148d550f5500fe2c6837b0c0a075401f818b027e29cc0d7c5a715b906b636685890af612aa0c7c6b50c9605ce3228596827f05cc0ea803f0316075c0c781ad027e14cc29b8ad9145604ba0b9c1d5007e16341bd86e302e506b60ea803f031624ec2c48377096e2b6433486431581063e0ea81db119216341bd843102e504fe0c581d503ae00fc504850f03961fbc380882b0fa604fa0b9c60515b904fe0c581d503ae00fc504850f1276053c0ea81d714120dc42c187a315c21adc30d8ad7022a11c201fc3710b0600fc56f803f029e2982020c3710b06340a01fc1d7031605ac2c6837b007e1814538403f807e075c0c5816b031e06bc0d885c903b6075c0b588bb148202a421882850dc605cc0ba85391276072c26181ad0fde1bfc2b8877d0eaa1c8c12c8d5f01ca16cc09f891700821bea0d6c1d70b1216340d6859b0b620ec453341af831605ac0eb857b06d206ba0c7c18b02d615ec0eb8369031e06be35a862d035e29cc0d981ad0c9a295a0d9c18b1276130c16c81db03ae05ac45d84310dc614e440941af83ae05ac0d7418f83b6075c0b588bb0a7224ec2e485e70bd629ac05581ad031e06c653981af9b32295a0c7c4c3031d06b60eb885506e2160c286850914ea29b44e986b6831f076c0eb88bb08620a1437185890396163437f85710f7e1c8c1fd80e50b620e2401e83b914cd00fe0ed81d7031605ac45d885502e605d449d814f03aa0d4c19c81b1035a0cd40978a4114ae34a46cc8a7114e610c4256803f008e01048658a210ed232f40fa81eb1ae6) (ReplayFast.packedGroup 6 0x207a227c4e300fa113a286c50d00d91ae635c8694935b123c015839286930d240e2495f84ca082a4a8d11102be1354036409b8136027c2968ae89277120c2e6492f8752120c2c543fd86a2163c1fe83ca925b100c1a847f181361fc4050491d85ca132c87c491b820a2466247802b21690596015816491a315fc20d48c1863208c2124c19b0492026a1f0c047120d0f7619d838086a30f741f0416b82d60d445028171157d0d460bb835082d7291c62a816b157522ee2bf8d531a7d223e18f8d2090fb041c14f4861867a082a10cc381057a0862240c5730aea120242ec57f0b0a120242ac6cd0d1d086610c8208904b15347824815851603ca409c265197d204665f838090170994103444d820a11323ecc405091635741e547d5a12a424a3dfd07f16fa0e4a3dcc51d0a4a0f323dac4cf0cc50ffe1ff83dd07951e8e1c98b7d08a11e8627c8c31135a122a39fc2a120f61cf6177825304651c7e1248cac87670bdc27283b287c30f842c74707996e122a37ac4f91862062c1f0888e8dcf43e487d86b789960e7a227c1fb089d06b60e881ac831312f40c4405f83a6017a351c02918511a860158c3a8d3b07344a8436b8a320daa346c42319d115e610b85788d17074c6ad468580fa33120fec10903f91a0619e8ce08ce703e4412465f89821ed2329c6e10e3d191e1308c988c8732ac6ac42a58c3a0a920d8c2eb0361089601a8d8a844708941ba82228c43091c677461f85be057a30ccca904e1185e30690e48bd7183432945e784ca32e20f7c02d03dd179628d87a28bbf146c3d04099864e02622e6c5a319ad162e2d1858a8b7f0bb450f45bd85da30422d6c3410d1916ae26a8a9a8adb14bc37a455f848e079a28bc209041608541098d0c8a1b0ba40af4505887203c2281c32909bf149c2e743358706446218bc36706ea0b02185c5050ae6140a178c49507210a9619282e7053716a42be866a8363133c3354191863e1a142d4417983a20b443cb4173852e2a7a097c24f03c5036e01f81d503ae28540ea81d703b622dc06d8431084e285c0978a0e81b707540eb884f0322286c28686df02f2076c45b857b03960da406d85c90536177c50b81b10a66284c0b985e50ca21a2c2cb417383aa075c427859902e50a6e06d85c903aa075c42781911436143436f817903b622dc0e58a0f0a6a0a6c0d88a1683231a040c8429b83ae0754427857b06d217642cb868b0ca2191c50340db82f207540eb857b03960da432c866d0d02286c36f850d0536283c29a80da853707540eb857b06d219643408a1b0a1a1b7c345866d02f2072c14d8a130a66036e3f7882b01b50a6e0ea81d7109e165c2bd8369037f179432586b483230dc42c182f10b51062608a815382ae11c43e98734825f16341bd85df0c05010633a856c807f373c01f81db03aa072c0eb81d91cb62d9c1528041066a1b8418581bf10fa2b6c4eb891905e2130c097854502a60c4c187819103120c5c5e78c5519aa18842df8ccd19860a6c6ad4153808207540df8adb03ae373c01f8e5b16ce21f4178812f06720a9419a81d913ae0b640ed891906161b840e58153179e0a0404484da82a701040df81cb1b9e075456d81db12320c2c0ec89d7054a0cd437082d903ae00fc72d8b6710fa0bc409783390986054c66885450b7616f42f38cc30a361a8c215894c837f0c2c1528041066a1b8401f8e5b16ce373c0ed81d50396075c2c6837b037e05a418482d911a22184178812f0666169c2d584df0bce36442e687a3104220b43018d650786172413d86c9156e15042f18af689bf373c02081cb007e0a9419a830b061206fc16c81db03aa05a446881d71cb62d9c43082f1025e0ccc2d385ab0dc216e42dd8af3154e022c14084db9de21bf2185c2a500820cd401f8dcf03ae29bc26d8307061628ec54985bb0b4e16aa26dc4db03aa075c0208a151b9e00fc72d8b6710b20bc4097854514de0cc4152833503b2251416c84c303b6230437081cb09be0a04142855f147616ac2f385bd0d3a2a0c39e842b0a2e1c0226fc6e1039616341bd83cf1aca1b242d385c90b59136e0ea81d71b9e00fc72d8b6700822164178812f14de0a9419a858d06f60bdc6c884df09b6169c2d6c6030b55157e0eb81db118229bc6e7803f05020a1451d85bb0b55137e0ec81d7128a185c30c8a8714a604ec08c8d9c89b701040eb8859054a0cd42c4858d0b2e166c2d683b114fd0bc62bd8369035d010601f8e5b16ce373c2bd81d503ae0da4020817102ee213c1788675025e06be32c81eb0ca1010601f8e5b16ce010473140db8a1a1a6a020c1d503ae0104504853903b622ec6e7893b054a29cc26186e10396139c26d80db14d210ac380876307a5036e6e784db03aa075c0208a090a72076c45d893b054a29cc26186e1007e072c0d7880b10221cf43f7843114e216e42de8b5901b61a8a0d7c0411b9e24ec1528a7305b2130c01f8e5b16ce15ec0ea81d706d2197c31685a70ca229c409785b9196501066e7893b054a29cc26186e1007e076c0ea81cb02d6143c464804116b20bc427384df0abe2b4c2dc81ae8abf10ac04587010ec60f5a178c03f1cb62d9c731404183aa076c6e7816b1192143c49d82a514e60b6426186e1007e396c5b3857b0396075c2c6837b06d20c5c3518821104e20ac2d38d650e7e2b7432f86030c5a)) (q (ReplayFast.packedGroup 6 0x184103822504320174118824b1ca101760e682ef06360bf40f08e0b1bde370c6bc8e0300f2139450b405b868a443c1a282df005e016c52082630581015602a83450c3e15d40e2405b817a03ac408405585be25f472c82df039e074c0e6805b06c6067c45b884f00aa00442de805d064a04c20cfc05b06460cac314862b0c0e135c566405b9186016c0cf81cf03a6073445b806103ca37ca02dc1cb062e073c0e981cd00b622dc4278a1e80b70b7c02d823f171a235211fc23f01da027a46ac8c303960c5c16f88d50b2a181c11981c906860b0a46acd210c51086e11e821b03c5230e16f82b703f2325c160431785be16f402e82b703f20c5c16083dd068608ca02ec6270c16043a02dc2df039e07340af85bd0afa016c0308d551b1e27fc2db8a1880b7017402d81cf03a6073445b806d01321dbc117405b83a6073402d80550b7a230c46585b711a9017616f806300ce01744a84d55812a06826a9c32707020a3c14880689a17168c56b4a1f80aa004248ac4751a150f7616d83dc9003042486546339002420c844802d091a18cc48a437f83ce078c151820d143d04ce09981370a520692134c37f0021060e03c81010305097e134825e9a1b34346a7cd4f09c6139482d4d4fa0c2139c8284d0d9fbe3f542708fd295cb2b947e28fbd09c23eea572cae509ce139480347f5852e078a185cd0d0615175e3d787f50bad343627f851f07950946148809304a1084e1098d0c9a9b031c520ca410195349e1828d26840b00d41024d2d8a5e06922b6c56d0a5e2c340d24d298a5a0692693c2cf079d04ae0958ae89a33155c05f8f049a1b08f40f14d0b8c161192681c29d0f0242241784d0186860a341c04cf589a6198a372c3ab0dc933a628e84c50a8e163a670c4d705da19a266cc4e5151d335e0398b928e3343a438c4cd5856a0792669c2a316a72d4c3514cd18f561f3c3d142198b42086227ac61109e907e601881f88c9301ec32441898a2a062234ec6dd0d39324e1c285b495af00c456b4053802a014a37ac6110de915e61ba857892bf16744af46198c3200d464946b789aa1ada667c38500211fe62c987f893af00ac24789d6999b0e0c8484cc584ca167410347f988b6089438d826d06761fe2661c385222d32f668585ee84bf097c1c04cb9852e3532659c60906692ade01c8c93156d32ae352868e940710144d4426d8b4200d41318c93140609b2654c38521211cf612390d4838710140e146fb80521bec45e873d03e52bfe0858afe8de30e0c3784c99a1f215f40d24c7d80521ff2136c22504c609b46524b59848e08c42e285c307be0642383c407006e1c1a585c385105d0de6203837885770c9415d45c78d4a171a551cd0b1616091c35285c28c8f18245ac41f999b2325410b81f9047a191a48cc97b02ad09b615f826d041505160e681d10289206e27083ef1231191e32383808cf3427c40d829f154619e2165c6070595315619d83009877091c515424f849e4352614c4e3212507f60d581fc9823249c0c746f78b221a945b3869118f60d9c37b4a7f94fe08c240fc22f04ba31ea33dc81f0cf5303e126845903160f8c34385c6825f1c7409782a3041a42a414e4c0d849a0f8c2e241278f8e049a603c00f22112f16012807917271bec8594ad38d4a2b4c5b34b7da10642ca5adc3af07412d66352862896af1fac883838096ab13840c78a7308a12d4600e814d028d233e00f88ce968f091c0f14b31848e32ea585c621048e0dc41bb8b46830706ac0c148bd805222f2584c111021d2c1e2cf800f222d2a5e03d8a96960b32040f34b0185ee279a579c079004606ac57984608e0f0e8c38380d895ff139417b8a8f80f2008c0d58a8f08c120d67428b931e491dee41a877b04ad2bde396883895e743440a44aed89ca0bdc37547eb84861faa56bcc9515ad2b8613286428e0f360c20387071aa12b7e177823295bb091486a4adb848a079a56cc6270a07140c3124ad799b22b9c10b81f90412079414383431ad60e0222ec45d0b2d2b566b5804295a71a3c565c3410d692b0629583ea80a700740294abf972609146be4abb84860ac615881e6956f098c3214aaf8c52188c17389ec9553006c6ba4aa38d320a8c3144a9b804a35d253acb0d14ea116227ac58f09ea11d422f4a938df62c8250bca1705412a4627187cf0f6e1f0c24180d907da424a538c02914e1086612d8218925b01d4775421984c208621fec92d09ee13c41fe4a8f8e4a060a53fc22f14eb0bbc32b4a73a192201a496c48b125a0f32537c48b14de0f2a538c0f714171da43c38411941607ca1bfc00b082235bc1bf826b019e0cfc6c449d3801610344e94a6f878e31f465b85cc86e715f42c283e506e529b627e86968c930fc43244a6b83563cda534c79b0e2d299e7d5810d1ebd298641290f71a321a5a529c451148f05240bb82a0946328c47844a118356284251dc14b147529062ab81c494770ea40374a31802e3daa282c31d064e08c214ac06b00de0a542824a2b9e36005c7bd4a219e46005c7bf4a1f946207c250bc1830e8a1e1a50ac4cd09a22cc2509c4950d41284624a8148941f11cc22f4a0b8e7a0a82504c027005a3d12502c20b05ba081a4e9c9d309151efe0a490d115d61e9c3e387be93af00244eb4a03857a082a4ebc7ab0f9e1efa4e9cd6f04d630bc067481f8f12) (ReplayFast.packedGroup 6 0x2741c8ce5306b3091c6fa409d813a35841c883591b62020c6c081ab1b9d0e461c881db03aa075c1cb8a0d011223321cbc1db03aa075c047808d116d0d562738354872b12441d3439183b607540eb8aab1402022c4624085810a36c20bfc023035605fa1bdc039199d087e38c821e86b336c42bd81db03aa0dc42c18369060200fc26c8501079608cc1f682531c5a373c731810305ee1bac6c08c8b1b06384c1ac8e2e82cf044c4ee40c79b9e36041aa8db0810b040c716408383b60764042802f0106031c0b3839700d5059e0ed816701090d6601680291b6508ae0148e00818f185406383832212396a063ce2d03b60754042802f018e09ac2c6837b0c06322c1bb85c107f6159c1ca8221221242e45ac8e1f010a076c01781d903aa01ac1d483fb211603dc2b380c704a6020c1f68359072229c411590c919e200fc2098e748ac30e0c88b439587f6445a1c8c35706b336cc1c88afa86af00a453f43178b3e0e62042c1db03aa322c1ac8357006e03242b0831706ee0dec1138dad06ee076c0ea836903b20b044b78a9d11b605040248b4b072a02122b0c37b06ee089c5a38e5287f70e1400685668723247c1c88db686af0d640ed81d519160ddc1b482c106ae0fea209c4d91b6613e47348dd3092241fa1accd3303aa0d6469a81db191634e4014857b06ee16341b482c10ac2136427c8d430b66350431480cd07da104c31583930f4a3a9c849462b9a66120c24a86171a9118a60ed81d5191634e4129826b20f6351c3b483ef0fa9159e2bd81db03aa16340648567018d16ce699802903b6075401b80c9018e0fb412981f321e6424a2b0cd3303b607546458d391a760d6469a8101005200fc17782a10f02422484185611a8200dc32b80c68ac3076c0ea907b04a6031c066800b07da2be441843599a66076c0ea8c8b1a7200a41bb836903b235140828359007e0bbc1608d3b1a6a0a843c485611a86360c6a0848f19a1158608282a10f0e432403e84e30f86285c0a089ca86b313646a28d330af6160c69a84fd1b0635041ac82ef0fbe34ea1accd331b06350424781db03aa322c69c84d9005208cc129856103e501461ac8050837306e40f8456f87e630a22b3c26b08251586852907e8a5328b449a8119146d0fee2c483770b1a0dec1dc822701090fe6308838721fd0f5e449829e8723123c24a8e8e86af0d5c720435d802a0d6638686ec86af0eac69e435582022a3a191c58d0b0642841f2431d8c1a215218bc20f1bd90b7e0828cd885230134454428b870a422a143c10318f9097601c8a0284a3240405888ca849714bc0d3423f85d608e614782268433153c25341cb899e1fb2090c12102bd067e61c839082f719a44f684cf08c504c62c38d17122a173a090c4cb09a2118a08fc4c50a4e163a076c3250b5102662a086dd050a172c77a4095877e142c380876d09d5024e1c583fa80d3182c3144059812a34a202ac1cf03a2074c02a8069112e024c02c83450ade0d741aa85610132346488781c51282029405e854d0ab224dc4a2848b128e17441f48257127e1df41df879307f10266074811e80d301640348345221e071407480bd0ae62ad4119406980aa07440e98059068a02640768131115a048404981cb00d20b740e285590aae032c53c831d195a0cac0bd8e9a82630d146164121823e0162076c02f221d026602c834500aa072c04c802f023d026603482dd1aa5024e02c834500aa072c0498459046608c4143824b07020b8416d82dd024203b404c8069001604ca04cc15b03a2074c4568099034e22941e685730a5214bc0e3862b018a229c1df8e8282430d140e881cf03a6225c076c0bd0db615dc0e3409380b201540e881cf03a6024c125824d024203b444b4121868a06942b981c481db01641a28093049608ac02a835d06aa15840e881cf126e047c05280bf1282071418085590cda251c2e8877b0d91024e02c8345045e024c07680bd023f0d1488740ed80aa159c1ae835703a2073c0e581d3112e227418e8b8d07ba0b8416e88a11162226c11b877510521d842d988b3115e14bc2dc809f0349024e12e910e80b301540e881d3039a226402c8e51023e024c0e88055039e0734498831d03962e341ee82e105ba253c4b1894901da252c12381d1039a258c0e789310b6625842dd8ab90c56381a076c1d1039e0734498831d0ace0d741ab82370eea20a43b08d2d12c9024e0e88055039e0734498831d03a622642b7856706ba0d641ab81cb007a01fc07480ed012a024c5868b8d07ba255c4a5825305ba1c7411c89490eee1dcc3de841d1af20f5c108802500f607cc02ed0eb0165016609081d300aa07340e888990396073c4988c9704660a2c02e82e105ba258c4a485b70b6625544b080590bc234c2090c1d300aa07340e888990396073c4988c9712a6259c09084590462017412382e105ba258c4a48131033e16ec2d98960833f07340e889650ce2382a098c1d1039e073449883270262056c349413183a2073c0e68931064e34b2090c1d1039a01540e581cf1262074c44c8c9704620174193825105b6087202acc9700a9016e16082c50b42081a02ac1cb00b60b7c0e781d3039a0154427883b00ba2e3408fc291184d0176119823105160c9c1c040558396015402d82df039e074c0e68cf90062072409080f7021a047c16288b70b42))))) (q (q (q (ReplayFast.packedGroup 6 0x261c211806317511d76194831f064a2e9c198832b145a05a42bd811f176615445dc86cb8cea1b241f984ea83270c94194806117620cac5168515032613145d74497864a0ca40308bb1063e2e9c1958a2d02d20db418181950222125c36b8772892f0c94194806117621b841b6857b023e2ecc2a88bb9092e130c2dbc6d7130d125e194831f064a2e9c33a8331065628b40b481cf06060dbc36586530d922eac2e485cb176a10962dc860080c30ca418f8325174e0cc41958a2d02d21b840e7836f096a01843aa84970dfe1094210876e85af0b5c5d5449786de0c94194832b145a0c7c5d38169066201843ac8795096a0d8c28a850f175e2ecc0c9857509a213344c38ba902820e2c24b862d0c5e2ee433f865083270ca4192832b145a143c5d9850703260752030c1bd03760294055814111d6261c079806100c62c442db8ba88d97073c419883721b61d743f78197037a109c03f80a50ef5064e194831f064a2e9c198832b145a05a4181836f0a8e152c5d88bb90c5e1e843658833106e436c3ae81bd03760294055814111d62e944c380f10c3e01fc08881928f430ca4192836f0b92172c3018bb48ccf186c333479382d205c45528bb30a9a071a3b7cbab0b7b2ed416bc5b912fd02a65d3833102d20db40de815f222216f425784d5176e2ea45d280a911d601842db8b1081531b845d3833102d2073418180a9085e2e6438090db032e035420b82d70ede2c423bec4290e02436c0cb807f01161dee07888ea8ee71dcc4c38115175d1dce08d811313251db6054827b01c91d863b0876d15021424541476d8a16144454347618a2a14642878cf68e3b15640e247198a4a10ec0ea4097887e025a379ca9d12de05045a540938a76024a28ec51d0ddf114c27f46438c7e27b2218c4310c8519c61688670875b1de41d64655823219520aac14102a9195621782d10ca90d0e08581091f95001e1a180068db72af44f34693841e3d9a184c30906260c3c5d34681889639340e0467389e20f32338c11902ad19762e486c88caf012c07346538a6a108404a462b84fa2442096c12d022604545d78ba9176a0d6e267813f8b622eda096c4af0b0a18ac1ad803d025a2fdc32b86e301e603d403f80450a7e14ec55680bf17d904b601e84af0b0a07442998653025a15c403f875301ea1b4c09f88ec8ca7052c3718bd117f205c4267813b1b290d6e25781d10ca614cc32e85710dc60d6c5e8866f82e204a232ec7530e5a1b4c0ab82d1174d194e257857503a22f3c5d98bdb17ee0b44371812902ae05a439c872d154e1c1434681c717da029405f88f70c870a14072462b895e074437082d90c56055c39b870b0a662f6c2d88bf68c571b8432e8483095e15d42c2803d0c5601fc022812d0a7e14ec556865717da02fc079462b83a200f407a862b0c86195c28785330cde1b8438090db0ca6044c5d4804911d5194e3298141032a0714553466f97be012447d465797b6012447b46438c862f7421888ee8c87012421688f88c572f6402488f48c5315245114621804a205c0d590ec82ff03ec00b818702fd170601485c08baf00a408185c183e6434c0a445b387e6175c1e2458f8a5e0cac574458d86da0b8c099434f821601ec1f8834e83df1bcc0f7458990fe165a003c00715a9097e003825e823f001c08f4583800e34022bdc00719d10f7600383dc8acf001c5ab4517800e2b8227ac00714dd129600384f487fb001c1fe4413800e1e821a8c00706a10fee00387d8872f001c28b4391800e343a1c0c0070c410dde0038a7886e3001c65b4369800e32921acc00719410c8e0038cee8457001c34041ff800e33ea0edc0070c85010e003804283b3001c4ac41d7800e21220aec00702b90756003858e82eb001c1c0416f800e00dc1d08ce90915036e40e86ef102d025e04b8d84818f083402740c3861a0f0a04ed0cb0f0e279a042c61108bd020e61c8148807f19cc390811c800f35fc0618083010a001400384d9007e0bbc04e8db10b1a160c6b080131bea38b469e8d0903ce325411782a31c26094c11540839b9e35a400384d9013a07540eb83710b0601d403c817502de35846c080db143a0f8c04185cf1cc619bc50d40c39b62076c0ea80290046384c6458d80810b02742c68583010a0c8c1f34085810a0fb45b58006810b160c2c6809d1afe0f9c04280090f5637d40618e4b1b62031c6c08d83135a3902063cdcf013a36c42c68583018d030e6fa85830b1a02746d88dcf01863604063c1ff04a6342411740c38b06163404e8d7f07ce0fac6fa808500121eac00384d9007e36c41b883691b06390424581171cbe183c604848308ce0c040868aa2800f0e5c0038e4b013a36c41bb81db03aa075c2c6858306d201fc1f38dcf0186005c0098d9f1bea34f4086828b192a360416081ab140e021c46340c381860dc41b4823105de0c0404180c68187160c2c6809d00fe0d641f540078722160c2c6809d072e01fc1f38db1020a11242c4857b03b607541fd8d831c82129401580c303b2122c06480cd000e00d412986ed1c26420c83d41d99b62123c08281db03ae0fb41e38c891512020449440c38b06163404e807f07ce360c2c481db03b2004c0618d3c87f70e5c6d881051b02008c1fd80131bea38b469e8c9506fe384a1fdc0c705de08c2191c3231af90e5e6bf8d60813b) (q (ReplayFast.packedGroup 6 0x2f42b88423085a2eb45da815d0a9216e45dc8bb30c0219d432e40bd864a0ca41b786e301bd029e2ba853106520c7c1928ba706da12e425f84b3175e2edc5d886670a8e15443168bb3177219d4363408186060dbc3a982d3032e09f403f80a501e1019e16081cf0a9a15642ab855317662ee45d68bb10cea1b74199868d0f220bea032c32506520c7c5d3832b145a0b0429880611752073c1b6842f00ca019c4c384c101022a942ac85570aa62ee45d68bb10dba0e2c1d6870a810315d42988573066202040558bad02ba153c5dc8bb10dba050411a4081837a1d6c3aa87050dfe0d7c072406786060cac1948325145a0c7c5d382c100c22ea40338195022215d430f8ba480cf10bc5d38a2d058215d42988573039e1d243a980c51aca1d0c0aa8aa501562eb40ae854f17722ec436e84b30ae101962ba803d009243e44c3406186560ca41928a2d063e2e9c1b6830300ce019447580bd03aa0b040b48195032e044403f808b1756018401e81630ee6120435883ea80c30c0c1928329063e2e9c1958a2d039e019c03288eb017a07541608169032a065c040808b1756029c298836f00c22ee42ac815d154a2eb419881bd084e1d6c38284310eda2ed45cc85e108490186181832506520c7c5d3832b145a073c033806511d602f40ea82c102d206540cb808101162eac05385310dba035c2a6854906e22a945d68bb11ae201842138755176e1bfc25884b7175e05ae4c3861b0b7d035e181832506520c7c5d3832b145a073c033806511d602f40ea82c102d206540cb808101162eac053807f0a622ecc33a80d709d60ef41f486b10d5a3f9a06bc329063e0c945d3833306de1f8c3cf8723106e10c43648bb50b921092053c01700fe075429880d702e62a942a685590aae154c5d98bb9175a2ec41998675014e05ac3f187911ada0be20b9c1d50a620cc40558bad03ae05742a48bb117722ecc36e867502d61f8c3a1879f05a61bfc41b81bb09121b1a0b5c4e909d6112c1de86bb175d05a65d38a2d03aa0b0429887491aca1d543a180c502aa2a9419880ab03762eb40eb815d0a922ec45dc8bb30cea1b1c24884e882ab14c42a685590aae2ecc5dc8bad06661b2a062c7490e861d546b28753174e28b41608531039e05ac5d8827d154a15342ac855717662ee45d686dd066619d4363842709d212142b840bd864a0ca403288eb065628b418f8ba706060dbc1b18575095e134c26384d502aa2edc5d8898705b2031405280bd101a055c045873917561c1421880df976a03762dc8604818b1e4c0ca874d0e6e1e140e38aa4817b0c9419484d5130e134c5db82d90dc2131c5d8832b145a05542578575039e0c7c5d3836d06060dbc1b180a5017a037406f80c5025305a40ca40c58e9a1a7c86d873706c21c043c2832f0a762a945cc80c5175902f626a8987008e2c4401e815503321d243a7819d0e0a1b545da8ba51aae089c66d8b9903d21724197827b04b101961958329064a28b40e7831f174e0c0c1b7836302e6261c0328575095e134c2638155176e2ec437082d9025200f407a80f300fe06643a6869f0ea61cdc3c28aa5017a02fc5cc8bad0c5614ec5da857108420b5a094c2d9025205a60b481ad838a2a92032c325065205cc4c38067065628b418f830306de07540d686d901ea029401e806516220b54207811105061dca207cba7145a0b040948195096e1d245d8875502d50b060b48171154a15345d9428386de06b436c8283064a019c0ea832906da0d8c1d8840f093a17341608ba48507019c23e41ad80ce0754192832902e6261c03f81ad007a01940748b1105aa0ca41928303065628b43848baf063e2e9c1b18793032e1d246b287550e860a0c8878aa4850714c4194831f064a2e9c19881bb037a05045d8854f0eba2eb20b5c531174e154c2a38aa502d609f619881bc835b0ca4195910b014105ce1b6827c80cf0cac1948325145a0c7c5d3836d06060dbc2be852b0a4e14845d58bb302e205cc3a6874f0e6e1c1403381ad04fb018c87d41ad945a2ebc4c381ad014203d20d6c03d00ca1eb45884067945a2eac0d68ba7176605c405188eb011610ac033813b1dd9019e87d803d00ce039c1418b10835b04443b981630b5600f40318b1111d6022c215828301cd05ce0cb8195011604443b988eb00c6058a0aac4cd09aa1dca05dc329064a02a40308bad063e2e9c198832b145a05a437081cf10da0c0c1b785070ac6145428c850f175e2eac5d98549078e15ec0ea8bb109a213344c38ba902820b640dd87590eaa1cdc1e78155007a012402688eb162203cc06080bb00222e6422b827d09f62ed434181730b2d02a61948325065628b42bb8585015214642878bab1766076421e84968153107c194831f064a2e9c1958a2d02d21b840e7836d060602a43ab875521b61bfc0ca84b5098604442db8bb08153107c2bf8ba7066205a437081cf037a02a486d8701097e12d45d48bb103ae110c5d680ab11d502a65d3833102d206f420f86e10606065c0ca81110152261c0d680d511d611142218497976a064e2d88ba8827b2e9c0b486e1039e0c0c5d784bb0e0215c486d82d3032a0444054877280c30ca418f8325174e0cc41958a2d02d21b840e7830306de01845d88193092e1d2486d8d650eaa1d0c0de80a5015623ac079803d0eba2ebc25d813d0e02) (ReplayFast.packedGroup 6 0x49209acac9026904fe48e8134827b132c09a412d822e12543d38805031d04a65a7846082430d3438e40e7863e34b2072c29705ba05d2070c31918a9037e3a88089029d037614b85f9183d035e36685ee818b1b74182867508dd02fe2a48418817b0c0419e822e81770d2c32840a986760d62053c31f02e9028e21784c100920b440898e448117022c0898eaa81330c6c04ac2ff02e9020630584790d79019e2a084230fdd01960e7851b129a1792030c29719b5011625c89aa80830ca4192832b06da28b403085850082019c194832500c201144758041175e10fc2228bb50dc610e4181836d063e2e9c1958a2d00ca14542bb841f0afe073c04085710e161d4c3c586d308d62ecc22483cb09f90206194832500c201144758439013101160208061064a0ca4195831f174e0db418183630102011404a8ba9086a026204ac36306060db4195832506520c7c5d38061008202040228a2d175e145404a8793032a1d3c3cd80a7175a10cc05140a7864a0ca429d854317622a9438a8ba481472eac04587a8812b0d8c181836d06560c94194831f174e01840208081008a28b4052809501332eb42a0853b0a6a2ee45d88bb30cfe193c5d24095886610dc5d58bb501162b8c3af4045945a01945d785150aee107c0e78045176a1b8c05e404581a228b45d78515083e10f45d580a30116358c022408186da28b42c280678222057c3b94065975e16142ae84b9097612f42588ba9176e261c5d8843b086a110c220864317562eb44758bb517720ccc2e580650ebe044436b40658e9235941c690dc80830184194832500822ed42208ba900ca12fc260816b176d01961958329064a28b40308041176a10f45d58519086e2eb422288eb08822ea42bb841f039e0c0c03281110ebe1d3c3a9870500ce15c434685410a6a2ec45dc8bb30cfe1472033c32b06520c94516806100822ed421e8bab088a23ac04584411752107c370835f176e039c30d81b100962c42032c36306060c94194831f174e0cac5168061083e01045da844511d610f45d5808b0a320db42c28441175202040328437175a15fc0e7885d08fa186c5db86e10ae21a3429a8bb108a62eca032c7530e46065c07080a50f250106030832b06520c9451681cf063e2e9c37180671766143c032843b08662ea45d6804117621a343a986d3022216c442e861b176d020601e804902c6261a020c329064a0184032843b175204fc194831f064a2e9c1958a2d00ce2ecc02086d3022201840328433175a14d421f88eb0a1e1b8c2c2841f0afe073c1b683030c36199c321847f0c5a18e45dc84550666172c090809915de05444c3404186520c940338bb300c201942198bad0a6a10ec5d4832b145a143c3718585083e073c18f8ba706da1d2486d8d650e0212fc5db86670c8618b40208bb880cb0ca418f8325174e0cac5168067176605c42878061083e0c0c1b18bab00ca14cc29a853917622eb45528439086a23ac5d4808b050a065c597874f014a1c1437c80e70092261a032c329064a01945db8363064a0ca40308577015206b2033c0610b0a15fc1958329064a28b40328bb700ce1aa433f8bb9012a2eac28c8081165a2ec2033c329064a01945db806100ce025621d819280cf0ca4192806500c215dc2bf832b145a2eac28c80670dde0ca41928bb700c215dc4368363176202040d78bb8810312d43718061083e0cac1948325145a073c18f8ba7066618bc29e8aef0b62172c5d484351759019e19485f700c215fc2e2852280cb01842c2836d010101861928329065628b41b680610a2a2ebc0328bb7099e0202032c329064a0cac51680610a1e2ecc28a8baf0a322eac2ad850706de02ec552854d03aa13340c985bc80c30ca4192836d00c22ea40328095176a019c0ea86b30cd604fa033c329064a019c5dc8061175202545da842d00ca0cac516831f10da0c0c1b78363014e132426b8bb1130e04b433f86510c7a18dc2cb40a786520c940308ba9012a04fc5da406786520c9404a8bb500ca01845d480a703aa0d6c03280a703aa0ca41928061175202545da842d00ce0cac516831f174e0c0c1b1813f095e073c26484d717621dcc29e80bd8ae21d4c09440a780ce0ca4192806117520cac516831f174e0c0c1b7852b0a4e14845d58baf176612e4053409580ca0ca4192831f012a2ee405e85e1045902f61b783630cb21ab4300409586520c941b7809501ba2eaa04ac329064a02542a2853d154a2ec460e8ba4812b0ca41928061175210a4032831f174e0ccc04a8bb7097e019c1958a2d039e1bfc6b280bd0b9243743178bb1174a047c09e8c1d154902f61b78602814f10a40e781710cea194c29b877d175a15c4052875305a609f40cb8aa5011602fc475409586520c94436836d06de180c30286b10cca439c31d8ba480cf0c94194886d0dc61b743708bb517722edc1b7836d0c0618142ec86b10b2e18dc332406586520c940308ba9065628b418f8ba706060dbc2b98575058201945d5809500ce1b745dc815d0a962eb45d983bf0792376204ac57506520c941b684b9097e2ebc5db80818c3619aa033c429058214c40e7877d0ae20294169827d154a15342ac855717662ee45d68675012901961928329063e2e9c1958a2d058215d4298857300c22ea40e7830306de01944758067154a0cc40408839014e))) (q (q (ReplayFast.packedGroup 6 0x173c2e485d90bb6166c2ce866d065e02b458f8b37167e024c46c40ad8cda02b4197832705862c7458788d7066e01243648af70ce102b61978975130625ac44d8093884602b419b80930f3a1b22161c30d00e20b441618b8111ce0e2c0248ee085870cbc33682770586121a13bc6dd08dd028e193897716522ce458c8b8305a20c340518b710b7217fc2e785c90bb2176c3368b87065e1b7448240a391c601242178b3905a22c640468e45014604442c78a268383031467082f105f60c0c169832705da18143018a9f0b7216ec2e485d90bba166c0f082cd0afa15d4264830903822dc45c3897716522ce45bc8b19170610a436e83370a7a09dc168838b061a0f0c14d88390f8a0be436483f70cda0ef428041c199c20bc4184832705da070459a8b2512e62dbc58a8b7716e60b4408c827708460c3436e833705361dc428a8b450e6e2894170878506562a841a28174838310a4288832906622e4458d8b2b16762dec36e83370a820702198c51108523fcc1c58b1717022c9c59b830d04ee0b4414d432f8a7614f45c0432992ea25e41c58ff2861307444ba8979071638fa166cce105e20bb43348663159a0db416686af03aa2d14194830903a225ba194c6dd0aca2e1c59f89830232054c1d58e42861310a42988327061214440228289022201fc0d3896d0232046c49943098a62121c5948b3916320c3413b8309082d0c9e25c84c112ed0c262888b488607031426986e906ea180c2cd83b085f7031417682970c0a180c2dd859d05b10b4e06282ed19c225c459981d105a20b4c5ae85b912fe33f42ff827506de0a4c59185c90bb2176c5898b6d16be0c3436e8337079e359429585cf0a820b5e33686c885a70314670897105e22d8425e81d105da144416986050c062a7c2dd85d90bba0b5a178c61b0f690bb6173861d0cc90b6617581e704410b5e5898b5f16da2c8c59989710a82108436e8337038309dc16881c085a70d9c13a837505260a3414c829713da19a43748b2316262d8c2ba84af09ae2ccc46e897105a20c340e9842b05362db4160c5d90d690a6e36e83370a7a105a148c30d0fc90a2628884b90e2e1e6c3d442718f2e08de1ea82368497023432a41c7897a074446c88df11ce237408c851108521b744d541c1861a105a0ccc1990522248a0ccc04b008e2772062c599171501060629117018a18b415285970c0e18e431b863b0b7e07042dc85bb0496180c2e482c106c60c0c1b6831f065619ac2ba84af099e134c09d829b038e01040cc8f7d023604644a141999cb2066408d8f7c8333296452d85110852299436e853d15de0ccc52b40419cb20cac18f830300820a246328a5113763174288808f022a1ea48708198838f311c52e85c9193609c40e38bbe84e3073c4ee89f513c6275421486dd0a7a14641998aee838f323c08982d10a32023c0cc880d0e9a00f439b82270f0a09c40e38ac685130a2452a8a4b14921b7429e82d705a50a2662485150dba14f416b90dd1066436c14481150332023c6224289936a26cc047828885a714442148aee85830a942d4857d183e07042dd829b83c23ff2125c36f06ea0a6a0e0c60506de161a0c8c0890f61031606286650c26165a062c37506da0b3417682e705d60b8430286030b7216ec2e4859703c2184c67a86630afa12bc26484cf0b520644336867d0c221a0c12580c5038231246468c91195e32744e88ca70852046434041c183a22742062c2c1018a0b4c0e081d1138e272c2258e0283830c3429e86dd05b209fc1788c7918e631d44df842902320702178c6dd06662d3469342d98dba0b64364883710720f0c13b82f105f30be4285851117090be65ba850916e10bc636e87ef00ce10a45b785e316490b661998b4085a714f436e82d70d9220dc16c82d3167a2cd428584290fdd0b660e889b085a709fc16982d786663102169c53d0dba1b2441c83c3060e3102062c6dd169609fc0628c6d18ca26ec62985370a1610a40e88333060e105a062c27f18ee327c4e483330a6e074406242c1990a310c5a1827f190e320c29e844b1c0631c419980c484972f0c1258761145e2eec3b98309039e0b044ca8b1b17e62f34026866e85831b7429e8bbd08520b04385899316321cdc026815684972eec36e824b132a2fbc58d8be717e62ec40e8804d0a2210a429b8b890ce1092e5de824b02222efc160c4290dba26245e081d10381092e125807f0a7a1b745df8289885239643d4851114d10a163438d1685070ce436342198ee6086213ec609195509ee082881a847f0ad486a8cd5047e189a12cc02b05e1037e14080de846b166c1cf8719079508663138c190a51080e2c8862682a712f40a942018c1a165c2cf83b883ef0e9410c83a283af14940ea40c188720302003c20903ca081c00381e2837b0c9c0ad41bb89b219220d8c26f0fce0d1c10541af870600e400840f38fe203cc2bf8ae8835b06b475c80131de506b600b80151d5905fe039817e833b01ec65a4197820e1244407907e832b09fc186836083270c641ee41738a9210cc0ea4171847a34140ba416b85120dd41b3836882d3041437641638756014a06bc59901ad057e5868c0d0bc62bd208bc1170e06279a0aac60f08ca118c276849b03a903060608814800f0804101800682a31b340fb85ed0bfa25fa0a7c10702163f52092c5f10176) (ReplayFast.packedGroup 6 0x1c40bc82f1193a0b8433286b102ea0cec1164179861a1b7419b823702f102b602684c105aa074417882ed19c202b46318c6b18d210a436e83370a8206540d384170626163c52741a78a0e14645278c1b0fd2314403f830709b50656088813b02ae0cac3998d65042102b602684c105aa074417882ed19c2065439987350e6e1cb46b287630fa602b4088813b0656069c19b81c7060e070463082198a820846364866d0ad9070621485110f5203c403f80e7189d069e63381998a2211c2056c19918ce1ea404780ac8333071c1898307015a1ea4525888f1899065602684c105aa074417687ad02ae044405681950b1e29320cac4c102ae04440e882ed0b1e0652089c423022506562118a4b14aa044e36e8541051102b603f87e9149a295452583370dba1444214854101e21c2c38b877f0ef21e6c3cc83d307e2095a049c2ed05e2028c02684c105aa074404980ad180a300c5ff8c010dba10a428885410e160a2439b807f011e055c51f80c382221fa2056c04d09820b540e882f1061a3b0c0388c23186a309421486dd0a8202b40ab81110226290c195852f034e01fc11d83d50f2e0ccc60d8c0a815b1b7418687350e761cdc1ea81950e1608ec199851900fe302c0738a4280e33384038830d03221cd41ea80c30475024e26081d10125028e02684c103a209fc13c809397422e745cf8b991746064421485110e5a03c202acce100aa09fc13c898480ab0bc41768ce100aa26944cc89af134226144d184b9059e1b7421485110a820a446f982890666023c4cd899d126e0b845c6405580be0bc41768ce100aa261c4c78993132e264416784290972144436e83370a8237cc144841700fe0c3c182893501ce262a02ac2f105da338402a89b9137a26d44db86dd085215040498df30511024e061807080ab3384167830d0146024c4fa8055138d028e18682cf19c227944e180558dba0cdc02a8270812712e467084290a2237cc7f98df7012627444f882e1071627b44fc4093866e0a6c20b85310a8227a426484aa80970bec06282ed008a18142dd81e106060bc42dc86030b3a17742ec8a9f011a338402f803d01260b3c051804b133e26344ee89e113b6276418685110a8210840568055138102b619b86dd19c2105c2578acd1381028e13f82791735012e0e88ce105da0bc401e8093059e012c66e8bd319be304c0c8830d0e6e071a025c1d119c20bb4178803d01260b3c02581910e6e028c60a8ce517aa0c340e340a383221cb428884bd03a2108405180f11841028e25e81d1059e028c07880ad17c103c636e85410ae1012e0388bd70096030e03f884501e1028e0e8872d014606446738bd7066e030a0c8c4bd0ce1028e36e856b0ce2339a049cc5b13662ff462f8ba918b2315c25e81d105aa09e419b86dd084215042888571082e1cb4189830702ae29246258111111d017e761820f1fd1012e167830d04761ddc3ba87bd0096339c6728cdf084214441ec404b83a21b7437e8337182e304c60a84bd0a2210842a087ee808b023418182fb018a0bc41768ce10b220d9c13a836f06ea0a4c146829913da19a433281e100e215f42ba84af01260b04022804b00be0b3c0c8899f131a278418681c72246028c1534191832207040cc4191842202b40c888ee84230b3c6738c1717ae0c3464181c7083a0b2410841918ce21ccc39b8d65015a2f645f08b9b0a7a1b7419b868b04962f4a056c2cf061a02b202fc2c118b626cc5fe8c5d120e317c5d483370a7a1b74051804705aa055c02f8737060e1a2c6258c570b7217fc1f282850bb6122a025c04b033206441f089b283230b3c0e0898d114624f408d85150321070616780470232249448088ef0dba0cdc3e4404b8096228c48381c111dd012e09d804b02ce316c4d98a4905aa0c4c044870882cf3adc0b38a7b023224f20b3c11b02cd012e09d898d17522f845cd821914661b7419b830f00bd011604680c519c20bb4178830306ea27b417d829303c20a6403886690afa15d4257804500963b0a051c1110b1d01161b382c105260a64049828d06de028c16a804d05860704487890b11fe243429e8337008a044408a858f1171011636e8157008a1ccc4848d6504950b0e47988eb11d223d447e81190ce21b7429e83370e66359402288f1049716e42ff85cf0b920b5a022c4290a2201120e3c6dd066e1dc20e0c2d5061a02b448c81110226163c45f40ad823225ec33840a385320a34149836f04ea0d9c45588a11152227444f82cf061a028c2e485d90bf622d42e7853d066e19b413b40a38bfe1ad42dc88b5114a1b7429e83370852144420b409383a607444518d370756083c6fd858b1bd5023618182fb018a0bc41768ce105a607041ba829913da19a42be8575011a074c0e8889a811b0a64146829306ea0dbc13a8367064e028c05683d10852092c04985fb0d6a071c1618b3f16221b7429e808d05110b0e16182cc838f226c0e3853d11cd0b0e04682c2859b14442148b1d12d21b7429e811900890b0e28884290caa1ea44c187630dba14f4380424b963625e459d824b11c902b613a836f05260a3414c80a3064e02b44bc8b73167623942dc878d0ca902b614c828d05260dd41b7827506ce0c9c04985b90bf62cd45928973162a237c35a82d102320c34217865516ee197c14d807f144a056c17c40938bfe)) (q (ReplayFast.packedGroup 6 0x191c18c86090d4a188c2e185c705ce05d42fd843d1715018e25784d30095016628f854915e1011e2e386470c121a9431185c306320b9c15b80470bf60252025c939009614fc0a089d1138227144e786dd08460192025cac515862b3c29d84230dbe0192023c43d0fea180a01ec5c70d4a170c21e86090c46191c173803d0096147c02381d50a961a4418c866901ba078c15b40478b8e1a942e1843d0c12191c023836f0632180c34885d90b2d011e32386090d4a188c2e1803d0096442430486a50c46198426484d309ae12bc2e3851f0b8610f432382e70cda06443488c1b008e05d454f81930c060cfc2e48c9b0332065452f81cf022a277c4fc89f713d21b7434d80671055011e13a8297051a0a64023819900b233ac5fa89f7171e24ac54582d5009a022418981151019016636f869b104e20a4416878b0e0a11b402c8943147228a452281d1062a0b541e183371519016608a89df132a22ac4bc8089085e195a023cd11008e344c5f78b83186627cc54286df062a0b5419b89eb0bc9012e173860904fa2d9c1a0831902ea17ec2cb863d0cd215d4569403d8d4a1824311864705ce012c257803d04fa05e4334403d8096158c2ae84af0c8e0acc08885c70d4a170c21e86090c460b9c336851f03aa152c2a68547007a344457e8d130d3620846b286690c5a0a0a01ec43d095e147c0ea84f70a8e15340b985690ac60b9c304866d097212f401e869b105220ac382869f07ce01fc2ef8063025601644ca895d13d222ac055828101c5018e53e85970c8a1ba201ec2e719d62fd44fb86e9040204ac031803d1516037c495404b82ce191c15a82b30222171c35285c3087a182431182e70cda062428f81d509ae132433086bd0b2e064434884fd17160f8c2e4859d0bf617740ad804b02ea0cb419f8055032a066628a8513151506560c6846c80ab30cc02a8d1115fa344c5c189f317de09e418a854505aa09da0c6c7d10fae3594415869b1606063468d41918d4a170c2d685d90ded062632382b30d4a170c304862305ce09f45b3834102ea17ec35a81798c7a165a0b3c5c70d4a170c21e86090c4615d40b380ad04f9059e2ba85730b8e1a942e1843d02af1824311864705ce13dc1f386690bf20a3458641538b3e12841cf413f8212138c54b4119857e0af40ba4113827e118a078c2550c41039e33d89e6819704141ca40c98b3e03161c28d76818700dc1fd40a388b208ac58640a1856a04e2038c57700e1027e01780e91a9900fe00a814d01f200fa049c0390b46081a047c08f020e040c7c8408f9f4a04047e7408d81920d24065408b870e35ea036c48d216901560e681d112b5011e0e981cf117d01160068593008d01060208593001a023406180c5063e0114175829705b205d4023c33b10c101160468041001e01140e584d309ae0e1402a80c3001a01bc023829901ea163c0504047808a135c2698041001a01bc046800f0396133c062831f070a015406181e7013e1fa4045804700da003403781e7011d01b6006859305c2160c103805f10c620f4423885105a201b2047c00d0b26082402f886480db01240c44045818a0114061831f0179011e0078137001a01b40f3887310ce20fc0b3804710950116047853100820e1c051804507060ec4062838500aa023406181e7001a164c33680ad0d0e039c3528cfd0c0a17fc2f68207194609d41ba82990b92153c334806d0c5a03c4049800d00da164c103859502a6044c437858910ce21c441f888711060c3416781d3085612c414d4113897204640898429085e21020a9c5110a12222a08cc05f10d5044e36e86c50d3a20dc41d81d30fdd03c6439887710ea21ec42d84b90852144434e40e7811a030c0f38ffc811f075404786a70d5619ac1ba8604811f0104061838500aa075429783870146023429083830762039c0508387070a21cc43b887510da214c43c84b90852023c6a78d6321de3c6426e836a81cf03140ea852f0a4201040078387011a030c0f380a30d320bbc09c8387070a3fdc7fa90011ed62604270811b10b1031606182308147186c293847a80ab14ac02a404581860234020800d0b260bac14b8c1f05b219a4022860304de028c10540c3852616ec30240ad8d9e1b4433483750c05028e170808d052e181402285bb057e0b62049c05f10d1022e006806f10ae2204426888910ee21a4421804d01150236020832505ce0a9430e82ed0cd615f4264888d0b7602340f182b8811b15d42be83870b2a0e1414b860302ea1b3430b833b14d901c620485ec80ab16e41f2404b852e0882022c6050d6205d2020c041018a0bb417882fb0606023402286050c062a7c2dc85bb0b9217642ee859b0b3a0784025805503a20b54260804d012601c40518bab17722ebc5d684290a22044c078807f0e5a1eb40ab80c31459028e17682f10146013426082d503a202b407386dd066e04645f28beb085215040a98417061e0c1451b888f1795054e28c858f146d046636e81d103221cec1b0830f060a046451a888f178d046608c851102a5039e5f881191ed502b626081d105e20bb467081110276055c39987350e6e1cb46b287630fa602b45f4819917e102b619b81c7060a02b40738bc7179210a428880f081cf05e45f187a900fe039a0bcc32b043102b6195821917d501c604982ed05e2028c02680ad1d86) (ReplayFast.packedGroup 6 0x30dc56041c78fc20e9a035c50d00d5070e21981d6834f15542f9419b8a9e07520ccc59d03bd06261958d2c830b0dbc139417f863e137a0adc2f7053d055620081c682a706ac07241518b2204ac334836d05ce3452095c591040604ac3114135806e0e82095c3250b9d02ee019840708060f1c1f180bb075e0e942c8845f09a20a52033c037011a019c1d140598d2a016434740f5811a03d45318367139904a682186c1207904966a8851f062101c6247864880ab013c224812902b610142cd8ccf0796122c019851f00e20f6c02a40c3833602f203fc10b020a3e2a02ac4ff0aea151c1dd839e809f013c02a807f080a166c54c848b09e6114c0c4407f825210142cd807f0aee030c0a981510795030e202843b079501fe03f84050915024627981a680ff056c27984ed03aa1264231860b1f6101567d5804f880a166c061807115ea04947a58f19009e17340e1839f205200cc1d48ed50026034c1078198809f01c409a840507b6013c02a848a809f030c0388125026a3d2c2028af51e3201cc01183d102b6131c12e89a9205200cc76a88cf0026034c10787690e221c4c0278091029a061403f8f78824b04a4202859b02560e8c0e184c70942127405d83c909da04940ea40bb87be02ea095c12b080a056c2cd80c3007200cc24583cb09e613b441283db02aa075424c86b7058e0e04111816980be1bca095c4050b362a6424583cb0f7213cc05dc3db03a901c6038840501760f2a092c441024902ee094815b080a166c0b4839f0876122c279812b02aa02ec2f64169825210142cd84a1093a1264245805502a310f40924071880a01c424540bb817619442f8836712fd01c609a851f0252166c27f854b00e104d620283ca8253056c20280c3026a0fec00c80330826122c26c81511f5605a47c08ee3002a04a20b4caf51e323de47ea817f1e9504a67f08f571f0203ec03c81ab029a04a20a8c169042210140ad813507f6122c26c80330032030c1c2815115ea1f6c7a881ad1fb601e40bf80cb17f63c820a8c169042210141fd848b0796136401980190186054476b90671e9a3f5c00a820682d30844202815b026a0fec0618033007200647bd8f731d723cac7b18af500f206b40b4820f214d08463ed8fb08417205c4938634840f01e4065415b80160fea09bcf0900263b0a09ac405026a2bd4202859b026a122c1ff8385040e17b209ac59b080a04dc105821102b6122c278813484230b94373420b80660fea09bc13702b6141409c415b8b3610140ad4137880a166c09b815b9532104c3dc87db08f504de202813702721adc1fe81a502b614b41e442078d12165a100c2e305d204ea0f7c48d0f81074e03e807b1dc903ae0ba8377005e03ac6a641d180f6432a06cc64f19fe03620e7c10b039b123466841bb890606ea066c48f0291029e19e80a6812f06cc692840d1ade09ac617822f012e03320e5c23309160bbc26c8182838f102c0ea41c588e6126c22f41c182461c6c1f682ef022d06e600a8ec8816b0fb405a405787da01e40118056836312440a4411982320e5a091c48b024630bc38d4113822604e20d3c4ed03a9066600f81b8832b00ac6814191805628420c6c02519ad0626202823481e301e407841518b3205420bcc59d036105c61218170817301ec05c417380f616ca0b7c40702dd059e01b826882bb040457941578212113a0a0c38503d504f601087fe825f003c2cb40a98b3a02a2095c4cd0e3104560838a4681cb041c50b40e3820604ba06fc1031179037610985668167096c5bf40ad80421f1c844848f0ffd02ae245854d104a30bc0e28267046502a6005895f04ca32ec1038a05015208ca044c03b016501fe262813c80cf131c22181d480cb00b40f7406389b2423a02dc10702163f8a024cb5f11c201244ba40598aa22b2a023c43302e6057413e40438d263ada01ec647007a1824352862305ce0c84120817505fe1a44119834b008500f630486a50c46170c01e800d0c8e0b9c02380590d220d1c32082c480b30c6419d858301ca016a02ac51f0a8e0752023c6090d4a188c01e8047070e0e0c25484c91b1a18fc13e4047808e00f41c383850b8e015428f84fc80ab171c35285c3087a1824311864705ce09f45b38319068205d42fd8b8a808f00f42c985c70d4a170c21e86090c46191c1738575008e196c334404b9272297a01ec5c700c609f428f803d0d4a170c21e815703a900f688485c700c609f426c86470d4a1824348831905de00f422485c3087a188c173866d095e135c26984c90cc201942518b8b00b217242fd859d0b3617740c98175065a0cfc0878111056a0884033804b00aa06640c6847080cf3e8c7d98b971f4d019630486a50c46171c031827d0c8e1a4401e83190892170c1738065056e078c14b809480cb135c2ba851f09fa0f8c09a40638b8e1a942e1843d0c12188c32380630a3e152c0ea86610322165a031c5c70d4a170c21e82e70c122d9c18c834102ea17ec023817915a500f6304803d0b2d011e2ba80ac807b1a943048623007a1a54348863d032100f630486a50c46170c2e3843d007a135c670863d0bf209f4146851f03aa13dc58683e6807b00f42418609008e1af432382b506321a9431185c30b8e10f4173866d00ca0d9c1a0833f0bf22a7c13e86690a3e15d427e83e302b60cec0318f9880cb)))) (q (q (ReplayFast.packedGroup 6 0x119402c8161212a1fdc24e839d0736047c05b82370baa03441e885f7088d074601281d10ed20b5a16ec0250206080a148c2ed01b20a4416e82e71f450b7601281d10ed242cc7d7429185da068c06c829102060b72148c07b004a0864148423983ca08e40f342ed8366050a173c1071f1d050e0a18fa3028606d60da81071f1906d606c81a3004a07443b4807b004a1ff40db81f082870bb417380d902860a4407b81b509b20b8c81e414381b20b9c176814285af009416b81f085db036403d828705462d4c0d142e78346036417382e98b360b1481f42e780f60b56669828685870b0c7fe41a385aa3fb20a1c07b20823e8c81e812907e6095410582110286068a16ac2d51e6d0b9603b8ee685ab3ff406c82d50b3601ec7ca810304223fea171c19d16fa1eba170c2f71ea90a4603d82112079036614882dd01b109c61388f6085bb3e8c0808fc885230364148810305a7168c1628fb08523408c06c810305a5036614880d90513168c1c185b481b30a4406c85a30c1e0df206cc29101b208d67a885a30589036606c8291046a008c2d18ad7051108d60118f9481b30a442d182c501b2038483c807b00121edc11a907507e633047f240d98b460e0c0ef901f00f600243db80d920320fcc16e40d981b20fb416eccc11f71038601c85a30426091c07089131609038601c824704ca03844af429185223d1216bc20d168d0a4616b829105b3167c2b04291a0460a447d042d785ae008c7d042d79fd20b5c03d80090f6e40bc3ed902b0d4a40b411b83d119d90b5e811902f05aa166c8189033205a0fcc2498fc685ab182c1be42d39f3e041c7c44291a0663d141488fc6846b168c11a4277820e09da0d1c0250345083e039820e8503009414041b1820a06c2167c2e90b1906460808190859b151c314404f8892013a134c60b04d103e607d80f880ff042403f4199870e0662164c38708b9074e03b81d2858b0e1c0ef42c387060c5a160c1030df5044e0868112857f043437840d98072166c4af80d90bcd0af617b87cb19810a4617b83548513208c75e4285808e3fd40058fb91fee0a247ca82851ff605545838f3701b63ffa142c2851ff90a267dc8ff709c60a447f98f9505123fea148cff705223ee47f98633091a0af2148c00f05210af63e387c2824f18cc09342b9821a422a146c1070519059e1c181668567124448b90a50f850a6e02f8c2a8527138c7dc40db89221f0c3ee87c707da2bac84180da851b01f4139428987de246a142c59b180d08de1f983c084570fbc11b41c5820e040479641bb8e9606ec04041b38b361852032cb2100ca1da4241909508ce13640ce4169a18a1e2420840d7820e035a0aac3f301e104be308822a81af06ac50940418bd641ec12980d70bea10dc02084150a920c72090c38321e1022603e80791259011e023812f1f71011e14280470826324c27c800b0112013c30881e902aa06cc2d2849b038a117c37a8a1509a20484326822302d23e52097c285008e104c27c848b07da03dc044804f070a3fcc79b8f95035603c45098292808f0a1427c812f0916324c1e68c3703660c440f485a5008e3ff2097cfb905123fb414282b3025e3e547ff828d1e6d0a2614282891fda3c2414d8ff2856f153c1ce841a8567104c142428984ce28c2142c0891fed097600986e4841f009400980d30756083c028404f99261844027828304de097213ccfd100aa3f62044c0891f7105be08580ff020a3d72044c28501123fb401681091f2a123c1448a0a826b32c40ba837716fd0226224808902de3fcc09a813682df02247f68ff304f204d618884f7054e101c6a881d9026a05bc2534279820e3c24761807504f10a9e2cf870683b30ebc0ec4285981e3fe2044c0891fda041c7ca82851e6d0a9614c8a0a81133fb479b8ff300f2009402a8ffb04aa0a9c7ca81ab21660a943b4803302c2022476142a7820e2f12152c0551ff609540d580f10bae0fb424881ff0b3e3ffa14dcf3700aa3fec083818c853343243b5848d0f450a56234803d1ff90a4e7fd829197f63ffa0aac1550796122c27b835082ab102c0aa83510ce50a36083802d14161cbc0c8428999a21cbc864878914a50a16016848f03561efa133c10d082504be27c860d07120e14086812f186230dc2458bfb008e099c20d42838b3e330a100c43f011905be09284071aa200cc2c283af07d605bc1d08cb1099606940758283040201ba141c10f19510a0603c8a9284ff007c0128eb284f3007c13942418922090213bc079004a09ca075c0eb06ee44a213ac40309ee122a139d0cb1415097627c83fd0dea062c1e6857504b909c608380fb02023d72137c59109f209a42458c37073a100c25242698932283a023c591038a011c2b986a7094a192c3474047808e0faa133c49f0902117a12ec6b506c60d0435c425b84d608ba0b9c25502e5095e03b8f0284971a9440f4241902e1d9c2c890c70f75018e3a58063010108ee03b8efe844b089422d82dd192e0b12031c48300c5087610e8cca846f30244428cf2846b00e4405895f04ca32e406c85ee845713bc23b40f981f203f47c542218216123431987c7199503861a980e103cd08761f6893a80cb0fd412a806484331ff486582a30ed2079410681f0832b040c0ca4211804a2e4a103c0f916a1080e123837e83af0aa410e41d5879a) (q (ReplayFast.packedGroup 6 0x13c0218085870240ea02ec20101e9013e7f68043809e010c02e808507023eda042c02902060b52033c07d04ad01760278ffe8087013c021809d2061013e027805d07023eb202ecf95009f021402e81030052013c53a806714fe091c0218167020600a40b4880920023fec0c784831ffa020451882c1010f3c2403b8ff4809f02147fc9065010e013c8294087820600a40434067808600dc2038066813b168c11240858086021455b83811fd102160218ab720550176042805d011b3eb41c08f9480bb040c0148a7f00ba023404e82471fe9027602e9052811b040c021802914fe00dc1c1808d14ea091c7dc807d05820246008810d1461023608180291ff2021e0688087058201f403b8f00810f0e0c021803721c628aa042c043156e059c8178fe92056091c125406787960c4457a83db09e6024407a849916b50176021840709f2122a027c04f008600dc2038311024a0f2c13784f3011a10fc048849908e60e841d784d301ea2bd4095404f8c16010c2038379093a019c2768475079214ac557404b81fa3d62021c04b0192010c0428f34808702147a38085009601547a7808500ba012c02a8043009e3cbc17b866d010e3d4c360808f01ce120c7a884d90c160f3461b845f08ea3422027c085009e3d52047c6c10db50216042804b071209e4042804b01923f740428f8d011e01740428fc91f8e040c01186c104aa05a43fd88090ba6169c318408f810a013c7ef4085809603240424087845e08c419e81850179021602e8079009e012c02a8043010a41b48168faf207a023c0128277141603440d582f71c5e05843a28f1d04a605f40e580870169021602e82c7009e012c02a8043010a02748208fa3204604a40d5825501be03c4105824f07da120c019848b07960e8427981d8813b041c17b809d20622da47d9409d85ee041c360809d1f4202ee0128b64813b0bdc02a81ab01ce13642458403034e3c145684085a0663ed482180250202037c0688a21057e0712027c04b0086013c27c8c310916352c1c08c9307d60e74292808480bb010c2d18289058a0384832404b813a012c2cd82c5017d016610190528097012c0218059206e3ea482a90b30ece427c3b4872f04aa391c72481e913ce040c177829d060a347c7e98f17017606ac179801700ba004c3a085c101aa12dc1688cc68097012c02c9027033202fa025c04b017f016482b404b81c60164813804300b2342c05f84831f523f4c0259036817f00e42d185cd1a3a34bc05f8268809706ac080802302922bac3c0804a81c70a2402c902681bf01e408082108087010c02c80551fe9027602c8f4880873fb404e80431ff63cdc8008fe91f2a095401281031c5e036617b8fb8818b01e417b80de813b3fb404e80e30b4642e43058f9c813b027419a860b1e810276071804320023fec2d1837b021a3ee403c82f7013a03147ff409d82061b0404e80e7146213640c58ff88177040c82a8f17031a409a04ec0230139012e580905a8087184406c80e3008e13e41448139021a122c6a58c3119260a0c5308403056e09bc16380850f72070c1f581a109a202ec7c982230de6012c0218f0f030e3f0209cc41301c701647fa40d980b2013c7fa405981b208d402c8f75002e3fb455f8f1481b3016411a80d91462038c68581b3000a000409c41b39ee6005c78940d9957e03640d98fb905223fa47fd81b51e6d0a4614480d8846b043437880e2836b05547ca40e380b2038c0d68abf1121038e06c8611070608d40718f47036a44647a241b580b206d408f424f9d9e00ec0de902300ba094c122822e80bb000c000805d102d038e11a8abf01c50486051902a81c703643088059070644640b980e501c60554127801302423b62127c1211e3908d606c8f371f7208d47f4810d035d08d67ca815503663fea06cc0d90287183c2cf837c827330ec1bf40e59d82004c77f40e39d9a004c78940d981b23cbc07280d90286342c7a28f4700b2038c7a38235000a00041bf81391ea108d677480171e55050e07280d900b208d47a2811f1e8e038e0718f4c823f3ba40098eb281cb3cdc06cc11f1f46047c06c8059049e039468581b51f41039606c824f023e01640a18fa1000a000c0008fb51f1a0bdc27382a11c5e03943c380b1212a3302127c0d900b2093c0da811f05a63e82127c11f00b205ce77d80131d79047e06c811f049e342c811904320823f24273817305d240f2127c291023e036402c8ecf002a3dd481d824f207d0a4608f8059037b3b3c0098f14823f036402c80050002047c068829100b22884002800106fe08dc09cc10d08f21d2c15a81bd02710b5610190668523016400180b7000a00041018fd6846f0014000820986fe07461239064838b3b7c0098f22836b001400080d083473b740098f20823f047c81985a3058a41c208fc0d9023e016400180b71a163f1a0a1c033042e15e42d18ae713f6082208fc059000602dc7608059002a3d8c0868383002200e47e340d99f2a01647f6800320023ee405bc1ab05ee139c0724059816e016479740b780b202dc08181c51e6502de02c8f4701b201640d180b700ee00a477480d1848a0dfa05bc0d903460b547a3805982860b6402c8fa3036a016606c82ed02860a440d183830c22165c16e81d1207a03dc308807b004a0fcc12a82e3216613643b487651062) (ReplayFast.packedGroup 6 0x168c01a4023803601cc011403583b600d40ff402381a60142007cfed02863fcc007800b0086168c7fb8f37015234ac0ed8fff04a63e547dc8023035602e40d88ff50e5607fc874805682ab00cc0dc812c8173138c0d581970172406a0a4c49102b9050e0d78ff2827f050c762412d80663dba095c023003a3ad208dc03320090406019901081e32adc7f986190001038601587fc819b041406640db833e081a06acc1103e5024606a80908067172401940d5892202bc539818e8067027c06a80610066011c0708fe881ab036c04f80d511223cdc76180b501d304fc7dc40d5813e00cc06a80e199663ff206dc09f00662adc05a80db11223ee47fc829502ae3fa400f8ec281b72adc06acff5008e3fa2019c001006602ee0218ff280673fb40808fb901aa40040198f3705ee02ec7f440339f72400406a809f01b600cc03085a303b607fc12983ed1fee0bdc2728f370dd63e5206acfb9013e036c0308101080e122c15384d920023ffc17b80d50541036e7f68ff701b604048008fb911220bdc79b82df1d763d6c04ec07905ee139400d8aa9100211843e787870e4a02742f440db9fda400404f80370202035c5728fb905ee02d44488ab71fea01f47618fe9003e11840ab80db08d203847fe40d7806e101c18882cd061502760c0811b0139027e0008ff281230b0c7ff406b803604aa01ac25307da04aa001c11b030100067fd812d070e05240788fed1f72060c7fa83ef0002002c0868f95012222440018f3702aa035c0be40038e3e03a4075809b06ca093404f837304a6098c0358fe9075233c2000c12d029203c47f681831fea3ee40018001070e00d479b815b112207240da8fe881e3052409680f11fea3fb4002800300020e1c0ce8ff91ffa0b2c0318fe914ea28c201ac00500020e1c8458011026e00d47f48a751ff103c61c380f1001602440af8ff881e33fb40b28f3707ea05847fe8fb91e6e0e1c0ef85a11fd203c47ca416187ea05820b2c005070e422c5858f951fd204dc1ab824d1ff105260968149070e3fb47dc810703063fd41f7807d1f2a00ac0b28c7f045629c40bec17d1ffd060e7dc838709f2011c2458f951fd20fb40c18fff0382035c79b414982920fbc7f690011f72068608382bc833b40047f683ef1ffe124c7dc418d80f60b920a4cff5029204b40c6860f033a3cdc7dc802701ea42e42d08fe90b5e0a020cec18d04da3fb48008fe91f7200b417b8f95058238bc03a82531e122c347fc414982923fb20c6cfed20023ffc7dc8f9505ee023a0c5c3cd091630dc683841a825b3fec7f68f95025a3fdc79b802b07ea123c1c987a7213e434408190b5022a3ee20a1c0131e1504b67ca812d1fee123c0c58ff507de050a0c5c48f020600ac668826d218a1e2439f8fe8830f005c7b8412b80e604aa09cc54911a213fa096cf95027204b40c58fff1fea0fbc0c3418b8cda040c80a9007092a0fbc44a86a1022e1e943d382ef1d4e427c402829d0c6a0c1435f86c32026182434b84d9212606743c741878206246c509811702ee3ee2096c103025a123c0c3900116aa3fd2096d017202a401c1f7812c830f408413d900c82733e54081802b0272011c0c3848f19a21cc47ff8fe91f7206c40e08a6a830f40547f58fbd03823cec1fa80d682733e54081802b1fee04e47ff9001031e0a644034185805a042c1524183808e05f66958fe8811f1254047416985ee060a0b0cf95200204b47ff415b80c63ff20a4c1071f71050e3ee8fb8820304047f780ff1ed104e67fb848d1ffd04ae009821e82531a147dc412583f617a2090c10702163ef2080c0fd02163db207ac3f500f229da070c5910cf1036e0e38cf281ab1b0433d406180c202f67dc83811fad0186030903701aa02f403083431fea01667d4802900b1035603090271a163fd205ec06100864142030c061010a3fb4030c0d5017a01840198d0b070240ac070859f070200cc83380db1f59038e17b906881c32a440708789020e032483440d5817a018455b803301aa167c7f4803301bf3ffc06d8f9481ab041c1c18a910f123ff4884900101930bdc15040bd817a0e0405a40bd80864172030c0bd070240ec07180df01aa02f401983830192167c07a85811ea207ac03040f5806602f406a80df01c6032407a859f0706160403081eb0066167c54882371535018688b8399168e091c2af8061190103d62cf8383222e138c7a2903305ee2a443a381831f41032607a8107006603242cd8a911ea21e243ed82e10541032606480f509c63d3c5a382470436157c10682a313de1e043c387831ea2420c84a881903da30a463d85d10d321a9433b8f5481eb03240128107040503260198f4520620324816859b09c62a443a3902f0fb60484819873d1e260bdc6648f728193138c08380c90ade40cc3d9902f218e234c01e40e381c63d3407a838303d6419207ac59f01c2041c831906901cf0fcc15e40e381be035405e8f4d20560094083807d20ca419c10c80e3157e28aa071ccd5041a0acc7d640e18706442483240df81aa02f4021902900863d2c01281070406417206acd0b017b02f47f690011e6e3e5405bc07d016d03261f98492817b02d41c180bd0b3602fe8848ffc817b3cdc7fd8ffd0ade32cc3d78b7d1fd102d60218ff6813b041c0ad40438286010a01fc187007d013e03e823a8087))) (q (q (ReplayFast.packedGroup 6 0x91c39e8b4703ce0834640808104be0d4c177810b1ea20094856404f8216007c7eb8fad20ca00a466a820d01c642b2009c01301462a5482e8add207e042c068401380b2004c1c0801f00ae035c666903b003e03dc54a8fad1a1a07a402781e5041a07c43b490c908a21244832806500b6019c82c40578702007c02b8d0d20762a5400f810b1f5a013c0f2820d215a07c43b490c908a2123c050404fa0a63c6c02780bf00d9015e1c0807f00ae3c540de90351f9203c47d14057952a0ef400f81e900963354032820d00ae03a485680a19fa20bdc827405782123e9a025cfb101d241ca009c7eb003e044413f803b009640e47a590611daa3c647ea810701a6004c17b80c50dda0f5c533870d054604cc0f2814b018d012e042801f0096015c68681e9016e091c39e8b4703ce028464040b78076007c07581c501ca05cc05b811e81d701b40f2820d0d463eb2036c2a3056a0a1c7d84057877a015c03f903f037a3d1c0368fc919aa0834140404b80ae3b3c78a8f47206a012c1074057821600ec13f801f03d20e04832806504e607140728173023e068c17b805681870fc41f99048817f004c76b40b9820e0f5a050c2971205018e0318132811302240e98fd281333204040c603187e15fc0768cec80cb0ad466a90d50c0e08e411f82eb0a05018e64c9100803f007c1338063003e04bc55f87eb034a0194021904a80c7018c00f812f157e1fac0d2903f00cb043423c80a080c72afc00f8611070e07a404c806500c62fec01681e90102419410181071fb501960978abf0fd60694308810d070e422c1c080b9064603e411e811303c9018e027802d00ca3d3c0318f5080cb04340dd906520d62d1c106806481330e048294081821a11e404082b50c4e08fc1db89ec803f007c81d80778e7a40fa036d03700aa40f200fc01f00b30e0482e401f8202016455f83810186042c036801f1d5a01dc1608ebc803f007c027827280db030c02eced700263c6a02cc10100b201b413a8d5101d600dc2038abf00b901b61c0810b1f5a00a40688101021601641c08fad06ae08f41c18283017e075c04c823304a64194833806d221102fe014810b14161cbc08282c1007700ec05f8ee8820b068c08f81b10356039202cc10b00b1040608081048237042c7d380290406411a082d04b0e7a411a080c1050e7a040482e4105a0be0406082860915ba1cf466a82b5041a3eb4016810082270b3c11341099f6606147d44105821600b410440e9821600b40744101922e1da43b3872f2192427c085848f028e113422882a1029611a426c82ef0276062434a405b8346016c86540eb8fd6075c07540f9855203e40f1816b044d03e611e81710132269a078c07513ad03a6505848f01f1025e04b89d32115015e03c805681af010c06b4071808607da01ac02b00e100ce019803481cf00ac09540d58002046a064c579001d030e1de8060816703c4007407b8a4a0faa036c1050481010679b80c91fee030c0208ff30166011c0368ffb1f7201ec7fa40b785ee039a059c06d1ff60954012900105863e547ff849101a901ee85990f30add01b67fe87db00aa3fd47f690011f2a02dc7dc405182120142020c0c91fee030c074804100da3fc41f8812880db042c1f88027052601b47ff404181d202cc0008ffd0d9a010426c827d1ff10106366859900f60fc41de8389078a19243d7848321060102059cfed01664002074c0e9008e3fd2074c1011fda03a40c28ffe82033fd400081411ff903e6864876b0f4503a6807900d091a0ecc7dc40c9808603247f940e780f2054a064c0c90c1e00041c390e68193030c7f68fff1f72009c0838a0b0e5e06447ca40c3801e3fa2060c57707d502fe03a8f3480af12440fe400f9fda3cdc02b800f000206647fe4071892a1f344f3405780e2003c8008ff700ae3fd4059c34f091e3e5202bc00f00e202cc0008057006204dc5ca8ff8816740047ca8aff1f7101c6007800107f202cc0078fb91fee3fd427180711f2902ce00780010b3a0e1405f40af830e3c4204ec48f015d012e81c81091f9100ee03c80731dfd00ce0838032806b03e413840338206012a010c0211d5d008e0e78edc801f3fcc7f6800f0046030c8004023801e008c28b80351e7e00cc0598f3c806b00ec00780230a2e010c5728fb9016a00d404e80b30b4600e4060900b1f362a443a381688183042c0739008813b042c019812d02aa0274764403b8072008c79b85a303fe100c1f681db04a6030401a800f01d22acc01d40c181ee333a01dc5a3007207fc0ed80c104c2015402180c904923fdc7ca83011f722bfc0d582f700762322064c03311220404096809d1f7d008e01180350187018401c85a30086076c0ff825307da3e5479b8fb915da3fda01ac00f2001008e0218121004600d405a818d01861e1c0648fb8806b008c01a80b51e7204fc7dc8aff1f2d00d601c85a303b607fc12983ed01d23cdc2d1803903fe0fb40ed8253008600d47868efd09ca0bdc3758ef881d3010c7638eb11d7e139417b86eb1d75008e021800f1e86405c7888ecb01d2407402a900f0036004c0858039198a08347dc8023125e12b2074c043202e042c0098043202e00d4074900e8187138484a90c9043a0f1205cc60b08f2044a059c0b3049a116406187f080af02a4667405180f2049201ac01b0072) (ReplayFast.packedGroup 6 0x2422480b3021e0ad4017402780121124013810e807f008400980f7007e41ec85e804d0f0e0a8403b82ef1ade0002026c20d04a60234004848f0052002c07b876b0e5e200c4d680cd028e0ea41f681a90162052c02680cf00de3aca01fc08d0012123c010802901ee1da43b3876b0e5e432484f8803135a0514066844d08a2045425c84230a7214246e889aa804301ec03c4009801201ec0048013007a043402180d50082274c0048013007a3ee4020810d00860354046800b1ade096c13582ef0636022c010866d06020cfc06783ed0342400c08b900c804300f4086800900263ee4046802901ee3fe47fa8a7500fa00dc0578272801300f4039807900a601d4004807e803b00840594009801202cc010801587023b5a004c0b300d6023401583ab017e02cc01f800900ce0a8c00a820d000e16741c09076802b0eac00a808d029a03dc00e406787022b6c0334009811a00ac1d580bf016600fc00482a307022b6c7944009875603dc046802b002a03d405f80b3007e053400487ab071e0fb41f78084803b058c00e870f0e42427c0404085906a048c05b40098e4e1e240048081823a05b443e407f80ea00f4039805300f20234015807f0102021405981e505463f74046802b001603dc24a819514761ca2042c0b3042e023401580819d820eac05f8fdc80ff014c03580b2800f002c0034075807a01d40868f6280eb00f40298075016604347bf8381012a1fcc7c2407580ea00f4039805300f2043404682f7011e02cc1c0806b1f0d01d601e80530166043405483811f05014e0298fe8807f023407b8075007e06dc00e4079a0460214059407380e6010c812407380b20e04086804300f2035202cc043208d00f602c803d205101ae0058213002e079c46080618426168408c405980b202ca00bc5a1002d014e1c0902a8077004c7fa402f83ce0794147821500fd008601780a2802f090c08c400f802e0082001c0a50006003a017c21710bd007600e835d00a5009e039902e8047091c05a80c4803f1fcc04a401b956209444904003814a2afc1c28003008601840538099031613b40408585157e028c0218017014a00ec832903b1fae1fcc165802f058a182c0a883910cd206b40bf82ef0c4a0a8c05c4017804e006c7684003957e028c00b85a3007213d40ed83ed04a6098406e8003012a32cc0e880c2800706b40018edf1d9e3b0476a8aff1d79000e00f801b00d63c5478c8f231dfe000c7794017814a2afc00b80a70132062c09c83cb0616147c0604017957e029401d80a3070a34ac04a9107003e06b406480270012005c76780231da9005e04a9107003e2afc052803b014606b40138009070a34ac00b905f039a41ba00bc095220e007c55f80a500760e148848381002e418c78d83f504b9032655f80a3012a441c0d683851a563f44822904d02923e9a041c10304b21254041406d8206038201fc075007d01861c0806c80ab015403040719a3a27f403840c7917600e42d18d3f083215d40cd8d1c818b0e0400740c3842a35ac0f040bf892a036a010c0e700423cc205bc0b7001e0e047a640b780ee3d1205ac263045d02ae55f80b281030fac04040a784ca204c05382331a0a0c02053c0b304ca167465e85e68147085c0fc81e501920b6c13182048133084c5988247045e08c405080a7042a078415580988143091c6378cec812b084c03f406d957e01b2023c013008d01fe1c882fd012901e630c800e80ef004c0204037806e01dc009800100fe00b403c8017002601046b782ff026a096c126826b1f7232fc603828d146204dc1568159026501fe00980010082096c126844900fd00de04b801301423ee40098041006e02d458380de8143004c666804080ff004c0208fb9020e01f4016803d014201fc51882728143004c7dc810700fa00b40f4813705361bb204dc0131f71025e0098ff2807b004c7fb40178b36005c0098ff31ff216647ff80971fee123404d80a1007a11a4093807a8143004c7fa859b1fe616647ff9001044201ea04dc017002601a402040178b36167481280a30136025c2cc859d014240c40348a091e8a073400b80739fd21cf48154017802e002403980b6802f3dcc7f48017157e3c4a050c0a1015616747e340b79e262afc7f440ab8b32167404d9031204e12343e187c70f9e42243c481ef1e8a35bc17789e71f41028e04d810b01431674811409b8b3a40a204bc59d1ffa004c8174081879a348c1e5407f870e0ae203dc0131fd901e60098ffc80ef3fe4009cabf070201dc0098f7a80ef3c6c81d80171fae01d41608fac80a3338c15d400385ee139407f805100f211841eb8725000501b630884f9082630c42458c3703aa01ec22f868f0592153c68281be80d30e1404b40679e4e022c794406581e6026a02dc393027a3acc0618ed2803f05bc00f80fd01f63f3200fcf77020e3d92009c013003e015e017804b87024192017c7eb021a1cf40988479056a01a2012c0a315ba4192009c38120ba004c01287eb03ae0ddc0178381009640ea017c02f00c2101c05580ce8097004c012807f07021fac0eb8377003e012c7d6802920ca335410690531fae42b408d82f505de0bdc1f78d6f20d9012e03f8adf009633541068fad009f00a48564025804a013c39e905e809f4174012c02500ee40ec012c01f0026075c10d87eb009e)) (q (ReplayFast.packedGroup 5 0xc00980091fea00dc80082f7000a138c0208167000e1f7c7ca40098006004c0208047004e01a406b809e800b001401e4001800200bc003c09700050016001801303d20e1c0208009000235bc1778021000e001400b800b00be013a005c0131f29001e010800300260104004800104d600b400383bd1ff22c340438273020e026a003c00300260024003804100d20002004c003002602ea003c03b000700fc0258053001200c40158007007e084c0058003048a0192001c053007e1fcc00483810062001c04a8039001a00d4001860b00a20b2c011804d05462b62005cabb007d000e01f800900a60e0401880390032001c00181ad207641747d6904720a63f5c24784ac8013014c019803f0016003c00f8008801f0074029400b806600fc00580528013014c01f80330fe6084c028824302ea09841228011000e00d4004820d03ca024c151804c801300fc02980330fe6001c888821300a2090c0ba82610056091407780450022002401a8003004a08a400781ad076a1bb484480430c1600a405b8023002a0164312801b00b607741c580491dad010e82e8fad20a63f5c83384e3019500962d1804300490146191803e809b06b481d8fad00da411a019c04500664192015c02b00a50116029803f042609944af804503ce064c116404580a616741328a05007e084c1218247009a05d2019c00700a600fc1098247014201442af4025818e16140384011870200fa005c06100220ac2004c033000f00fc0128053007e441c004803f00a61fac51e8006801300fc15a8055207e053c01f805301460e0410982a9055e05d4151803500160bbc022829f00121e1c00c805d21950156029805501ba00fa02ac03f00a60d9404a8056809b05e40294015987a209400a403f8166014a01ac0530156014c001808900571fe40154007800e018a017c007199900ae003882e8053001c0984027800e0a2a011c00702f5005e003908a802b001c233400380a6001c05980150132000c1c2882f1e990056059802320ca007c0594011847a005a005c391016500260088007804e014c00a81db0012112408780b3000e0ad40149064800f02cc00a85a3000e07d400583971b3602ca00ac015208e0054013902500530e040594027811a004c0f4801500121124013805f1fe60a1402a90011ff602447dc4027811a00a400980090042112407b82852002036485640158012112400a8027161200fa00ac0b3002a0074035906f1db6002401080f7011a123c056845100560eac01a808302ee3f6a00ac0b307023f5c0048449016602340878cd5042e00bc0568014805f0024059808d013a00bc04c9068805f) (ReplayFast.packedGroup 0 0x3002601040008021017a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27868 : (runProg 6 (evenMask 217) (s27868,get4 s27868 0) p27868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h27 h34 h50 h52 h66 h69 h75 h77 h85 h89 h98 h116 h117
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s27868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3852,(R (R (R Z7530 u18 18) u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z979,Z5058,Z979,Z979⟩,⟨Z2007,Z5513,Z2007,Z2007⟩,⟨Z2890,(R Z6372 u18 18),Z2890,Z2890⟩⟩,⟨⟨Z249,Z4564,Z249,Z249⟩,⟨(R u32 Z1215 32),Z5158,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2188 u98 98),(R Z5664 u27 27),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3135,Z6616,Z3135,Z3135⟩⟩,⟨⟨(R u1 Z417 1),Z4816,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5298,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R Z2345 u77 77),Z5827,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3331,(R (R Z6941 u54 54) u77 77),Z3331,Z3331⟩⟩,⟨⟨Z643,Z4950,Z643,Z643⟩,⟨(R u96 Z1658 96),Z5396,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R (R Z6130 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3555,(R Z7273 u54 54),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z7566 u18 18),(R u1 Z92 1)⟩,⟨(R Z1037 u116 116),Z5077,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u48 Z2032 48),Z5550,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2991,(R Z6432 u54 54),Z2991,Z2991⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4738,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1280 u17 17) u27 27) u57 57),Z5199,(R (R (R Z1280 u17 17) u27 27) u57 57),(R (R (R Z1280 u17 17) u27 27) u57 57)⟩,⟨Z2229,(R Z5694 u27 27),Z2229,Z2229⟩,⟨(R Z3182 u54 54),(R Z6692 u58 58),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z488,Z4860,Z488,Z488⟩,⟨(R u96 Z1556 96),(R Z5328 u27 27),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z5869,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,(R (R Z6999 u34 34) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R Z719 u77 77),Z4970,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1813,Z5424,Z1813,Z1813⟩,⟨(R u113 Z2616 113),(R (R Z6196 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3620,(R (R (R Z7322 u34 34) u75 75) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z152,Z4016,(R (R (R Z7695 u34 34) u89 89) u98 98),Z152⟩,⟨(R u85 Z1125 85),Z5104,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u112 Z2073 112),(R Z5587 u27 27),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3032,(R (R Z6534 u34 34) u98 98),Z3032,Z3032⟩⟩,⟨⟨Z336,Z4763,Z336,Z336⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z5247 u27 27),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2260 48),Z5714,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3222,(R (R (R Z6783 u34 34) u77 77) u98 98),Z3222,Z3222⟩⟩,⟨⟨Z519,Z4913,Z519,Z519⟩,⟨(R u96 Z1602 96),(R Z5352 u27 27),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),Z5994,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3445,(R (R Z7092 u18 18) u58 58),Z3445,Z3445⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z4992 u27 27),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z5449 u27 27),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6292 u75 75),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3684,(R (R (R Z7408 u18 18) u58 58) u77 77),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z184,Z4236,(R (R Z7753 u34 34) u98 98),Z184⟩,⟨(R u85 Z1185 85),(R Z5133 u27 27),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2131,Z5617,Z2131,Z2131⟩,⟨Z3081,(R (R Z6564 u34 34) u98 98),Z3081,Z3081⟩⟩,⟨⟨Z375,Z4791,Z375,Z375⟩,⟨(R u96 Z1446 96),Z5266,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,Z5764,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6851 u54 54),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z616 u75 75),Z4933,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1642 32),Z5375,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2460 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3498,(R (R Z7191 u77 77) u89 89),Z3498,Z3498⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5020,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1959,Z5472,Z1959,Z1959⟩,⟨Z2822,(R Z6334 u77 77),Z2822,Z2822⟩,⟨Z3739,(R (R Z7469 u54 54) u77 77),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3857,(R (R Z7541 u18 18) u54 54),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z986 u81 81),Z5062,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2017,(R Z5529 u27 27),Z2017,Z2017⟩,⟨(R u113 Z2924 113),(R (R Z6392 u18 18) u58 58),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z261,Z4596,Z261,Z261⟩,⟨(R u96 Z1232 96),Z5178,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2199,(R Z5668 u27 27),Z2199,Z2199⟩,⟨Z3143,Z6628,Z3143,Z3143⟩⟩,⟨⟨(R u1 Z424 1),Z4829,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1522 32),Z5305,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),Z5831,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R (R (R Z6949 u18 18) u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z677,(R Z4954 u27 27),Z677,Z677⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z6144,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3561,(R (R Z7294 u75 75) u77 77),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R (R Z7590 u34 34) u98 98),(R u1 Z102 1)⟩,⟨(R Z1041 u116 116),Z5082,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u48 Z2041 48),Z5561,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2997 u114 114),Z6446,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z308,Z4744,Z308,Z308⟩,⟨Z1347,Z5212,Z1347,Z1347⟩,⟨(R Z2239 u75 75),(R Z5698 u27 27),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3191,Z6712,Z3191,Z3191⟩⟩,⟨⟨Z495,Z4889,Z495,Z495⟩,⟨(R u96 Z1560 96),Z5333,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),Z5887,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3424,(R Z7029 u54 54),Z3424,Z3424⟩⟩,⟨⟨Z724,Z4974,Z724,Z724⟩,⟨Z1818,Z5433,Z1818,Z1818⟩,⟨(R u52 (R u50 Z2640 50) 52),Z6232,(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,⟨Z3649,(R (R (R Z7354 u34 34) u75 75) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z159,Z4068,(R (R Z7737 u34 34) u98 98),Z159⟩,⟨(R u85 Z1129 85),Z5117,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2083,(R Z5597 u27 27),Z2083,Z2083⟩,⟨Z3041,(R (R Z6539 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨(R Z348 u69 69),Z4773,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1411 u75 75),(R Z5252 u27 27),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2274 112),Z5730,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R Z6802 u18 18),Z3235,Z3235⟩⟩,⟨⟨(R Z538 u27 27),Z4921,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u96 Z1606 96),(R Z5356 u27 27),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),Z6022,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,(R (R Z7129 u34 34) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R Z775 u75 75),(R Z4996 u27 27),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1919 u69 69),Z5456,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2787,(R Z6298 u77 77),Z2787,Z2787⟩,⟨Z3701,(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4288,(R (R (R Z7762 u34 34) u54 54) u98 98),(R Z188 u66 66)⟩,⟨(R u85 Z1189 85),Z5139,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2136,Z5625,Z2136,Z2136⟩,⟨(R Z3103 u116 116),Z6574,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z380,Z4799,Z380,Z380⟩,⟨(R u96 Z1456 96),Z5270,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2318,Z5775,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6891 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z621,Z4937,Z621,Z621⟩,⟨(R u96 Z1646 96),Z5379,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2465 48),Z6070,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3505,(R (R Z7204 u18 18) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z936,Z5030,Z936,Z936⟩,⟨Z1974,Z5480,Z1974,Z1974⟩,⟨Z2832,(R Z6348 u77 77),Z2832,Z2832⟩,⟨Z3759,(R (R (R Z7491 u18 18) u34 34) u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3863,(R Z7548 u18 18),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R Z1010 u18 18),Z5066,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z2022,Z5541,Z2022,Z2022⟩,⟨(R u113 Z2936 113),(R Z6408 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z269,Z4708,Z269,Z269⟩,⟨(R u96 Z1241 96),Z5184,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,(R Z5679 u27 27),Z2205,Z2205⟩,⟨(R Z3153 u117 117),Z6648,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z459,(R Z4839 u27 27),Z459,Z459⟩,⟨(R u32 Z1532 32),Z5314,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),Z5841,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3357,(R Z6958 u18 18),Z3357,Z3357⟩⟩,⟨⟨Z681,Z4958,Z681,Z681⟩,⟨(R (R Z1789 u33 33) u51 51),Z5407,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2512 113),Z6164,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R (R Z7303 u75 75) u77 77),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R (R Z7595 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5091,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2050 48),Z5565,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z3021 u27 27) u51 51) u57 57),(R Z6500 u89 89),(R (R (R Z3021 u27 27) u51 51) u57 57),(R (R (R Z3021 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z320,Z4748,Z320,Z320⟩,⟨Z1351,Z5225,Z1351,Z1351⟩,⟨(R u48 Z2243 48),(R Z5702 u27 27),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3202,(R Z6734 u18 18),Z3202,Z3202⟩⟩,⟨⟨Z504,Z4904,Z504,Z504⟩,⟨(R u32 Z1575 32),Z5339,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨Z3430,(R Z7059 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z738,(R Z4979 u27 27),Z738,Z738⟩,⟨(R (R Z1865 u98 98) u116 116),Z5437,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u52 Z2645 52),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3665,(R (R (R (R Z7359 u34 34) u58 58) u75 75) u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z164,Z4128,(R (R Z7741 u34 34) u98 98),Z164⟩,⟨Z1147,Z5121,Z1147,Z1147⟩,⟨(R (R Z2109 u33 33) u57 57),Z5601,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3045,(R (R (R Z6549 u34 34) u54 54) u98 98),Z3045,Z3045⟩⟩,⟨⟨Z353,Z4779,Z353,Z353⟩,⟨(R u32 Z1425 32),(R Z5257 u27 27),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2281 112),Z5743,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3251,(R (R Z6839 u34 34) u98 98),Z3251,Z3251⟩⟩,⟨⟨Z581,(R Z4925 u27 27),Z581,Z581⟩,⟨(R u32 Z1628 32),(R Z5360 u27 27),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),Z6035,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R (R (R Z7134 u34 34) u58 58) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5001 u27 27),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,Z5460,Z1924,Z1924⟩,⟨Z2807,(R (R (R Z6311 u34 34) u77 77) u98 98),Z2807,Z2807⟩,⟨Z3707,(R (R (R Z7444 u34 34) u77 77) u98 98),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4384,(R (R (R Z7767 u34 34) u58 58) u98 98),(R Z193 u66 66)⟩,⟨Z1193,Z5144,Z1193,Z1193⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z5653 u27 27),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3109,Z6588,Z3109,Z3109⟩⟩,⟨⟨Z403,Z4804,Z403,Z403⟩,⟨Z1476,Z5275,Z1476,Z1476⟩,⟨Z2329,Z5784,Z2329,Z2329⟩,⟨Z3321,Z6904,Z3321,Z3321⟩⟩,⟨⟨Z628,Z4942,Z628,Z628⟩,⟨(R u96 Z1650 96),Z5383,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R Z6092 u58 58),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3528,(R Z7214 u18 18),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z960 u17 17) u27 27) u51 51),Z5035,(R (R (R Z960 u17 17) u27 27) u51 51),(R (R (R Z960 u17 17) u27 27) u51 51)⟩,⟨Z1990,Z5493,Z1990,Z1990⟩,⟨(R Z2836 u117 117),(R (R Z6360 u18 18) u89 89),(R Z2836 u117 117),(R Z2836 u117 117)⟩,⟨Z3763,(R (R Z7520 u18 18) u89 89),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3869,(R (R Z7561 u18 18) u58 58),Z88⟩,⟨Z1023,Z5070,Z1023,Z1023⟩,⟨Z2027,Z5545,Z2027,Z2027⟩,⟨Z2979,Z6420,Z2979,Z2979⟩⟩,⟨⟨Z293,Z4734,Z293,Z293⟩,⟨(R u96 Z1247 96),Z5191,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2217,(R Z5684 u27 27),Z2217,Z2217⟩,⟨Z3158,(R Z6684 u54 54),Z3158,Z3158⟩⟩,⟨⟨Z475,Z4854,Z475,Z475⟩,⟨(R u96 Z1546 96),Z5320,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),Z5859,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3388,(R (R Z6994 u34 34) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z697,Z4966,Z697,Z697⟩,⟨Z1798,Z5418,Z1798,Z1798⟩,⟨(R u113 Z2612 113),Z6182,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3616,(R (R Z7313 u18 18) u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R (R (R Z7690 u34 34) u89 89) u98 98),(R u65 Z130 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5096,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u112 Z2065 112),Z5574,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3028,(R Z6520 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z326,Z4755,Z326,Z326⟩,⟨(R Z1355 u89 89),Z5231,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2253 48),(R Z5706 u27 27),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3207,(R (R Z6754 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨(R Z510 u66 66),(R Z4909 u27 27),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1582 32),Z5345,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),Z5978,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,(R Z7087 u18 18),Z3436,Z3436⟩⟩,⟨⟨Z742,Z4984,Z742,Z742⟩,⟨(R Z1869 u116 116),Z5442,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2774,(R Z6280 u75 75),Z2774,Z2774⟩,⟨Z3672,(R (R (R (R Z7401 u18 18) u34 34) u77 77) u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z174,Z4172,(R (R Z7746 u34 34) u98 98),Z174⟩,⟨Z1173,(R Z5128 u27 27),Z1173,Z1173⟩,⟨Z2121,Z5609,Z2121,Z2121⟩,⟨Z3050,(R (R (R Z6557 u34 34) u58 58) u98 98),Z3050,Z3050⟩⟩,⟨⟨Z359,Z4786,Z359,Z359⟩,⟨(R u32 Z1432 32),Z5262,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,Z5747,Z2295,Z2295⟩,⟨Z3262,(R (R Z6844 u34 34) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z605,Z4929,Z605,Z605⟩,⟨(R u32 Z1637 32),Z5369,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2437 112),(R Z6046 u18 18),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3463,(R (R Z7173 u75 75) u77 77),Z3463,Z3463⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5012,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5467,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2818,(R Z6319 u77 77),Z2818,Z2818⟩,⟨Z3715,(R (R (R Z7449 u34 34) u77 77) u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4452,(R (R Z7847 u54 54) u58 58),(R u1 Z205 1)⟩,⟨(R u32 Z1206 32),Z5148,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2172,(R Z5658 u27 27),Z2172,Z2172⟩,⟨(R (R Z3130 u53 53) u57 57),Z6598,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u1 Z408 1),Z4809,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1489,Z5288,Z1489,Z1489⟩,⟨Z2338,Z5823,Z2338,Z2338⟩,⟨Z3325,(R (R Z6918 u18 18) u75 75),Z3325,Z3325⟩⟩,⟨⟨Z637,Z4946,Z637,Z637⟩,⟨(R u96 Z1654 96),Z5390,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R Z6113 u18 18),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3536,(R (R Z7250 u34 34) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z969,Z5046,Z969,Z969⟩,⟨Z2001,Z5503,Z2001,Z2001⟩,⟨(R Z2864 u54 54),(R (R (R Z6364 u18 18) u34 34) u98 98),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3823,(R (R (R (R Z7526 u18 18) u34 34) u54 54) u98 98),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R Z7531 u18 18),(R u1 Z4 1)⟩,⟨Z980,Z5059,Z980,Z980⟩,⟨Z2014,Z5514,Z2014,Z2014⟩,⟨(R Z2891 u116 116),(R Z6373 u18 18),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z251,Z4568,Z251,Z251⟩,⟨(R u32 Z1218 32),Z5160,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,(R Z5665 u27 27),Z2189,Z2189⟩,⟨Z3137,(R Z6617 u58 58),Z3137,Z3137⟩⟩,⟨⟨(R u1 Z420 1),Z4820,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1519,Z5301,Z1519,Z1519⟩,⟨(R Z2346 u77 77),Z5828,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3333,(R Z6944 u77 77),Z3333,Z3333⟩⟩,⟨⟨Z644,Z4951,Z644,Z644⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5397,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2480 112),(R (R Z6132 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3557,(R Z7283 u54 54),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R (R (R Z7578 u34 34) u89 89) u98 98),(R u1 Z99 1)⟩,⟨(R Z1038 u116 116),Z5078,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u48 Z2035 48),Z5552,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2993 u114 114),Z6436,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z299 u66 66),Z4741,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨Z2236,(R Z5695 u27 27),Z2236,Z2236⟩,⟨(R (R Z3184 u54 54) u58 58),Z6696,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z489,Z4861,Z489,Z489⟩,⟨(R u96 Z1557 96),Z5330,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),Z5870,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3399,(R (R Z7000 u34 34) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R Z720 u77 77),Z4971,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1814,Z5430,Z1814,Z1814⟩,⟨(R u113 Z2617 113),Z6202,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3644,(R (R (R (R Z7343 u34 34) u75 75) u89 89) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z153,Z4024,(R (R (R Z7696 u34 34) u89 89) u98 98),Z153⟩,⟨(R u85 Z1126 85),Z5108,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2074 112),(R Z5588 u27 27),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3035,(R (R Z6535 u34 34) u98 98),Z3035,Z3035⟩⟩,⟨⟨Z345,Z4768,Z345,Z345⟩,⟨(R Z1408 u89 89),(R Z5248 u27 27),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2261 48),Z5720,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3228,(R (R (R Z6796 u18 18) u34 34) u98 98),Z3228,Z3228⟩⟩,⟨⟨Z525,Z4915,Z525,Z525⟩,⟨(R u96 Z1603 96),(R Z5353 u27 27),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),Z5998,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,(R Z7094 u18 18),Z3446,Z3446⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z4993 u27 27),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z5453 u27 27),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6293 u18 18) u77 77),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3686,(R (R Z7409 u18 18) u77 77),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z185,Z4264,(R (R (R Z7759 u34 34) u54 54) u98 98),Z185⟩,⟨(R u85 Z1186 85),(R Z5135 u27 27),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2133,Z5618,Z2133,Z2133⟩,⟨(R Z3099 u116 116),(R (R Z6566 u34 34) u98 98),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z377,Z4792,Z377,Z377⟩,⟨(R u96 Z1450 96),Z5267,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,Z5765,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6864 u54 54),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z617,Z4934,Z617,Z617⟩,⟨(R u96 Z1643 96),Z5376,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),(R (R Z6063 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,(R (R (R Z7192 u34 34) u77 77) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5022,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1960,Z5473,Z1960,Z1960⟩,⟨Z2823,(R Z6336 u77 77),Z2823,Z2823⟩,⟨Z3741,(R Z7472 u77 77),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R Z7542 u18 18),(R u65 Z25 65)⟩,⟨(R Z988 u81 81),Z5063,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2018,Z5535,Z2018,Z2018⟩,⟨(R u113 Z2927 113),(R Z6397 u18 18),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z262,Z4604,Z262,Z262⟩,⟨(R u96 Z1235 96),Z5181,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2202,(R Z5669 u27 27),Z2202,Z2202⟩,⟨Z3144,(R Z6636 u54 54),Z3144,Z3144⟩⟩,⟨⟨(R u1 Z426 1),Z4831,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1523 32),Z5306,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),Z5832,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,(R Z6951 u18 18),Z3351,Z3351⟩⟩,⟨⟨Z678,Z4955,Z678,Z678⟩,⟨Z1770,Z5404,Z1770,Z1770⟩,⟨(R u112 Z2484 112),(R Z6152 u54 54),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3564,(R (R (R Z7296 u75 75) u77 77) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R (R (R Z7592 u34 34) u54 54) u98 98),(R u1 Z103 1)⟩,⟨(R u85 Z1070 85),Z5087,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2045 48),Z5562,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2998 u114 114),Z6448,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z309,Z4745,Z309,Z309⟩,⟨Z1348,Z5213,Z1348,Z1348⟩,⟨(R Z2240 u75 75),(R Z5699 u27 27),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3192,Z6714,Z3192,Z3192⟩⟩,⟨⟨Z497,Z4892,Z497,Z497⟩,⟨(R u96 Z1561 96),Z5334,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),(R Z5942 u58 58),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3425,(R (R Z7043 u34 34) u98 98),Z3425,Z3425⟩⟩,⟨⟨Z735,Z4976,Z735,Z735⟩,⟨(R u52 Z1828 52),Z5434,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 (R u50 Z2641 50) 52),(R (R Z6236 u75 75) u77 77),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,⟨Z3651,(R (R (R Z7355 u34 34) u75 75) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z160,Z4084,(R (R (R Z7738 u34 34) u58 58) u98 98),Z160⟩,⟨(R u85 Z1130 85),Z5118,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2084,Z5598,Z2084,Z2084⟩,⟨Z3042,(R (R Z6542 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨(R Z349 u69 69),Z4774,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z5253 u27 27),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2275 112),Z5731,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R Z6805 u18 18),Z3236,Z3236⟩⟩,⟨⟨Z565,Z4922,Z565,Z565⟩,⟨(R u96 Z1607 96),(R Z5357 u27 27),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),Z6030,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R (R Z7130 u34 34) u98 98),Z3452,Z3452⟩⟩,⟨⟨Z777,(R Z4997 u27 27),Z777,Z777⟩,⟨(R (R Z1920 u69 69) u117 117),Z5457,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2795,(R Z6300 u77 77),Z2795,Z2795⟩,⟨Z3703,(R (R Z7436 u77 77) u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4312,(R (R (R Z7763 u34 34) u58 58) u98 98),(R Z189 u66 66)⟩,⟨(R u85 Z1190 85),Z5140,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2158 u34 34),Z5637,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3104 u116 116),Z6576,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z385,Z4800,Z385,Z385⟩,⟨(R u96 Z1457 96),Z5271,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2319,Z5777,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6893,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z622,Z4938,Z622,Z622⟩,⟨(R u96 Z1647 96),Z5380,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z6074,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3506,(R (R (R Z7205 u18 18) u34 34) u98 98),Z3506,Z3506⟩⟩,⟨⟨(R (R Z957 u17 17) u27 27),Z5031,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨(R Z1976 u98 98),Z5481,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2833,(R Z6349 u18 18),Z2833,Z2833⟩,⟨Z3760,(R Z7494 u18 18),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3864,(R (R Z7549 u18 18) u58 58),(R u1 Z36 1)⟩,⟨Z1016,Z5067,Z1016,Z1016⟩,⟨Z2024,Z5542,Z2024,Z2024⟩,⟨Z2973,(R (R Z6410 u34 34) u98 98),Z2973,Z2973⟩⟩,⟨⟨Z287,Z4720,Z287,Z287⟩,⟨(R u96 Z1242 96),Z5185,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2208,(R Z5681 u27 27),Z2208,Z2208⟩,⟨(R Z3155 u117 117),Z6652,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z471,(R Z4843 u27 27),Z471,Z471⟩,⟨(R u32 Z1533 32),Z5317,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z5842,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,(R (R Z6961 u34 34) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z692,Z4959,Z692,Z692⟩,⟨(R (R Z1791 u33 33) u51 51),Z5413,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z6168,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R (R Z7307 u18 18) u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R (R Z7596 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5092,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2058 112),Z5566,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z3023 u27 27) u51 51) u57 57),(R Z6504 u89 89),(R (R (R Z3023 u27 27) u51 51) u57 57),(R (R (R Z3023 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z321,Z4749,Z321,Z321⟩,⟨Z1352,Z5227,Z1352,Z1352⟩,⟨(R u48 Z2247 48),(R Z5703 u27 27),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3203,(R (R Z6738 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R Z506 u66 66),Z4905,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1576 32),Z5342,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),(R Z5966 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,(R (R Z7071 u77 77) u89 89),Z3432,Z3432⟩⟩,⟨⟨Z739,Z4981,Z739,Z739⟩,⟨(R Z1866 u98 98),Z5438,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u52 Z2646 52),(R Z6258 u75 75),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3666,(R (R (R Z7360 u34 34) u75 75) u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z165,Z4140,(R (R (R Z7743 u34 34) u54 54) u98 98),Z165⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨Z2110,Z5602,Z2110,Z2110⟩,⟨Z3046,(R (R (R Z6550 u34 34) u54 54) u98 98),Z3046,Z3046⟩⟩,⟨⟨Z354,Z4780,Z354,Z354⟩,⟨(R u32 Z1426 32),Z5259,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2285 112),Z5744,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3258,(R (R Z6840 u34 34) u98 98),Z3258,Z3258⟩⟩,⟨⟨Z588,Z4926,Z588,Z588⟩,⟨(R u32 Z1629 32),(R Z5362 u27 27),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),Z6036,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3458,(R (R Z7135 u34 34) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5004,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5464,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6314 u77 77),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3708,(R (R (R Z7445 u34 34) u77 77) u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4432,(R (R Z7788 u54 54) u58 58),(R u1 Z195 1)⟩,⟨Z1199,Z5145,Z1199,Z1199⟩,⟨Z2165,(R Z5654 u27 27),Z2165,Z2165⟩,⟨Z3115,(R Z6592 u58 58),Z3115,Z3115⟩⟩,⟨⟨Z404,Z4806,Z404,Z404⟩,⟨Z1478,Z5280,Z1478,Z1478⟩,⟨Z2332,Z5785,Z2332,Z2332⟩,⟨Z3322,(R (R Z6907 u34 34) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z631,Z4943,Z631,Z631⟩,⟨(R u96 Z1651 96),Z5384,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),Z6104,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3530,(R (R Z7217 u34 34) u98 98),Z3530,Z3530⟩⟩,⟨⟨(R (R (R Z962 u17 17) u27 27) u51 51),Z5036,(R (R (R Z962 u17 17) u27 27) u51 51),(R (R (R Z962 u17 17) u27 27) u51 51)⟩,⟨Z1993,Z5494,Z1993,Z1993⟩,⟨(R Z2837 u117 117),(R (R (R Z6361 u18 18) u34 34) u98 98),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3764,(R (R (R Z7522 u18 18) u34 34) u98 98),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3870,(R Z7562 u18 18),(R u1 Z89 1)⟩,⟨Z1027,Z5071,Z1027,Z1027⟩,⟨Z2028,Z5546,Z2028,Z2028⟩,⟨Z2984,Z6422,Z2984,Z2984⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4735,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1275 u17 17) u27 27),Z5192,(R (R Z1275 u17 17) u27 27),(R (R Z1275 u17 17) u27 27)⟩,⟨Z2218,(R Z5687 u27 27),Z2218,Z2218⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z6685 u54 54),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z478,Z4857,Z478,Z478⟩,⟨(R u96 Z1547 96),Z5321,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),Z5862,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,(R (R (R Z6996 u34 34) u54 54) u98 98),Z3393,Z3393⟩⟩,⟨⟨Z714,(R Z4967 u27 27),Z714,Z714⟩,⟨Z1799,Z5421,Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6184,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3617,(R (R Z7316 u18 18) u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3984,(R (R (R (R Z7692 u34 34) u54 54) u89 89) u98 98),(R Z139 u75 75)⟩,⟨(R (R Z1121 u18 18) u54 54),Z5097,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u112 Z2067 112),Z5581,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3029,(R Z6528 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z333,Z4757,Z333,Z333⟩,⟨(R Z1356 u89 89),Z5236,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2254 48),(R Z5707 u27 27),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3208,(R (R Z6765 u18 18) u75 75),Z3208,Z3208⟩⟩,⟨⟨(R Z511 u66 66),Z4910,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1599 96),Z5346,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R Z5986 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3437,(R Z7088 u18 18),Z3437,Z3437⟩⟩,⟨⟨Z747,Z4985,Z747,Z747⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z5444 u27 27),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2775,(R (R Z6284 u58 58) u75 75),Z2775,Z2775⟩,⟨Z3675,(R (R Z7403 u18 18) u77 77),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z175,Z4204,(R (R Z7747 u34 34) u98 98),Z175⟩,⟨(R u85 Z1175 85),(R Z5129 u27 27),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2122,Z5610,Z2122,Z2122⟩,⟨Z3051,(R (R (R Z6558 u34 34) u58 58) u98 98),Z3051,Z3051⟩⟩,⟨⟨Z360,(R Z4787 u27 27),Z360,Z360⟩,⟨(R u96 Z1440 96),Z5263,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2305,Z5749,Z2305,Z2305⟩,⟨Z3264,(R (R (R Z6845 u34 34) u58 58) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R Z612 u75 75),Z4930,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1638 32),Z5370,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),(R Z6048 u18 18),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3464,(R (R Z7174 u18 18) u75 75),Z3464,Z3464⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5013,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1953,Z5468,Z1953,Z1953⟩,⟨Z2819,(R Z6320 u77 77),Z2819,Z2819⟩,⟨Z3719,(R (R (R (R Z7450 u34 34) u58 58) u77 77) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4468,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1209 32),Z5150,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2183 u98 98),(R Z5659 u27 27),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6600,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4810,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1490 u21 21),Z5291,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2342,Z5824,Z2342,Z2342⟩,⟨Z3326,(R (R (R Z6922 u34 34) u75 75) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z638,Z4947,Z638,Z638⟩,⟨(R u96 Z1655 96),Z5391,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R Z6116 u18 18),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3540,(R (R (R Z7252 u34 34) u54 54) u98 98),Z3540,Z3540⟩⟩,⟨⟨Z970,Z5053,Z970,Z970⟩,⟨Z2002,Z5505,Z2002,Z2002⟩,⟨Z2870,(R Z6365 u18 18),Z2870,Z2870⟩,⟨Z3825,(R (R (R Z7527 u18 18) u34 34) u98 98),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3855,(R Z7535 u18 18),(R u1 Z5 1)⟩,⟨(R Z983 u81 81),Z5060,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2015,Z5520,Z2015,Z2015⟩,⟨(R Z2892 u116 116),(R Z6388 u18 18),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z256,Z4572,Z256,Z256⟩,⟨(R u32 Z1221 32),Z5172,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2192,(R Z5666 u27 27),Z2192,Z2192⟩,⟨Z3138,Z6622,Z3138,Z3138⟩⟩,⟨⟨(R u1 Z421 1),Z4822,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1520 32),Z5303,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2347 u77 77),Z5829,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3335,(R Z6946 u18 18),Z3335,Z3335⟩⟩,⟨⟨Z671,Z4952,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5398,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2481 112),Z6136,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,(R (R Z7284 u54 54) u58 58),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R (R Z7588 u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R Z1039 u116 116),Z5079,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u48 Z2038 48),Z5559,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2994 u114 114),(R Z6440 u58 58),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z300,Z4742,Z300,Z300⟩,⟨(R Z1330 u58 58),Z5209,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R Z2237 u75 75),(R Z5696 u27 27),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3189,Z6700,Z3189,Z3189⟩⟩,⟨⟨Z491,Z4867,Z491,Z491⟩,⟨(R u96 Z1558 96),Z5331,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z5871,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3417,Z7014,Z3417,Z3417⟩⟩,⟨⟨(R Z721 u77 77),Z4972,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1815,(R Z5431 u27 27),Z1815,Z1815⟩,⟨(R Z2626 u116 116),(R Z6224 u58 58),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3645,(R (R Z7349 u75 75) u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z154,Z4056,(R (R Z7734 u34 34) u98 98),Z154⟩,⟨(R u85 Z1127 85),Z5109,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2076 112),(R Z5589 u27 27),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3037,(R (R Z6536 u34 34) u98 98),Z3037,Z3037⟩⟩,⟨⟨Z346,Z4769,Z346,Z346⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z5250 u27 27),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2269 112),Z5726,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3232,(R Z6798 u18 18),Z3232,Z3232⟩⟩,⟨⟨(R Z533 u27 27),Z4916,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u96 Z1604 96),(R Z5354 u27 27),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),Z6002,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3447,(R (R Z7097 u34 34) u98 98),Z3447,Z3447⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z4994 u27 27),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5454,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6294 u18 18) u77 77),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3688,(R (R Z7410 u18 18) u77 77),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z186,(R Z4268 u27 27),(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),Z186⟩,⟨(R u85 Z1187 85),(R Z5137 u27 27),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2134,Z5619,Z2134,Z2134⟩,⟨(R Z3100 u116 116),(R (R Z6568 u34 34) u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z378,Z4793,Z378,Z378⟩,⟨(R u96 Z1451 96),Z5268,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,Z5767,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6886 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z619,Z4935,Z619,Z619⟩,⟨(R u96 Z1644 96),Z5377,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2463 48),(R (R Z6064 u34 34) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3501,(R Z7195 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5028,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1971 u98 98),Z5474,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2830,(R (R Z6340 u58 58) u77 77),Z2830,Z2830⟩,⟨Z3756,(R (R (R Z7480 u54 54) u58 58) u77 77),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R Z7544 u18 18),(R u65 Z27 65)⟩,⟨Z989,Z5064,Z989,Z989⟩,⟨Z2019,Z5537,Z2019,Z2019⟩,⟨(R u113 Z2930 113),(R Z6398 u18 18),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z263,Z4632,Z263,Z263⟩,⟨(R u96 Z1236 96),Z5182,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,(R Z5671 u27 27),Z2203,Z2203⟩,⟨Z3147,Z6640,Z3147,Z3147⟩⟩,⟨⟨(R u65 Z441 65),Z4832,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1530 32),Z5309,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),Z5834,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,(R Z6952 u18 18),Z3352,Z3352⟩⟩,⟨⟨Z679,Z4956,Z679,Z679⟩,⟨(R (R Z1786 u33 33) u51 51),Z5405,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6156,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,(R (R (R (R Z7297 u34 34) u75 75) u77 77) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R (R Z7593 u34 34) u98 98),(R u1 Z104 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5089,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u48 Z2047 48),Z5563,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,(R (R (R Z6494 u34 34) u89 89) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z310,Z4746,Z310,Z310⟩,⟨Z1349,Z5217,Z1349,Z1349⟩,⟨(R Z2241 u75 75),(R Z5700 u27 27),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3193,(R (R Z6721 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z498,Z4900,Z498,Z498⟩,⟨Z1572,Z5336,Z1572,Z1572⟩,⟨(R u112 Z2389 112),Z5951,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3427,(R (R Z7057 u75 75) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z736,Z4977,Z736,Z736⟩,⟨(R Z1840 u34 34),Z5435,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u52 (R u50 Z2642 50) 52),(R (R Z6238 u18 18) u75 75),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,⟨Z3654,(R (R (R (R Z7357 u34 34) u54 54) u75 75) u98 98),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z161,Z4096,(R (R Z7739 u34 34) u98 98),Z161⟩,⟨(R u85 Z1131 85),Z5119,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5599,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3043,(R (R Z6543 u34 34) u98 98),Z3043,Z3043⟩⟩,⟨⟨(R Z350 u69 69),Z4775,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1413,(R Z5255 u27 27),Z1413,Z1413⟩,⟨(R u112 Z2279 112),Z5733,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3248,(R (R Z6808 u34 34) u98 98),Z3248,Z3248⟩⟩,⟨⟨Z567,Z4923,Z567,Z567⟩,⟨(R u96 Z1608 96),(R Z5358 u27 27),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),Z6032,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,(R (R (R Z7132 u34 34) u54 54) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4999 u27 27),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5458,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2796,(R (R Z6308 u77 77) u89 89),Z2796,Z2796⟩,⟨Z3704,(R (R Z7437 u77 77) u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4320,(R (R Z7765 u34 34) u98 98),(R Z190 u66 66)⟩,⟨Z1191,Z5141,Z1191,Z1191⟩,⟨(R Z2159 u58 58),Z5638,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3105,(R Z6582 u54 54),Z3105,Z3105⟩⟩,⟨⟨Z391,Z4802,Z391,Z391⟩,⟨(R u96 Z1458 96),Z5272,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,Z5778,Z2326,Z2326⟩,⟨Z3319,(R Z6902 u77 77),Z3319,Z3319⟩⟩,⟨⟨Z626,Z4939,Z626,Z626⟩,⟨(R u96 Z1648 96),Z5381,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),Z6076,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3510,(R Z7208 u18 18),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z958 u17 17) u27 27) u51 51),Z5033,(R (R (R Z958 u17 17) u27 27) u51 51),(R (R (R Z958 u17 17) u27 27) u51 51)⟩,⟨Z1977,Z5483,Z1977,Z1977⟩,⟨(R Z2834 u117 117),(R Z6350 u18 18),(R Z2834 u117 117),(R Z2834 u117 117)⟩,⟨Z3761,(R (R (R (R Z7512 u18 18) u34 34) u89 89) u98 98),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7550 u18 18),(R u1 Z37 1)⟩,⟨Z1017,Z5068,Z1017,Z1017⟩,⟨Z2025,Z5543,Z2025,Z2025⟩,⟨Z2976,(R (R Z6412 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z288,Z4732,Z288,Z288⟩,⟨(R u96 Z1244 96),Z5186,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2209,(R Z5682 u27 27),Z2209,Z2209⟩,⟨(R Z3156 u117 117),(R Z6676 u54 54),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z472,(R Z4846 u27 27),Z472,Z472⟩,⟨(R u32 Z1534 32),Z5318,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z5849,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,(R (R (R Z6982 u34 34) u89 89) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z694,Z4960,Z694,Z694⟩,⟨Z1796,Z5414,Z1796,Z1796⟩,⟨(R u113 Z2518 113),(R Z6175 u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,(R (R (R (R Z7310 u18 18) u34 34) u75 75) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R (R (R Z7688 u34 34) u89 89) u98 98),(R u65 Z126 65)⟩,⟨(R (R Z1116 u18 18) u21 21),Z5093,(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,⟨(R u112 Z2061 112),Z5571,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R Z6514 u54 54) u89 89),(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R (R Z3025 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z322,Z4750,Z322,Z322⟩,⟨Z1353,Z5229,Z1353,Z1353⟩,⟨(R u48 Z2248 48),(R Z5704 u27 27),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3205,Z6739,Z3205,Z3205⟩⟩,⟨⟨(R Z507 u66 66),Z4906,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1580 32),Z5343,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),(R Z5970 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,(R (R (R Z7072 u34 34) u77 77) u98 98),Z3433,Z3433⟩⟩,⟨⟨Z740,Z4982,Z740,Z740⟩,⟨(R (R Z1867 u98 98) u116 116),Z5439,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u52 Z2647 52),(R Z6260 u75 75),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3668,(R (R (R Z7361 u34 34) u75 75) u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z172,Z4148,(R (R Z7744 u34 34) u98 98),Z172⟩,⟨Z1167,Z5126,Z1167,Z1167⟩,⟨Z2113,Z5603,Z2113,Z2113⟩,⟨Z3047,(R (R (R Z6552 u34 34) u54 54) u98 98),Z3047,Z3047⟩⟩,⟨⟨Z356,Z4781,Z356,Z356⟩,⟨(R u32 Z1430 32),Z5260,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2286 112),Z5745,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3260,(R (R Z6841 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z590,Z4927,Z590,Z590⟩,⟨(R u32 Z1630 32),Z5363,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2435 112),(R Z6042 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,(R (R Z7136 u34 34) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5005,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1946 u34 34),Z5465,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6316 u77 77),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3710,(R (R (R Z7446 u34 34) u77 77) u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4436,(R (R Z7843 u54 54) u58 58),(R u1 Z199 1)⟩,⟨Z1201,Z5146,Z1201,Z1201⟩,⟨Z2168,(R Z5656 u27 27),Z2168,Z2168⟩,⟨Z3121,Z6594,Z3121,Z3121⟩⟩,⟨⟨Z405,Z4807,Z405,Z405⟩,⟨Z1482,Z5286,Z1482,Z1482⟩,⟨Z2333,Z5787,Z2333,Z2333⟩,⟨Z3323,(R Z6912 u54 54),Z3323,Z3323⟩⟩,⟨⟨Z633,Z4944,Z633,Z633⟩,⟨(R u96 Z1652 96),Z5385,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z6110 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3531,(R (R (R Z7238 u34 34) u89 89) u98 98),Z3531,Z3531⟩⟩,⟨⟨Z967,Z5041,Z967,Z967⟩,⟨Z1996,Z5497,Z1996,Z1996⟩,⟨(R Z2839 u117 117),(R (R (R Z6362 u18 18) u34 34) u98 98),(R Z2839 u117 117),(R Z2839 u117 117)⟩,⟨Z3820,(R (R (R Z7523 u18 18) u34 34) u98 98),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3871,(R Z7563 u18 18),(R u1 Z90 1)⟩,⟨Z1029,Z5072,Z1029,Z1029⟩,⟨Z2029,Z5547,Z2029,Z2029⟩,⟨Z2985,Z6424,Z2985,Z2985⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4736,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1278 u17 17) u27 27) u57 57),(R Z5196 u27 27),(R (R (R Z1278 u17 17) u27 27) u57 57),(R (R (R Z1278 u17 17) u27 27) u57 57)⟩,⟨Z2226,(R Z5692 u27 27),Z2226,Z2226⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z6686 u54 54),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z480,Z4858,Z480,Z480⟩,⟨(R u96 Z1548 96),Z5326,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),Z5864,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,(R (R Z6997 u34 34) u98 98),Z3394,Z3394⟩⟩,⟨⟨Z715,Z4968,Z715,Z715⟩,⟨Z1808,Z5422,Z1808,Z1808⟩,⟨(R u113 Z2614 113),(R Z6190 u89 89),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3618,(R (R (R Z7317 u18 18) u58 58) u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3988,(R (R (R Z7693 u34 34) u89 89) u98 98),Z141⟩,⟨(R u85 Z1122 85),Z5100,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2070 112),Z5583,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3030,(R Z6532 u89 89),Z3030,Z3030⟩⟩,⟨⟨Z334,Z4758,Z334,Z334⟩,⟨Z1395,Z5237,Z1395,Z1395⟩,⟨(R u48 Z2255 48),Z5712,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3210,(R (R (R Z6769 u34 34) u75 75) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z513,Z4911,Z513,Z513⟩,⟨(R u96 Z1600 96),Z5347,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R (R Z5990 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,(R (R Z7090 u18 18) u54 54),Z3439,Z3439⟩⟩,⟨⟨Z748,Z4990,Z748,Z748⟩,⟨Z1871,(R Z5445 u27 27),Z1871,Z1871⟩,⟨Z2776,(R Z6286 u75 75),Z2776,Z2776⟩,⟨Z3677,(R (R Z7404 u18 18) u77 77),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z176,Z4212,(R (R (R Z7749 u34 34) u54 54) u98 98),Z176⟩,⟨(R u85 Z1177 85),(R Z5131 u27 27),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2125,Z5611,Z2125,Z2125⟩,⟨Z3052,(R (R (R Z6560 u34 34) u58 58) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z365,Z4789,Z365,Z365⟩,⟨(R u96 Z1444 96),Z5264,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2306,Z5754,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6846 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z613 u75 75),Z4931,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1639 32),Z5373,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2457 48),Z6050,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,(R (R Z7177 u75 75) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z920,Z5014,Z920,Z920⟩,⟨Z1954,Z5469,Z1954,Z1954⟩,⟨Z2820,(R Z6324 u77 77),Z2820,Z2820⟩,⟨Z3733,(R (R (R Z7451 u34 34) u77 77) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4536,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1210 32),Z5151,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2184 u98 98),(R Z5660 u27 27),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3132,Z6604,Z3132,Z3132⟩⟩,⟨⟨(R u1 Z414 1),Z4812,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u85 Z1501 85),Z5292,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2343 u77 77),Z5825,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3327,(R (R Z6932 u18 18) u77 77),Z3327,Z3327⟩⟩,⟨⟨Z639,Z4948,Z639,Z639⟩,⟨(R u96 Z1656 96),Z5393,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),Z6120,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3542,(R (R (R Z7254 u34 34) u58 58) u98 98),Z3542,Z3542⟩⟩,⟨⟨Z971,Z5055,Z971,Z971⟩,⟨Z2004,Z5511,Z2004,Z2004⟩,⟨Z2876,(R Z6368 u18 18),Z2876,Z2876⟩,⟨Z3829,(R (R (R (R Z7528 u18 18) u34 34) u58 58) u98 98),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3856,(R Z7539 u18 18),(R u1 Z8 1)⟩,⟨(R Z985 u81 81),(R Z5061 u27 27),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2016,(R Z5526 u27 27),Z2016,Z2016⟩,⟨(R u113 Z2921 113),(R (R Z6389 u18 18) u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z258,Z4588,Z258,Z258⟩,⟨(R u96 Z1229 96),Z5173,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2193,(R Z5667 u27 27),Z2193,Z2193⟩,⟨Z3141,Z6624,Z3141,Z3141⟩⟩,⟨⟨(R u1 Z423 1),Z4828,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1521 32),Z5304,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2348,Z5830,Z2348,Z2348⟩,⟨Z3337,(R (R Z6948 u18 18) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z676,Z4953,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),Z6140,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3560,(R Z7285 u54 54),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R (R Z7589 u34 34) u98 98),(R u1 Z101 1)⟩,⟨(R Z1040 u116 116),Z5081,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u48 Z2039 48),Z5560,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2996 u114 114),Z6444,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z307,Z4743,Z307,Z307⟩,⟨(R (R Z1333 u18 18) u58 58),Z5211,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R Z2238 u75 75),(R Z5697 u27 27),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3190,(R Z6704 u58 58),Z3190,Z3190⟩⟩,⟨⟨Z492,Z4877,Z492,Z492⟩,⟨(R u96 Z1559 96),Z5332,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),Z5883,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3420,(R Z7027 u54 54),Z3420,Z3420⟩⟩,⟨⟨Z723,Z4973,Z723,Z723⟩,⟨Z1817,Z5432,Z1817,Z1817⟩,⟨(R u52 (R u50 Z2639 50) 52),Z6230,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,⟨Z3647,(R (R (R Z7353 u34 34) u75 75) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z158,Z4060,(R (R (R Z7736 u34 34) u54 54) u98 98),Z158⟩,⟨(R u85 Z1128 85),Z5116,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2079,(R Z5591 u27 27),Z2079,Z2079⟩,⟨Z3038,(R (R Z6537 u34 34) u98 98),Z3038,Z3038⟩⟩,⟨⟨(R Z347 u69 69),(R Z4772 u27 27),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),(R Z5251 u27 27),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2273 112),Z5727,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,(R Z6799 u18 18),Z3234,Z3234⟩⟩,⟨⟨(R Z536 u27 27),Z4920,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u96 Z1605 96),(R Z5355 u27 27),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),Z6014,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3449,(R (R (R Z7118 u34 34) u89 89) u98 98),Z3449,Z3449⟩⟩,⟨⟨(R Z774 u77 77),(R Z4995 u27 27),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1899,Z5455,Z1899,Z1899⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6296 u18 18) u77 77),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3699,(R (R (R Z7413 u34 34) u77 77) u98 98),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z187,Z4276,(R (R (R Z7761 u34 34) u54 54) u98 98),Z187⟩,⟨(R u85 Z1188 85),Z5138,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2135,Z5624,Z2135,Z2135⟩,⟨Z3101,Z6572,Z3101,Z3101⟩⟩,⟨⟨Z379,Z4798,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5269,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,Z5773,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6887 u18 18),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z620,Z4936,Z620,Z620⟩,⟨(R u96 Z1645 96),Z5378,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2464 48),Z6066,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3503,(R Z7202 u18 18),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5029,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1972 u98 98),Z5475,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2831,(R Z6344 u77 77),Z2831,Z2831⟩,⟨Z3758,(R (R Z7487 u58 58) u77 77),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7545 u18 18),(R u65 Z32 65)⟩,⟨(R u52 Z999 52),Z5065,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2021,Z5540,Z2021,Z2021⟩,⟨(R u113 Z2933 113),(R Z6400 u18 18),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z267,Z4676,Z267,Z267⟩,⟨(R u96 Z1238 96),Z5183,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,(R Z5673 u27 27),Z2204,Z2204⟩,⟨(R Z3152 u117 117),Z6646,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4837,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u32 Z1531 32),Z5313,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z5836,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3355,(R (R Z6956 u18 18) u58 58),Z3355,Z3355⟩⟩,⟨⟨Z680,Z4957,Z680,Z680⟩,⟨(R (R Z1788 u33 33) u51 51),Z5406,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z6160 u58 58),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3595,(R (R (R Z7302 u54 54) u75 75) u77 77),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R (R (R Z7594 u34 34) u58 58) u98 98),(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z5090 u27 27),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2048 48),Z5564,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,(R (R (R Z6496 u34 34) u89 89) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z318,Z4747,Z318,Z318⟩,⟨Z1350,Z5224,Z1350,Z1350⟩,⟨Z2242,(R Z5701 u27 27),Z2242,Z2242⟩,⟨Z3201,(R Z6732 u75 75),Z3201,Z3201⟩⟩,⟨⟨Z501,Z4903,Z501,Z501⟩,⟨(R u32 Z1574 32),Z5337,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),Z5954,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3428,(R (R (R Z7058 u34 34) u75 75) u98 98),Z3428,Z3428⟩⟩,⟨⟨Z737,Z4978,Z737,Z737⟩,⟨Z1853,Z5436,Z1853,Z1853⟩,⟨(R u52 (R u50 Z2644 50) 52),(R Z6244 u75 75),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,⟨Z3663,(R (R (R Z7358 u34 34) u75 75) u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z162,Z4124,(R (R Z7740 u34 34) u98 98),Z162⟩,⟨Z1140,Z5120,Z1140,Z1140⟩,⟨(R (R Z2108 u33 33) u57 57),Z5600,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3044,(R (R Z6544 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R Z352 u69 69),Z4778,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1424 32),(R Z5256 u27 27),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2280 112),Z5738,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3249,(R (R (R Z6829 u34 34) u89 89) u98 98),Z3249,Z3249⟩⟩,⟨⟨Z573,Z4924,Z573,Z573⟩,⟨Z1624,(R Z5359 u27 27),Z1624,Z1624⟩,⟨(R u112 Z2432 112),Z6034,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,(R (R Z7133 u34 34) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5000 u27 27),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5459,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2797,(R (R (R Z6310 u34 34) u77 77) u98 98),Z2797,Z2797⟩,⟨Z3706,(R (R Z7440 u77 77) u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4332,(R (R (R Z7766 u34 34) u58 58) u98 98),(R Z191 u66 66)⟩,⟨Z1192,Z5143,Z1192,Z1192⟩,⟨(R (R Z2161 u34 34) u58 58),Z5649,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨Z3108,(R Z6584 u54 54),Z3108,Z3108⟩⟩,⟨⟨Z400,Z4803,Z400,Z400⟩,⟨Z1466,Z5274,Z1466,Z1466⟩,⟨Z2327,Z5783,Z2327,Z2327⟩,⟨Z3320,(R Z6903 u18 18),Z3320,Z3320⟩⟩,⟨⟨Z627,(R Z4940 u27 27),Z627,Z627⟩,⟨(R u96 Z1649 96),Z5382,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2469 48),Z6086,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3527,(R Z7211 u18 18),Z3527,Z3527⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5034,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1989,Z5488,Z1989,Z1989⟩,⟨(R Z2835 u117 117),(R (R Z6357 u18 18) u89 89),(R Z2835 u117 117),(R Z2835 u117 117)⟩,⟨Z3762,(R (R Z7515 u18 18) u89 89),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3868,(R Z7551 u18 18),(R u1 Z40 1)⟩,⟨Z1018,Z5069,Z1018,Z1018⟩,⟨Z2026,Z5544,Z2026,Z2026⟩,⟨Z2978,Z6416,Z2978,Z2978⟩⟩,⟨⟨Z289,Z4733,Z289,Z289⟩,⟨(R u96 Z1245 96),Z5189,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2214,(R Z5683 u27 27),Z2214,Z2214⟩,⟨(R Z3157 u117 117),(R (R Z6680 u54 54) u58 58),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z473,Z4853,Z473,Z473⟩,⟨(R u32 Z1535 32),Z5319,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z5857,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,(R (R Z6993 u34 34) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z695,Z4965,Z695,Z695⟩,⟨Z1797,Z5416,Z1797,Z1797⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R Z6176 u77 77),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,⟨Z3615,(R (R Z7312 u18 18) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R (R (R Z7689 u34 34) u89 89) u98 98),(R u65 Z127 65)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u54 54),Z5095,(R (R (R Z1117 u18 18) u21 21) u54 54),(R (R (R Z1117 u18 18) u21 21) u54 54)⟩,⟨(R u112 Z2064 112),Z5573,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3026,(R (R Z6516 u54 54) u89 89),Z3026,Z3026⟩⟩,⟨⟨Z323,Z4751,Z323,Z323⟩,⟨(R Z1354 u89 89),Z5230,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2249 48),(R Z5705 u27 27),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3206,(R Z6750 u18 18),Z3206,Z3206⟩⟩,⟨⟨(R Z509 u66 66),Z4907,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1581 32),Z5344,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R Z5973 u18 18),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,(R (R (R Z7085 u18 18) u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨Z741,Z4983,Z741,Z741⟩,⟨(R (R Z1868 u98 98) u116 116),Z5440,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u52 Z2648 52),(R Z6266 u75 75),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3670,(R (R Z7390 u54 54) u75 75),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z173,Z4164,(R (R (R Z7745 u34 34) u58 58) u98 98),Z173⟩,⟨(R Z1172 u21 21),(R Z5127 u27 27),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2116,Z5608,Z2116,Z2116⟩,⟨Z3048,(R (R Z6556 u34 34) u98 98),Z3048,Z3048⟩⟩,⟨⟨Z357,Z4784,Z357,Z357⟩,⟨(R u32 Z1431 32),Z5261,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2287 112),Z5746,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3261,(R (R (R Z6843 u34 34) u54 54) u98 98),Z3261,Z3261⟩⟩,⟨⟨Z591,Z4928,Z591,Z591⟩,⟨(R u32 Z1634 32),Z5368,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2436 112),(R Z6044 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3462,(R Z7153 u54 54),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5007,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1948 u54 54),Z5466,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6318 u77 77),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3713,(R (R (R (R Z7448 u34 34) u54 54) u77 77) u98 98),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4444,(R Z7844 u54 54),(R u1 Z201 1)⟩,⟨(R u32 Z1203 32),Z5147,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2169,(R Z5657 u27 27),Z2169,Z2169⟩,⟨(R (R Z3126 u53 53) u57 57),Z6596,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z406,Z4808,Z406,Z406⟩,⟨Z1485,Z5287,Z1485,Z1485⟩,⟨Z2335,Z5797,Z2335,Z2335⟩,⟨Z3324,Z6916,Z3324,Z3324⟩⟩,⟨⟨Z634,Z4945,Z634,Z634⟩,⟨(R u96 Z1653 96),Z5389,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R Z6112 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3533,(R Z7241 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z968,Z5045,Z968,Z968⟩,⟨Z1998,Z5499,Z1998,Z1998⟩,⟨Z2840,(R (R (R Z6363 u18 18) u34 34) u98 98),Z2840,Z2840⟩,⟨Z3821,(R (R (R Z7524 u18 18) u34 34) u98 98),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3872,(R (R Z7565 u18 18) u58 58),(R u1 Z91 1)⟩,⟨Z1036,Z5075,Z1036,Z1036⟩,⟨Z2030,Z5548,Z2030,Z2030⟩,⟨Z2988,(R Z6430 u54 54),Z2988,Z2988⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4737,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5198,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2227,(R Z5693 u27 27),Z2227,Z2227⟩,⟨(R Z3181 u58 58),(R Z6688 u54 54),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z486,Z4859,Z486,Z486⟩,⟨(R u96 Z1549 96),Z5327,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),Z5865,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,(R (R (R Z6998 u34 34) u58 58) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R Z718 u77 77),Z4969,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1812,Z5423,Z1812,Z1812⟩,⟨(R u113 Z2615 113),(R (R Z6194 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3619,(R (R Z7321 u75 75) u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z146,Z4012,(R (R (R (R Z7694 u34 34) u58 58) u89 89) u98 98),Z146⟩,⟨(R u85 Z1124 85),Z5102,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2071 112),Z5585,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3031,(R (R Z6533 u34 34) u98 98),Z3031,Z3031⟩⟩,⟨⟨Z335,Z4761,Z335,Z335⟩,⟨Z1404,Z5242,Z1404,Z1404⟩,⟨(R u48 Z2259 48),Z5713,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,(R (R Z6779 u18 18) u77 77),Z3211,Z3211⟩⟩,⟨⟨Z517,Z4912,Z517,Z517⟩,⟨(R u96 Z1601 96),Z5351,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R (R Z5992 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3443,(R Z7091 u18 18),Z3443,Z3443⟩⟩,⟨⟨Z749,(R Z4991 u27 27),Z749,Z749⟩,⟨Z1873,(R Z5447 u27 27),Z1873,Z1873⟩,⟨Z2780,(R Z6288 u75 75),Z2780,Z2780⟩,⟨Z3680,(R (R Z7407 u18 18) u77 77),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z177,Z4216,(R (R (R Z7751 u34 34) u58 58) u98 98),Z177⟩,⟨(R u85 Z1178 85),(R Z5132 u27 27),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2130,Z5616,Z2130,Z2130⟩,⟨(R Z3075 u58 58),(R (R Z6562 u34 34) u98 98),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z366,Z4790,Z366,Z366⟩,⟨(R u96 Z1445 96),Z5265,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2311,Z5760,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6847 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z614 u75 75),Z4932,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1640 32),Z5374,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2458 48),Z6052,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3467,(R (R (R Z7178 u34 34) u75 75) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5015,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1958,Z5470,Z1958,Z1958⟩,⟨Z2821,(R (R Z6332 u54 54) u77 77),Z2821,Z2821⟩,⟨Z3735,(R (R (R Z7452 u34 34) u77 77) u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z247,Z4556,Z247,Z247⟩,⟨(R u32 Z1212 32),Z5152,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2185,(R Z5661 u27 27),Z2185,Z2185⟩,⟨Z3134,(R Z6612 u54 54),Z3134,Z3134⟩⟩,⟨⟨(R u1 Z415 1),Z4813,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1507 85),Z5293,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2344 u77 77),Z5826,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3328,(R (R (R Z6936 u34 34) u77 77) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z640,Z4949,Z640,Z640⟩,⟨(R u96 Z1657 96),Z5394,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R Z6128 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3543,(R (R Z7256 u34 34) u98 98),Z3543,Z3543⟩⟩,⟨⟨Z972,Z5057,Z972,Z972⟩,⟨Z2006,Z5512,Z2006,Z2006⟩,⟨(R Z2887 u116 116),(R Z6370 u18 18),(R Z2887 u116 116),(R Z2887 u116 116)⟩,⟨Z3830,(R (R (R Z7529 u18 18) u34 34) u98 98),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27868 ok27868)
