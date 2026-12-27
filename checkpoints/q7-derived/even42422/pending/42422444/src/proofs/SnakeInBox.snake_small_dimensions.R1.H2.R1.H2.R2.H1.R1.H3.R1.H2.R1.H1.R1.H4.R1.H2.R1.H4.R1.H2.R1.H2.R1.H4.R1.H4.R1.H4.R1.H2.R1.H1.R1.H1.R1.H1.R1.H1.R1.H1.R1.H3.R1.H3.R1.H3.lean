import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s23597 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 7379481334988652527632) (lf 2113546) (lf 2113546)) (node (lf 64324987412517) (lf 738678859909857306) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 9076545766473557393434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643749955258445950812216)) (node (node (lf 114908697059469) (lf 9371765730346996776988) (lf 114908697059469) (lf 114908697059469)) (node (lf 67624193450011) (lf 1157560360137310318) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356811) (lf 115462009143366) (lf 138003676356811) (lf 138003676356811)) (lf 2105597)) (node (node (lf 990895282853224602) (lf 9371765736944066543656) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548465) (lf 97866064740366) (lf 1548465) (lf 1548465)) (lf 2105561) (lf 3326247)) (node (node (lf 828759099802173604) (lf 9372081008709192351820) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912724082829) (lf 13556596756) (lf 114912724082829) (lf 114912724082829)) (lf 111225898279995991998988336) (lf 3539297))) (node (node (node (lf 1812045835) (lf 6198817661073102192664) (lf 1812045835) (lf 1812045835)) (node (lf 1098981675520925860) (lf 1125991177113255974) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215052822) (lf 9076743924857162055706) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 69827243499579)) (node (node (lf 1252047979033116695) (lf 8043744272225569259548) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124061) (lf 127552744914956) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 130855977467986) (lf 6241755165) (lf 6241755165)) (lf 3482023)) (node (node (lf 7010483411371519295630) (lf 8855337970971087274030) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 47834058006599) (lf 891790798793261070) (lf 47834058006599) (lf 47834058006599)) (lf 1621361843598065704) (lf 3424565)) (node (node (lf 1433647) (lf 1157509776025010188) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 1098987168514752532) (lf 131405666967751) (lf 131405666967751)) (lf 16846315699) (lf 3211639))) (node (node (node (lf 112711552868493) (lf 9372026936926361485336) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 17248878696) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 7305712384087305895972) (lf 5973401673) (lf 5973401673)) (lf 68727329366077)) (node (node (lf 1269787) (lf 7896017198347805163550) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 1107963581577723918) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 135256305746036) (lf 6376054863) (lf 6376054863)) (lf 3522833)) (node (node (lf 160532187643941) (lf 8043618185729653817398) (lf 160532187643941) (lf 160532187643941)) (node (lf 860233) (lf 1071934784022609934) (lf 860233) (lf 860233)) (lf 893003) (lf 3195205)) (node (node (lf 7583703087) (lf 1098966829294845966) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 7748326147769501958166) (lf 7583965257) (lf 7583965257)) (lf 136905641205973) (lf 3539325))) (node (node (node (lf 9961593097067841052682) (lf 9371657643955939688476) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639541) (lf 1157552660871446598) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 135251071254566) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186097745982)) (node (node (lf 120409073885339) (lf 8043681222930297585694) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 6567779558648170446862) (lf 12819292319) (lf 12819292319)) (node (lf 778329) (lf 9076843030437243453514) (lf 778329) (lf 778329)) (lf 3277083)) (node (node (lf 100617059377319) (lf 9371873833230728282170) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302214667) (lf 945840589646282772) (lf 5302214667) (lf 5302214667)) (lf 69826572574799) (lf 3277139)) (node (node (lf 32439284441139) (lf 130852689133588) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 8560181045397803286550) (lf 185823505596499) (lf 185823505596499)) (lf 1684415537855774774) (lf 7379400270195359711248)))) (node (node (node (node (lf 1368215) (lf 9371765723749927010320) (lf 1368215) (lf 1368215)) (node (lf 93091568025198314593222676) (lf 10335821850) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134154915848402) (lf 115459056353306) (lf 134154915848402) (lf 134154915848402)) (lf 136905775456473)) (node (node (lf 46731190542357) (lf 7896044218846057807900) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393267) (lf 7305550241306580729868) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407790235) (lf 134153707094086) (lf 138003407790235) (lf 138003407790235)) (lf 3187075)) (node (node (lf 34636696870935) (lf 9371864816135868874792) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 127552879132686) (lf 1515681) (lf 1515681)) (lf 9445732885817342951584) (lf 3522861)) (node (node (lf 1044936280432255142) (lf 9372026971011221946454) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114362968260748) (lf 15972810772) (lf 114362968260748) (lf 114362968260748)) (lf 132507192074417) (lf 3342697))) (node (node (node (lf 5033385995) (lf 7600770210677578252312) (lf 5033385995) (lf 5033385995)) (node (lf 31339772698647) (lf 13288128545) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 8781397866791225835556) (lf 135804250415303) (lf 135804250415303)) (lf 140204578660539)) (node (node (lf 14429708439) (lf 9371927859933582409756) (lf 14429708439) (lf 14429708439)) (node (lf 8389107765) (lf 135249326424076) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 15570141288) (lf 16980353243) (lf 16980353243)) (lf 3178761)) (node (node (lf 8191210140627843072142) (lf 7822239241346715402292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167328839) (lf 7748542316153569624078) (lf 179226167328839) (lf 179226167328839)) (lf 128108474212521) (lf 3391803)) (node (node (lf 11142328850567662002190) (lf 88520215658510) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131406606491851) (lf 1071967769371164692) (lf 131406606491851) (lf 131406606491851)) (lf 68727597867093) (lf 3408249))) (node (node (node (lf 112161729937549) (lf 6641539521041959993372) (lf 112161729937549) (lf 112161729937549)) (node (lf 135801968418983) (lf 17248927854) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 9002956954059747770404) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672121417788)) (node (node (lf 32437539397643) (lf 9371765731446508404766) (lf 32437539397643) (lf 32437539397643)) (node (lf 8523341883) (lf 82472901722126) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 8560199075189475590194) (lf 6375989279) (lf 6375989279)) (lf 3326229)) (node (node (lf 125906229502117) (lf 9371864823832450269238) (lf 125906229502117) (lf 125906229502117)) (node (lf 118761216090310) (lf 9224443971639603740686) (lf 118761216090310) (lf 118761216090310)) (lf 8389533805) (lf 3162439)) (node (node (lf 3288670225) (lf 141297579147284) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 91269531746326) (lf 16174948559) (lf 16174948559)) (lf 139104664461493) (lf 3441023))) (node (node (node (lf 11745239183) (lf 7379472334386467536924) (lf 11745239183) (lf 11745239183)) (node (lf 12416639145) (lf 1044946175029739594) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 9002920926362240368678) (lf 52232909840411) (lf 52232909840411)) (lf 140204578824415)) (node (node (lf 981886983952629915) (lf 8043708244528061857822) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 738668411462385678) (lf 17114325151) (lf 17114325151)) (node (lf 729121) (lf 1099005860212736104) (lf 729121) (lf 729121)) (lf 3490077)) (node (node (lf 1384489) (lf 9150566947541339553850) (lf 1384489) (lf 1384489)) (node (lf 119860593524939) (lf 909817289648668692) (lf 119860593524939) (lf 119860593524939)) (lf 69826438094895) (lf 3359063)) (node (node (lf 102816619602099) (lf 10805755926) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055269994707) (lf 8560235088593331830806) (lf 133055269994707) (lf 133055269994707)) (lf 136905775308983) (lf 6346391609265000529936)))) (node (node (node (node (lf 2751668241) (lf 7896107262643771342864) (lf 2751668241) (lf 2751668241)) (node (lf 134702859460787) (lf 11007172644) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106587207) (lf 134150754304026) (lf 48934106587207) (lf 48934106587207)) (lf 9445854496202495295672)) (node (node (lf 1243039680132513813) (lf 9297996768450533867548) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 855787295844221082) (lf 76973061865484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9224371956933029609626) (lf 127556905664586) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260675)) (node (node (lf 52231030431771) (lf 7527172396562072010796) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 135249460641806) (lf 2105505) (lf 2105505)) (lf 15638241445) (lf 3522863)) (node (node (lf 59927477723173) (lf 9372081028500401651824) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 909824986230177812) (lf 1695823) (lf 1695823)) (lf 16577896691) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 7379508360984463310872) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 13556596769) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976631447) (lf 111061680865316) (lf 122609976631447) (lf 122609976631447)) (lf 1135045111048782010)) (node (node (lf 1677910037) (lf 6862963501421172195358) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 7748542315054057996300) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 137454523727976) (lf 14832803997) (lf 14832803997)) (lf 3178765)) (node (node (lf 270361) (lf 7822338320538517733428) (lf 270361) (lf 270361)) (node (lf 14430101703) (lf 9076707889463073259534) (lf 14430101703) (lf 14430101703)) (lf 136904835670185) (lf 3375425)) (node (node (lf 855780697969049742) (lf 10805690382) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781587041621250719886) (lf 127550597431316) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1675407239156768820) (lf 3506553))) (node (node (node (lf 25839664226315) (lf 7526983236581629083676) (lf 25839664226315) (lf 25839664226315)) (node (lf 7010591510958326464662) (lf 17248993398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 97867675353126) (lf 14564384981) (lf 14564384981)) (lf 1153060609606779068)) (node (node (lf 50029859659787) (lf 7822257243650597011486) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228243487) (lf 9002686725987477143566) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 7748542346939895201862) (lf 17114587355) (lf 17114587355)) (lf 3293463)) (node (node (lf 125356406571173) (lf 9372026953419035902006) (lf 125356406571173) (lf 125356406571173)) (node (lf 127557846040777) (lf 10066509844) (lf 127557846040777) (lf 127557846040777)) (lf 7315497005) (lf 3342663)) (node (node (lf 11879702673) (lf 270356) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 115458787917846) (lf 14027432081) (lf 14027432081)) (lf 9298276040563618513076) (lf 5829855753602429288464))) (node (node (node (lf 13892968591) (lf 6862972507520915324956) (lf 13892968591) (lf 13892968591)) (node (lf 12416622745) (lf 141302814310504) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 115460666966066) (lf 67626072694811) (lf 67626072694811)) (lf 9445881521099197104318)) (node (node (lf 15944730714125) (lf 8043744273325080887326) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056831) (lf 91268994875406) (lf 1056831) (lf 1056831)) (node (lf 1827025) (lf 9224480053213180903534) (lf 1827025) (lf 1827025)) (lf 3195173)) (node (node (lf 57727112241189) (lf 7822338331533634011208) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1098968476816801812) (lf 1679437) (lf 1679437)) (lf 140203773255855) (lf 3490139)) (node (node (lf 133053122248883) (lf 1157552657650221078) (lf 133053122248883) (lf 133053122248883)) (node (lf 5973385299) (lf 9076843001849941131286) (lf 5973385299) (lf 5973385299)) (lf 1144050661371822262) (lf 8043492064049366286352)))) (node (node (node (node (lf 145140366901264) (lf 9372026932528314974224) (lf 145140366901264) (lf 145140366901264)) (node (lf 9002857885867424759972) (lf 1157522971909570598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 9002812833374113513498) (lf 47834326425623) (lf 47834326425623)) (lf 69827377979451)) (node (node (lf 47832447000599) (lf 8043699236229295472668) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126003273486450842) (lf 97865930522636) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241869853) (lf 135253487173706) (lf 6241869853) (lf 6241869853)) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 8043618181331607306286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 21743894600) (lf 9002812826777043746830) (lf 21743894600) (lf 21743894600)) (lf 66528037642313) (lf 3277107)) (node (node (lf 97318390243469) (lf 137449759055994) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 909835981346619412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846348531) (lf 3178869))) (node (node (node (lf 9887797121270329483274) (lf 8043618169236979400728) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 93696104730989123407855638) (lf 14093533217) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 130852890460196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727732084797)) (node (node (lf 118757994471574) (lf 7379481342685233922078) (lf 118757994471574) (lf 118757994471574)) (node (lf 12685058221) (lf 801718802353127438) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 16778215532) (lf 6376087639) (lf 6376087639)) (lf 3408145)) (node (node (lf 1319065) (lf 9371900851529957670964) (lf 1319065) (lf 1319065)) (node (lf 7047028807) (lf 9002956941965119864846) (lf 7047028807) (lf 7047028807)) (lf 1117024664621220008) (lf 3506497)) (node (node (lf 1071961176664227982) (lf 1044923633766301710) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 135247849947156) (lf 5436465229) (lf 5436465229)) (lf 139104664576181) (lf 3391869))) (node (node (node (lf 43433863553039) (lf 8043492070646436053020) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655849) (lf 1157560356110778418) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 127554489745446) (lf 14564368585) (lf 14564368585)) (lf 69826975227999)) (node (node (lf 10404369013426366930954) (lf 9150422816960100646942) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325103) (lf 84671925010446) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 8781695123058330501190) (lf 14967038111) (lf 14967038111)) (lf 3490073)) (node (node (lf 1324087980348211239) (lf 8043699252721969889338) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 43435877294091) (lf 82470620020756) (lf 43435877294091) (lf 43435877294091)) (lf 68726792233005) (lf 3359055)) (node (node (lf 16174686381) (lf 108862456250388) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 134150485868566) (lf 50033618231379) (lf 50033618231379)) (lf 2023543) (lf 5829873768000938803216))) (node (node (node (lf 5435957261) (lf 7822230220953321111580) (lf 5435957261) (lf 5435957261)) (node (lf 33539064487963) (lf 130852689133676) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510733439131) (lf 134152364916786) (lf 121510733439131) (lf 121510733439131)) (lf 1056893)) (node (node (lf 85837127663781805736280076) (lf 9371927861033094037534) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 747675610717143054) (lf 1564849) (lf 1564849)) (lf 1810641) (lf 3162407)) (node (node (lf 101716168335525) (lf 9372026963314640552008) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315529805) (lf 1044926379994693652) (lf 7315529805) (lf 7315529805)) (lf 1144046262788145326) (lf 3440993)) (node (node (lf 31339638579237) (lf 1157555956185153558) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 9076870023447705403414) (lf 64327135158293) (lf 64327135158293)) (lf 66528440393833) (lf 8043537100045640073232))))) (node (node (node (node (node (lf 1237135) (lf 7527055287578597376016) (lf 1237135) (lf 1237135)) (node (lf 64324987412501) (lf 747686059164614682) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269854716114) (lf 97866870046746) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 113643749955258445145505848)) (node (node (lf 936845490254913678) (lf 7379535384781250838556) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 67623924949019) (lf 1126030759531855982) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855819) (lf 127556637229126) (lf 138003407855819) (lf 138003407855819)) (lf 2105593)) (node (node (lf 990895282853224588) (lf 8043618178033072422952) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 108861181181966) (lf 1548449) (lf 1548449)) (lf 1777825) (lf 3375405)) (node (node (lf 8560118009301034123428) (lf 9372026966613175435342) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849485) (lf 14093533204) (lf 121509793849485) (lf 121509793849485)) (lf 111225898279995991730552880) (lf 3178857))) (node (node (node (lf 5033271307) (lf 6420178589958019465240) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 11946696754) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 9076843004048964386842) (lf 119311441748167) (lf 119311441748167)) (lf 8255135803)) (node (node (lf 10671562903) (lf 8855419025868775440412) (lf 10671562903) (lf 10671562903)) (node (lf 8389107771) (lf 9396125708) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 134154512400466) (lf 8389369885) (lf 8389369885)) (lf 3514795)) (node (node (lf 8191075032088930599054) (lf 9371864819434403758126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468220762757857351) (lf 9002902898769591320590) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 132506789388489) (lf 3359031)) (node (node (lf 34637770711055) (lf 10805673996) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439695047) (lf 945866977925742612) (lf 122609439695047) (lf 122609439695047)) (lf 16309182643) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 6198817663272125448220) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642841255) (lf 1319020) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901719) (lf 8560199067492894195748) (lf 8120901719) (lf 8120901719)) (lf 68727329235005)) (node (node (lf 17044376608779) (lf 8043591150937750011934) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228341815) (lf 1125977980355641358) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 137455329034356) (lf 8523604055) (lf 8523604055)) (lf 3178773)) (node (node (lf 160532187676709) (lf 8855274924974350483510) (lf 160532187676709) (lf 160532187676709)) (node (lf 128107132035271) (lf 1098956382189486094) (lf 128107132035271) (lf 128107132035271)) (lf 1007727) (lf 3260741)) (node (node (lf 3288703017) (lf 1107974028549603342) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 9076491721079005593622) (lf 5436416017) (lf 5436416017)) (lf 136905641205941) (lf 3359103))) (node (node (node (lf 9961593105863934074890) (lf 6862945485923151052828) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825541145) (lf 108862456561734) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 137450094542886) (lf 1794139) (lf 1794139)) (lf 115457138711701987074490430)) (node (node (lf 120409073901723) (lf 8043699237328807100446) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 7305649321597894688782) (lf 17114325175) (lf 17114325175)) (node (lf 778321) (lf 1071967769371443274) (lf 778321) (lf 778321)) (lf 3375389)) (node (node (lf 11745435815) (lf 8043735281518988918842) (lf 11745435815) (lf 11745435815)) (node (lf 6107521035) (lf 1098962979258581012) (lf 6107521035) (lf 6107521035)) (lf 69826572574767) (lf 3293523)) (node (node (lf 168228903354419) (lf 134151224066068) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410953392339) (lf 891795196839772182) (lf 120410953392339) (lf 120410953392339)) (lf 136905775538391) (lf 7600761199080276983824)))) (node (node (node (node (lf 1630359) (lf 8043618164838932889616) (lf 1630359) (lf 1630359)) (node (lf 101716973740197) (lf 17248239642) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184283858) (lf 127553684439066) (lf 134155184283858) (lf 134155184283858)) (lf 136905641238713)) (node (node (lf 46732801155093) (lf 8043618171436002656284) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 7453124193896525578252) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 135253218738246) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195139)) (node (node (lf 52228882915351) (lf 9372026945722454507560) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 9530343438) (lf 2105529) (lf 2105529)) (lf 1990885) (lf 3359023)) (node (node (lf 1044936280432255140) (lf 9298276023513268551766) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 990906280989769868) (lf 16375513108) (lf 990906280989769868) (lf 990906280989769868)) (lf 132507191877809) (lf 3285391))) (node (node (node (lf 1155085) (lf 7822131139562495524888) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 13288874054) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415255) (lf 9224119724561060380708) (lf 135804250415255) (lf 135804250415255)) (lf 1144052860663513306)) (node (node (lf 118209782210711) (lf 9372026939125384740892) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 137448349712396) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 130857453863016) (lf 14832853149) (lf 14832853149)) (lf 3211529)) (node (node (lf 1318945) (lf 9371765743541136310324) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 909805197302775822) (lf 118211393167559) (lf 118211393167559)) (lf 136905372803273) (lf 3473723)) (node (node (lf 91277957943850287122137102) (lf 1157507577135939598) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 1098989367538040852) (lf 131405532717199) (lf 131405532717199)) (lf 68727597867061) (lf 3424633))) (node (node (node (lf 112161730035853) (lf 6715326497336932417564) (lf 112161730035853) (lf 112161730035853)) (node (lf 135801968418967) (lf 16375881844) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 1071946878650515492) (lf 8120901705) (lf 8120901705)) (lf 114852675792886373586534460)) (node (node (lf 50029725442059) (lf 7379535385880762466334) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228309039) (lf 7453160223793056235534) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 909824988512075826) (lf 8523603999) (lf 8523603999)) (lf 3162391)) (node (node (lf 98967590600869) (lf 9371873831031705026614) (lf 98967590600869) (lf 98967590600869)) (node (lf 127557309112518) (lf 9076897040647423164430) (lf 127557309112518) (lf 127557309112518)) (lf 7584194605) (lf 3211591)) (node (node (lf 7583703057) (lf 90170758299668) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 97866601611286) (lf 14027448465) (lf 14027448465)) (lf 139104664330421) (lf 3473791))) (node (node (node (lf 13892722831) (lf 8043555121041219354652) (lf 13892722831) (lf 13892722831)) (node (lf 12416639129) (lf 111057922768929) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195803) (lf 9002956955159259398182) (lf 67626341195803) (lf 67626341195803)) (lf 140204578824383)) (node (node (lf 119859250954395) (lf 9150512888952648220702) (lf 119859250954395) (lf 119859250954395)) (node (lf 516157) (lf 8781388847497343172622) (lf 516157) (lf 516157)) (node (lf 106390194915959185433296928) (lf 1108016358136594540) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359007)) (node (node (lf 26940786663461) (lf 9298140900131284402234) (lf 26940786663461) (lf 26940786663461)) (node (lf 13826097355) (lf 945846087204503572) (lf 13826097355) (lf 13826097355)) (lf 140203907735759) (lf 3424599)) (node (node (lf 133602945179827) (lf 17248206870) (lf 133602945179827) (lf 133602945179827)) (node (lf 133055538430163) (lf 9002956946363166375958) (lf 133055538430163) (lf 133055538430163)) (lf 140204310421719) (lf 6862900443329807499280)))) (node (node (node (node (lf 4899151889) (lf 7600977371862391160848) (lf 4899151889) (lf 4899151889)) (node (lf 134702322573477) (lf 141298250907684) (lf 134702322573477) (lf 134702322573477)) (node (lf 52232641470535) (lf 135250265948186) (lf 52232641470535) (lf 52232641470535)) (lf 2056315)) (node (node (lf 1237015) (lf 9371783744745506291740) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261234) (lf 82472767504396) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869909) (lf 13556875338) (lf 6241869909) (lf 6241869909)) (lf 3285391)) (node (node (lf 34636696838159) (lf 9371864818334892130348) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 137448483930126) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16443547813) (lf 3162419)) (node (node (lf 59926403915789) (lf 10805583892) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 1044932977064558612) (lf 61028197556295) (lf 61028197556295)) (lf 16846332147) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 7822230218754297856024) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258007) (lf 13557309514) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 115459727441956) (lf 135804116164807) (lf 135804116164807)) (lf 1144052310303523002)) (node (node (lf 31337759301653) (lf 7527046288075924013086) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107373) (lf 738668406630416398) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 15972810860) (lf 16980353229) (lf 16980353229)) (lf 3244301)) (node (node (lf 270353) (lf 9371864822732938641460) (lf 270353) (lf 270353)) (node (lf 117661570236615) (lf 9224281842053018107918) (lf 117661570236615) (lf 117661570236615)) (lf 1117024664621449416) (lf 3408193)) (node (node (lf 1071961176731410598) (lf 17248141326) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092566125297806) (lf 1071984262045827092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1675405039931916340) (lf 3539321))) (node (node (node (lf 43431850270731) (lf 7600770212876601507868) (lf 43431850270731) (lf 43431850270731)) (node (lf 9076653869361651925158) (lf 16778535034) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 108862791794726) (lf 14564384969) (lf 14564384969)) (lf 1153060609204125884)) (node (node (lf 50031738740763) (lf 7896044219945569435678) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 9076473702282449567758) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 909835983628353606) (lf 14967070879) (lf 14967070879)) (lf 3326231)) (node (node (lf 1368103) (lf 9372062982216054931510) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 909809593067159572) (lf 1663051) (lf 1663051)) (lf 68727060930637) (lf 3195211)) (node (node (lf 16174686383) (lf 1318932) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 127553416003606) (lf 14027399313) (lf 14027399313)) (lf 9298276040563618382004) (lf 6198790635077291409424))) (node (node (node (lf 927837191354318991) (lf 7600842270470639566876) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622837) (lf 1157555961688080488) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357895706) (lf 127555295051826) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445881518900173848766)) (node (node (lf 51129237069845) (lf 8855419026968287068190) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 7305658328797149446158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2105567) (lf 3260709)) (node (node (lf 7046766631) (lf 9371864833728054919240) (lf 7046766631) (lf 7046766631)) (node (lf 7315497035) (lf 1107975676205760532) (lf 7315497035) (lf 7315497035)) (lf 139654084813006) (lf 3318163)) (node (node (lf 133053390684339) (lf 88520753250326) (lf 133053390684339) (lf 133053390684339)) (node (lf 6241820755) (lf 1098960780235997206) (lf 6241820755) (lf 6241820755)) (lf 1117028513516011702) (lf 6346436645261274316816)))) (node (node (node (node (lf 145140367032336) (lf 5829873772398985314328) (lf 145140367032336) (lf 145140367032336)) (node (lf 1098981675520925874) (lf 141298385125414) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426781003799) (lf 8560181047596826542106) (lf 65426781003799) (lf 65426781003799)) (lf 8389615675)) (node (node (lf 47832447049751) (lf 9371864809538799108124) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004372998078618) (lf 108861046964236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820749) (lf 137452510462026) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 8855274920576303972398) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 21743960136) (lf 9076599803072016171022) (lf 21743960136) (lf 21743960136)) (lf 66528037642281) (lf 3309875)) (node (node (lf 103915460010125) (lf 725157614727577612) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 945864778902454292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880275) (lf 3277173))) (node (node (node (lf 9887797121271134789642) (lf 7896107267041817853976) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 93696104730989123407757334) (lf 14094180434) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 134151425392676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727732019293)) (node (node (lf 972878685320454294) (lf 8043564129339985739806) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058205) (lf 891790796242714638) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 134156391448686) (lf 6376087631) (lf 6376087631)) (lf 3440913)) (node (node (lf 1319057) (lf 9298122882434240004148) (lf 1319057) (lf 1319057)) (node (lf 598087) (lf 9076743918260092289038) (lf 598087) (lf 598087)) (lf 9150666052578913616040) (lf 3522881)) (node (node (lf 3288719405) (lf 88520216379406) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 1108019656671526932) (lf 5436465169) (lf 5436465169)) (lf 139104933028069) (lf 3416479))) (node (node (node (lf 25840603750411) (lf 8855148809891132719132) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825655833) (lf 909835987185123398) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 11140956198) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186634747998)) (node (node (lf 10404369013426501148682) (lf 9297996769550045495326) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325087) (lf 9076491716680959082510) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 945866979670638666) (lf 17114587343) (lf 17114587343)) (lf 3522841)) (node (node (lf 161631296618535) (lf 9371864826031473524794) (lf 161631296618535) (lf 161631296618535)) (node (lf 6107537483) (lf 1098960780235292692) (lf 6107537483) (lf 6107537483)) (lf 1957999) (lf 3162451)) (node (node (lf 16174686377) (lf 127554154201108) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 135249997512726) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 69827109511255) (lf 6198808649475800924176))) (node (node (node (lf 5436219409) (lf 8043591149838238384156) (lf 5436219409) (lf 5436219409)) (node (lf 67624059232283) (lf 141303619682412) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139083) (lf 135251876560946) (lf 138003542139083) (lf 138003542139083)) (lf 1056889)) (node (node (lf 85837127663781805736230924) (lf 9372026940224896368670) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 9002758783581515202574) (lf 1564833) (lf 1564833)) (lf 2105565) (lf 3211559)) (node (node (lf 128104447402149) (lf 9371927886321861476428) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448781) (lf 1125991174495322132) (lf 5436448781) (lf 5436448781)) (lf 139654017433774) (lf 3473761)) (node (node (lf 33538661834789) (lf 1098966829831716886) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852466261) (lf 90170288537626) (lf 7852466261) (lf 7852466261)) (lf 66528440393817) (lf 6420241635954756255760))))) (node (node (node (node (node (lf 1368207) (lf 8043564121643404345360) (lf 1368207) (lf 1368207)) (node (lf 64324987297813) (lf 10335035418) (lf 64324987297813) (lf 64324987297813)) (node (lf 120960776315090) (lf 108861986488346) (lf 120960776315090) (lf 120960776315090)) (lf 113643749955257345633878072)) (node (node (lf 936845490254913676) (lf 7600896313666168111132) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11585104751533025091610) (lf 1126035157578367094) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 120410684874907) (lf 13288439878) (lf 120410684874907) (lf 120410684874907)) (lf 2105585)) (node (node (lf 1302559) (lf 7822320299542938452008) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 111060204470286) (lf 2105533) (lf 2105533)) (lf 2105553) (lf 3391789)) (node (node (lf 1044931881915957412) (lf 9298122900026426048596) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 120960239378634) (lf 15570108436) (lf 120960239378634) (lf 120960239378634)) (lf 111225898279994892218925104) (lf 3211625))) (node (node (node (lf 1812062219) (lf 6641539518842936737816) (lf 1812062219) (lf 1812062219)) (node (lf 31339772796967) (lf 11946434610) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 91270471270436) (lf 135804250415315) (lf 135804250415315)) (lf 140204713140443)) (node (node (lf 118209782161559) (lf 9150566931048665137180) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 130851279847436) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 135254024044626) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 8043708253324154880046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 179225630408775) (lf 9076689875064563744782) (lf 179225630408775) (lf 179225630408775)) (lf 136904835899593) (lf 3522871)) (node (node (lf 61026049777679) (lf 891801246301208588) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717255) (lf 1044946171204288532) (lf 131405532717255) (lf 131405532717255)) (lf 9224480056519836713138) (lf 3277175))) (node (node (node (lf 94568470151309) (lf 6346391615862070296604) (lf 94568470151309) (lf 94568470151309)) (node (lf 105015642841239) (lf 2105452) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401625) (lf 9002920925262728740900) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658419772)) (node (node (lf 32437673631771) (lf 6863008537417445982238) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 6051207674188580175886) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 137455463252086) (lf 6376054815) (lf 6376054815)) (lf 3277077)) (node (node (lf 99517413531813) (lf 9150422830154240180278) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906183) (lf 1107963581578444814) (lf 128107668906183) (lf 128107668906183)) (lf 909387) (lf 3293509)) (node (node (lf 3288702993) (lf 1107963582316724238) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 90170020102166) (lf 7583965201) (lf 7583965201)) (lf 136905641074869) (lf 3383707))) (node (node (node (lf 9961593105864873598986) (lf 8043537106642709839900) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 1071965573770756166) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978075) (lf 891803992932794406) (lf 67626206978075) (lf 67626206978075)) (lf 140204578889967)) (node (node (lf 102265185861787) (lf 9371864810638310735902) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819226783) (lf 7453223274187839537166) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 1126010965705195594) (lf 761945) (lf 761945)) (lf 3391773)) (node (node (lf 12282355879) (lf 8043744288718243676218) (lf 12282355879) (lf 12282355879)) (node (lf 12175256455500821782538) (lf 747687700647411732) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 62129856700463) (lf 3342675)) (node (node (lf 168229171789875) (lf 738678859641421846) (lf 168229171789875) (lf 168229171789875)) (node (lf 133605361377491) (lf 9002920917566147346454) (lf 133605361377491) (lf 133605361377491)) (lf 140204444672215) (lf 8043483056850111528976)))) (node (node (node (node (lf 1630375) (lf 7527172381168909221904) (lf 1630375) (lf 1630375)) (node (lf 134702591025331) (lf 891801247240732698) (lf 134702591025331) (lf 134702591025331)) (node (lf 134155184308437) (lf 10335649818) (lf 134155184308437) (lf 134155184308437)) (lf 9445854497302812229816)) (node (node (lf 1243039678521868309) (lf 8855274910680699322396) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 138001528610995) (lf 9395404812) (lf 138001528610995) (lf 138001528610995)) (node (lf 8191345281055680184474) (lf 137452242026566) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3219847)) (node (node (lf 34636696870927) (lf 9371765739143089799212) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 130851414065166) (lf 1450145) (lf 1450145)) (lf 1982692) (lf 3457327)) (node (node (lf 1417261) (lf 9372026973210245202010) (lf 1417261) (lf 1417261)) (node (lf 120960038027404) (lf 16509747220) (lf 120960038027404) (lf 120960038027404)) (lf 1153054011731607728) (lf 3408241))) (node (node (node (lf 42332338626571) (lf 8043492068447412797464) (lf 42332338626571) (lf 42332338626571)) (node (lf 34638307680279) (lf 13288611910) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976631495) (lf 97867541135396) (lf 122609976631495) (lf 122609976631495)) (lf 1144052860663513274)) (node (node (lf 14429905047) (lf 6862945487022662680606) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 7453376395475658784780) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 134155988795496) (lf 14832804045) (lf 14832804045)) (lf 3293449)) (node (node (lf 270367) (lf 8043618184630142189620) (lf 270367) (lf 270367)) (node (lf 13893181639) (lf 8781559984283183562766) (lf 13893181639) (lf 13893181639)) (lf 136905372803241) (lf 3506491)) (node (node (lf 131403519221927) (lf 725164211931660302) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 1107996566926999572) (lf 131406606491847) (lf 131406606491847)) (lf 66528305913909) (lf 3449251))) (node (node (node (lf 918828892453732493) (lf 6862900449926877265948) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322663) (lf 17248977012) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 1125990074984267812) (lf 5973286937) (lf 5973286937)) (lf 1153060609606975708)) (node (node (lf 50031738724379) (lf 7527109338470707314718) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 7748308128972945932302) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 1044932977333436466) (lf 14967070935) (lf 14967070935)) (lf 3211543)) (node (node (lf 125355869667493) (lf 9371900852629469298742) (lf 125355869667493) (lf 125355869667493)) (node (lf 127557845983430) (lf 9224480000436622770190) (lf 127557845983430) (lf 127557845983430)) (lf 8389501005) (lf 3260743)) (node (node (lf 11879702701) (lf 91270269943828) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 108861718052886) (lf 14027432137) (lf 14027432137)) (lf 134705544077493) (lf 3506559))) (node (node (node (lf 113811198713999) (lf 9297933718055750565916) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 111059332333642) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 108863597101106) (lf 67626072694859) (lf 67626072694859)) (lf 140204310388927)) (node (node (lf 119859250970779) (lf 9371873817837565493278) (lf 119859250970779) (lf 119859250970779)) (node (lf 516153) (lf 9002749776382260445198) (lf 516153) (lf 516153)) (node (lf 1827037) (lf 1126030756914511980) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 31338833174565) (lf 9371927876426256826426) (lf 31338833174565) (lf 31338833174565)) (node (lf 14631403723) (lf 1044925280483049492) (lf 14631403723) (lf 14631403723)) (lf 140203907735727) (lf 3539287)) (node (node (lf 133603213615283) (lf 1157522970835828758) (lf 133603213615283) (lf 133603213615283)) (node (lf 133055538446547) (lf 9076743922658138800150) (lf 133055538446547) (lf 133055538446547)) (lf 140204310192311) (lf 7379409277394614468624)))) (node (node (node (node (lf 4899282961) (lf 9371864802941729341456) (lf 4899282961) (lf 4899282961)) (node (lf 134702591025317) (lf 11141390374) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470487) (lf 137449289236506) (lf 52232641470487) (lf 52232641470487)) (lf 8523849851)) (node (node (lf 30238650343447) (lf 7527172387765978988572) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227824150620029082) (lf 84671790792716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 130855440597066) (lf 6241869901) (lf 6241869901)) (lf 3293443)) (node (node (lf 52228882882575) (lf 6863008546213539004462) (lf 52228882882575) (lf 52228882882575)) (node (lf 5704884297) (lf 7453286324582622838798) (lf 5704884297) (lf 5704884297)) (lf 134155989721252) (lf 3195187)) (node (node (lf 11068532865974057410572) (lf 1319041) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 43435743043599) (lf 1071954575231434772) (lf 43435743043599) (lf 43435743043599)) (lf 16443662547) (lf 3506545))) (node (node (node (lf 42334217707533) (lf 7896017195049270280216) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307581975) (lf 13557047370) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164759) (lf 127554355527716) (lf 135804116164759) (lf 135804116164759)) (lf 2072701)) (node (node (lf 3825410069) (lf 8043555122140730982430) (lf 3825410069) (lf 3825410069)) (node (lf 12685107357) (lf 747675606019375118) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 16375513196) (lf 14832738461) (lf 14832738461)) (lf 3326221)) (node (node (lf 1319071) (lf 9150539922645040398388) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 8560235084195285319694) (lf 1646665) (lf 1646665)) (lf 1117024664621449384) (lf 3440961)) (node (node (lf 1071953480082833550) (lf 891801246435426318) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 1108013059601661972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1675407238955171892) (lf 3187075))) (node (node (node (lf 25840603766799) (lf 7822131141761518780444) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651925142) (lf 17249026170) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 111061815083046) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 50031738707979) (lf 8043618172535514284062) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341855) (lf 9224047654872394416142) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 9002920943954426413126) (lf 14967038159) (lf 14967038159)) (lf 3408153)) (node (node (lf 30239724216359) (lf 9372080996614564446262) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 945838390622994452) (lf 50033081294923) (lf 50033081294923)) (lf 68727060930605) (lf 3342667)) (node (node (lf 11879686313) (lf 2105364) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 10067214358) (lf 16174948497) (lf 16174948497)) (lf 9150688575524852891828) (lf 6420151563962208682000))) (node (node (node (lf 1187857) (lf 8043564128240474112028) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 1157559260223012968) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 11946262578) (lf 121510733439179) (lf 121510733439179)) (lf 2105473)) (node (node (lf 51129237069837) (lf 9150566932148176764958) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 7453232281387094294542) (lf 1564861) (lf 1564861)) (lf 1826977) (lf 3309861)) (node (node (lf 7046766629) (lf 8855365006862502707272) (lf 7046766629) (lf 7046766629)) (node (lf 5167996941) (lf 11140382740) (lf 5167996941) (lf 5167996941)) (lf 139654084812974) (lf 3375457)) (node (node (lf 133053390700723) (lf 141297311383574) (lf 133053390700723) (lf 133053390700723)) (node (lf 7852433491) (lf 1107967979624955926) (lf 7852433491) (lf 7852433491)) (lf 1144050111280234678) (lf 6420223621556246741008)))) (node (node (node (node (lf 145140367032344) (lf 6862891440528599253016) (lf 145140367032344) (lf 145140367032344)) (node (lf 1098979476296319140) (lf 1157555957258895398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426780905495) (lf 909811794372542490) (lf 65426780905495) (lf 65426780905495)) (lf 68727731871803)) (node (node (lf 1252047977422454807) (lf 8043708243428550230044) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124085) (lf 111060070252556) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 127557442535506) (lf 8389369941) (lf 8389369941)) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 9371783754641110941742) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 21743960140) (lf 7453376396575170412558) (lf 21743960140) (lf 21743960140)) (lf 66527500509225) (lf 3326259)) (node (node (lf 103365905588388) (lf 141296639574028) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912858300615) (lf 1044943972181000212) (lf 114912858300615) (lf 114912858300615)) (lf 16577880243) (lf 3309941))) (node (node (node (lf 95118293082253) (lf 9371864807339775852568) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107957927) (lf 17248698450) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 135250937036836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727732019261)) (node (node (lf 972878685320454294) (lf 6862999530218191224862) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091061) (lf 945833992576466958) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 135255903092846) (lf 8523604059) (lf 8523604059)) (lf 3457297)) (node (node (lf 1351717) (lf 9372026952319524274228) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1044913186124136462) (lf 7047028807) (lf 7047028807)) (lf 909421) (lf 3547567)) (node (node (lf 3288719401) (lf 141296774512654) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 1126034055449444372) (lf 5436448841) (lf 5436448841)) (lf 139104933028053) (lf 3473789))) (node (node (node (lf 43432789794827) (lf 9150296715071022415900) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639543) (lf 945864784204152902) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 130853024677926) (lf 14564368537) (lf 14564368537)) (lf 115457138711704186634747966)) (node (node (lf 102815008792731) (lf 9371783745845017919518) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 6125057700878335901710) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 8781695125257353756746) (lf 17114587295) (lf 17114587295)) (lf 3195163)) (node (node (lf 161631833489447) (lf 8043708259921224646714) (lf 161631833489447) (lf 161631833489447)) (node (lf 5167996939) (lf 738675003700232212) (lf 5167996939) (lf 5167996939)) (lf 8523751535) (lf 3195219)) (node (node (lf 16174686353) (lf 10805411860) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 137449020801046) (lf 185823237144659) (lf 185823237144659)) (lf 69827109511223) (lf 6420169578360718196752))) (node (node (node (lf 82209907429036952849072140) (lf 6863008536317934354460) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638576115739) (lf 135250735710316) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 137450899849266) (lf 122610245066955) (lf 122610245066955)) (lf 1056881)) (node (node (lf 103914386186381) (lf 7379481348182792060968) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105535) (lf 9076545759876487626766) (lf 2105535) (lf 2105535)) (lf 1810593) (lf 3260711)) (node (node (lf 128104984289447) (lf 9372026965513663807564) (lf 128104984289447) (lf 128104984289447)) (node (lf 7315496973) (lf 11945787412) (lf 7315496973) (lf 7315496973)) (lf 1974385) (lf 3490145)) (node (node (lf 33538661834773) (lf 1157560354231730198) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973385237) (lf 91269800181786) (lf 5973385237) (lf 5973385237)) (lf 66528440393785) (lf 7379472327789397770256))))) (node (node (node (node (node (lf 1630351) (lf 7822230214356251344912) (lf 1630351) (lf 1630351)) (node (lf 93091568025198314593337380) (lf 10805788698) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854716114) (lf 111061009776666) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905775554793)) (node (node (lf 29139004497941) (lf 7822257242551085383708) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648923) (lf 78074720927756) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855771) (lf 130855172161606) (lf 138003407855771) (lf 138003407855771)) (lf 3162371)) (node (node (lf 17044242358287) (lf 7896107275837910876200) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 115458251046926) (lf 1515697) (lf 1515697)) (lf 1712289) (lf 3457325)) (node (node (lf 1044936279962468516) (lf 9372026969911710318676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 990906280989769868) (lf 884756) (lf 990906280989769868) (lf 990906280989769868)) (lf 132507192074449) (lf 3309929))) (node (node (node (lf 5033287691) (lf 6862900447727854010392) (lf 5033287691) (lf 5033287691)) (node (lf 31339772796951) (lf 17248436274) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 7453232293481722200100) (lf 119311441748119) (lf 119311441748119)) (lf 140204578857179)) (node (node (lf 12282224791) (lf 9298140883638609985564) (lf 12282224791) (lf 12282224791)) (node (lf 4094074909) (lf 134149814779916) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 137453047332946) (lf 14832853197) (lf 14832853197)) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 9372026949020989390894) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167279687) (lf 9224263827654508593166) (lf 179226167279687) (lf 179226167279687)) (lf 136904835899561) (lf 3359035)) (node (node (lf 11142328850567662002214) (lf 141296640294924) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 113813078204559) (lf 111057922768916) (lf 113813078204559) (lf 113813078204559)) (lf 2007157) (lf 3375481))) (node (node (node (lf 112160656195725) (lf 6420178592157042720796) (lf 112160656195725) (lf 112160656195725)) (node (lf 135802505322675) (lf 15973228654) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 8560235096289913225252) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672658288700)) (node (node (lf 50029859676187) (lf 8043600158137004769310) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 6124994650483552600078) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 8560181060790966075442) (lf 8523604047) (lf 8523604047)) (lf 3293461)) (node (node (lf 125905692598437) (lf 9371846809433940754486) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044953874766045382) (lf 1125977980356362254) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1007691) (lf 3342661)) (node (node (lf 7583703085) (lf 1125988427059118094) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 7305649325995941199894) (lf 14027448525) (lf 14027448525)) (lf 139104664461525) (lf 3408255))) (node (node (node (lf 10671497359) (lf 6862963500321660567580) (lf 10671497359) (lf 10671497359)) (node (lf 12416639157) (lf 1157555959406379078) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 9002902911963730853926) (lf 52232909905947) (lf 52232909905947)) (lf 140204578889919)) (node (node (lf 119857371906203) (lf 7896134291938117009438) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325167) (lf 7748371179367729233934) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 9003056058540317540434) (lf 1056857) (lf 1056857)) (lf 3440925)) (node (node (lf 100067236446375) (lf 8855419042361449857082) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410416455883) (lf 11006148628) (lf 120410416455883) (lf 120410416455883)) (lf 7449731119) (lf 3391829)) (node (node (lf 168229171806259) (lf 1157516373765963798) (lf 168229171806259) (lf 168229171806259)) (node (lf 119861130461395) (lf 9076707893861119770646) (lf 119861130461395) (lf 119861130461395)) (lf 140204444672183) (lf 6198817656675055681552)))) (node (node (node (node (lf 108862792450190) (lf 7600959357463881646096) (lf 108862792450190) (lf 108862792450190)) (node (lf 103915996995749) (lf 1157562553523453978) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 130852219371546) (lf 1761367) (lf 1761367)) (lf 9445854497302006923448)) (node (node (lf 1243039680132481045) (lf 9150422815860589019164) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 138001260109979) (lf 909804095509004300) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 115462277578826) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227907)) (node (node (lf 52228882915343) (lf 8043618180232095678508) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 134149948997646) (lf 2105521) (lf 2105521)) (lf 16443580645) (lf 3506479)) (node (node (lf 59926672416805) (lf 9372063014101892137072) (lf 59926672416805) (lf 59926672416805)) (node (lf 120960239378572) (lf 16778215444) (lf 120960239378572) (lf 120960239378572)) (lf 1153054011328954544) (lf 3441009))) (node (node (node (lf 42334217674763) (lf 7600842268271616311320) (lf 42334217674763) (lf 42334217674763)) (node (lf 30239992635415) (lf 17248600134) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068499) (lf 108862657576996) (lf 135804653068499) (lf 135804653068499)) (lf 1144052860663316666)) (node (node (lf 963870386419859607) (lf 8043537107742221467678) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 7748524300655548481548) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 135255500439656) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 270365) (lf 7822320306140008218676) (lf 270365) (lf 270365)) (node (lf 14430052551) (lf 9002920913168100835342) (lf 14430052551) (lf 14430052551)) (lf 132506789159081) (lf 3350935)) (node (node (lf 131404458746023) (lf 747686058359308302) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 1108000964973576212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727329169461) (lf 3473785))) (node (node (node (lf 1171471) (lf 7379409283991684235292) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 16510099574) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901657) (lf 9224443983734231646244) (lf 8120901657) (lf 8120901657)) (lf 1153060609606975676)) (node (node (lf 32437673615371) (lf 7600896314765679738910) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341879) (lf 675618016679084046) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 1107983372787744818) (lf 14967070927) (lf 14967070927)) (lf 3277079)) (node (node (lf 125356406538405) (lf 9371909859828724056118) (lf 125356406538405) (lf 125356406538405)) (node (lf 1044953874766045382) (lf 738672804676943892) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 8389500973) (lf 3293511)) (node (node (lf 11879702697) (lf 141298384551956) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 111060741341206) (lf 16174948557) (lf 16174948557)) (lf 9298276040563618513108) (lf 3539327))) (node (node (node (lf 13892837519) (lf 6715398554930970476572) (lf 13892837519) (lf 13892837519)) (node (lf 12416622761) (lf 141300801044554) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 111062620389426) (lf 50033349713947) (lf 50033349713947)) (lf 9445881521099733975230)) (node (node (lf 1286173) (lf 8043735266125826129950) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 9224110705267177717774) (lf 516145) (lf 516145)) (node (lf 1827033) (lf 1108019656671527020) (lf 1827033) (lf 1827033)) (lf 3178789)) (node (node (lf 2751782949) (lf 9372026955618059157562) (lf 2751782949) (lf 2751782949)) (node (lf 14631420107) (lf 90167201529876) (lf 14631420107) (lf 14631420107)) (lf 132507191861423) (lf 3391835)) (node (node (lf 1089973376620331187) (lf 1044923634303172630) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1744981) (lf 8781695096670051434518) (lf 1744981) (lf 1744981)) (lf 1144050661371822294) (lf 7526983229984559317008)))) (node (node (node (node (lf 4899282969) (lf 8043708236831480463376) (lf 4899282969) (lf 4899282969)) (node (lf 134702859460773) (lf 17248337958) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 801725403315453978) (lf 65426781003847) (lf 65426781003847)) (lf 69827377979483)) (node (node (lf 47830836387863) (lf 8043681221830785957916) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004373065261210) (lf 90169349013516) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369947) (lf 134153975529546) (lf 8389369947) (lf 8389369947)) (lf 3318163)) (node (node (lf 86441664234464075638292494) (lf 7600896323561772761134) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 178126521466952) (lf 801718806245687310) (lf 178126521466952) (lf 178126521466952)) (lf 1908841) (lf 3227955)) (node (node (lf 90673421238059478307602444) (lf 17247862817) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197523471) (lf 1107983372787269652) (lf 61028197523471) (lf 61028197523471)) (lf 16443662515) (lf 3539313))) (node (node (node (lf 42334217805837) (lf 9371765728147973521432) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 17248632906) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 11006738468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727732084845)) (node (node (lf 84628054252200188107210772) (lf 6862972508620426952734) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 9529622542) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 16509747308) (lf 16980353181) (lf 16980353181)) (lf 3211535)) (node (node (lf 1319069) (lf 9298113875234985246772) (lf 1319069) (lf 1319069)) (node (lf 5973286983) (lf 945833994321805326) (lf 5973286983) (lf 5973286983)) (lf 1117020815994978472) (lf 3473729)) (node (node (lf 1071961176731410574) (lf 945844441963970574) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092016033906830) (lf 134148204101652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104664576213) (lf 3219847))) (node (node (node (lf 43432789811215) (lf 7895918118056491204636) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651826838) (lf 141299190431794) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384921) (lf 115459861659686) (lf 14564384921) (lf 14564384921)) (lf 69827243663423)) (node (node (lf 10404368998033204142090) (lf 8855274911780210950174) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325111) (lf 6051225688587089690638) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 945864780647383110) (lf 17114587351) (lf 17114587351)) (lf 3424537)) (node (node (lf 1324087980348211239) (lf 8043681238323460374586) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5302231115) (lf 1044917583901540372) (lf 5302231115) (lf 5302231115)) (lf 62129722466349) (lf 3539277)) (node (node (lf 11879686289) (lf 97867339808788) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 130851950936086) (lf 1728595) (lf 1728595)) (lf 9298276040562678857908) (lf 7600743184681767469072))) (node (node (node (lf 1140973581) (lf 6862999529118679597084) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 1126027460996972648) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 130853829984306) (lf 138003542139091) (lf 138003542139091)) (lf 1056895)) (node (node (lf 85837127663781805736280084) (lf 9298140884738121613342) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 7748380186566983991310) (lf 1564857) (lf 1564857)) (lf 1810649) (lf 3326245)) (node (node (lf 97318121824421) (lf 9371873840927309676616) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710733) (lf 945847186716147732) (lf 59928551710733) (lf 59928551710733)) (lf 131957436039342) (lf 3408225)) (node (node (lf 1482805) (lf 1071945232067444758) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 9003083047152732979222) (lf 5704933397) (lf 5704933397)) (lf 2039929) (lf 7379454313390888255504)))) (node (node (node (node (lf 1006739467) (lf 8043483061248158040088) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675319574692) (lf 1157560355305472038) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038939215151126) (lf 8560235090792355086362) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523833435)) (node (node (lf 1252047979033067543) (lf 8043735265026314502172) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124077) (lf 115458116829196) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 14093746258) (lf 6241820701) (lf 6241820701)) (lf 3449251)) (node (node (lf 87421577519247) (lf 7600959373956556062766) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 7748524301755060109326) (lf 1630279) (lf 1630279)) (lf 1621357445551554600) (lf 3391797)) (node (node (lf 103365905588364) (lf 1157507577001721868) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967755) (lf 108858899480596) (lf 131405666967755) (lf 131405666967755)) (lf 16846315731) (lf 3342709))) (node (node (node (lf 112710479126669) (lf 7822347312344609701912) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669491) (lf 15570575464) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401685) (lf 137449960325156) (lf 5973401685) (lf 5973401685)) (lf 68727329366109)) (node (node (lf 118759605141657) (lf 7822230222052832739358) (lf 118759605141657) (lf 118759605141657)) (node (lf 12684992669) (lf 1098956382188765198) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 137454926381166) (lf 6376087583) (lf 6376087583)) (lf 3490065)) (node (node (lf 160531650773029) (lf 7896044233139708969014) (lf 160531650773029) (lf 160531650773029)) (node (lf 7047094345) (lf 9076842997451894620174) (lf 7047094345) (lf 7047094345)) (lf 1007725) (lf 3178821)) (node (node (lf 3288719377) (lf 1071945231530573838) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 84672461881366) (lf 7583965261) (lf 7583965261)) (lf 139104933028021) (lf 3506557))) (node (node (node (lf 43433863667727) (lf 9297870667660967264284) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 1044943976006484038) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 134151559610406) (lf 16711885001) (lf 16711885001)) (lf 115457138711704186634616894)) (node (node (lf 120407194837147) (lf 7600959365160463040542) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 90169483231246) (lf 12819292335) (lf 12819292335)) (node (lf 778333) (lf 9003056054142271029322) (lf 778333) (lf 778333)) (lf 3244315)) (node (node (lf 161631833538599) (lf 8855364999165921312826) (lf 161631833538599) (lf 161631833538599)) (node (lf 6107553867) (lf 10334978068) (lf 6107553867) (lf 6107553867)) (lf 7584210991) (lf 3227987)) (node (node (lf 1466419) (lf 17247862804) (lf 1466419) (lf 1466419)) (node (lf 185823505580115) (lf 801723204292198422) (lf 185823505580115) (lf 185823505580115)) (lf 1684412239320891446) (lf 6862891436130552741904))) (node (node (node (lf 97316511015053) (lf 8043600157037493141532) (lf 97316511015053) (lf 97316511015053)) (node (lf 67624193450035) (lf 137449758998636) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003676356819) (lf 111063962566726) (lf 138003676356819) (lf 138003676356819)) (lf 2105599)) (node (node (lf 121506572230797) (lf 7822230227550390878248) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 9224119712466432475150) (lf 1548473) (lf 1548473)) (lf 1777873) (lf 3309863)) (node (node (lf 128104984289445) (lf 9372062994310682837068) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 13288128532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856946281) (lf 3514795)) (node (node (lf 29140480991253) (lf 1125988427595989014) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852433429) (lf 7748380193164053757978) (lf 7852433429) (lf 7852433429)) (lf 66528306077753) (lf 7600833256674315042832))))))
set_option maxRecDepth 524288 in
private def p23597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4cc09e867509f60c44182844f0d1a021c44d81010d761a7438f87b9040e037417987350d3e1eac35c40dd83be19fc34089810cea058c47280dd01be256c4bd827f092e191a0b1c67f06160bf416882cd124601040b18d6d04a11aee341867f12fe098433a87a90d73181428b8d908d1b1a0c33f897f089e0984340898105521a144be83c5039604cc2eb802b027a19d4279831105fa082438f869d0d721b54399807d016e0bcc0278093022604a447245d7861e0c140cf867f0d0a25f434688150d02260427d8311060a244c2aa89a70062175a346c50506220c3c04245d78206226a2e9c6a10f21173e05f883c8a770c3c182819c8a53175c28585d2889716742f84157800e10f2020c041005619fc6bb883702ae251c2828311061e004c0428808808319fc342895102ae251c1e0868312a614643408955089624342aa8675038e16143c6869d0e0a010453d85ab12560ab41858305032e04f4110444b8cfe010434289510d06254c0ab89470a321a044aa830b060a14a42d5892b089625242a98a7104421a143418149028a14ea294c67f00821a144a8868112aa29ec2a98949089719fc6bb883702ae251c009876710110106342868302ae14a402040f9828a0672020c67f0d0a254434089550d06254c0ab89470a3229c42a989490aaa24342d3844b0a020c4418585cf0056010402188091102363407c45cf8cfe1a144a8868312a6055c4a385190d0225545388555121a0c3c182819e8a53143c29941578a0214141a4867f0d0a2544340895502ae25242a984f306220c3c185830505fa001c005832f0252352c4fa894f1192025c41b41578d0a1a0c282850109f6055c29483510a6a143c20645298cfe1a144a8815712021a044aa850106220c2c29485551b062432294c6810cfe25543418953129a16a4342895102ae240428d837114e229ec28785ce82af1414280830f0616055c28b8d4e82af1aec6b28a7b06e229c429481570b9f0cd434186810bae173c0fb859714ae078c38986898d121cfc18c41578d7605a41b883350a020fbc6b383170e7e1d04344868d0df21aac19a867f000e0034196801b137a286c4a5805902ad359633f868312a61a044aa850109f6169c2d4840d12991aee33f868512a21a044aa85050a0213ec2aa8d8f121a1d9c404838f06a200ac021851711021aec4a68d651b1203e26b2c67f0d06254c28083110616113c6c040f98d0219fc4aa82af09461a144a883c5039604cc34189530cea0c4407c46bb8d0219fc4aa82af09461a144a883c5039604cc34189530cea0c442d4844701f318143d487ab0d3a1a7c37286bb0ef203e403e84eb0182043c0278d65119136462828501061e0c2c6a74d8f8cfe1a0c4a9850106220c2c6c6c2651b01362e67d87489b13169c2064d878f5236163dd87b89b071d9c40480111b0302fc41b47678a0a0c4418780410109100620087670f5135fe3a386f7028535f637a87458ee61d126bdc53314e935e62ca850c8db71a9436d4d778a020c4418580be9aeb168414781f49ae7142c0fa476187c21a4600087610f161a426b8c28f01c91c6637c86a98f6a1aa2380c7010e320c9a6b7c30f05fa003400381b09adb0c3c17e8009000606c26b5c205028521b60ea81450301219e43382a3053e21b2433c867055a22426b4cd570e69359e1e683489abf13cc33f8d5e9acb0bf427981269ac704dc0804d6189d6197c3e187749047016402b8822905f166412a458f8d0a163a414c82900aa20ba46fc73305e50f9e1f383e90b3e124245cc8df00b2015c45c48df91be015448f4d519aa20bca6afc575076935762ce81f29ab716642f74d598d4a1e026abc69f0f551d9e3dd87668efb1a8c3be84ea9aab13bc1d74d53865a003a6a8c7310f871f143e146cd8f6e1b326a7c189001a0d3a3afc0db0ebe1b7e3d186de84870a3412185a103e9353629886109a9704e405e850106251b9e07d82090dce1c863d687209a9316642864219828a0ae410c4121826a04824e7c1af0cd615ea4e6c9cd139e0c4a6a3ca2714460c4a6a2c66b0ae9285e50a8a170625350e16b82909a4b349436649d58a822e1a4e9c9d313aa0c4a6a0c5a10a1902f609c80bc9a7f04d416d81209a7b19942fa47278f8a1c9a331c6770cc534ee33c84a305e603ec3998d398f761b9269bc67d0b060bcc3c887930e6d34d63dd878c9a67144c28647698f8a1da23acc7c50eb134c637e86cf8f161b3a51bca370a8229123a7c7730e9d1a6e34d87008e331a6c3a846dd820e036c03286dd0d6f1edc35b46fb8df6057a349c7190d2634be34880009a5b1a1433f85729a57105c694c3291a4f0f843a5c74b1a4b1edc3ae4d238042348618e8d1f8e7e1a24343c68700011bde34d86f69a3b33ec3ad4d038002340c0a146c38f6a1b0a3b1c7730ec5346e3c587609a330f840f38d178ec61dcc38d4d15834a057a689c17102b91bee37d868d0e2a079a688c0f10121343e67b87149a1b1a3437d815c93fb08bc4fe4d0b8462079a377c7b50ddd342610081e48d631ed43584d078f161c6267accf514911a3e34780009a0b33e43a94cfb8f6a1cfa34bccfb0df51a5634b86950001340e37787b50d0d0dde014819306ee3406078803a99ff0ca467ec74b19f71a34345c68b000133e63db874a99ef1edc37d4cf58a7a2912679c32b068d) (q (ReplayFast.packedGroup 6 0xc44187830b060a0bf43538093010a352c40c884100f200f401980b1133901e6282806700f213ec1c540798d4e055c342867f055a030404b8683131e0c3c17e830506161a9c0498d4b1082099422785050622019c042881900f2263424284890d02264415784a3025e19d428084f30162004407b890b0dca1a743d48d910a2e181430185a70b56176449e85a5087607ac35c40978cfe1a1418782fd060a0c2c35380931a962104282831100ce021440c82ad00f22634242850109e60044485832f0872028c4c4809711f5055e33f8685061e0bf4182830b0126352c42085050622019c04286a480f31a9c049867f0d0a13cc18882fd00f212ec25f898311f601bc094407988c60ab407780eb08c60ab406086a7012603bc342867f0a0213cc188830b05fa0dec2eb80e7025202ec03c8841010e24f40f481ed008202644c486830cfe140427985f102ad028e279809305fa0c4409486850d0619fc28080a3000e001442084390bde1aea2ebc30505fa0a4a03cc6a70126019c342867f0a020c4418580bb133a01e4420437b88c60ab435380930d0219fc342850109e60c4418582fd051e18ac2cc859f04aa10ec02089890132190a156c6a70126019c34286810cfe13cc188830b05fa049447d837b131a031c25f89a10d3e210404a804100f2021c49e82ad141e18bc31581e9105d0ab6340867f0d0a264418282fd0c2618744b781e9052901e633f86830d0a263c227868113220abc251812f00ce19d42828311061e03dc372869d0eee13ac03c82ac86f71a9c049867f0d0a1404188830b0c8619fc342837b0bae261c04489c886f719fc34282fd09e61a9c0498311024a23ec182810b018a25bc35189870d3e2104044837b0c260a5a34fc6a701261a7a351c67f0d0a1a9c04983110a020c2c2eb8643817621022ebc67f0d0a0bf427986a701260c4409288fb0d022644341898f0cea140427d844f04ca025c4c483e30876123c2ec86130bae169c20145d7855e128c3238d870c010dee340867f0d0a264415784a3025e019c341898f0cea1414188830f0b52111c32387b90f7e1a7435187770dd213ac321837b0bae0d9c4c183bb05591a9e353867f0d0a25e433f86850a0a0c3c1888067010a2064280830b002602fc42046a78cfe1a14282830f0622019c04288190a0213ec1a486a700660e3c2eb46a78016267a225c1310946021c32141638d0619fc124844a82031cd417940699ad20bca033c6bd0daa000c4f5867f0d0a1af46bb88410daa019c47d806b13061324034892705a2001c00281630a2e000c0278683131e0994227813100561a044c8867509f60c44185830505fa1aec04a85d90082180c12887a70f521a9c34e86eb0dca046c06081011156128c062864312de021c0f4893c8dab1414188830f01051b06342867f0a0a357c2bc46bd8cfe1a1440c8d7710821af400989788d7b19fc3428d771082206435e832f0a0214141a4432f8d0a19fc34184f306220c3c18582fd0016001c00681290312060447d8511065e14cc4c4832d012e260c02b89aa8d7b19fc34288191aee2104008890a82c71414280830f061606241a781628d771a1433f850109e60c2c17e843d04ae1ae64c4809900810cbe342867f0a0a0c44187832f01061a964bc8013103108ee3d9823b0d4a1c92350c7c50e451a7e188830b0a0202ea346c77f0db1190e15780fa8ba314d43ba45cf8dae1eb43bc453b8d421af2051c5010616028a29ac7c50dd5028e05180bc89bf178438a84058f6e1e821e0c3dd1a2e078a0cbc341032d0ab6042881884ff144c0a74207887217ba0cbc33b14c1058e342867f1082242c00b897881bb29644fe8a1e807b00f433f868512fa1a044c080dd0aaa14ec4894115863a044e6be814081bb044c004800501b9044e01e8a130cfe0c3c185816281bb037428b86850cfe25f4282830f0622020c40a81cb0cea0f142c287910d421dec39b878f0d3e1eac4de89970d0625fc340898109e60c2c18282fd13ea352c094883d11ca113c132811502261814275864305e5058e0c08a1b02de24220a4c6a50d81037601e853b007a19fc341897f0d022604342897d061e0c2c489855514e2146c0c58908807b19fc341897f0d022604342897d007a242428d80dd122605342aa851114e10376341867f12fe1a144be803d1212146c06e8a40822f168410d40dd8d0603740a48685007a14d206ec6830cfe25fc342897d007a242428d8681130224cc0a785ab0a26144453a403d8bae00ac09e867f0d0625fc34089810d0a25f433a803d12e60f0428c80dd122605140a389330b5635ec34186810a0213ec2e885290b2a101206ec1c70aaa0ab40cb85851a6a1c1201ec5d70cfe1a0c4bf868113021a144be85050a020c44187830b007a16ac49981451226155405f89df107a02c402489f50006020a01ec5d7005604f4341867f12fe1a044c0850106220c2c06e8815007a226c02584a3055e05144998261022e021c2e74117825e1b9a01ec505061e0c44041804f0bae00ac09e867f0d022604342897d0cea140427d830b060a00f448981c70aaa0ab44cb81970e061c1c35386a10dd61ef405f89df0202192c41e80b10182137c4fa8117023e239206ec5d700ea03740a2804881bb19fc2808311061624cc2e786830cfe25fc130868113020aa4342897d0396) (ReplayFast.packedGroup 6 0x1062b184350081158e28586830cfe17bc020c6850a0a002c02080091342357a06ec6a705fa0c1435c82971ae6142c0f9850109f602b435f83e880831a9c28586850cfe1404279830b060a0bf400280031342095c21e857507da121414b8d7301ba01e42ed80411286158c48a49ed8c821c024f3c3ef0635277e0b8815a80e301c41d749c9840a05024c4c98903c91e2634d8788937b088c0fb81f0927b05a449e49a78e960ca24d0c6850cfe0c3c17e81b303620eac2b946a78b3e1a9a4cfc40d07d12676342867f074a15ca4cbc005036526461b88318931f1bd409f498d834a056a4c5c0250d2924761fa83da922f36143854561922e1a1433f85611239246e3a283188073007c01c45618ac2246a4c4cd1707bd261e09f89839a1a1bc24c0c69702b925fe357875092fb10643bf46898672192a32bcd8b0649192e19286890e9117fe5398173143916160e583c5055e128c09787bf0f2a192432585810b0a17fc32b82f292f715c43394977894a12424bac45908a20cca4b9c59f090e0faa4b7c417065125b636b81e292c327c44f7831292bf191c6c288de92b708c40ae4955846e0572397c3ef07d11cb6397872c92a7121c4494951810601224a7c23303cd23e6319862d095223e24a6c1af1a89252e2c985cb0c6125261fa85b4928f08c40f14945879e163a3d4c5a1041e1ea249fc1d90b1924f60fb814e926708c4430c15d02d22182495c69f0df92186430814e924f15f428f49238446057248fc641092e1c0240cc41b1031244e20b8326921b3544330490b88c60f7a484c40f06512406006800715ed23ee319862b056e194a47cc2bd0ca52396136860c91930ce418c478f846e057c2f081a10f1d22ae11b88a982e6057244dc6310ca60bd433948938b3e0fb2440c07f008921b668f831890c307dc0f1484183ee14a241ec57f0a3d20de073813701fe1422417c3f907b920a62c980a2904708cc3e24819846e028235ac6b50e8d20560b7813e902708dc0af480f8d9a0282376c6ed05e520266ab87c8900b1154306480388c60f82394c72911bd1f1610081e28f770cf419347b98466078a3dbc5f90b651ed6193874b8e960f723d6c09f0d9e34ba3d5c6950e36078a3d4c28903e5085610a817904fd1e960f1808b07b91e8e10181e28f430f44041479b8f523614323479985c204a23c9c39519fd1e4619d83268f1f19542bd478b87ee2dc23c2c175027d1e0e1fc820307811e060d0857d0aed1dfe1fb8772807301dc34786b300711dee1fa83dc8ef31df43e6477786e60c723bac5a1051e07ca3b9c3dd0ee3347418e476f8b2634ca3b5c37306311d9e23783e08e7f0e54194431182620c4239ec12f1a751cee4118828817719e405d47398d063532302c67b0c09180e33d860281ef04bc07b40fb825e03ea32fc6770cbd198633b86608cb719dc32d465d8cee1972300c67b0c01191633c864480fb04cc03e45858cfa161205bc131016d191e33c86468c9719e432546498cf219222c0c67d0b011c4639e87108e131cf4384472f8efe1dc2376c77f0dd9000639780008e3b1cbc38e46d38e5e1b4a364c72f0d911ad639786b48d5f1cbc35746d18ee61b42363c7730d8d1ab63b986ac8e1b1e4c38647078f261c1a39bc7ad0ed51cd63dd876e8e531eec39447338f161e6a370c78b0dc11b163c586c48d671e8c35947318f6e1e12355c7b70d551c963da87988e471ed43c144eb8f0213aa38fc77909d51c2e3bb84ea8e0b1dd427542f38e720bca34cc73705e5000634c8000823304b408c411b825a046a08ec12d02390ec62a183b087ab19fc1ea41eb826607aa381c26f10d908661378218810704ec0414129826a04a2092c13502491636342858c817f04e405f40b9827202e2329c6810ca5184634186108ce719fc339460f8d06183a306c6830c19048e09a8122824f04d409346718cfe19c2337c67f0cdd194634086508c9f1a04327464d8d0219321a6c13b0699029609c80a48e030bcc2758d590e751bae39882f28dd30bcc39e873a8dcf151c1dbc53f19250ec629e8cb883730edc27883b0836b06d417c81b88dcb151429e8a6e8db31f14385424f99f21bc2103c5f1049e081a36bccf90e2916be2d7898a8dab33f419246bf8b9a103235ec51104411aee20e83288bb70bf418582530d06140427980dd087a010449f85db1289177e2fc85de8d7312141b746a78d0219fc241862a8d4b0ca4351c5df0e9a1a7e3c587a48ac7158c540469d94a228f420b8a2e8acb33dc3a040dd8aca279c06e8233143100f601e86850cfe257c2b189608acb0374118823713d900f62b48565007919d6401881300be1fba321c6430fe2017c402464380ae016445d45d7923e25dc2b189748ba322e440745b78b6e171c28643d589a219ca1a6c3d503ba020a1a5c34b09fe0d322e7c3cd094e14222c1c67d0b05169634082730b7e1832081c13702050e2e2ce83ec81770abc32440a5814a09ac05d437b89d6174408e432f826600cc25080fa8623099422784eb0b9e02da05dc45701750ab6380815c83db1dfc35f41eb83960f1403e41578b22028e287850c812f1dfc37440858b221432033c0671152224c069886080cf019c46e80c712d901e65058a550506289a033c0cd018a23e201ec6850cfe13ec188830500ce00f408188aa807b019c33f86850a0a))) (q (ReplayFast.packedGroup 6 0xc926b3c3f707bd241e146824703e90d9e23184fd09ea359c1eb8367091a122c4838137026a35c45118137000627a409a80e504ee00140038a151b0228aa694c50709fa0e146c3490786ce35a2408c193027d0d9e40883671b0e360c001890710220e446b384631a5210644f44d87827604dc0234907920e360c0038a2a920f04ec09b881106ce011a408cd950a06359c6c8800700060c346c38309000a0624283834f102120ee33285729023140c1eb84f5087227a45158419067a04ec09c8811107600444834d959b0e28fa6c9c27703c936464d88025140e290c244853f14a5265e09d8135061a0bec4cb80729b0f361c27a8d6707ae143c27e88290a1a123c2cb89ea9b1f165c2864d8d815e002c21b4d839b06268a6c3c36b06e2361a6c4c1810b1a14e26c3cd6708c629bc52549eb826a04dc18182fb13d5360e00f89b09b0310641178d189af718dc1ff82050b69359e6b38d6f147535de0ce8d73827604dc0224d6f8906294c29f8a429ad328cc01389b09acf359c09d8137008e35a24f2c16f13c935b62cd850c9ad3268c0118a329acf141c27e83848dc70cec51540f781ee046429a86e28237132c16a811a9acb0abc3234d61812a27a26afc59703e11a4e34981e69ab333ec377831b011605026a8c5a1051218b26a6c3ff1a970d042fc831b1a1a1482143c47107c1095610f828704a92d76559810716b9351e0e583c50b05351602a82d1023934fe13481cf02c2062269dc2650c01137626e8128824f168c6a281f51a7e0b6c09384311a7535162d182e10156049c69dc4d307d934d623883de833717d42f884290c2106660cc819b043d34ce1fa8d2d87ba347668e831a9a1b1d143c34cf5874e0daa663c3ab06d52dc6354801a950310641ee4a7b87a6020a53ac2e909ba049a539c33b0c9529c6289808494df0fd44f84a678c5e298631985930ca529662b98a578af6074c2c74917922e191a081c4b502052956258810284df0544137814c94a30d0418c4a4d88a210f2524c00d18d929161b88a1e94830cec6634a3d86360ffc5be438d8e0e1caa1c4c38d09f20e2251bc5f10bea11543084a2f89b619c2513c6af0e8d287e19d831892f7136c4bd4a1d8162007250dc5f912bf257c2904a198a62062a509c4831125283e434809e94170ad4070c0e11ac527f613481d481570b8405584d9025107560ea82b3043d27e61ff831a93e327c418e49f58eca0f724f8cd1d07bd27be20c8d2893d70a4c07249b38b460fa24d5c3390a3e0c944afc74f0f0d22d626c81229133028419488698da61d4241bc4510ffb135414c47e18cca17ba3c4c5a103e51ce62d081f08d4f08bc4c0469d808e1a0e15f8d628d0317a4472467f88aa183a274c4e509ce13a430c82c912bd173e21a859b07d109d613a873884c309842d586008b7316e401980370ff916e643480350fc116be0b985210f120572284c58f0a031944279c8290ca50c4e2dc850c861f120c1b6430b89f213dc2768005001a10f421c859b060a075c25584b107d50c1625384ad07d5075e025804703ae020a17ec38306d500f601e8836853700f42e74299807a142210fc03d0625087614c82f50535037610f82ff043900f601e8899145d00f651b80dd0d3a118c01e830505fa1a0433f862f06de0e4413b88b50b262934185830f1a8e1a9c51e89ab14a21404279831f082e10dc2d7874d065116be34186811a0e346c0f283dd0b5a16ba34eca4501ba28dc3538a3d1356226434e8a2f0a7a292469683911a51226644c8cf4807b037401e8d409357037401e8d4893430dc41c8836a933b01c447b4959818e22424a1c01f0d2924563a2879c91c716d41ef88dd8ec61e7245ac03d0a1922c6089831a9133267451b46e582d2053a36ec5a307d91b0626582d51ac11afe1fa87728d0b226447180c512b117fe24380e68bb7211445a80cd116115860b9815a8a0b107411b82ac824b08bc0f1407192d6031445340638d6e018a01ec6850cfe04942ba8573007a14142798d6f00e113ee3778140840f11bc1ef41b79aae1c7a0cbc3f50635059668381e2824b292401e86e481bb0374522403d8a161a0433f8a45007a118c31580dd8a7e295201eccf5133a28bc33f86850ae60e4401e850b0aea2684092869d1a520372092c6830cfe1404279820681bb00f451e407982de0ab2020c6ef028500f6353804101ba065c231812502c60e4401e86a7060a0bf435f804f052e29241d286c1034226840db807902ca35ca0dbc9eb1416009436e4197824a0db20b1c48506d9049606e803d0d4e142c341867f0a0213cc1b88367024a0fb41f5840f07de06dc02783a70756176c21e85f10446058c082831d101e1d020b1c6830cfe142c2f8822314ce13ec280830505fa03b4149840d02c6143c2ff8a1d032e0ab20dbc5050a1603741b383ed007a1a14341867f0a0213cc198843d1abe17c40b289a0824b03741b3803d0d4e1a0433f84f3060a0bf409282970ac2237435f8a55141627ac08381b691bb1a1433f807902c626842ba8a488d7f292406e83ab136515862b0803d09e603741b3850b0a0210f41f645db93f20eac4d5456391a6231404c88268ac3267452441b791aa236c30b88dc81bb34b43538a490083150c52a403d8d4e0c3c18282fd008234b435c829701ba01e400181b7149200f42b040dd81ba) (q (ReplayFast.packedGroup 6 0x4d442c84f502560bec37486eb0f661b643028d3b0a32146c2ec889710ca19cc24e846b00aa015c43a897b113911ae2ad8135026e21640958621035221fc2358874893b04dc09a88590a06141c26484c5113a33cc450446b86120c340b084658ede060a223c137022e229c27e83030717298432842f1948e28fc2bf8a4284f713f41818500847313d417d81571b21045e09a813710b20b1c09d87e50c32141c31a82a304722294132844f04f618bc1788517022e07140df81cb10d621d4451856d127d045e31a844f04ca19e409b830902560c0c37487b30c0a169c2d5887b022e18c2178c63504ca113c13d862f0cf204dc09d87e509ea04ac283830d05f6163c45181cb078a1ba43d982f10c0634dc2ec855b0ce50bc63e0863500f60bc432285f914fa166431842f1826e0c34283858f0a92228a13dc679026e04ec3f2813510b201ec27a812b0a0e0c3417d8a7f04f619bc03384cb05e2145c2c788a3039615fc48642f1826a04dc42c84cb0cf204ec3f2812b05e2228c0e583c50dd21c043d9863f0c090bc609a813710b2132c33c813b0fca04ac283830d0b1a156c33087c90f9a1f3c6ab86e90c0a06fc31f88750efa15bc1dd889c84f719e409b813b0fca01ec09a812b0a0e176413d85170c061e9c3d987c30dd207140df81cb10d621d4451893f0ada156c32e806684f7176403d8a7f0cf204dc09d87e50a0604d4095850709fa0c342c78a77114615fc0e5851b0aaa1ba4432886b0f9e1ecc32e8601088e098403385a7113e21ec10c84030b3a07d42f6838a84730a8c33c8635026a04dc42c82c702761f9430c807b0a060c240958507061a08e4317806714fe09ec2c7860f0c2229dc45185d90b4e15fc0e5865d0f8e1f3c6c286e90c8e097c24e887b0b8a227a13dc13702761f940098011112e14c443242398c6a140c27a830905f608e4337860d0b2618c211cc135026e216430c81390bce179443f80af1ac101ee27a8135026e0bec09c86130c2a19bc11c85e70bca02bc03d827b0c320bc406288a110fe026c4f442f1826a04e405788c711e202644f4427b826a04e405784fd0606184c328813b025604dc283830d11aa202c4b5888b107225944a0867909460abc04d8445098a096c16689f30c6e27ec303858f12ce072c1e2870080f7184c27a82fb0cde176433884fd0606194409a812b02721194238846b04f60bbc31d867900f6031c178856311a6111420fc71f0e6e107a03dc679026a04e4057813b025604dc42687df10fa222404a825b059a111420f89f30ed218f4375807b0e0909ee09a81370c3908e630a84fd0606184c3288135026e08e413d861d81a6033430e885e84f7184c27a82fb0cde1764338813b026e1a8413d863905e2031c3ef83c5077622342b588848c730bbc227826509fa0c0c30986510c7619e42358465027604ac09b8507061a06dc3be85170f62163c30086390e02185c06387df0396223230bc13b026a1fac0e588d684f713f418186130ca218ec17784f505f619c42ad866f0bb2185c13d46a1826a04dc46c80c7111d18ee09a813712b1185e09d813705e2031c16887df10e20f142b6888c85e304ec09a87eb078a0eec46b856b119d0bbe09a813702722074063882684f70bbc17682f108d6119409a812b026e141c186844f036e1df428b87b10f2a163c30086370b02235c063888c8473184c27a82fb0c2a19c42ad866f0bb213f41818651027604d40958507061a04e411c858f0d4209ec46a880b12d620e44b489670cf20abc132844f03960f1430b81490db61ba40868109050307ac07880b684f704ec09a812b04f60a0430c80c511ea23dc3f8863b11e51a8609d812b026e04e444588a7114a1f9440f88a304f60a0431dc67904ca113c0e583c50dd2185e3d987970c0218dc2c042398c2613d417d86150cde176433884fd0606194409a81370a2e185c141827b050218ec11c88a5018a23d211cc6190bb204ec09581370cf6099422786030f4e1ebc3d986a10ba61ba44ce81b71b3e031426484c502161f9444e88a1047206fc2b885ed10dd367e2ad813b026a1fc46a381bf11e615b445d499d8ab604ec09a899d018a1fc46a383bb11e615ac474499d8ab604ec09b87e51a8e0eec451856b113918ee27e83030c26194409a8137105a229c31d8a42905b031425188f68c3304d409b8139105a031440f41b78cf6099422781b70c05185e2ad813b026a04ac09b813911aa202c4b5888b107225a433c84a304ca113c30187af0f62174c6a389670ad6257426483bb0ef9185627e83030c26194409a813700ce186430b84fd0606184c328861512d514b6283830d0a5a163a34cc011120514ee29d86988c43025412d86ed0239186609a81370c4218644ce4617826a04dc30b895992b2236a6a8c303061a067235ec2490b3a07c42ce82490cca35442f88d3d04e6115428685c30d7a18426cec59d03e935461448d51057a07ba6cdc26704ad35de18683031aed36662558d6296bb2d745a7478b87ea1e2a6cbc4ab0d05365634883de8873133421c45a98dbe035a05fc27108ba02fa223c4470b5218026c8c8290cdd010e02181029b0709cc2e286109b0300940004d699ad608142a7c54f0b690a1e14384710ebd27f61b683c706dd09fe16b815113fa09fa41bc3c70b3e0c142cf8893106e0faa1abc31906ae) (ReplayFast.packedGroup 6 0x16342c780fb0ad609ec438888500e6032431d81bf00aa0eec4dd89c70cf2199441489c30c1a270435085fb0bfa27b204bc089026e01c406382ef00f6140c27a8309026a0bec09c809701ea03e4350846b098621f4057809513fe199418b40f98ab604ec09b80c70fbe21c402a83c5039619f406884bf05de04ac22780c90efa1c1438787950a6a06ac2c18d450a3602544c040f580e2031c04484f505f603d204bc08900e2031c27a82fb012e03d633985d901ea1a84064807105de113c132813b026e031c3ef83c5039619f404484bf02560c0c27e830d036e1c043be851b0f62218c30085a70ca618ec43382a901f221da07ac4f505f619cc09d8137018e1f7c1e281cb0cfa12fc1778309026a04ac18184fd061a04e423584c310fa02bc444809504b627cc22289f70afe2584303865313f6247c31d4097827604dc06387df078a19f425f82ef0256156c2b8888500ae032404b86a108d6130c43e8889012a11141bd4097889e025a064c137060613f424b84931122221c05bc5b70ca5025e09d81370fbe0f140e5867d0a0604ac283877d0e0a1e543ac85830736145c28c831f069e220a044c13b026e01c406387df01a20bbc03d813505aa0b44166806710e221f4008869510c61bfc232816102b206cc5108665098901c609a8137012e235405b896700e20b54168806701f62462038c137012e222c09a88d50a0e0c3405b89670b1a163c13d8071055e128c2ad8139107202244b4844f04ca032409d880b00f604ac07a8067099619843e687cf0efa1ba41dd81bf12ba15bc48c40f58a0e0c342c6813b101604d446a812b01f615ac48c895d037e13241dd870081e71e6c30240b78272025c41c808912d2113c13280c9026e222c09d880b026a2354095830309fa0c3408480710ca603cc05b82a7055624b4487801101f2240a079c139107204ec405813511aa04dc16a82d1059a019c48c89410472004469f8902816f042c1e281cb0e020bcc07980f503da1a340f58107016d042e0e5810a8213072c2278265055e0424085c111021e042c17981ed0d1a0a02084c2af09460f140e5844f04ca1c04275810d021205240f580f1062102260648097027220e409b888b0276202c09a88d500f6140c184812b060613f408b808904c6096c12f8903128224b4296846b12ce019c1e284cb0392194c306827500e217644ab84a3089a1b020e4c139107204dc445813511aa04ac2d385c50b7e258c038849f0892245a064c097026a235403d81370606141c27e830d0cfa19e44cc896700e213cc2c74089812e04e441c813b10161a6404b81c9022e032409d880b00f614b404483c512cd072609a88d5026e0b54166806708d6250208bc137012e222c09a88d5060613f415382af125a14040384089827220e409b888b0276202c09a88d50a0604ac17988df0d1a3614009895704ea045c4b1849f08920224380810b016d045e2d385bd00e2128c32340c98276202c0e481cb120614b44b3409780f604ec09a812b026e186408b80c505421fc404b84e109ce13942248445089a113c47788f111c223d417684c300ce032426386e90392072c457844711e5131e281813504c6097c45788c30b8a09d2064c503061204d43e787c10cbe176430685a70b7a0322261c50309ea0c2417d85e5062f183c6c8860c85db04d409b82c30592231c2358066812f04d408b80c502761fc430c8097002222ba04bc135022e031409d87f10c3201ec0958137060613f418b809705da096c132825f118e23d4461852d11e60f142358067098e17642f488f10986197c3e6877d105a14062df8652898f04d409b80c508d6019c09d87f1078a0a8428183090256169430788e5105a23dc31785170b4e2a1432387bd0f7e174c3be86591a8d11ae28184f506120bec2f3860f1b22239204bc117018a04d403d8137012e0b1416182c91176231c033816108ca06cc23584c589ea0c2417d866f04a612762d0863088d7199452941b3861a0bec0d9446582c20c2418184fd061a1944329823908c903ee283830d0ada163204bc117018a0c5c09d81350fe201ec09581370606141c27e830d012e06fc0e588bb11e61634223855b0ade15b447088e900ce299c1e184c70ca219844168778812f045c0628317027604d43f882a10c3201ec281812b0dd21f0400988e101f6230c04b88f504ea169c2df882d0193191c47b4097822e031409a80fb1186186409d87f102560c5c15082f30026238422388f3012e1ba43e080c9060613f423586530b9623bc197c089065e21b2235c1170542031403d8135026e0c0c186882d11ee02ec32385ab0aaa230c07c85da888f141c186852f0b1d0c5e09a867d0cf623cc29688f481f704d408b80c50606141c27e830d01f619f433c88f30a1223da07dc117026a031430c813b0fe2032400087470026021c150812b026e0bcc04b832f0d0a0c5c28384fd093e03ec104c02b071d045e30c8309027604d40958137060613f418688590fca0b1c08b88a70ca6169c22385bf0b7a21ec44f829d04be022c4c9801110ca14b445181cb02021c841048013027a286444b444789fa0c0c09b8117114e1944329813510b20b1c09d87e50c32141c18688a504f6163c451844708d60a7c14e886b10f612740088864893b0c0c18680f888d704dc09d87e50396113c132867b0b4e)))) (q (q (ReplayFast.packedGroup 6 0x4c42d83c5039619f409c881b09ea04ac17d825f012e19cc2ec80bb0e3e1c046ab82c304c2212c235885c817704dc09a81391036111422788570986217204bc07100fa034c09a8137019a13f4181865310be004c42d807b0c5e152453f4089810e04dc038807d01a604ec09a80cd0fb2004c42d83c5039619f409c881b00f604ac2d3808910be125c15186470f7e1df42248445089e215442b885d0b8a130c424806704be13a2044c5a7010e04dc038807d01a604ec09a80cd0fb2004c42d83c50cfa04e440d812b011216fc2e5885d10aa099422784930e3e355c302851705e1022627e83030ca2021c09b807100fa034c09a80cd0026216c5338137026a212427e83030ca2164c09d87d9078a04e440d84f502560bec33985d90a1a16dc2dd885510ba124c04589dd036e15fc4f0408780e201f40698137026a033409c881b09ea0c0c27e82fb097212f442b8067010e19cc33885ed0bd6212c28686310ca6171c2e48855109207bc04581e113ad021e09b807100fa03340698135060613f404382a3053a217c42486530b920c4a043c07d00e2034c0668135026e12f403384bb10a615c442382c50ab604e440d84b910ae130c42e826502761f64009885b078a072c281812b0a0e34dc28b851919e6213a009c07100fa034c0668135026e04ec3ec81391036021c009884e810f04d409b813b0fb204e440d844700230044421407d80e201ec09d8135025604dc181850709fa0c341778089109a1fac06580970d42099403e84e3078a0eec46b88cf0b1a03242b785090ab6019c45b863b05a606fc157890c80fb01c41778135011204ec3f5807d0026232c0088447115901f603882ef012e1a84227812b026a04dc044884d0932032c03e8067097a1df43ca87bf0f9a04ec3f5807b060613f446b80bb010e156c07c86610cb6194417585f90c8e18ea05dc55d1a8d021e09a813b01121fac03882ef026e213404b86a1089e032c24c812b00fa019c25e88d70efa01ec18184fd071604d409b80670c7618bc2c2857f150501f603882ef012e1a842278265019604d409b8089109a126403d84f502560c0c28384fd061a0bec043877d0f621efc03e858d0ce6235c2ec86010b4e194c31d8549017501f6065807105de025c350844f026a04dc044884d093204ac04384eb029204ec3f580f5119e03cc07d88b7037e0164085807c81e704d404480f5119e156c065807105de025c350844f026e213424c812b010e1c143ac877d0f2a04ec3f585030a0e235c30b80f30b02004c465834f063e15041cc40f58ab6032c03882ef012e1a842278135026e022442684990256021c3be879502761fac28183090a0e0c3406488d70c2e03cc2c180130a36232c6a788ac810f01c404b86a1026a04dc044884d09320bbc03d84f5060613f418682fb097211a423384bb11a6233c06488d701ea021c08681090ca229fc3378a770c7615542f5851b0bb614344568147033904263328108821b04d419583a51196146453441098a0613d418184fd086e167c31880b707d5021e2278135026e213427a830309fa0bec33986710bb217ac318850d0ca617242d385c7117a34ec4688087080103d6044813500e212ec46780c90972234c27a830309fa0bec07986730ce217ac0ab86530c6103ce28b8089026a235c03882ef012e1a842278265026e213424c813b0fd601ec2ad827b1a8e18ec3c682af1b0a03cc05d85a70b56155445e80f50bb50326283830d0ad6163204bc0cb026a022403881370212032404b84b9097a234c2618066819704d404481370606141c27e830d0cfa19dc33c88d700ce236c2c782390ca5032609a8089026e213403882ef0a060c242248445089a234446988cb0986019c06586170216032430786111b0617a42de88bd118a18ec154808704be0b3c39e40c9826a04ec3f585310191042e09a813b0fd604dc426850709fa00ac019838f1199032e283830d0195042609a813b0fd6141c18683c50786235c46580cb8a56163a04bc071026a04dc044884d093204ec3f582ef0256141c186877d0e161efc69c809711ae163c29580131195025e0388135026e022442680cb09320bbc03d83030a0e13f404b85a70ca618ec05d85530aaa23342ed80f5117a082422540f5826a04ec3f583090606004411081451159032600888ac812f04d409d87eb026e213418184fd1aca236c32985bd0b7e234445e82a700260cba044c30309fa025c1c580f5027604dc03880c70fbe032444683c5039604d404b80670cee022425f82ef00f604ac31d862f092e29fc541857f14ee04243508265089e1c043be86410f621812084c13b026e1f7c0098011110614c443140f5827604dc03880c70fbe032444683c5039604d404b80670cee022425f82ef00f6140c184812b060613f42ad86610f961f342e985830a2e03e4328863b092e1df422786a101ea184207cc30309fa299a07ac5a70f8e36143e6812b026e125c323877d0552112443b85c5110d032609a8137012e019c33b8089027601c406387df097e0bbc03d8507061a16342c7855b0a2e09ec330863b0c5e1f243e687cf092e29fc6ab80c90d4214b40088862819304ec09b87df0256099422786050efa19041dd86e9110a06fc2b78870812f022409d813700e2031c3ef84bf00f6140c18481350256141c1868097111a) (q (ReplayFast.packedGroup 6 0x12224bc493165a15045a044938a8a2c12235c6f50281032e065844b961a14f458544498bee16ca17ec4a5095a0db212dc25b0eca1d9a065c0cb05a5096e01480008367150457c40cb8366142c1cf80cb07de096c1d282fd06de1454225838b06661334224825e889727041ff89a888930a6421183e884bf097c0e48b3884bf0fd412f425b96460ffc55d40cb83662b7c065844b04b6103c2248b03074a0dbc1b5800b066614541b883450a460c742bb85730e8206842688cf702b60a6c40989e488930e7c4e18b25074a0bf41b783330a2a0e2e1a28523053213442b9425b88960e2c22483d704b60e94005836f06d60dc418e874119ee10143c78469959e14fc1cd425b936a11941b6836f106e096a232c483043111261cf89c316962c941d282fd06de2d1423e8483053211245a6438b88ca0e2c58f83a506d60dc418e800b0e822b34233c16f19ee25521c5c38b1592002c581438b846e0f743ae8cf7071511965928b3b074a0dbc1b5846306e211363b883da88970e7c57e89af15e60e9417e836f06d614541b8831d00161d0c5638d1b0896103c20d833315ee0d1423e82988897118c57c8afb135e0f6c57b847d09060a6457f84498c9a108c4ba8637130906ce56f80cb062206ca223c4cd08790e7e1cf838106d511163a7876308170ca4204c3910803200c1b741b78cae0c6a0d9cb0f036e06cc169435983c61c5438d8cf90e8a1a541948359063906ce0d98b370786103c1e2ca1304310f0e19d83bb8636362c19341b38366103c1bd853f0dea1e746b48abd14262b0a0d9c53f03661bd43ce8d69069e1d0467c832907220dbc55e848315850e6e566848315a90e6611b838b82de05721bdc745069f0cec18d41b7836e0afc20b832f16560c4e18983dc865f150458242bf966215045a241b7857e105c0db42bf968a0cbc3a2831d057e0814560432f8dea1e746b48ac08657120c187883706dd06ce3a7874503650c5e2fb811086271d6c67d82c90639032e06582d286232adc1ff8b0e86172cbc2a08b4283df07bc0f142f38d9a027a092c20102490bc60b784fb0e250bbe20584f708110bb62b2831a85d70afc174c31d0e8e1d0c37b87330a9e050a15fc5510a9a050c15f85b485a72c14168c54116150b3e572854115d10b362a38b1285930d6c1ae8d94858b15442a6814312920afe39986f2855f0abc2a3853f16550abe5998541168d0aa65658373159d0a9e0b7811484b72c9c29f8b208197032c12d42a382e20ce445841ef844617ca0f6c66504a9032e06582190cca08e423181c907be1d6c67d831d06e207bc1b540cb83da08640e486650472118c56f8b01036e0f7c2078765022e1c7411180cb03c508e6285823906d90a8619d816f11610a0614184711a3109fe1c1829884f7123c008427584020982132c8dd0b65098e20c81b684c30a0c238898883db07b412d425f87fe2af212dc50b04321994583825589060c3c11cc38311f5082622b833283db07b428581f11aba08fc123820904332c4c29f8b0a84130a244d88b03043e0e9441d85890a2907be1d28b0283db02dc0e481b708322b220e7c36b06de0dc423189f083570dac0d5836e8397118c1b8836c83930fd41fb8abe837f0fd40dbc3dd0eba1d6c67c8cfb03670c744d083288357118c1b88a6e830f0b5c12a4185804e1e4a0c1c131036d0586289827e82b3007c345414980120c2a03ec44f00f9051e0c38307030905162cd8906822f166469e41118b321f82043c2dd010d010e15f8042821f116c6c1410d85d21372085c4550d0104262d181f481f7168c0f940f986e20daa07ac3f51226105c3a540f388c6103c1f640e986820c6a066c31d06e20db43bb8ae4819708040ff8abe81930be418382508177107419340b78b3a092c0f84097839a06c2044c1cf05be05840d840878c521344338407d84ca180a03dc59f0a1901c609d813511d2205c02a892480cf166c21983ec80270eac1b74011826a04dc0748a070a060c2409d8135025604dc18184fd027201ec038807d01a6033440d87d90026216c33e81cb078a021c008855b0112019c07c82c90ca2198442f87c70f961f0c24b82a31b0a174c38286470b06113c2d385170c222172044c0110ab6021c09b807100fa034c09d8135019a1f64009885b078a19f4095830309fa02ec0448d470f2a1df424b849310be02dc42a408980e201f406980cd017600440438137027604d43ec801310b60f140e5867d0272206c03d8503061204ac18184fd061a145c04485d90cca194453f885f092e0a8c2aa870b0e3e1df42ed8d851aae191c2d3861110ba099428d826105e6210c42482c3028a086442582490305022628b8137026a140c184860f10ba146442785030a0e0d42008c087026e01c403e80d3027604d406687d90026216c1e281cb0cfa04e440d807b0a060c2418184fd0112194c42f849705460044033862f059229fc541857f14ee025c222844d089e215c427885d0c1a14942f1850c812f04d409c81371036140c09587050e021f0c12d82650cbe212c42e85d911c9004609b807100fa034c09a80cd012e212427e83030ca6217c1518497010e04ec3ec801310b60f1433e8139103601ec095830d01761c2c6c286490aaa176c0ce81450021025e03e813500e2034c066813709fa0c0c329885f0546125c043813b0fb2) (ReplayFast.packedGroup 6 0x203c38a45a5995214f4655458988c626222c3c99106d515d633285748b0b08bc0ae440b83ee0502204c7510eca102a191c4090645160e11882ac8b0310ac08845718832349c153456f98ea14f463b456d8a1e2ec2162c3f504020b122aec55d0ac714f42a18c4c8abb312c29f8c4e8aab1d7468c86cd0aa7033c050454f86de0e44344454b87ee07fc08a454982ea11ae34a846a8a630cec4fc452f8832096a295c54b0a3d0c1e19d83f5060d149619d83f7060d142619d83248a030fd427dc46f0052365227cc53d193d13be19d81b689d7139464244e987ee2dfa272c53d190d138628784dd8cca295c41d44cb867a05d450e44c797ae14f45ea44c387ea0fdc5d0449f87ea0fdc5c54493872206da234cd1f01d10c2e1fb8339060f0c6c6c582a685d30ce43778cfb0e4604fc46485570a3d0a9e20c832683bb16ec31641b3808a012425a8d6280fb0774006807c833b00a456c407d83ba01f40d9819d07de0a9c16942cf82de0502153c50b07d2108c21683eb08ea09fc1818309044109fe12a8299073a0daa0cec19d05a506ce12f827f03ee0c2c16781b305d62cdc595816f05d109fe12f819d95be07dc153837106d609fc0ce830708d10aa659783f5165106760ce84c705510a9e1538af088d309fc110446595f60fd457b445387460952188c0450f42012a0eec07d03ba0c42131c2730c21077613181dd05a50f461a0817511610ae6158810884ff0aec15c827f07a1111e48a8d7a83bb142c6bb832b088e13e44fe848503b9111e06e83d104420bdc183823d055204241c18297090a0fac1e283ec87a30c0415d82b9010601121e2c4510819098e12f826286271ab437a426384c6130c131800906262ce45978b43157e0f14568431384c600241e88313160d0f8e1248166862700240fb82eb1656137418943d195ce2b945748ab3158a0f161b9897c84c72c3c0fb826315c62c7c1628b2084c72b7c0fb800905d62cdc1318ace865f2a0419d8d1c86230c44197439b849e0c921c0c50b09c10ba608a81410dea1d8c1ad83de858b0b1417443599a2e0f72197c07d03ee2b7c58182a115e10b9619d88b085ab35fc18e407d862201f215fc751064d0abe59183f5163d0aa60ce895084ff012c1e8804484d70b5c10f4255870209fa0eec381093e0daa065c683009101f6065800d00f9061e1b789fd0ff901f6065807d09c9048e0f18099011d043627684ef0819042e27c84ff08190386332862a814b1d1c18d409589a6048a03ec51500fa029404a8ade815709ac05e40958012042c07084f30a1602ac1f483ed08ba043427784f707ae284c242864d02460254234809b0132209204ac8c1106a025449d40ab821613cc1e284c3057e13a4275832f083a02aa085c50b02162c3407084ef0c1217cc2f7824d0ce20954249410b81c21824088821881c3142c066c3e90a4a0fb2052c07d0a2a142c07d800903e208f426484fb136614ac25284ff0a06116422d80a480fb01f42288457019a10942138adf09e620cc28580e112520fac085810d857e13a411984ea82170f5c24184850a1222d449b88bf012b02545688acf0c6e0e6a070c07d08a203342078adf09e6088c07084c309d60cbc05540e18a1611941f540cd80fa11542138453084a140c27f84f70a2a142c07d81f1047a13ec052c465070a0294180817d0a72162449f81dd01c20132052c2d7043e061c144850080fb01f400480a481570d6459540a58a1610f427684cd081a0faa03ec4470a2a145c06682a909e601f405281490819029621a842f01562c340528929117e025405c88328157142c094810d05ca17c42938166814b14f4567407d89e610bc2ec840f0a16088c05580a5021617b4157807d09f20c141da836b098613ac1ac853d165501f620688bf106624d449c807d09960b543d387c30a86197a154cae90a7a2baa066c447085e10d428a85170a16156c06684f3055e052405c840d07d620cc1548483073e142414c8937138226ec31b89c6855324a427482a9012a149c45f816705ca04a2157c4f30a1602ac05285ed0a5e10341f184af05fa18ac157452f8bda22fc41989390996176408585ed126a24e403e82d51012198a066cae9019a2b82223c50b0012132422384fa8a5b074404144f389e62afc0ff8b188a5726cc36e8525894a1032291c42505311466364808e8553142c2f982a902920dc41c2811502d21462154c0090a1617cc154842501710aa6004850b0be617c42128149021a10344988833117e24a404a82a88a3b0d3429c451b828205960b286f28a33161c1e685388a1312a43264501892213bc266899e89f71b741f58451081a13b421e41ed875e133c26a86dc819b2bb42858ab30406033457287770e8e1d0c38e873303c616d42d982230c6e17dc2708aee819b2acc57682030a1607b457786370b6a1e743cf87450e3a03340f2848505062b5a272c0cb001a1392279c201040a2ae2272cb0709ca0b4a275cb150a822c5a274cacb0a822b3a273c31b0a3a16ca272cb030196098c271c0091591138633285f080830dc41b6846307be238c3ad8559008113765908419159d13463328238899309240f844c787960122262c40f0f2106ce0d98af489872c742a08b208947128c25ec53d0a862d1a251cb490a7e2d0212ac50b04aa120c1b789fd09b60ed224fc3cb0d3a))) (q (q (ReplayFast.packedGroup 6 0xfd4634822f03ce1c6c003898b05510abe1418d350d461d9438e81e7045e001c57a426199aa0fd41308203173109d604282af001a001c13a83f508ca08bc62f4465874a0a0c14081e7081e1c6c1998745066a161a13ac2831a6a098435187650e3a079c1178afb04062ad20e4c007050611c413a81c9004a041c06d86df08ca1c5c2dd4275850634d435187650e3a079c1178add04ea2bea157c28308e20f5c42c800510b6215c157485b84c21a8c59182031575130e26186a3000a2b8c13a8b2290b30a0c42c870f81261d9438e81e70a7e1c3a42cc4c31a6921561fb83f51755072e0e58cbf039621540068c8690ab21541fa8157197521561418d350eca1c740f3822f18b91a8e1418471004a1a8a0e5c1cb07ee2152232c3f507ae319c003846510af00943f041cb90aa150c64d8c8d000e1f7c3b287471ace072c18e48558a862e3a424c4171092207a427c493103d213627d8c989097105c61e48498722269a423c33912261d343a88d070e4f1a6c4994359882e0d62380cb890a7a2e1a372c7650e8e0fd4350461f8832187c1b0836313dd187e67f835f0ec1034e36780d30141185e19c86168b57106411988370aaa035406885ab129d155620c855507c10d661ac83dd0eba1d9467b871d0c3e251a363c7270509188e117886089cf04bc273461f83ee078437244e7826202321acc41706b2342a250c4510be5060e0a7815102f20662091c20309ce1e8a047c3f704061e0c09187a3082a1c6c38986c70e8a1c94048808f063616cc25083bd0305076e1e781da8a6b1b4c34d870083b7076c2c644df88360f84311861f09be079a190c31506420d9214ac29516e9047629a811c90870eac40f470f8e1e2f8a41cc53f1909029600080a48d1b32342a38c7e8cef32342a18c86880b1bfc4c641fd8d1a1a520dec0231529030e061808c823734941ee40b38a8e2f7202dc22f08360f743ae87650d9a33dc202871d0002206404f881302ba17844a3894f025a0b1c059805b037a19dc08d81fd0dd91a3620d86d10ec61a3241bc41b046634bc3b086cf1a0e0284069894e906b08cc20d83c0903f0fdc40f836a90670fdc1d38cf5103f0dbc1b88463103d20b6589876f161d1a5e34b8d14904f007c549482587ee2e0240fc7711acd1f0e11787c2903b02c404f481b891a004240bcc630a863172407cca70a863282405cc8f0a8e329a404c10701b5200e64d854319291ff63738cb88fe31fc42a3854519d91fc6672854319c51f961418cb88fc31a3c697876101371b7c683809a8fbf3604589427587ea09d214ac1ff07ee098213dc2fb09fa0c0c14a827a8f9f150c5ee46018ce618aa034c0690c0119c626b867082cb05942ed468d8d1a20623e6c025020e1f063e08d2e8f9732fc2c98cba8e5b11cc39682848f93088c05747c788e20a0c35ac025020e1ad469746818d0217ba3e1c75d0eca33dc38e815d127a251a380c8191026016c00043f187e60fc438047c18d9e02823dfc41b06b2253a091c3f702451ef629f8cbe8bab181c2ea47b7868205cc0748a2714391ece30385ee8247080c09146e58dca05723d8c2dd0ce512ce259838e8cff09cc33f47af8a82326a3d3c283187d1e8638987250f6d1e76686883c8f370fdc234479782e21cf23cac22f0f55139e38a871b0e2633dc3a2872509ce0572349c22f0d251e4e1a0886c8f1f0cd44f347378e6e30723c6c3ff1a211dfe058808e8efb00a46374779868228723bbc029192d1da63908c928ebf00a4649464d8a8219323acc1750bb51d2e2198116867f0cfc1bc83188e7b1a5c4c6473780523032390c54519651c7e244836c8e1f08bc632470580422a2a01dc19300751bce58186e98756139201dc02106fa03c401d831c8db71bfc0ae45c98b9218b236cc37d003e3482229c541170109fe229848108f609fa360c02510d9026e06d809b03cd1ad637080da82471dfc18e87470d921c74091445386de114c1b646a3820e1d7c1ef46a1863a1a760e583de8d3308bc68a468d81a20f82342ccbb0a1e32aa341cc890a1e320a340c5f305c628ba33ec37d0073064c01c461187f20f7a136c26d0c2119e6639850f18f10ade332850b0c6618ac15b86530522350c27b82f70c220e02331c35f07c119862d581e68c9b14f464a44c18c9a14442898cde883f130420f465f86720a9a32ecc370a2632d232dcca90a1e32d232cc5110a2633a22b6c56d176d195e67e82a68ca330d42878c3a840f0fd4103464987ea1922326cc450a1e310a324c3ff1705191e0ff8b808c8b14442898cac8bcf041c2f346418d4602ea31fc63f18921444673463f8a26143c623403b8d6a00ea31ec391121118ee2c281710df21bbc2ed463986fa064c01d46378cca18ca31ac3f5150118be1be8d228c430084000461d832635aa30cc3f70f16143c5b64617854e15c43a4846319f626441b641d983b2163a30ac1cb0ec1183e690800106e21d94485836c8c0b0fe454045fd86fa23222fdcd0f0b09018635b80608bdb107411988988bd7260c2ed45e98312052a2f3c41d014117961ff82eb840a0baa2c0c6090b01178e244836e8bb707fc0a045d383fe08bc2e5c16f0b8f260c0a045bf982a14fc60645bd86721d443a38325134223222a7c48306e2153a222c417046211140ae45bb845e079a222c4450dfd16160b885848b57) (ReplayFast.packedGroup 6 0x72e06781cb03f2023e02d822f011e2dfa0fccc8303f2016e02d8b7e8397001c117829d07ea0b1c1f08d1503961bfa1f0c0cf07c2016c55b43e1845e023c55b42c7853a0fd458682c7083614d44fa42c7845e023c5c4429d83ce08bc067835307c2105468a81a50dfe1bf437d86d10ec6341c0f185430a7a0a7432c82c7083632dc286859108c232b2163c2c707e60f72230c1571a92330a20ac54310590f861178cab161a32ec34281570a1a32f43e585350eca137a163c0a107c20b1c25f872c80b70fdc02d41e78136105420c822f019e1024369871d0142079c082827717f603b4231833b0ae1105620c822f00f30cec03c43458ebe1cda19fc5410e410b7e2cd84c8833b009c0ce409b813630bc02081fd074a2fec2f182b7987e14fc61b41fd987214f461b409b813608bc0b781fd074a0dbc1b5846306e21b6c157c7450ec60c6414a83e0841311841044295881e0cd419941fd845e05bc28d81ff0e01026e117816f0136146a0fccc8b02ae32220cdc3450535049623180ec813707fc5bf40418136033c09280cf013601042978c90824b0ce4185857108de2e02067c09b0c2e033a069c0251611033e067809b083201040028b090676009415740d183fe2e12067c09b0c2e010404d80d118b1026e0698125001a0a5401481f903360a540fc809b050600a402080cf03fa1a2c6578cc519ee16143b78c3c83f307e4154c54118b507e6014804109f61a2c1fa8cf70a8232a42c2865d1a9207e214ac29518aa0104648822f055230c415b876f192d0ade1fa812317010aa631d8b80852b315464d82830d2614fc3af4125824a09f62a08c84824b034c63f409b88de00a412d868f013634ba06ac8a90aca03a2069c0d3001a035409281dd804a2c0a092c4e90c1d035600280d381a6035409280070a02066e41b8c60824b314c06ac0d30082033c6458caf000e2c44012829481a7034c06a81250336001c612851315e200946c0876518be0fd434e8d208337049406a8d49000e2bc43e38c62824b0354020827d000e07740cd81250d4e1a2c67b844b0d3205cc65541dd83ba0a540128218852b05cc353427d9a92034c06a81f9004a09f41d2836f06d6001c231837114de0214587427d800e128a13cc543161907e634987950d4e24f43d341dd96121f1c65840d581aa034c02080c103be30bc2898c85191220e41fa8c8d09d618bc15b8a9b08c60e7c1ef84dd0eca360437940d59072352464640d3808214e414a80d301aa066c0e9cc5d0a7a316a0cdc0070a16066a06ac0070a16010415480d503370e94332883b0af6074c0d882f705be0b640cd81dd0701035606a81710d4e0496012844a81ab196c29e868481a7314c29c8041045e0aa40698683145a28a4642827d04f216140b886ff0df21bf435389870da21d143b186ef1a0e03540c78125067e0f7c0a0841503f114e66a482948a03009457844c38c762dfa14ac041098614046318041052a14062808cb102e21a9c01280071625140611782830f8e079c38a800719ee161458444c3808232341418c5301a708bc0f385fb1905010606980410b5614945c644718a4a2e02069c04101a6143c18383f18a4a2e2a157c6150d81034e0208d4902ae034a140c3071875034e183833b198611c42b840d1883208bc069855501aa034433040d3845e1064697876101a61a4a092c55303cd0106092800d008107f6660850119310106020841b04661f340928005160501060208c8a824b049402082af07e220a4067841b04660a0463140cf883607f441b871b129e033c06a86cd0eba0f82260cc990a8232da1f8c3f1105233121f8c47105061ad40038b10855f04940208c8b083608cc14081ef90523232092c1ef024a0fd4020851709f60abc426841b04661e0c5c042af87ea0abc20d82330f7e0f743b987cd0eba0dc43668cf5019e2bc2157cc61045e023c5c642a987ea0aa20f7c12507ea0104645841b0f7e0f743ae8c530d9a033e40c80cf106d04960208c891982106c11987cd000e2c3a064c5110a1901060f780c90b320104303850f005204920f7c0410a0207262a08cb481930724006804100521404064850f0b2213ec1f783f70baa151c0fb879516f5032627d80c907ee2ef2092c4fb07de17540fb8695024a096a064c46f005203220e4c04106a61a32092c40f0e3607ba064c2830fc101060e480410192003409285171a9214442608c27045e17640478b68824b00346a4850f192e0fd410081250e361c4c3a286ef0e4a0c740a189490ab2324a092c12518a903260e48c7f0083010400680411a92144428b809303be03241f880070c320abc23240c98b3213fc21483450c1217cc2f781110192199c26143f1808235242878517000e0abc23283f707ea278c13f865b161e19f4553425187e20942261c2510b1a0fc61348538855f36044d8827f0c422a1a020c829008109d629e8c848083145c6a4851104ea01020fcc1f907e101061578683185e00141008c85160600940208d2088cb1d943a386a0855f32241fa8c53185e0aa6092871b03971d143b186a0839307240e58c9b02ae323415483f519850aa600382610fbe1d92130c3a507be118c1b741c984c2143c2888517055200340e442a98506130c3878d3504eb0fd43414261839609d4042826105522154351800516090aa614183d7055e)) (q (ReplayFast.packedGroup 6 0x2c321805500120d9c2318309027604d41818507061a0bec09c8a2b142e000c0f681b113620e5413d836500ae1d4c2078cf919ee02bc192822302ba005400b87d684f704ec09b83710d4201344d1405580aa288a01ec13b026e35cc01e804684a707fc6884055801628ac1848055001609ec004857f080e0d9c0ef813505f604e41f3840f015e094c2e783ef01490f9e005827b0afe101c1b382be87cb04ec09b85b9112a2034018891084f7000c02a800b080e09ec0048139026a0f9c057840f086a0f942838503069210dc28685030612141c186850f0a2218346c4443789ea0bec3378367061a33fc1c881b10af50f9e00480550a06077c18482fb015a094c2cd8157019909ee02a84fd080e121c27a8483086e0f9c207836704f510de28184fd10521032203c1df06060bec0088189052109ee19d82be831304d409b80e682cb07fc0b24057872a1cfc682836480ab28ec13d8709063e077c2818309026a04dc18184fd061a0bec2708009086e101c10d805504ee0044072836700ae06244e689cb068f0804178c16f08d50b961fa82e483130c34184818107f2080c37d88ff140605bc50040578a06141c2888189068e15fc1fc8203125d015621b80030012138413d8709063e077c2818309027604d418184fd080e086c17883f9040615a437d880703ca22fc50189ad0e2a015c02a86a285e30c24181830d05f627340c489cb04020bc4684418985f60c0c1868309139a140c2838511068e15fc0c489db07ea05cc4824437886e077c6a486f28ad3080c2c444e184f6292a21bc709063e077c28184f5026a04e421b870b015d09ee0ef850309ea04d409c85ff04f61c2418f84f5026a04dc283830d05f61644004800301ca039c3878629091206c40ab83af0a1a0c7c28384e10ad11c3e0ef86f284f7077c28184f5026a04e413d85ff8e16363213dc1df04f61c243878009000635240ef827b063e13d428384fd061a0bec289858f0bfe35dc0d8838f06d615d41da470f83be143c6a4827a8e170c2417d800904a51c260058a2a8b1304d409b83f901ca039c13b85888df704d409b8879117e031c06289888de727ac13dc4f504f50afe00082be8ceb04ec09a86a100ee19d2350c13b026a1a8437986fb006e1fa402f87fa8df704ec09a81370fba017c3ec46f3826a04dc01a805700662112350c6f300661a82379c13b026e1ffc01b87e28db70cec4d245af8bf216ba351c135027233e467b832902be103c3e446a1826a04dc439805510a51a7627a830309fa0bec34e45ff89ea0c0c27e82fb0bfd1a7614b849100211a1600389b08c870c0c1868d29033d01c609d81350c8601c2339c395064917fe148881a8baf1a5437a45d187fe34822ddc33b10d903862cc80e0891f04ec09a85d086630394247403d9aa234a41b88503026a04dc18184fd05f600f42eb836f002219cc2cf85ff052214d436e840d0a26084c19881f11a9202b42dd46738022140c27a81350606141c17d86728baf35bc694403d8bae140c27a8309026a0c0c283830d05f626c451d89d307ee34841b38025007a281a2ebc007000628ec1848303061a0bec51589e90a4a274a2b4c69d0afe0c34283858f0a060d2434285690bae26e41cb8a5e8aff0d0419d8a5e8ad3141c2818349068215fc2eb89210ad225e234ec50709ea0ed42818349027604d453289bf0676174645c85d11002017c3f645d1827604d42e846858a0e13d41da8503069226ec5318a7906760e5c2eb4673807a0a5a11dc23b0c05186e3a387430e3a1ccc0f286058c3616d22fdc6050bf61d6a333c2dd052d19860048bc4896f05e410584b68cb316740f8464f801a2f32311c00d191518661be8b8685670c0415985e88c2b0ce41dd45fb8d861dfa05ec4570179175643483268573092415c82de8b771b7429a845109aa10f22d5c64f0ca611dc25785348b1b10f40664557801a30ba1eac67307aa135c36e427184e2105222bc45708ba0fa2131c45504c512de0a7850b03e10b0625b82c10ca511ce144878886ab0d5424a83bf8e161cd4239437f88de035a0e3c2bb14a900be0b883390d1226ac2ab8325036e1d2424d86ef02820a9436a802f06ba0efc0e3837f0eae1c240ca45578d12155c4d5426b82e60cf4282426784ce09aa2c3c8a902e61c643bc4583882e160a2aac1731a9905f60d6817d02cd154e01288088a73168c1f683c50a6b168c1f542af85fa0aba11fc20b047e105226fc5cf086a092c05b80bf817e02ba264c59d049217d2230c1091b3603ea20ac5a303e110062588d6287e70c046b141618b2e084c0f8816103e50f86354816f1ab20072163c1e30e2a33e405d406b808e0f2c03581d6855f11440c3429d867a1b520f3c33906ad044e08983188247007c34b40cf834a31da04dc01f1601023e2878d8e80b7023c30b808f01360a740f380cf045e016c64483f502462dfa02dc513010a016c645429d811e08bc454869b08ca0fdc38041f9868222a467a86ff06e2246a0f3c08f045e0e941b7836b08c60dc415786ff1151072e1d38c2e811f079c047841908121a6c38e81cb06761ed20e5c3f50c8a188a07cc06f01d9023e06781cb01f2023c06781cb03f203e61d280f903ce19141d2829d08361f0c200429d874a0a72130c3ab039d03e61fa82610eb633ec07c831c853b207c5c580851719) (ReplayFast.packedGroup 6 0x15fe19c89f88ad305c42e342dd8be617c416e86708a0f011c6cb8048875b0ccc186836a86ff09246ba4133812203bc6c980ea82630ce420387ba825f166c2f989b3021e07c200cc019140a0dfc19d835b1472141c1b08391025d0066098837f02660cec00c86a90e9200a451883ad07221422273c33b06ad0eb60988133067600643558741148a0daa1bfc13102660cec063c0c7003104be35c8a30825b04bc096837e85f70eb417d411b8836046c40c406d879601b21adc9d107ee139c3628743063a0dc427386c30eb60fdc1ef835b08c60db4518452d83ee357a291c68b0d9a0272273c3f709cd0ca620b86a50652269c2d6896c8a0f04c4099801912fe1422126c66d049a28da163c233058d140e2fc841d0466190227ec339122513d611f812a82ff035c095817f0299138619c82be84f7007c13d44d9994e14fc64f44b7990a150463f423d847a12da269c4ff1aa9133e013869480c3007c03b80610d1503362cd8433019909a6414858e83370ac40cd411985ae05440a782690231128622d84a0897f116c08842718d220f7205ec2030f42251a055c0bd08ba02ac13844bb85ea0c040d844ad8d761b5c4a742b58b360fac1f48475084a0362143c025020e1064143410381da039c15a810289330df450f406d80da14b21d9c3b302b5124611888a8891f199441d8a590b1625121cdc33d07361e12189c3130035123619d83411835122e1a084368253039c09480ea887b15dc1738572886f08c42d74407881e1cbc18d4113867605bc08943e7868205d408943e586e21c7a1dcc74f0e8a0c944d08318833f142c24283ed0a1612140cf83ea8767016400d43a189060faa1c5c50b03d217221c3c6dd033e14d2056c36d0b360c14056436783a229ea1aac28d0c660b8c0fa4349899e0eca173c2e70cdd0cc6014802115390cae11885ea852b0fd41ee829506350b6e0118d2082530b6c094430d895a0f3406c430986822902181cd8116210bee1d080d8855f080c5b342ab8f1631241ff8b6a85372fec54a819318190a6625d83b906a90a4e1ba8c9284ff001c1a6427b81e207b2071c4df086a00f407186dc84cf134c26c86dc84ab1c543ae87a4843f166431b41d58dce1ebc3fe41a3873e11ec06c416182e6352a008c01102c1067e00882ae830f00440c3419b8022099a0ccc0110335060e00881828313004413f413b80220caa09bc01104a904d6008838a825700440cc411980220752072c01105350366008829881af004410f40ad8022166c1b789fd07da0ea4291403d8496367201ac6950e36253a018c43312a500563268768802302b408c8303061a005401580350022041c0cf80308023004401e871f140d00d6008803d0e3e281c00a8021002200f4187836b072200d44db80070272297201bc7510a1100d63428119006a10645154035807a0db4231801500421d82019c41919fd00c6019813b026a04dc01a885100621fba01ac13b026a04dc01b80350fb100f65198541148500460088015807a268a008c0d7023204d409b8011025628ec073846306ce00541b583a5034628aa00aca530a86291a008c011198e281c00889970722008434786df0c421d4400880e500560054003846301b209ec37183248023281c00a811906060bec14b89b10022118c35a418188361d82019c13b026a04dc459884500661fa209cc33b0da9039618182fb0022062414b40d78302294a00ac1370276011c13b8139026a04dc07280d7142a281c13b82930212092400880fb03ee0d9c231811906120c0c18682fb13a6268c0788015000e26c40f6c1070b521a3a00ac0150a0613d421e89b307de07b206bcd8704ee004409a81370526039427a84fd09220424111827700220d9c34786df01ae0aac0038997072228ac37186d48557268c4d88123148d035e13b801106ce118c08c830906060c3417d836b0756281c4e989a3136203c408380d68527004427a8135026e13f419842138d22359a0d1c4190ec104e618182fb052604d409b80e5027106062a38a3282730c0c17d8293144600441b3846302320c24181830d05f6294c50382830d6a1a4c4d88005142d04ae2428188823300544f440f78a821fc2063c6a90d0d02d61fb8d2c815f36043a8407187de26ca00ac015015e190c6b989a2802b000c4d88071015e190c00a8093061204ec09a812b026e0c0c18682fb027200240d88181132a285c508816f00ee1fe43ed87d30fce1fd43f984990556031c25f81bb034603dc08c80b50dd901c600480af0c86005428184f5026a04dc28384fd061a0bec0738071063e0d240018d7303620ebc1c383e504261b6a1f2c3e5091e266a038c0af0c860c2418680710bd202bc321851102a1084e33a89b080e30c0c00a801105f60a44057869d0b42140c27a850709fa0c34109800b081a000c1d78a5b136a28341f581b100e211bc52e427b93b203c44d240af802a0db4056c50709fa00f41c74057804a174202ac74d0d3e177a00ac01500aa0c0c17d80570b46002c2428483052e07d4515827b015a02ba13dc009142902be24282fb0606120c14b80af01f507b668886c30d0d02be4d983ef03ee168c28182a11422084c0664057827204d402a8057081e002c057824b1476293c20b8a2a80af28ec1b384630ec1005602a84f5026a04dc27e8015091a35c424540159466))))) (q (q (q (ReplayFast.packedGroup 6 0x133444d430182763202158c05705610bf61048c8080bf02c402f42e782e20caa158c433099909fe38e894e8413002c0e641d9987e2aac589867d1971073602b83a5039a207c5a841cd80ae0e9400681cd103e2dd20e6c057074a0dac1b8836f08c60f5c02d81d9039a16244f841d980ae0e9440f8b7c839b0e941b5837100ae023c00885970a1a207c5b38b850dda29420d8cb071b0230220ccc1f5056207c204bc193153d015e04b805709b1046e2b087810805036623e8650812f0e941b58057074a036419983cd06de11f40cc830d056a025c52c40d980ae0e94219842d08460dbc25383cf0879025e173866f0aee0be44a24057874a0dbc23d8481001604ec1b5843b01b20dc42f18007001a025c08d8057081e0ccc19a81990362207c0e68bc10d822b320e6c1d90d822bdc0e68b3483b32ffc60f81cd846e161a0d8c1b118421b0459d41b1836207343608afd07ee1edc59f41cd98020fdc3db8c2283632b4c5e18bf1018700943cd4057874a0dac1b7847b0902002c09d843b01b2046c04b820908c6178c003809505fa015c0d880c315a61c2c5e140c38bc602c40e68adb07ee20ac1ed875b0eca1b0c0618000839b02c41fb83db105620fc3b2805d000106c66108b3b0a462fb208dc48f0cca10a43048d5a80af025c1d2836b06e204ec00585e3000e015c40f8bc1159a00944368d210682163c4148be880af025c1d2836f0902002c09d836b0876015c2d388290b262964286865502760e942f1881f001a046c480852317fd046e11b811b0b0e05bc31f4057812e0e941b7847b0902002c09d836b0876036410483710bc6001c04a881f03620034635890100ae2ffa0d8c0b1046e207432686cb034233ec2bb831d04fe017c12f411b846e255449585e0812f0e941b7847b0902002c09d836b087603641b8846305fa00342f18007012e046c199840f085211540e688290b2606c428641cd839a07641808b5b0df62d52180c30116ee2af41a6c2370f990c062268181004a097a0eccb610df62d8a0e6cbaf0df62eea0d8c13d14b216a428a86250a5207dc0a083e70b5a1bc437a8cf70e8a255418c834116f1046e09e8371066a066422f831914b216a43a386270c4a1bdc28681411082145204bc3a506de11ec1b5800b0276120421d838f001a178c003811b0332025c1b3834d0aed025e52c866b039a15dc04b84bb0365046e1d2836f08f60dac005813b090210ec1c785e3036209fc0e68829074a178c1b5800b02760dbc240843b08f60e3c19981b104fe073406c8429081e0dc4231800d000e046c2888d410de61c245c141cd928a076418081b283630e9400685e3000e15dc2b9866b097607340d8411b969e2d745b98b6b16ca0aac08d443b89fe0f3c1e6883b08760cca385c0250ec11c2637d8cc103022f6237dc3f50ee22472379c6f3004a14045808b0700b62b22379cc03177e302402d8bfc8bf32f6463c805b18bd100e0b9851e875b2a1c2fc8ade85fb0e944ba800b02760dbc1b582fd0902100c1d6843b1052123a0bbc17702f2035a10bc17702f2144c0c1821701ad0e2e2d0828d021203ec171838b11f11bbe07b880288b30bf422c80d881e7142c3e680f30d69015611b841d00aa1eea376c7410e8e33dc37b850b02e2344c4de81408dc70fd420d82708dbf170c12787ba880f142c3a78745080e0c9a038c31b081e01c236dc027072a1b522d9c02f073516ae0b882370b8d11ce2a38a9c857b16ac15e847281d714d407d81c701d50fee20b840884bb0cec0cb423b8b660b0c12e823a866f0fec19b831a8daf009c09cc39502710f661ec83648baf175c40a46c787ee1192350c50b016e092c35046a98c52199a352c5131af11a8e28588fa8d43199408b8d4904c617c2256c1070235095613b84ac813f095404f4523820e009405885228d3f008429b46039aae180a348c1710d2109961fc81170702103c2fb8265105d1a7620d823301411a462eb85da8d0b118c00946758462172a29bc1931a0514ce07f838483b714dc0ed85328ce305cc4c6465188ea0362255ca9515320a0c55541d18956282a0e6c1cd03a206ca326c09f1a62057a2e1c1750281098e2e1826283db00940f640bf817e10521d6c3a5075919262cd85f28157168c055464387f202f2096c0290259068e24081a28c83191432845918b221eca1d0c59f074103de1a980f6861b1164186463786b628e2300c019145104d61a1813489af17cc26b85f0817f000c4d98127017d031e05880c686ab16841aa86008bff064c40a45f983262c2a1e4c3c90af517a63328a368bbf064c65945cf84020b922e4c3ab0bc516e6127813e8b5f1b1c37544cd89ae1ec2253c4a7099a036202fc73b0fae1f4402f87d487cf2d3c1f38b568b5b2ed41f38b728b5316a45b3453b88660cca043c24b007a10d404385a30be908463328666841b083410880d68a5b121c4b98775051e252a278c48306d10e761d1839d01b2116c15a43a989e20ea2152c7470dee1d0467b815d0282088c2964235867220f2114c22f0b0d07ae2988d7d139102ee20e80b1067a283c05d41c582e60cf420c82a7055a1d2411a82290d521bbc391801b0f0a050428f81c503d60a9429d454f8a9e0c3a2d4c16f02ea2de22c7c58f16b60fdc5f5458f87ea0ffc5aa458b835e15ea1d4c3a914b11626324849f1945) (q (ReplayFast.packedGroup 6 0x64144822f0c562b7a144c01905110aae617820918710a26617800b17890776000846507ee14f45b741ab803230b40d581dc846b0cec1dc41ab85120c0c00c80c10356168461a833902e60ee437f87870ac222a420181a1044615f40fa8199046a30e41d58579002508d611a8c3683570a2400c851706760c5c61e8d4902ae1904155849303550c5e19d84170f6a0c2e1fb8b6682b7001c0ad430380322b7c14482a3804a0882144c019185e08240fe424b8d4235220eec0191865056e61780198276056c00c81dd02de0cec1dc86f50bb62e0a110c33b0b76268436a415b8032077431f813b18e1025e18b85208033077404b8221049605bc0ef833b07721bd437f87870bb6056c0ae8b8500321abc2de424b82de1112041c1d707e6020a110c16f067611141dc86f50bb605041008680816f0e7c26e409783ba025c05b85250c7e034e0018bca816f077431f8b7c812f077405b8097044210641fb830b01a633fc4d08d20844310643598408812f02dc0ee80970d8208841fb828906060a8c6a480251b0210ac34586e5081e113c08b817117a6092c33c430386060a8e5648b091602161c1514303863e0304313837106da0dac24083b50796141a144c30308c9088605b81dd0d821b2c32a8d4916fa1a845a840b783ba025c36080b7083208841448d4902ae0fdc03e842b804a189c4d08cfe8513106418184088443077404b86c1171a35240ab82210d0102de0ee86831a92055c04b80b717b208863728d8100f902de6a48157012e02dc11084d10b02068a110cb01004a1a5a05bc599016e00f41258289044209cc26b85f10be618a4215813706d91a0e34186c106061b1a341c6c10d661a0a365c63f172d1b061fd868f0d67360455b46a98a7a2a92165c1ff00d308c43d54019859600645be8b85044a01a229bcc73195207fc29b448f998e0eac24745a982a616a45da844f176519365c2864d170d025e04b86a902762a7a354c0970d520774175ca99151a0fdc0ff868f05462aa41758aa08d53025c0ee85a1151a0fdc3478aa905d62a84176c171054626f417642eb87ee055c55382eb15451a3e1fb8848812f0774347809689e30cec40a83b90de9025e01084f1012d1a3e35481dd004200041fd86e50d1e008469786c500021d1c34386b307ee0c6c688833903fe31ca359cb8502e20ba45c3468f8a2e008469786c50d020fdc3178d110cb607fc6a48c7a8c7f05bc19d83b90dea1bfc31f82ce812f008434786b31706327c010837d012e3402354c0210bad1a0e3728681971a055c5c5466f86aa2eca326c1711021177e2ff8b16807300e463a43b38dfe0eca1e1c40f07de0f0a1d9c16f0a120cec1d945d782de1932278ca130742103c1f78cff1a420e441b884f089e705c42274301804a1cf212fc3d709e6097c337814083bb0c040ee80070412112c01286810d0600043a385d714a215446594301860207742ef8007001620a410483d702a6030434b80250de601f46a0469780021b9434b4681804a18c434145df86020774003867d00020824372869710521a0c0b785df0d011a5e587835519751a0e58483551955177e0b886310d2a2a942ef898e8d0319f434a86f5075a04fa33ec021004a2a1a32acb85171218c455b463d87ee183a0eec30103ba09d431e41dd8cfa077432a8c6d19061a445bf467d90520c0433e8c8918da0b14642467d860220a428b8d410cfa322464286e9035519f60ee86830cf70004372466f8dee1192129c3f704a519ae0108025151119560ee8c830ca305c4326c69508d61bfc31fc1f702ba088c39c463d990e0eac40f8b7e8af31aa42bc4631804a1e5a315c0250d2d189e0128d208c4b120c1c341238462048a180c301027632040038b07080b262c0b7840485630e84509859f0906019c21682b086ab05bc39e434d942610b4241806707420d542db82bc865732041048ca085630cac2578631056218aa180c3010412328400382090906002c5098067081e2c3465e834d17ad102e689822308161ce22d7c29f0b5d18360fb82230ad1179619d850907c21d222f0c0270301170e30688e504e607c22c7c58f07c5170601385ba8b73181c11045ad87d21704088444f99ee33e4332815d02b6088c0d081170c7a15ea034c171067a170c00e84030a42113c0e08068899b088c266458f82d211aa16ec59d05ba07d2017c17106720e4c192802f0b71161e0fb80b6886b0ce446486890e820e4439889271075021e21a80868aef143c6a44573882e1d822b2c16f139114a61fb82c88a4f0fd4164c2c91a420d8c4f845238546302a28fc3751a41146e60385158a82303226fcc0d182217945af44cd83ee172a25dc4170f2112ce20b833d14361eea133c55f0a3d03d619d80f4810f1b744d980870496137c08b826685e7248c20a42c7840208cc20e8823058e146c38a801705e5093e3c8824f059d129e07485650ac111ee08689768233105408c80fa88bf0e4408d445b8cca044422d826c889b0db44fe84b285db057419c82ec887b20e4646443b845e2f6a034c67b040207ec034442998ea1f9460642638a4e098a1f3cbcd000e2b22133c26712ed09b62f7826d0be902e600580b8856b166c15a847d07d50f6e14181e4879f1bdc2e143cd81622eb21d2c71b0f450e762cd839d0d01028e2ca80a286cf09cc402432b91f6) (ReplayFast.packedGroup 6 0x940f9868b0d2a33dc37a816f0bb62e645d2800b0b0a2d4a0f9c025037707cc63741558ea21d1c273409d858200ec00c809d040a055401286950dea00ec28b80190376087c414807b04f61504112865a84f7167c21980cd097e0fa2112c5651771087e012859f0a8201ec287821f06aa33aa10fc43300ce03341f484ff069225d20ddc0250d1633dc1cc81ba840b002c0aac019007609f404ecc7f0b3e002c0128155040a041c6c08d2f0e8e1b3c04e83e907da087c1f7846306360c740f6833506e203bc199806b153902762078433079a027210fc3e907da0fbc23186d904f62e9a102c00b16a62f9c2bb82f1040a2f920aac025179e0316233868a812319941e4857480cb009434a86f50d161adc6978d070d8a07fc2ed80910f560794062815500c90346012868b19ee08c44ad87ab02e20342103c65b0a1907ee3458cf703f605c44ad8691175907ee5d282cb19c107862a08c74837715045ea413f8a8232a2096c6650b32087c31684a90ca500ee01d82c5160d04760b886f50dfe102a06dc44f05a900ee01d8019058a2c14014868b040e036c2a28541168213cc59e40db805234bc370812d0d2a1bfc37a80010eca11bc2b98b3f138a05c43288d1313be11ac09f8b1b044a08ac0dd81fb03c214bc3b386eb01b6104c08e4207960a00a4000876505b615142a087671682103c33282070b222d0a16dcb05005211bc2b98b1085ab33743488ba8858b00ec160c0250d161aac6c0875113160eca01dc03b052b0064129c253191d00ee01d825f80320b4a01dc03b052a006412f82c10a8200946548c750d222752160c02505b5097e0128c931922097c637869108a50a5600c84b7052a15040128d2f1a36081c4148cb4852b006414a429b80162f3a14ac0251a5e346c3438cfb192620a464b83f5052a14f469083df001632541b8846300d62f3c16084ad01c2326212fc02503e71944648405791f207ca01dc03b00ae094e2a08c9e80af006414d86870d622ac45d180f10c72336a01dc019053634bc68d803b00ae0b14129854104be359c548425f80021d546978d1b04bd094e14d8d2f1a360b5434386c30d62094c0c9837d1a022e02129cba704a6332a162c01905360b1416dcd2f1a36081c32885410cb6350216acd67151d0b1600c829b00ae34bc68d882507bd015e2378019153a11bc00c829b0d0e33ec02b831d0c5e006414940578d2a1bd41fb83f517562e9c408817110522e9201dc01905361a1c3588057058a00ec5578cd106ee335a01dc46f07ee2ab401d8cd2858b2e642378b9a853700a4012870484bf0dd44368365066a0e44331840f066507f61ba83f705b5015e3358d2f1a362dfc6b38c80803304ec00c403980ae20a41584019803200e461941df96e21a1a00cc13b00720064604871f06e2178c1c881a314e632020d1c057013713e465040518016320201cc09b007e00e404d85e300a203e41d380031882016c5e340518072026c0538051185a016c5e240518072002c6174039813600e401fc71f06e2178c1c88a728073026c01c80030bc60e9c07c82d48073068c04d80a70e3e0dc424485e30072054c16a8209074606d4094803f065a05bc0ef88290536051c1a0879311fa1fdc028844a83bf05bc0a985f90dca1bdc34d82cf04be27244c682011729068e04d80a70e3e0dc40058c6d02de152c5bf415b8446068a04dc15b17f6056c0fe863f18060b140ef8391063e026c24683250e9233ec18c8c0d0aa213c2162c2c518190bae6028209181d07f660281dd8412073660781cb8a7a303201cc1cb00720bac2e481fc8397072c01c82eb0bc60e4418f8adf152e007c67f81cd1095072e01c81dd05d6072c2f142eb82b600e45fd41dd80722b7c54b82ab003e077214dcc7300b62f4a07cc4890bc60a3c07c406f8eea13346ba403985361c7c01c85e3091201bc08142d5979a016c636429b82b62a5417682d502b60a6c5af83f7180607fc291429b85da0b540ad82eb02ae2d7c36386f7070207fc14d81428703306430e8c1685db0b540ad83810b422d7c60583f705d90e060ad838102ae137a1c0c15b05d72d7c3478c1285ab00e40ad8c05074e077e40f8b5e839b1c7c2f183c709120e3c22684ed01c20ed201cc1df014e00e417581cc83bf056c54a803987021c7c1b885e3091200e40e681df003e2adc1fb81ff075a0b520efc3910d2a1bd40ef83cb053a14dc32643cb872233fc20b83c7063e0e3c22684ed076a20a40708cc1058a32da04dc829182100e60e68381014e026c01c40a789120fcc2f140398bc60e44244869519fe1bd420c83cb0e3e0dc405380390bbd0fce0538408879710245e54381839a056c56c801f00021d1c1c08c0d07ea17f41d5c3cb182107361d583f3039910262d0828f0812136c31944099aea0a3c3cc80ec87e71c7c2f183c709120fcc09484b5071d0fce1e384ed071d07361d5815b180a2a540ad81cd15b2007c00086e5181e30443cb83cb9052302a1d5c3ab0e3e0dc40058b031536007c33d8793191220a464143ab82b60eaa053c4891aea0a3c05380ec8757002c6024381981a2b6436c8a9482b700641c0815a87070fdc427438196ce0c5e1fb83038676213a144c1cf03570cec249415b87ae056c14481aa8347352408b838108aa068c1b68383030d0a2600c82a315bd06ae0d580190556))) (q (ReplayFast.packedGroup 6 0x1504267823700f614443b786ff0e36081c10987a309222ec2109cbb7045233a2103c8a9199908164ba80cc83f701ec2cf84330b5a029a079c23701e5071607180f9005e06f62a08c36834b2e245c281a5094d064e13b80f282e30fbc3db416b8a82081a09fc547187d01962cd850d0866166c03383e9094a01946a982fb0c1212842f782e30ad60942032c0670b3610cc1f484a500c904d60118027150d04764d9878f066504160058bdc81f30d4c0ea40a78b36029c1f440ed8b360322071c00d0551034e104839c80f313b403c40a78b32116a050c209069900e61eb8038813f00a40de408781c6021a04ec0f9014d00be09e802e81170bdc126407988f214d4258812880af168402b406f8e9a33e4367809e8063106c11787950f5a022c138402f826a00ac001802f013a2d42017c02b0062000c0178079003205aa018c06f005e0b9c0ff809d0056006434880290a36254c207800317b600c436f8bcc80df00ac037825b013b00bc03c8019012605ac01785850dfa341c37f86d10e9e08bc0b886a70c7601bc00c80290a362e0c2438953081e028408280ed04ee253c3dd82c0805f027409f80d300f200646378c7302e20ce4017850518ee31ec21a837318e902760698019027e04d408e809d0d5a132c5c0413f858a31b400c802b032602741654135803201e408dc13f1921045637f8787023501be0378135022a071430f802b02e2000c5a8854503fe176c5eb8295089e1bc20e2c115026a01e4015861f042504d609a806f0056013c001800709860f9a09ac06f00f200ac001800717c2174c5ce411580de01e400c8135022906ee0ff83f707a104d6049816a80df034c03c802b003201bc027835b144a31cc6378171000e31b409a8023038904d620c80930d2a1a2c67f86ff072604d4102406f803201bc2eb802903f501be1ad80d300f200ac0278019192228d40dd806f0a3600840e282ca832701e401580071905034e08a819301a5084e0018bd28327084c04ec019013a064a109c079053a2f4a0c9c51b0eea18346ba40d381a600aa08ac02b0032084a089c2c918dd01e608a80790226254c1e18972822b00ac03c811303e6064c0f0897307de001c08a429582de19d421d85c6822b05bc5bf81ff022a0dcc642425b80062f42127c36106ba29ca0b6c88101ad044e14a8079022614a44ea4135889e31da089c0190182184c31b8a351702044c1fb8775057a07dc37a82ce822718dc6378c8f146a05b45c040798032146c03c802905aa167c06d825a80f30b5412d80790032146c152831f026a1df43008a3505b60d145c0816f0bca07fc2f581130542093c117837909360ff420f42db8c8e19d2152c2d504b6006428d85d702de0a943bb81eb17010a9619d816f0b3e0a945c0834f07c20fbc3a484c507d10b5600c807904a5096e162827d032503462a28c8680f3006428d807901a213ec12d802900021d1c3aa875108de0c841ab40d180f200ac003827c80f30b6c0c980d100320b542c9816f0676160c64c86650c0e16442f8840f044601e216dc01900290b5664b820102de0b92109c003179d064e00c82cb0055034600c851b032603441098b7c81a30064068851a832700645c0819318dd0b2e0038c7e832700641fb82c5032631fa162c00700550a76001802a842711bc0148212832705bc1a781eb054a325a0b5cc91170218ec5e74147803e2a7205cc419030900ee1b183611a5500ae05c802b028e006401d851b02d6064c583897307de2adc0ff82a083272c0c55b8b07006207fc33a8b1082d714a455b40b9817200ae00c803b0a36064c0a3829d004e00ac30984cf0e3605ac0ff89d4853b0a745c042c197062e340188b7e82d7340c23587ab03ca15040b5822b053e06541c68284853b07fc3098a31146a05b46478953081e093c33a8c7f006232620b6c1ff07ee0af437a871b0bb6050c0b6816b05390af63a28763063a0c6c1ee82bd07bd0a760f181e5045616ba10fca350e51064e00c825f003200ec28d821f028e07fc14e8027099e1bd40c94125820a04920c9c375028634840c983ef07ee25cc64f429d828e087c00c829d04bd0af625c849508820ef41df429d92861bd40ff81430326324a13dc395004e0b2400086db030a1d5418a83d884bf2a742a08aa2844b002c549421f951a250c37a85ff170d051e10f81e1028d087e00c803b03f701bc28d41f3890e14b414782bd0939051e00c803b0a3601bc63741358b3e036e19d8001057e1d1c207872f069d034601485d681730064582403b8076097a04ec0290ca1019609a853a8077036c04e80250076167c000868b0ea202e40a3839501a21cfc339840f0a8a0fa41f78065067a16a20a3c0250d1633dc0b781470b0a1a442a08b9f00162d620a3c6950dea167c28685db028208042a0856c817300943458cf701b6027405c83950a8205bc14e82f102ba07dc1118739199902e6012868b19ee036c0a9809d028e00ec0b780b903e607ec454822318da1d2c00580250d1633dc0b7820598f625545e541fb8d2a1bd45c989c900f6150432d41f3804a19446418d4100160bc40fb873901f6088c13b80f317a502e6012835518ee00941aa816f0b3e0304093865119b219bc0058bef020e02c441084570171036e04e8025003208140f9868b080a07ec0b780da83e7006404e81f2840b) (q (ReplayFast.packedGroup 6 0x942dd8371061e1d441288d2f0dc21b3c4c5871b0dea002408e82010f8a05040a183db044605a40c681d902ce0dac0368048823b04ec5ec8cc3197604a408e821b198103be0778c0901de00b40f68009177d07b62928b5e81df00b4004824d00c300945e885bb020e0dc41b6836b08c60e440f6806101de01ac54f424d801236043a3834f07ee0932128c3970a1109360208b50846f2f4c4148bdc8437118c05641df80122f32016c21b001a10f200dc3410d5a1d1400d802d14a101de00f807703bd086e52485570436087600684b6843700345bf81ff001204ec5e68c8101620fdc28c84648427007c54f41878762061a0d9c07f0365083636f8c90840f138465542058d522a8a0eec3ef069d076e5288c82836b302c601875916bd064e2ea881c830f1ef46594171880214d2092c41b0f8204940c04165805630ba093c255024d05461fb8ab2827f0fec369869c825308cc2f34063803e018a093c9ef024a17b2090c02501c901c661c80710aba04ec2a28c30823b0a0c2a941058a6a293436e4103881e0fbc1dd40f9841a357a072c39719fd034e38f8489020501c661c8c3300e22f14185832e80e3151419d80e517f601c406940e598620cec07285090e9233ec2ae83e5063103961cb80d281c70cec03840d380062b7a031c07700c61a2a037c22f054e106403740cd872e25ba062c17309650286253878704cd01c61cb80250da9019e34382bf19f601c202cc46d0bc1010e38e87268057001c0154039827e30c2015c00b00b200ac01c831f00860baa02cc043014200ac2a18c148087010c01c8485018a1b72015c00b00ce00e41048059161a019c02c803904122f5c01580430b46032401c820900ce016400680250d2a1bfc62e8cbd115632aa033c0a10072010c015843300ce26cc008847501a6081202cc0a1097a00ac02185a30192016405087ce80b3003402c862b046e0c040b98cae80b3028416280388087010c02c803904122c3202cc5430086028458940438086028400581db0071010e01c8093008607740498043019a10cc2cd80e300720824050800d036a0874083806707d211d423e83ef01a614ec4ba80e501b20f4c02c84290c5e141c2554059916e233c02c87ea81c729d409082e10be903360498043019a304c050800d019a31ec012803904121a5437f8c61040e1a6467840cd8072082405080930086033460a8543181d033600680930086028401c8209004a1a5437f80cd18a2033c40940cd846600d40938c62808700e4015848502c6067c06286b907da0e8c2ca8129008609bc0a882bb0435031601c8163090a108c2168129096a061a055c01f15290286050803904120f5c15840a18ede00aa01cc03904b5017e5c08203192d00e60ea802b0072144403d403981c60a6c02f80390056038c05085a3052a10cc4d9801107de033425082230539028602f803901c63264219859b014233241f481711721028611782a080bf0754071801502ca038c02f81f3180e01ec01c823702a61764005838b03261182032c453174d017e0ea80e300561dbc01c8c9118de122c64b403981c60942015c0f9007200ac1048278805700e40158b1280730c7c07c803900be150c155405f807203e402f8019187d017e01c806501f202840068c2b0412150c614403980ca03e402f811d0072041400580ab018a076e10481c797ba150c5eb40c5841203140d2ccbd0a7a32da062c23704120c7c0938543018a0baa093cc150c5632fa055c0f90156017a08ec105001608242d1848502c6067c00685350dba108c2168129061a04dc0ed81c701d6170c30581f10516095a082c0390866019c4d9847501a614ec4ba8212815700e4104800d102d017e03280f900560034126811d020a0a9410481b5024e024c10482bd0866019c4d9847507de034c29d8975015606941a883d300bd0af665e8caf0c62304a08ec24d001a00ac07c8065023a12140338c60823b31845fe843300ce360423a874701a60472126c06501f200ac00682bd020b00ac08280f90412150c12642bd8126176410485a305820b142a1823719560af42b442c58412205a160c5d90126168c6588c630b560af60fb81f101f60b5c12b82ff052e0a96242838681f3038c61880e303aa003407c429581c6326207cc02f18a9019607180f900ca0824637425b81c62c12032c06501f2038c0b2c2090535019607c820901c630c404980f90412038c12d8153045e0a540b28065054310cc2cd83e907de0a7606a8c9082cb08bc104816f02ca2eb214ac20905b5096e07c80e3041209460068c5481f303e41288c76818b0094062425181f200ac0fd4213868603620fdc54318f903e607c802b063e07ec2b182aa806b0094141803483f7003407c802b03f62c3465f8c5d042612140cf8067001609445fc8675040214342ca8bf684a308bc0cf85cb040214342ca8cba8427084c126c00b17ad084e18f82eb040f0094141869283f700ac1d841c587fe186a07cc02b01c6200a015c0e302760034618802b18a903ce36e847b1365025645a80951125038e16881c501f2038c19f859f019207ea071c0f901c6054c03d800b040e07cc1c5846104ee150428a8cb701e62f52103c1c501f2002c3b7802701c615041038bf5199e33bc3ca82031771081e2a0800b0ede009c1038bdf17e601a41018b58840f) (ReplayFast.packedGroup 6 0x340308d75051e088c63f80270249018600485d9001a02ba02cc0930bb2003402c405380a60106016804100c20bf4072813f194e3294124865903ee06540b18c9f0272328a0cac3cf0b7904fe35e8ca481cb00b4020806105fa136404e800903622f443a8841d0f2101860208b0700c201040aa4061808200b4072880f013a024c0308c0881cb010403ec00d1901010603e818d008210640df804100fa00b407286170a7e196c286859707e1039630b8cc3011e32c2020c07d00820346104843c80fb010401686bd1a82002407280d1005a027456c8b111592185c5848829161e01f433e86e281a31af4004809d0c2603445df8bdb1b02105c3a8876509fa1dec11b8bd881a3027420c80d10c2e06fc1d540d19b0203443a887650cbe18d46578829198103961048b030412027435e8009015f322c6028bcd004a106c2748270808302bc020800907622f5c2928b88815f010401680af049219640fb800901ca06545648829060e2c3a072c009013a03941518bbe81cb027420c81ed1b02009437280e5027e20a465d40af8082112c01681b5016202740048bdb015e2efa0dac09d036a32f40688c0e836b106407280250395067600681de819b05f406b40af815e03320cbc0b3179d06565848ac908321b7a0c8cb87031f14fc5c7418d801205465ee853f17a904fe0728206824f06140728c9481a336041fd405d801a2c0a02ccc8d191631fc02c8bcc80a700340688c7e808301040068c8480830034272402d805a014c616403582a20cba016c05315be014c01a8195005900d6016805d025200b4029805d008200d45fd859b0a1a262c38d87a71b0204c40f282af0c8100d60208053001200d202ec05300ba00b40c88c3280bb00b40298041032e30cc330805d02ae0a0202ec18d187a063c093813f046609dc02e8124832f00b40298c33032e06720d3c1b70722073a0cec0530cc1065e30b8c34831b024c0c6418f84fe0fea020c053008205aa060c6650b3e03041f541318e8e1d440984041827600b4029818f0082065636b8c30808330cc414807100821c7c0ca8371187a105c35f8c3a80832fec0208660832b12246a484d1089a03820c7c053186a00b4029818f06721b6c618419184f630c20c7c02d00a6063c2f1871f07220dc43448c34831f014c0168bfb1b021d443308c330cbe30d20c6cc3f18662fec5e28283050d00d661f8c3d17f600d45e2416b837a30c2080c025181103be0f08c6e80db19f456c405380a62c0401686d700da014c05680ef18dd02b663e853f18e9014e056805305a102b6029806d005a086401f8b0480a702b401680530202009c2ca85a70d0e1a2c67d8cf903ce05aa080c0ad00a601b401681010b2a05d437341018202165464d8175833e1432080c13b12a62e0420781ff01460832029c02d0dae00b40808053191e037623880dc80a702b4029802c82d300245ed4163994a055c64e40538442014c26c415580122f42029c053016b055c0a0841702aa14fc19d80b5170d055620b833b016a2e3a029c0530a7e32a42de82350dee0552029c053046a1e1a0aac78700a614fc6548759170d014e65c8cb102ea0cf4295805282872aac29f8aa28283331429f8cb6820300b4056806d007e323c4148c9103762e02029c39b0f0a05d419e8053062502b6056810105a5030607084af0d4502b601686d700da02b4080802d0182050464d8b81040207142984141863e25cc0a083ef06f503d622385308183040464b40ad815a2c1c05684e3015a00b4080861f160902b6016810100da03040a980f5004e0e54267871b015a080468487c51a0611ac2a285470a820b0c0e1829f050a1cac383870d032a069c03140ad804e02b207acc97191e054c07a41418c26080406086f50e36050c0a08d090f8a070c161829f04b20a14300821e820301b4016810102530cec35c816307220dc4325410182520404016815301ea327c653813982721d0c3998d7b170504e62988b8281eb0cec10082e504ba0fd418380f51a6605d43a3874308221c743998d0904761f12094cca3005a0cec094849f069d04a63a0874319f2346c191841900122f6208ec01f0441040603680ef807e00b2042c16902cd01b60368c0300da2c04016806d01de02140808c70810b169c0128d810d0e1d4425d8c7b010a31d433c817505d103be03680ef0059040e1d08103142503be63c833b1b021d1c51e40d99a3e065a065cd810e8d020e04180cb03ad01b60368ad900da00b406c8b05033a1a1c67d833b0ed62c2a06cc06d005a03bc06c82191052153c58440d980da0362077c02d00da0364587820101de2c4c1ed871b0e8a14c455b40ef81de2a1c34f8b0a81df01f403d40d9960e0104271406d805a01b428d80d901de0406012811c81df00b4036851b1b021d1c077827b06761dac64f40ef8a36323c02080dd80122f3a06cc02d00da146c6c087470ea203642738531170103660aa8c96816300245eb40ad8272325a036c06d01de00b4056833b0b2a028c28684070dea06d2056c06d01de00b419d8c11040207340048bbf058e304c056847d020202ac1cf82b501b2116422e8b5f01ba02c44184101858e0804504831f0c0215243d58d031a5e1a1c2dd8c0d044e08b40c8818f0ab21ccc67d81010b620cdc301406d805a0094077806d023b165406d406d9b02)))) (q (q (ReplayFast.packedGroup 6 0xc60158031151a2a7c2948a9c806335240598113006201741fb879b0a3e3242018c02b1052162428f8b81001600c2089c02b0181021654d8b7f04fa31fc6a48c8b046204ec640808507ee0354641805110523222028c2030f461eac028871a80d301940348a9b15562a64239802b020f2a7c02d822480d301a40ea4031979e00c464c406980ca041c0158c6d02261a5437f8d6d191601a449e895a822700ac00f80211606301424280130ced041e1a9810703f60182083c1070002044c104880f00b6002c0e3411399021b1c5bf40f7956e000c07b4107803e041c2ad8543097a19dc4078833171d041e195810f020e207c10483a70945043e5bf82091711041e6408b03108619da028c01f00a204165bf8007156d03de5c1805b16a103760b9801a80a31d1406e831d07ee014206ec37d00163212037c00b190d019607b807b00dd008e011806500da2e04001895301ba2f3a07bc1d500de03dc54c8129095635b45548d0b046a1c6a07bc06f044204a407ac0210b7d0376117840f0325034e54f803f020902965be8a9903fa31ba037c0f700de2a7c19d80a5049e0084647803f18110296436837d193d01be07b806f16fa0fdc19d8383022501be19d80d307ee0e0c03782c9014a03745e740d3951a03d45af805d00b6034c5a840f58042186443640d381a6047c07a40f988c60dc41b440f781f203da082cc090c421d1c24c8c9e81ef0cec6388b83101608d407b871b00062f441178193045210743d18163194503e605680f907ee0a2419d832f014a03740cb40f9971e151c5c0805b01ee000c5a840f781ea0c5c5838213044103d6546811d156d0396654853f196101860308c6c81c7330c29f8cb481bb000c03240a7881e029a06dc11b04121692066c56f041203ba060c1a304a500d62888b0919522a8401a864481732b240128bbe8167001c03240b1904e2b22057c12b029902ae6578b110ce232f204fccc10f96048c58740898112025204bc3f50672069a04ac5990bd1024e19c86650126088c08b85f1081e17dc4af87ba8127057415686f9081e1c8c04b40859902016c5e6407d8cca1664048857b09a60ebc26a826c8087010c1fd40799932325c64783f506b101c66488c9904d62f3a036c331013e301a032c135028e2c12030cc6f041231da029c05300d901764ea806480af00ac0824053804a02aa020c005004d00ee310813080730a3c02b403780021d94308403587ea1b62019c33d086d00b66a48483074203042db80e0804f009c56f8033004e30cc016802702c900b60138661004e01c401a802d0076168c01c8037186204ec61e8bfb004a360434587510d9a010201bc03906a600da01cc5a303e605d401c40418d76179c1c8822303ea0664333858b052d00de01b851a8077009c0198c32806b00d4019802702ca30ca01ac02d004e01c435e80331866010401c4033804e00b40048033158a003401a8ae2806719842ab80b918620a0430b808f1869009e013803305a5009e0198219005a18940134033805a009c029824902120ae416f803b00ba0a2c019840f1366192413980cd021d00ce019802d004e00ec02982df03ee0104124810900ba0a2c0c286bd0492326c106817d192603e464b80f51701017601680270076014c020824902120b7c0fb86bd05720a5c28d81af004a163a029c02d00a6009c2d1817503e60752029c053001201740a8405380ba00cc01680270b461434029840f083a26cc36e8c13198a0fbc2318d810d6a1e7c13b80fb03ee17343028cc080a700b4013805d0b7e0094029405d805a009c019813b0a36009402cc5a301b500ee01d8059016200242a28bce80b300ec0048bd7007600b401380090c4a1f3a029c5a30f9a088c20a8109033207dc14b846b05b2021201dc033005a009c029803b00ba016428d405d8492042413b86b51b02118c3a381dd0a6900ee016802700a6024c02e813b090a00ea02ec2df049204ec16e827302120ae414b82f905b20f8c2dc818a80b307cc3774053834a00cc013841d00a60d4c1ca873f0e9a1b3c07b802b03721074049802d03e6090c04a851b07aa041c2f388ed11ce088c2ee841511d619fc414836680a700cc01380531006107401681f30a36009409340538066009c016813b00b2014c65c4059854a14fc20e8c15024232fa029c5431965010612481090d7a0ae416f85a302ea143414b8211035e13242f8826307c500ce0138033005610f2019c033005609f201dc6dd0a6a114403c82df04920b742e2840c806700ac09d8c7e804f009c5838041004e202c01d8033004e01040168c8f006e146c1bf8ca4806f0e546c08036807700ec019841d030a009c0208c8e8077009c0aa403380fa009e02e8053004e0b3402c80530066009c016803b0d7a2c4201dc0270082125a019c03b03020d7c019405d804e138a02cc02700b9014e01380411609009e0298059017215140168027001202cc00486bd17ad009e02980590172009c0b44059808200245e78041004e014c0578059005a09242ce81f504ee19640fb841910060184143820d0a360c1c0be828b01f2325a02cc02d00b20dfc64a80e30a3502be01380411931014e0138041005a014c057800d0d1902be35e862280c3326c02cc6bd1931009e0138417030a010406e80278082009c02c819c804f0024327802d0082) (q (ReplayFast.packedGroup 6 0xc42cc80c9035602da018c317194a08d411883a48053061c0078029087a0c5c26c402981c600441ff800f040610f401480ed028208c43d1871b0e261d14392831d0076153401b402987fe0cec07283b9036e1bfc3c3845e8023001c636800f000e31e463a83ff0a7e13bc63e839106d60dbc1b88463090629bc638400f8022325c5c083ff000e31bc02f803d0052323c00a800f0a2232443218c9904ca088c0f183c10e26103c39284490221003e003801118de017c5c08029191e325c1ff803d1a9201e464c800f096d00a6003801118de325c5c083ff007a00ac63f80150052144464880bd0c2a029c64c4029802201ec01e4011807200ac00880170a8212dc01981d4802f01ec0ea4011800e03ba007c8350535001e024876f0092168400b80070b1203240078b8d171605845c2400f80921684008803101920274014800f039a169441980c3089500c600780310e0100a60078028800f003c38080490022027400b800f0b4203242c48047006235240038035031213dc27f804d06e2020a026c1cd0c4e112a01ac0530f3600d2018c0110092003c2d080c9002e1624023804d0b12011c13a85a5012e00c2026ccab19761edc5eb809700dd011e64e8c9f194205cc1a0879d01d1003e0248011002e0824031800f008d012e1958c9d1706328c6048b07019615fa023c589009a011c025404d994a32740b08ca2801f012403180110412054c125848f001d00a600b809a802301240318011002e00a42c4804d1932325c0b08c90809b005c01cc5890592094a014c0390052325429e8c928053005c2c48029002e16240248d7504460b2406a8c9c8073005c2c480490f521684332804d007207c4111829d0b1200a61648c9d181200a4234404d841604b40f4809480972e2c5bf8b8d018a2e12022c55b0412043c0228c82809300440c3819103aa082421e81d50092005c2c483028093005c26c4047862e01aa022c3f701a900ee1a78c8480430fe42fd40178076005c010828f090e03aa01ec3b71935008600b82a503a9005e01d802b007a005c6028b5f004200446084021867614c43a08cf90f22103c509806d00cd005e0158021002e00446444021807a00ec19d8067027601b200bc02b00762a6c0108b7f1a5e1b1434a86ff00021d1c07883ff13f21e3404681f7002e0bca01ec011007600ac01e8a9b16fe32246028c8507fe18ba01ec05901ea050a01dc03d03e600f4008803b008a1b7429c80a901fe039a01dc03d002200ec0258045890a075201dc01102a600f4015800f047e00ec09580650092121423c807306e20e141118081008a03f4026807f0342057c37f8745143e076a01ec0110056014409d8153007a0154001804700d60cec033821900c300942df4047800600442888119041e01dc03f82f9048a0c4405f87030862109c1b3813703ae011c1e9851c80ab00ac028813b087a054c01e813b002201840a880e301ca01540a0405180a207543d4801100d201c403f84c100ba046c0b98d4d0392325a038c5a3048a0a340fa4069802201440ea85a3009611dc23f806909fe0e143d4807700560044023807500c601ac19d80710a8201741a280c717a901ae5bf8c891906155464540638a223502028c05102a6021c01587a9047e05140314051810e08fc015815300a2042407d8247010901460088061047e168c0a9806b00a21bba030c5a3019100f609d802b047e03b4030806b01f600f4042c20f00c7018c007406b852e083c159406185ea091c0308077025e109409b806b06d500ee2d18247007501fe2888119041605fa03bcd9902e1012e29a810d00ad0126025804901fa01fc06b40738b4607d40cc81d102d901a6015858c80cb000c00885a30a6a14e408683050962015c27a804a809b03fc024804d070a14d41e380df00e5018e09581b301ad0136085804d008a14cc024404d8b4603cc20083c5060a0132030c247085e04ba028c2470cda28da01dc28b03e900de1ff85b4806332d429e8cba8037006c066801b006e00c4288830916fa31b4077813b00470e0c638401b8062144428980230056162400d8aa30a7a2a94104825e803700ac18f80c101b605cc1a0846901d20354253807700361d0c117823104561e1c68d84030a420f7c1ee81c10abe110c25c842103521c443b64023806e00c428885130a16008c54d8a8d154e2a841ff816102e608140498aa8804700c401b85110696144c01d833b00660df443680510276008a028c33b05de16244b883890512034a019c5110a1604f432e8b8719520ffc019817309de129c65b80930ace32ca01dcc85190632240b98341091609f403b8c8b18fe13942478b02806f00dc0ea8209030d00de0188511006e050c285843d03aa067c2df803b01c900de28981d50b1210f414484d880630194034803116fa2a64636802b18e20fdc028835300c200dc639817306821e6c06e80a0806f08240158c71000e20a45808c79003e033c03185d1006e0e4407c405180560294638403180d20194042802b0062041c6a4802b00a2027c058801f01ee08241fb881f08ca0e9c34d8b09092202aa058c6950dfe18f45c284911719027e0158ca50166327411881f880a3352401580071052027c2c480b300b6183c00f80b1020a2c44118805081670cac6528123160d027e6a482090c26001c2868829013d) (ReplayFast.packedGroup 5 0x1401f802981720362010c0150032106462b8005003f2c1c01f8028802f0cf400a876f002e00643dd8cf9003e008462b8c7117a2328c0028503160e32940ac8d490cca2a7c11c84890053040411040218f761d3468d876f00421dec5ec40218c2e005200fc015098e185c04d4017802a04ec00b8015013a0064014876f003e00142c4802b004202e42348bd28057005427c804a8043005400c80170052350418386170c89007e5e48c57060e317a00bc015013a006400b8c5b18b22f245fe853d067a3174018801f18ae195c2b886850a01007e016848300ad005e09e8040802b005c00a800505a5005e0178032802b087418f804f004e007c0158037002a075454e80170b320324010803900fa06b401e8009007500f60138179011100ee2cc80c9004200e4332803b05fe090409681170be20a440a484550ca603842438438807719942cc80950256052c0cd88f88073144c10a8217015d00862cc82f9035e2534045809104d1005e015804f004e007c01b8a9d193203bc00a81d500121dbc5e78c97046600e408d8511002e094c19480210722273a010c18303ee008402e4039867a140a01bc01503aa168435e823d00121ea412180c9193205dc06b800d035a12dc0b38c910446017405d8bce8057013c013802b0dae12da00fc04f004e007c2a082930056170425b402b8a82075401580c10ede149c65a401f843a007c000833b006e301c0ea86130ea21d943a38509064e126418c831b081e29b4535843f12a60a641298d6700b900de00f8d810e8e003425b85bb09320a4a017c1d5000e00ba00cc007003100be017816a803720e400d403598c614fc62d403385523152018c669075100a60208c248037001c617802f1919003e20b8d2709f9002e1fa8260800f003c014800b000e08244148186800f002c00780290a26001c00d8031004600cc021883903dd00ce41484d88047055c4148140803720a4056400b8016006c06d8c828037003c014800b000e31cc00d8caf0a26010c3528c9c801700a400380230056082400580cc8047003c3b780310046006c00780290a26061c0a084d90462211c02240318d4a003a011c029000e2df40568c6d0672153c0114029801e1dbc0ea401b94e2003a008c20307fe0c74537874708c61b2438e8132801f003c00d801100560824005c00b0136016c263401b800e0334008c011001e2dfc00d8b830b120a2200dcb870276063a008c00f0022006c27583170135006e007813b005100460078029027616240088ca306063222008c00f000e004400d80290276156c101803106561b9438e89470f46056c6454031801e04ec2c480070036))) (q (q (ReplayFast.packedGroup 4 0x160078015014604a409d8001006a038c2df8007004a0d1c15b4001801e00540028027019200042cf8013002e0862000c015001a00142ad802b0002007c1954001801a0054015802100121b940088000801300ac0108015000a00fc19d8307001200a2015c02109b2004c004830702a100860078015001a008400984d9016a038a010c005004e032410488290b32328c6448b0f1982105c01f833b057e0094608400d801e00540c38021027600540c3800d09d6026c020817b019214442d085990ade069400483fb029e131c38e81f70f71008600a802b030d003e007802109d600340108015001e004c015c01903a5008600a800f002600641048c53000a009c3b78c89002208246448c830ab60d0406c813b06550046104801918a60014581855b004a301409d871f013a32041b88c6d0022043a009c01501a2061a007c00f01ca004c01a8007056e16cc1c8833d030e005411a81148027004c26c80050432005400bc12900c20882009c0150c2e0632007c0150032005c007800918b1003e00b8009002a006462d853d18ba008462b803f17fa00ac009848f08c6003c630402b8a020882010c13b0029005e00a813b002a006400b804118b22f2430b8c56802f1dbc00b8bd3193a0c1c6564017802e0cf400a876f003200845e48bd917a2) (ReplayFast.packedGroup 2 0xc0a840058002003c0028011011e002401a80e3000e0adc0b781eb0321002619d8001001e005408180088023000400a80ad00323142002c013000a0042009c001002a086400c8af080230cec000800f002a002426c8035000e0adc0b785830046173c071400986760064414803f18be2ff462b850101b1)) (q (ReplayFast.packedGroup 1 0xe000800f001a005419d8005198e0dc411a83190dfe1d0467c86ab064e000c00c88290276317c0058c568007000401a8007056e05bc0ae801d0132) (ReplayFast.packedGroup 0 0xa800d04120004001801b18a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23597 : (runProg 6 (evenMask 217) (s23597,get4 s23597 0) p23597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h34 h50 h51 h53 h57 h67 h74 h85 h98 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have good : Claims4 f s23597 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z4816,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1316,Z6294,Z1316,Z1316⟩,⟨Z2159,Z7421,Z2159,Z2159⟩,Z3075⟩,⟨⟨Z383,Z5137,Z383,Z383⟩,⟨Z1482,Z6696,Z1482,Z1482⟩,⟨Z2335,(R (R Z7653 u21 21) u85 85),Z2335,Z2335⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z720 u74 74),Z5362,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1649 96),(R (R Z7107 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2482 112),Z3506⟩,⟨⟨(R Z1036 u68 68),Z5816,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1954,(R (R (R Z7230 u21 21) u74 74) u85 85),Z1954,Z1954⟩,Z2864,Z3764⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4921,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1359 u74 74),Z6446,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2214,Z7472,Z2214,Z2214⟩,Z3121⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5178,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),(R (R Z6976 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R (R Z7669 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3335⟩,⟨⟨Z771,Z5547,Z771,Z771⟩,⟨Z1770,(R Z7140 u118 118),Z1770,Z1770⟩,(R (R Z2652 u50 50) u51 51),Z3566⟩,⟨⟨Z1148,Z6044,Z1148,Z1148⟩,⟨Z2009,(R Z7262 u74 74),Z2009,Z2009⟩,(R u113 Z2937 113),Z3852⟩⟩,⟨⟨⟨Z289,Z5053,Z289,Z289⟩,⟨Z1395,(R (R Z6472 u21 21) u85 85),Z1395,Z1395⟩,⟨(R u48 Z2247 48),Z7513,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3176⟩,⟨⟨Z618,Z5241,Z618,Z618⟩,⟨(R u96 Z1561 96),(R Z7051 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R (R Z7685 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3399⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5658,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u34 (R u4 Z1834 4) 34),(R Z7163 u118 118),(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,(R u53 (R u49 Z2687 49) 53),Z3633⟩,⟨⟨(R u32 Z1210 32),Z6158,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z7300,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2986,Z3879⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5072,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1426 32),Z6580,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),(R (R Z7576 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3235⟩,⟨⟨Z654,Z5272,Z654,Z654⟩,⟨(R u96 Z1604 96),Z7084,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2457 48),Z7806,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3446⟩,⟨⟨Z967,Z5731,Z967,Z967⟩,⟨(R u53 Z1887 53),(R Z7195 u74 74),(R u53 Z1887 53),(R u53 Z1887 53)⟩,Z2795,Z3703⟩,⟨⟨Z1255,(R Z6218 u74 74),Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7364,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3025 u51 51) u57 57),Z4758⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4848,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1333,(R (R Z6303 u21 21) u85 85),Z1333,Z1333⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z7427 u21 21) u85 85),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3086⟩,⟨⟨Z472,Z5142,Z472,Z472⟩,⟨Z1499,Z6892,Z1499,Z1499⟩,⟨Z2341,(R (R Z7657 u21 21) u85 85),Z2341,Z2341⟩,Z3318⟩,⟨⟨Z736,Z5389,Z736,Z736⟩,⟨(R u96 Z1653 96),(R (R Z7112 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2487 112),Z3534⟩,⟨⟨(R Z1040 u68 68),Z5859,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R (R Z7234 u21 21) u74 74) u85 85),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z2873,Z3800⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4929,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1368,(R (R Z6457 u21 21) u85 85),Z1368,Z1368⟩,⟨Z2223,Z7497,Z2223,Z2223⟩,Z3147⟩,⟨⟨(R u67 Z556 67),Z5186,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1532 32),(R (R Z6980 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7673 u21 21) u85 85) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3351⟩,⟨⟨Z775,Z5591,Z775,Z775⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7145,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2670,Z3591⟩,⟨⟨(R Z1172 u21 21),(R Z6102 u74 74),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2017,(R Z7268 u74 74),Z2017,Z2017⟩,Z2958,Z3859⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5060,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1401,(R (R Z6480 u21 21) u85 85),Z1401,Z1401⟩,⟨(R u48 Z2255 48),Z7549,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3182⟩,⟨⟨Z626,Z5257,Z626,Z626⟩,⟨(R u32 Z1576 32),(R (R Z7056 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),Z7706,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3420⟩,⟨⟨Z927,Z5679,Z927,Z927⟩,⟨(R (R Z1866 u68 68) u98 98),Z7169,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R u53 Z2736 53),Z3642⟩,⟨⟨(R u32 Z1218 32),(R Z6176 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R (R Z7320 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2990,Z3883⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5092,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1444 96),Z6606,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2310,Z7609,Z2310,Z2310⟩,Z3251⟩,⟨⟨(R Z668 u69 69),Z5287,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),(R Z7090 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2467 48),(R Z7834 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3456⟩,⟨⟨Z989,Z5744,Z989,Z989⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7207 u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2807,Z3716⟩,⟨⟨Z1281,(R (R Z6246 u21 21) u85 85),Z1281,Z1281⟩,⟨(R (R Z2133 u73 73) u97 97),Z7377,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3035,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z4862,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1340,(R (R Z6354 u21 21) u85 85),Z1340,Z1340⟩,⟨Z2191,(R (R Z7431 u21 21) u85 85),Z2191,Z2191⟩,Z3104⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5146,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1513 u85 85),(R (R Z6912 u74 74) u118 118),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2345,(R (R Z7661 u21 21) u85 85),Z2345,Z2345⟩,Z3323⟩,⟨⟨Z740,Z5464,Z740,Z740⟩,⟨(R u96 Z1657 96),(R (R Z7116 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2552 113),Z3543⟩,⟨⟨Z1113,Z5871,Z1113,Z1113⟩,⟨Z1977,(R Z7240 u74 74),Z1977,Z1977⟩,(R u113 Z2921 113),Z3829⟩⟩,⟨⟨⟨Z261,Z4981,Z261,Z261⟩,⟨Z1375,(R (R Z6461 u21 21) u85 85),Z1375,Z1375⟩,⟨Z2228,(R (R Z7504 u21 21) u85 85),Z2228,Z2228⟩,(R Z3156 u117 117)⟩,⟨⟨(R u4 Z567 4),Z5211,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u96 Z1546 96),Z7009,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R (R Z7677 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5618,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u67 Z1809 67),Z7150,(R u67 Z1809 67),(R u67 Z1809 67)⟩,Z2674,Z3614⟩,⟨⟨(R Z1195 u85 85),(R (R Z6122 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2026,(R (R Z7278 u74 74) u118 118),Z2026,Z2026⟩,(R (R Z2968 u50 50) u57 57),Z3863⟩⟩,⟨⟨⟨Z303,Z5064,Z303,Z303⟩,⟨Z1407,(R (R Z6488 u21 21) u85 85),Z1407,Z1407⟩,⟨(R u112 Z2269 112),(R (R Z7567 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3208 u118 118)⟩,⟨⟨Z633,Z5261,Z633,Z633⟩,⟨(R u32 Z1580 32),Z7065,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),Z7769,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3428⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5704,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R (R Z7176 u21 21) u74 74) u85 85),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R u53 Z2744 53),Z3651⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2994,Z4734⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5104,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1451 96),(R Z6656 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,(R (R Z7636 u21 21) u85 85),Z2314,Z2314⟩,Z3261⟩,⟨⟨Z676,Z5298,Z676,Z676⟩,⟨(R u32 Z1631 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2474 112),Z7851,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3489⟩,⟨⟨Z993,Z5754,Z993,Z993⟩,⟨Z1924,(R Z7212 u74 74),Z1924,Z1924⟩,Z2833,Z3739⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z6272,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u34 Z2138 34),Z7386,(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R Z3047 u115 115),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z4900,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨Z1355,Z6408,Z1355,Z1355⟩,⟨Z2204,Z7441,Z2204,Z2204⟩,Z3109⟩,⟨⟨Z522,Z5160,Z522,Z522⟩,⟨(R Z1517 u85 85),(R (R Z6971 u21 21) u85 85),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2352 48),(R (R Z7665 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3327⟩,⟨⟨Z747,Z5537,Z747,Z747⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z7125,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,Z2645,Z3559⟩,⟨⟨Z1133,Z5951,Z1133,Z1133⟩,⟨Z1998,(R Z7257 u74 74),Z1998,Z1998⟩,(R u113 Z2930 113),Z3842⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5007,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1383,(R (R Z6465 u21 21) u85 85),Z1383,Z1383⟩,⟨Z2237,(R (R Z7508 u21 21) u85 85),Z2237,Z2237⟩,Z3165⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5225,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1556 96),(R Z7042 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3393⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5637,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u34 Z1821 34),Z7155,(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R Z2679 u115 115),Z3618⟩,⟨⟨(R Z1200 u85 85),Z6146,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2032 48),(R (R Z7285 u74 74) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2979,Z3874⟩⟩,⟨⟨⟨Z310,Z5068,Z310,Z310⟩,⟨(R u32 Z1418 32),Z6528,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2279 112),(R (R Z7572 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3228⟩,⟨⟨(R Z643 u9 9),Z5265,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1600 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),Z7783,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3437⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5720,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1875,(R (R Z7183 u74 74) u118 118),Z1875,Z1875⟩,Z2754,Z3680⟩,⟨⟨(R u96 Z1242 96),(R Z6198 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R (R Z7340 u21 21) u85 85),Z2084,Z2084⟩,Z2999,Z4751⟩⟩,⟨⟨⟨(R u4 Z366 4),Z5120,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1472,(R Z6674 u118 118),Z1472,Z1472⟩,⟨Z2328,(R (R Z7640 u21 21) u85 85),Z2328,Z2328⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z695,Z5306,Z695,Z695⟩,⟨(R u96 Z1645 96),(R Z7102 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2478 112),Z3498⟩,⟨⟨Z1017,Z5785,Z1017,Z1017⟩,⟨(R u34 Z1936 34),(R Z7221 u74 74),(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R Z2838 u115 115),Z3760⟩,⟨⟨Z1309,Z6280,Z1309,Z1309⟩,⟨Z2146,Z7393,Z2146,Z2146⟩,Z3054,Z4794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4817,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1317,Z6298,Z1317,Z1317⟩,⟨(R Z2183 u98 98),(R (R Z7423 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3077⟩,⟨⟨(R Z404 u68 68),Z5138,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1485,Z6698,Z1485,Z1485⟩,⟨Z2338,(R (R Z7654 u21 21) u85 85),Z2338,Z2338⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z723 u74 74),Z5368,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2483 112),Z3527⟩,⟨⟨Z1037,Z5834,Z1037,Z1037⟩,⟨Z1959,(R (R (R Z7231 u21 21) u74 74) u85 85),Z1959,Z1959⟩,Z2865,Z3793⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4923,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1360,(R (R Z6450 u21 21) u85 85),Z1360,Z1360⟩,⟨Z2217,Z7477,Z2217,Z2217⟩,(R u53 Z3125 53)⟩,⟨⟨(R u67 Z543 67),Z5183,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1523 32),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R (R Z7670 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3337⟩,⟨⟨Z772,Z5558,Z772,Z772⟩,⟨(R (R Z1787 u3 3) u33 33),Z7142,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2666,Z3572⟩,⟨⟨Z1165,(R (R Z6054 u21 21) u85 85),Z1165,Z1165⟩,⟨Z2014,(R Z7265 u74 74),Z2014,Z2014⟩,(R u113 Z2939 113),Z3854⟩⟩,⟨⟨⟨Z293,Z5057,Z293,Z293⟩,⟨Z1397,(R (R (R Z6474 u21 21) u85 85) u118 118),Z1397,Z1397⟩,⟨(R u48 Z2248 48),Z7540,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3177⟩,⟨⟨Z620,Z5242,Z620,Z620⟩,⟨(R u32 Z1573 32),(R Z7052 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),(R (R Z7686 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3412⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5659,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1850,(R Z7164 u118 118),Z1850,Z1850⟩,(R u53 (R u49 Z2692 49) 53),Z3637⟩,⟨⟨(R u32 Z1212 32),Z6162,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z7305,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2987,Z3880⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5077,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1430 32),(R Z6582 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R (R Z7577 u21 21) u85 85),Z2295,Z2295⟩,Z3236⟩,⟨⟨Z660,Z5280,Z660,Z660⟩,⟨(R u96 Z1605 96),Z7086,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2458 48),(R Z7808 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3451⟩,⟨⟨(R u67 Z968 67),Z5733,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u53 Z1891 53),(R Z7199 u74 74),(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2796,Z3704⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6222 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2110,(R Z7365 u118 118),Z2110,Z2110⟩,Z3028,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4854,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1335,(R (R Z6304 u21 21) u85 85),Z1335,Z1335⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z7428 u21 21) u85 85),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3093⟩,⟨⟨Z475,Z5143,Z475,Z475⟩,⟨Z1504,Z6893,Z1504,Z1504⟩,⟨Z2342,(R (R Z7658 u21 21) u85 85),Z2342,Z2342⟩,Z3319⟩,⟨⟨Z737,Z5414,Z737,Z737⟩,⟨(R u96 Z1654 96),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2508 113),Z3536⟩,⟨⟨(R Z1041 u68 68),Z5860,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1974 u118 118),(R (R (R Z7235 u21 21) u74 74) u85 85),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2876,Z3823⟩⟩,⟨⟨⟨Z247,Z4930,Z247,Z247⟩,⟨Z1371,(R (R Z6458 u21 21) u85 85),Z1371,Z1371⟩,⟨Z2225,Z7500,Z2225,Z2225⟩,(R Z3152 u117 117)⟩,⟨⟨Z557,Z5189,Z557,Z557⟩,⟨(R u32 Z1533 32),(R (R Z6981 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R (R Z7674 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3352⟩,⟨⟨Z777,Z5597,Z777,Z777⟩,⟨Z1796,(R Z7147 u118 118),Z1796,Z1796⟩,Z2671,Z3594⟩,⟨⟨Z1173,Z6108,Z1173,Z1173⟩,⟨Z2019,(R Z7269 u74 74),Z2019,Z2019⟩,Z2959,Z3860⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5061,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1402,(R (R Z6482 u21 21) u85 85),Z1402,Z1402⟩,⟨(R u48 Z2259 48),(R Z7557 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3184⟩,⟨⟨Z627,Z5258,Z627,Z627⟩,⟨(R u32 Z1577 32),Z7060,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),(R Z7707 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3422⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5686,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1867 u68 68) u98 98),Z7170,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,(R u53 Z2738 53),Z3644⟩,⟨⟨(R u32 Z1221 32),(R Z6178 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R (R Z7332 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2991,Z3884⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5097,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1445 96),(R Z6609 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2311,Z7615,Z2311,Z2311⟩,Z3252⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5289,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1627 32),Z7091,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2471 48),(R Z7844 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3460⟩,⟨⟨Z990,Z5745,Z990,Z990⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7208 u74 74),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2821,Z3719⟩,⟨⟨Z1284,(R (R Z6248 u21 21) u85 85),Z1284,Z1284⟩,⟨(R (R Z2134 u73 73) u97 97),Z7380,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3037,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z4868,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1342,(R Z6384 u118 118),Z1342,Z1342⟩,⟨Z2200,(R (R Z7432 u21 21) u85 85),Z2200,Z2200⟩,Z3105⟩,⟨⟨Z512,Z5147,Z512,Z512⟩,⟨(R Z1514 u85 85),(R (R Z6920 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2349 48),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3324⟩,⟨⟨Z741,Z5480,Z741,Z741⟩,⟨(R u96 Z1658 96),(R (R Z7117 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2557 113),Z3553⟩,⟨⟨Z1114,(R Z5887 u74 74),Z1114,Z1114⟩,⟨Z1989,(R Z7242 u74 74),Z1989,Z1989⟩,(R u113 Z2924 113),Z3830⟩⟩,⟨⟨⟨Z262,Z4984,Z262,Z262⟩,⟨Z1376,(R (R Z6462 u21 21) u85 85),Z1376,Z1376⟩,⟨Z2229,(R (R Z7505 u21 21) u85 85),Z2229,Z2229⟩,(R Z3157 u117 117)⟩,⟨⟨Z568,Z5213,Z568,Z568⟩,⟨(R u96 Z1547 96),(R Z7039 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3375⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5624,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),Z7151,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2675 u115 115),Z3615⟩,⟨⟨(R Z1196 u85 85),(R (R Z6124 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2027,(R Z7279 u74 74),Z2027,Z2027⟩,(R (R Z2970 u50 50) u57 57),Z3864⟩⟩,⟨⟨⟨Z304,Z5065,Z304,Z304⟩,⟨Z1408,(R (R Z6490 u21 21) u85 85),Z1408,Z1408⟩,⟨(R u112 Z2273 112),(R (R Z7569 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3210 u118 118)⟩,⟨⟨Z634,Z5262,Z634,Z634⟩,⟨(R u32 Z1581 32),Z7066,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z7771 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3430⟩,⟨⟨Z936,Z5706,Z936,Z936⟩,⟨Z1871,(R Z7180 u74 74),Z1871,Z1871⟩,Z2748,Z3663⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R (R Z7337 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2995,Z4735⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5107,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1452 96),Z6660,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2319,(R (R Z7637 u21 21) u85 85),Z2319,Z2319⟩,Z3262⟩,⟨⟨Z678,Z5303,Z678,Z678⟩,⟨(R u32 Z1642 32),Z7098,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2475 112),Z3493⟩,⟨⟨(R u4 Z999 4),Z5760,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u34 Z1930 34),(R Z7213 u74 74),(R u34 Z1930 34),(R u34 Z1930 34)⟩,(R (R Z2834 u115 115) u117 117),Z3756⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6274 u118 118),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u34 Z2141 34),(R Z7389 u118 118),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R Z3049 u115 115),Z4784⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z4904,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R Z1356 u74 74),(R Z6432 u118 118),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2205,Z7455,Z2205,Z2205⟩,(R u53 Z3114 53)⟩,⟨⟨Z531,Z5164,Z531,Z531⟩,⟨(R Z1518 u85 85),(R (R Z6973 u21 21) u85 85),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2359 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3328⟩,⟨⟨Z748,Z5538,Z748,Z748⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z7126,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,Z2646,Z3560⟩,⟨⟨Z1138,Z6030,Z1138,Z1138⟩,⟨Z2002,(R Z7258 u74 74),Z2002,Z2002⟩,(R u113 Z2933 113),Z3847⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5015,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1385,(R (R Z6466 u21 21) u85 85),Z1385,Z1385⟩,⟨Z2238,(R (R Z7509 u21 21) u85 85),Z2238,Z2238⟩,Z3166⟩,⟨⟨(R Z614 u74 74),Z5230,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1557 96),(R Z7044 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R (R Z7682 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5641,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u34 (R u4 Z1822 4) 34),Z7156,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,Z2680,Z3619⟩,⟨⟨(R u32 Z1203 32),(R Z6150 u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),(R Z7290 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2983,Z3875⟩⟩,⟨⟨⟨Z314,Z5069,Z314,Z314⟩,⟨(R u32 Z1419 32),Z6570,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3232⟩,⟨⟨(R Z644 u9 9),Z5266,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1601 96),Z7080,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z7798 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3439⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5724,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u53 Z1879 53),(R Z7185 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2787,Z3697⟩,⟨⟨(R u96 Z1245 96),(R Z6210 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7341 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3005,Z4752⟩⟩,⟨⟨⟨(R u4 Z372 4),Z5122,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1476,(R Z6680 u118 118),Z1476,Z1476⟩,⟨Z2329,(R (R Z7641 u21 21) u85 85),Z2329,Z2329⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z697,Z5309,Z697,Z697⟩,⟨(R u96 Z1646 96),Z7104,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2479 112),Z3500⟩,⟨⟨Z1019,Z5810,Z1019,Z1019⟩,⟨(R u34 Z1937 34),(R Z7226 u74 74),(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R (R Z2839 u115 115) u117 117),Z3761⟩,⟨⟨Z1312,Z6282,Z1312,Z1312⟩,⟨(R u34 Z2150 34),(R (R Z7399 u21 21) u85 85),(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3055,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4821,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1327,(R (R Z6301 u21 21) u85 85),Z1327,Z1327⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z7425 u21 21) u85 85),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3078⟩,⟨⟨(R Z405 u68 68),Z5140,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R Z1490 u21 21),Z6710,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2339,(R (R (R Z7655 u21 21) u85 85) u118 118),Z2339,Z2339⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z724,Z5375,Z724,Z724⟩,⟨(R u96 Z1651 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2484 112),Z3528⟩,⟨⟨(R Z1038 u68 68),Z5841,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,Z2866,Z3794⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4924,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1362,(R (R Z6451 u21 21) u85 85),Z1362,Z1362⟩,⟨Z2218,(R (R Z7489 u21 21) u85 85),Z2218,Z2218⟩,Z3134⟩,⟨⟨Z548,Z5184,Z548,Z548⟩,⟨(R u32 Z1530 32),(R (R Z6978 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),(R (R Z7671 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3339⟩,⟨⟨Z773,Z5561,Z773,Z773⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7143,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2668,Z3579⟩,⟨⟨Z1167,Z6066,Z1167,Z1167⟩,⟨Z2015,(R Z7266 u74 74),Z2015,Z2015⟩,Z2942,Z3855⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5058,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1398,(R (R (R Z6476 u21 21) u85 85) u118 118),Z1398,Z1398⟩,⟨(R u48 Z2249 48),Z7543,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3180⟩,⟨⟨Z621,Z5247,Z621,Z621⟩,⟨(R u32 Z1574 32),Z7054,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),(R (R Z7687 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3417⟩,⟨⟨Z920,Z5660,Z920,Z920⟩,⟨Z1852,(R Z7165 u118 118),Z1852,Z1852⟩,(R u53 (R u49 Z2693 49) 53),Z3639⟩,⟨⟨(R u32 Z1215 32),Z6163,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R (R Z7308 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2988,Z3881⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5083,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1432 32),Z6586,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2305,(R Z7600 u118 118),Z2305,Z2305⟩,Z3248⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5284,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z7087,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R Z7811 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3452⟩,⟨⟨(R u67 Z979 67),Z5738,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R Z1893 u33 33),(R Z7202 u74 74),(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2797,Z3706⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6238,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2121,Z7374,Z2121,Z2121⟩,Z3031,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4859,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1337,Z6314,Z1337,Z1337⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R (R Z7429 u21 21) u85 85) u118 118),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3101⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5144,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1505,(R (R (R Z6905 u21 21) u74 74) u85 85),Z1505,Z1505⟩,⟨Z2343,(R (R Z7659 u21 21) u85 85),Z2343,Z2343⟩,Z3320⟩,⟨⟨Z738,Z5453,Z738,Z738⟩,⟨(R u96 Z1655 96),(R (R Z7114 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z3540⟩,⟨⟨Z1095,Z5865,Z1095,Z1095⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,(R Z2890 u118 118),Z3827⟩⟩,⟨⟨⟨Z251,Z4932,Z251,Z251⟩,⟨Z1372,(R (R Z6459 u21 21) u85 85),Z1372,Z1372⟩,⟨Z2226,(R (R Z7501 u21 21) u85 85),Z2226,Z2226⟩,(R Z3153 u117 117)⟩,⟨⟨(R u67 Z558 67),Z5197,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1534 32),Z7001,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R (R Z7675 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3357⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5603,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u67 Z1798 67),Z7148,(R u67 Z1798 67),(R u67 Z1798 67)⟩,Z2672,Z3595⟩,⟨⟨Z1181,Z6110,Z1181,Z1181⟩,⟨Z2020,(R Z7270 u74 74),Z2020,Z2020⟩,Z2962,Z3861⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5062,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1404,(R (R Z6484 u21 21) u85 85),Z1404,Z1404⟩,⟨(R u48 Z2260 48),(R Z7560 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3205 u118 118)⟩,⟨⟨Z628,Z5259,Z628,Z628⟩,⟨(R u32 Z1578 32),Z7061,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R Z7718 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3424⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5692,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1868 u68 68) u98 98),Z7172,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,(R u53 Z2742 53),Z3647⟩,⟨⟨(R u96 Z1229 96),(R Z6182 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2992,Z3885⟩⟩,⟨⟨⟨Z336,Z5100,Z336,Z336⟩,⟨(R u96 Z1446 96),(R Z6611 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,(R (R Z7634 u21 21) u85 85),Z2312,Z2312⟩,Z3255⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5291,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),Z7092,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2472 112),(R Z7845 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3465⟩,⟨⟨Z991,Z5746,Z991,Z991⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7209 u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2822,Z3724⟩,⟨⟨Z1287,Z6252,Z1287,Z1287⟩,⟨(R (R Z2135 u73 73) u97 97),Z7381,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3044,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z4875,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1348,(R (R Z6402 u21 21) u85 85),Z1348,Z1348⟩,⟨Z2202,(R (R Z7433 u21 21) u85 85),Z2202,Z2202⟩,(R u53 Z3107 53)⟩,⟨⟨Z518,Z5148,Z518,Z518⟩,⟨Z1515,(R (R Z6934 u21 21) u85 85),Z1515,Z1515⟩,⟨(R u48 Z2350 48),(R (R Z7663 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3325⟩,⟨⟨Z742,Z5521,Z742,Z742⟩,⟨(R u34 Z1723 34),Z7120,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R (R Z2574 u98 98) u118 118),Z3555⟩,⟨⟨(R Z1119 u21 21),(R (R Z5907 u21 21) u85 85),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1990,(R Z7244 u74 74),Z1990,Z1990⟩,(R u113 Z2927 113),Z3831⟩⟩,⟨⟨⟨Z263,Z4985,Z263,Z263⟩,⟨Z1377,(R (R Z6463 u21 21) u85 85),Z1377,Z1377⟩,⟨Z2231,(R (R Z7506 u21 21) u85 85),Z2231,Z2231⟩,Z3158⟩,⟨⟨(R u4 Z579 4),Z5217,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u96 Z1548 96),(R Z7040 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7679 u21 21) u85 85) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3380⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5635,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,Z7152,Z1818,Z1818⟩,(R Z2676 u115 115),Z3616⟩,⟨⟨(R Z1197 u85 85),Z6134,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2028,(R Z7281 u74 74),Z2028,Z2028⟩,(R (R Z2971 u50 50) u57 57),Z3866⟩⟩,⟨⟨⟨Z308,Z5066,Z308,Z308⟩,⟨Z1409,(R (R Z6492 u21 21) u85 85),Z1409,Z1409⟩,⟨(R u112 Z2274 112),(R (R Z7570 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩,⟨⟨Z638,Z5263,Z638,Z638⟩,⟨(R u32 Z1582 32),Z7067,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),Z7773,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3433⟩,⟨⟨Z941,Z5707,Z941,Z941⟩,⟨Z1873,(R Z7181 u74 74),Z1873,Z1873⟩,Z2749,Z3670⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2996,Z4737⟩⟩,⟨⟨⟨Z353,Z5110,Z353,Z353⟩,⟨(R u96 Z1457 96),Z6664,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,(R (R (R Z7638 u21 21) u85 85) u118 118),Z2326,Z2326⟩,Z3264⟩,⟨⟨Z680,Z5304,Z680,Z680⟩,⟨(R u96 Z1643 96),Z7099,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2476 112),Z3495⟩,⟨⟨(R u4 Z1005 4),Z5764,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u34 Z1931 34),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R (R Z2835 u115 115) u117 117),Z3758⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6276 u118 118),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u34 Z2144 34),(R Z7390 u118 118),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R Z3051 u115 115),Z4785⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z4910,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R Z1357 u74 74),Z6436,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2209,(R Z7463 u118 118),Z2209,Z2209⟩,Z3115⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5167,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),(R (R Z6974 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),(R (R Z7667 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3331⟩,⟨⟨Z749,Z5541,Z749,Z749⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z7137,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,Z2648,Z3561⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z6036 u74 74),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2004,(R Z7259 u74 74),Z2004,Z2004⟩,(R u113 Z2934 113),Z3848⟩⟩,⟨⟨⟨Z287,Z5028,Z287,Z287⟩,⟨Z1388,(R (R Z6468 u21 21) u85 85),Z1388,Z1388⟩,⟨Z2240,(R (R Z7510 u21 21) u85 85),Z2240,Z2240⟩,Z3167⟩,⟨⟨(R Z616 u68 68),Z5236,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1558 96),(R Z7046 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R (R Z7683 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3395⟩,⟨⟨Z883,Z5649,Z883,Z883⟩,⟨(R u4 Z1828 4),(R Z7158 u118 118),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 (R u49 Z2682 49) 53),Z3620⟩,⟨⟨(R u32 Z1206 32),(R Z6152 u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),(R Z7291 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2984,Z3877⟩⟩,⟨⟨⟨Z315,Z5070,Z315,Z315⟩,⟨(R u32 Z1420 32),Z6574,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R (R Z7574 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3233⟩,⟨⟨Z647,Z5267,Z647,Z647⟩,⟨(R u96 Z1602 96),Z7082,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),Z7804,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3443⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5727,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u53 Z1881 53),(R Z7188 u74 74),(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u53 Z2789 53),Z3699⟩,⟨⟨(R u96 Z1247 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7342 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3006,Z4754⟩⟩,⟨⟨⟨Z377,Z5127,Z377,Z377⟩,⟨Z1478,(R Z6682 u118 118),Z1478,Z1478⟩,⟨Z2332,(R (R Z7642 u21 21) u85 85),Z2332,Z2332⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z705,Z5330,Z705,Z705⟩,⟨(R u96 Z1647 96),Z7105,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2480 112),Z3503⟩,⟨⟨Z1022,Z5813,Z1022,Z1022⟩,⟨(R u34 Z1943 34),(R (R (R Z7227 u21 21) u74 74) u85 85),(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2840,Z3762⟩,⟨⟨Z1313,Z6288,Z1313,Z1313⟩,⟨(R u34 Z2151 34),(R (R Z7411 u21 21) u85 85),(R u34 Z2151 34),(R u34 Z2151 34)⟩,Z3056,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4831,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1329,(R (R Z6302 u21 21) u85 85),Z1329,Z1329⟩,⟨(R Z2185 u74 74),(R (R Z7426 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3080⟩,⟨⟨Z471,Z5141,Z471,Z471⟩,⟨Z1498,(R (R Z6889 u21 21) u85 85),Z1498,Z1498⟩,⟨Z2340,(R (R Z7656 u21 21) u85 85),Z2340,Z2340⟩,Z3317⟩,⟨⟨Z735,Z5376,Z735,Z735⟩,⟨(R u96 Z1652 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2485 112),Z3531⟩,⟨⟨(R Z1039 u68 68),Z5849,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1972 u98 98),(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2872,Z3799⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4926,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1363,(R (R Z6452 u21 21) u85 85),Z1363,Z1363⟩,⟨Z2219,Z7493,Z2219,Z2219⟩,Z3143⟩,⟨⟨(R u67 Z555 67),Z5185,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1531 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R (R Z7672 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3341⟩,⟨⟨Z774,Z5583,Z774,Z774⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7144,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2669,Z3589⟩,⟨⟨(R Z1170 u21 21),(R Z6084 u118 118),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2016,(R (R Z7267 u74 74) u118 118),Z2016,Z2016⟩,Z2946,Z3858⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5059,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1399,(R (R Z6478 u21 21) u85 85),Z1399,Z1399⟩,⟨(R u48 Z2254 48),Z7546,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3181⟩,⟨⟨Z622,Z5253,Z622,Z622⟩,⟨(R u32 Z1575 32),Z7055,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),Z7699,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3418⟩,⟨⟨Z922,Z5671,Z922,Z922⟩,⟨(R Z1865 u98 98),(R Z7166 u118 118),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u53 (R u49 Z2698 49) 53),Z3641⟩,⟨⟨(R u32 Z1216 32),Z6166,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z7311,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2989,Z3882⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5091,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1440 96),Z6588,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2308,Z7602,Z2308,Z2308⟩,Z3250⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5286,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z7088,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),Z7820,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3454⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5743,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1899,(R (R (R Z7203 u21 21) u74 74) u85 85),Z1899,Z1899⟩,(R u53 Z2803 53),Z3708⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6244,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7375,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3032,Z4768⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z4860,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1338,Z6348,Z1338,Z1338⟩,⟨Z2189,(R (R Z7430 u21 21) u85 85),Z2189,Z2189⟩,Z3103⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5145,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1511,(R Z6909 u74 74),Z1511,Z1511⟩,⟨Z2344,(R (R Z7660 u21 21) u85 85),Z2344,Z2344⟩,Z3321⟩,⟨⟨Z739,Z5459,Z739,Z739⟩,⟨(R u96 Z1656 96),(R (R Z7115 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2550 113),Z3542⟩,⟨⟨Z1108,Z5870,Z1108,Z1108⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R (R Z7237 u21 21) u74 74) u85 85),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R Z2892 u118 118),Z3828⟩⟩,⟨⟨⟨Z257,Z4971,Z257,Z257⟩,⟨Z1374,(R (R Z6460 u21 21) u85 85),Z1374,Z1374⟩,⟨Z2227,(R (R Z7503 u21 21) u85 85),Z2227,Z2227⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z561 u73 73),Z5203,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1535 32),Z7002,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R (R Z7676 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3359⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5610,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u67 Z1800 67),Z7149,(R u67 Z1800 67),(R u67 Z1800 67)⟩,Z2673,Z3613⟩,⟨⟨Z1192,Z6118,Z1192,Z1192⟩,⟨Z2025,(R Z7276 u74 74),Z2025,Z2025⟩,Z2965,Z3862⟩⟩,⟨⟨⟨Z300,Z5063,Z300,Z300⟩,⟨Z1406,(R (R Z6486 u21 21) u85 85),Z1406,Z1406⟩,⟨(R u48 Z2261 48),Z7563,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3206 u118 118)⟩,⟨⟨Z632,Z5260,Z632,Z632⟩,⟨(R u32 Z1579 32),(R Z7063 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R Z7725 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3427⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5697,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1869 u68 68),(R Z7174 u74 74),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u53 Z2743 53),Z3649⟩,⟨⟨(R u96 Z1232 96),(R Z6184 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2993,Z3886⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5103,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1450 96),(R Z6612 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,(R (R Z7635 u21 21) u85 85),Z2313,Z2313⟩,Z3260⟩,⟨⟨Z671,Z5293,Z671,Z671⟩,⟨(R u32 Z1629 32),Z7094,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2473 112),(R Z7846 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3488⟩,⟨⟨(R u4 Z992 4),Z5749,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7210 u74 74) u118 118),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2823,Z3735⟩,⟨⟨(R Z1302 u81 81),Z6270,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2136,Z7384,Z2136,Z2136⟩,(R Z3046 u115 115),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z4878,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1351,(R (R Z6404 u21 21) u85 85),Z1351,Z1351⟩,⟨Z2203,(R Z7439 u118 118),Z2203,Z2203⟩,Z3108⟩,⟨⟨Z519,Z5152,Z519,Z519⟩,⟨(R Z1516 u85 85),(R (R Z6947 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2351 48),(R (R Z7664 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3326⟩,⟨⟨Z746,Z5534,Z746,Z746⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R Z7123 u118 118),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,Z2628,Z3557⟩,⟨⟨Z1121,(R Z5934 u118 118),Z1121,Z1121⟩,⟨Z1996,(R Z7246 u74 74),Z1996,Z1996⟩,(R u113 Z2928 113),Z3832⟩⟩,⟨⟨⟨Z267,Z5001,Z267,Z267⟩,⟨Z1380,(R (R Z6464 u21 21) u85 85),Z1380,Z1380⟩,⟨Z2236,(R (R (R Z7507 u21 21) u85 85) u118 118),Z2236,Z2236⟩,Z3163⟩,⟨⟨Z588,Z5224,Z588,Z588⟩,⟨(R u96 Z1549 96),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3384⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5636,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1820 34),(R Z7153 u118 118),(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R Z2678 u115 115),Z3617⟩,⟨⟨(R Z1198 u85 85),Z6142,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2029,(R (R Z7284 u74 74) u118 118),Z2029,Z2029⟩,Z2978,Z3868⟩⟩,⟨⟨⟨Z309,Z5067,Z309,Z309⟩,⟨Z1411,(R Z6516 u118 118),Z1411,Z1411⟩,⟨(R u112 Z2275 112),(R (R Z7571 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3226⟩,⟨⟨(R Z640 u9 9),Z5264,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1599 96),Z7068,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),(R Z7777 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3434⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5712,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u53 Z1874 53),(R Z7182 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2750,Z3679⟩,⟨⟨(R u96 Z1241 96),(R Z6190 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R (R Z7339 u21 21) u85 85),Z2083,Z2083⟩,Z2998,Z4743⟩⟩,⟨⟨⟨(R u4 Z354 4),Z5116,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1466,Z6670,Z1466,Z1466⟩,⟨Z2327,(R (R Z7639 u21 21) u85 85),Z2327,Z2327⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z694,Z5305,Z694,Z694⟩,⟨(R u96 Z1644 96),Z7100,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2477 112),Z3496⟩,⟨⟨Z1016,Z5767,Z1016,Z1016⟩,⟨Z1934,(R Z7220 u74 74),Z1934,Z1934⟩,(R (R Z2836 u115 115) u117 117),Z3759⟩,⟨⟨Z1307,Z6278,Z1307,Z1307⟩,⟨(R u34 Z2145 34),Z7392,(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3052,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4916,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1358 u74 74),Z6444,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2212,Z7468,Z2212,Z2212⟩,(R u53 Z3119 53)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5173,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3333⟩,⟨⟨Z761,Z5543,Z761,Z761⟩,⟨Z1765,Z7138,Z1765,Z1765⟩,(R (R Z2651 u50 50) u51 51),Z3564⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6040,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2006,(R (R Z7260 u74 74) u118 118),Z2006,Z2006⟩,(R u113 Z2936 113),Z3849⟩⟩,⟨⟨⟨Z288,Z5029,Z288,Z288⟩,⟨Z1390,(R (R Z6470 u21 21) u85 85),Z1390,Z1390⟩,⟨(R u48 Z2243 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3175⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5240,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1559 96),(R Z7050 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R Z7684 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3397⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5657,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u34 Z1830 34),Z7161,(R u34 Z1830 34),(R u34 Z1830 34)⟩,(R u53 (R u49 Z2686 49) 53),Z3632⟩,⟨⟨(R u32 Z1209 32),Z6154,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2985,Z3878⟩⟩,⟨⟨⟨Z320,Z5071,Z320,Z320⟩,⟨(R u32 Z1425 32),Z6578,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),(R (R Z7575 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3234⟩,⟨⟨Z648,Z5269,Z648,Z648⟩,⟨(R u96 Z1603 96),(R (R Z7083 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2456 48),Z7805,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3445⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5728,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u53 Z1885 53),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2791 53),Z3701⟩,⟨⟨Z1254,(R (R Z6216 u74 74) u118 118),Z1254,Z1254⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7348 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3023 u51 51) u57 57),Z4757⟩⟩,⟨⟨⟨Z382,Z5133,Z382,Z382⟩,⟨Z1479,(R Z6686 u118 118),Z1479,Z1479⟩,⟨Z2333,(R (R Z7652 u21 21) u85 85),Z2333,Z2333⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z706,Z5345,Z706,Z706⟩,⟨(R u96 Z1648 96),Z7106,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2481 112),Z3505⟩,⟨⟨Z1028,Z5815,Z1028,Z1028⟩,⟨Z1948,(R (R (R Z7229 u21 21) u74 74) u85 85),Z1948,Z1948⟩,Z2841,Z3763⟩,⟨⟨Z1315,Z6290,Z1315,Z1315⟩,⟨(R u34 Z2156 34),Z7416,(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z3067,Z4805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23597 ok23597)
