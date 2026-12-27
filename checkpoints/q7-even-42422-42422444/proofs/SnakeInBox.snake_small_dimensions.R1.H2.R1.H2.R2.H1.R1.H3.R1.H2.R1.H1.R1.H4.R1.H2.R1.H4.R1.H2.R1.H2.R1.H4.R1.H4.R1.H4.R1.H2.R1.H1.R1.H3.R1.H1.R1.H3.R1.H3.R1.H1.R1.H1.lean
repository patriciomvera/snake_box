import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37970 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3277083) (lf 1125990074983677972) (lf 2113540)) (node (lf 161631296618535) (lf 6641539521041959993372) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729796874309) (lf 7896134305132256542774) (lf 57729796874309) (lf 57729796874309)) (node (lf 14966972575) (lf 1071947981584711718) (lf 14966972575) (lf 14966972575))) (node (node (lf 95118293049483) (lf 3424585) (lf 9076680874462378754074) (lf 95118293049483)) (node (lf 26941189349391) (lf 7895963155152276619294) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 88519813898248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 1157552660871446598) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1269907) (lf 3506553) (lf 13153894442) (lf 1269907)) (node (lf 8120639543) (lf 7600842277067709333544) (lf 8120639543) (lf 8120639543)) (node (lf 14698602709) (lf 1107974028415385612) (lf 14698602709) (lf 14698602709)) (node (lf 140204444672183) (lf 91268592222216) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8043618171440365453450) (lf 7527172381168909221904) (lf 8781695123058330501190) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 8043699245025388494892) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 1062938032812687382) (lf 1794139) (lf 1794139)) (node (lf 69827243728991) (lf 9396191244) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 15972810772) (lf 9463472261)) (node (lf 57727112224777) (lf 8043537106642709839900) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 9298086856935755857978) (lf 128107668906181) (lf 128107668906181)) (node (lf 1827025) (lf 141300800765994) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980775231620) (lf 3473749) (lf 127554355527716) (lf 7527046286980775231620)) (node (lf 1071961176731410574) (lf 9150368773764572102686) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104501263) (lf 725162012505718792) (lf 52232104501263) (lf 52232104501263)) (node (lf 1648386740299874350) (lf 141300801110090) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252047977422454807) (lf 3506559) (lf 1126008766681628714) (lf 1252047977422454807)) (node (lf 16711622809) (lf 7600959370658021179432) (lf 16711622809) (lf 16711622809)) (node (lf 14564368581) (lf 882794047180668942) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955257345633878072) (lf 8560181037701221892104) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 846764701413228684) (lf 7895909108658213191704) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564857) (lf 9150404811357684154414) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 882790198017556506) (lf 16846151899) (lf 16846151899)) (node (lf 1056893) (lf 1107963581577723918) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9740205152083657170948) (lf 3326251) (lf 747680009300525078) (lf 9740205152083657170948)) (node (lf 8560118005452542083208) (lf 8855220867485170778140) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 113813212455051) (lf 9298077857433082495048) (lf 113813212455051) (lf 113813212455051)) (node (lf 1908903) (lf 13557309514) (lf 1908903) (lf 1908903))) (node (node (lf 113810124955787) (lf 3514795) (lf 1044925281288912932) (lf 113810124955787)) (node (lf 16174686383) (lf 7600896314765679738910) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717199) (lf 1062938031873163272) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279994892218925104) (lf 1126029660020228204) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 48929945346069) (lf 7822122127965194256400) (lf 111063962566726) (lf 48929945346069)) (node (lf 4094124077) (lf 6862972516317008347180) (lf 4094124077) (lf 4094124077)) (node (lf 119311441649815) (lf 1125988427059118094) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255135803) (lf 7231799293808627335180) (lf 8255135803) (lf 8255135803))) (node (node (lf 86441664369572614550765582) (lf 6641602569237720039448) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 7822347324439237607470) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 1157562553523453978) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 7453232281387094294542) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 3440961) (lf 738675009069023258) (lf 13624270987)) (node (lf 59926403964941) (lf 8043681221830785957916) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 9372081008709192351820) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145129) (lf 17248993398) (lf 16175145129) (lf 16175145129))) (node (node (lf 82208726765350394861289480) (lf 3408241) (lf 108862791794726) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 9150512888952648220702) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 1157515273583230988) (lf 7583965261) (lf 7583965261)) (node (lf 8389566517) (lf 76974940848136) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270046982769180699) (lf 7379472327789397770256) (lf 135255500439656) (lf 1270046982769180699)) (node (lf 12684992669) (lf 9150395803058917769260) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 141300800765972) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 8707610877302113878028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319065) (lf 9371765728147973521432) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 9372080992216517935150) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604059) (lf 1107975679092113444) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 8781532962685419290638) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 9799024772) (lf 3473693) (lf 1071947978161569812) (lf 9799024772)) (node (lf 11745435815) (lf 7526983236581629083676) (lf 11745435815) (lf 11745435815)) (node (lf 99135164195684672269221896) (lf 9150666024534118629430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 778329) (lf 1157560355305472038) (lf 778329) (lf 778329))) (node (node (lf 112709673787525) (lf 3162443) (lf 7453232293481722200100) (lf 112709673787525)) (node (lf 61026049810471) (lf 6862963501421172195358) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 91270270689318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554573168844) (lf 108862456627270) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 46732801155093) (lf 3375485) (lf 15838576682) (lf 46732801155093)) (node (lf 3825541145) (lf 7822230227550390878248) (lf 3825541145) (lf 3825541145)) (node (lf 14631485652) (lf 141296773791758) (lf 14631485652) (lf 14631485652)) (node (lf 17114783927) (lf 909801896485928968) (lf 17114783927) (lf 17114783927))) (node (node (lf 33537051025429) (lf 7600977371862391160848) (lf 9076870052035007725642) (lf 33537051025429)) (node (lf 17114325151) (lf 9371873825534146887724) (lf 17114325151) (lf 17114325151)) (node (lf 52232909840411) (lf 1107974029086474262) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186634747966) (lf 8707754992490189996044) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 909834881834975252) (lf 13221601413)) (node (lf 101716168335525) (lf 7527046286976412385308) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 8855419042361449857082) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1810641) (lf 141303082745898) (lf 1810641) (lf 1810641))) (node (node (lf 43432789811215) (lf 3539287) (lf 135250937036836) (lf 43432789811215)) (node (lf 3288719401) (lf 7600869293167915466782) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 1157516372826439688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735727) (lf 1071984265468428392) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985504407) (lf 6346364587667236257808) (lf 127551134302250) (lf 100615985504407)) (node (lf 67624059232283) (lf 9298059825442386935848) (lf 67624059232283) (lf 67624059232283)) (node (lf 48934106488855) (lf 909815644944941070) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315055288) (lf 78074720927756) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990895282853224588) (lf 6641539518842936737816) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548473) (lf 8043618181331607306286) (lf 1548473) (lf 1548473)) (node (lf 14698504347) (lf 909811795781828634) (lf 14698504347) (lf 14698504347)) (node (lf 2105597) (lf 8781343811501069385742) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110511187435657) (lf 3359023) (lf 107762206408726) (lf 110511187435657)) (node (lf 1342104577880981547) (lf 6863008536317934354460) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 981897982156300426) (lf 9150566955237920948296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023623) (lf 15839010924) (lf 2023623) (lf 2023623))) (node (node (lf 927828394321764490) (lf 3309929) (lf 1107975676206415908) (lf 927828394321764490)) (node (lf 11879653521) (lf 8855274911780210950174) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 141296371925000) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107210014928) (lf 1108016361022341230) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84628054252200188107210760) (lf 6346391609265000529936) (lf 13288505414) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 8855220876281263800364) (lf 4094074909) (lf 4094074909)) (node (lf 16577650887) (lf 88521021014036) (lf 16577650887) (lf 16577650887)) (node (lf 139654890217690) (lf 7231817308207136849932) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 7010483411371519295630) (lf 8043555118842196099096) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463588810756) (lf 9150512897748741242926) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832853197) (lf 11007172644) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 909805195020812302) (lf 3178761) (lf 3178761)))) (node (node (node (lf 15944059559941) (lf 3547567) (lf 84670180311066) (lf 15944059559941)) (node (lf 90673421238059478307602444) (lf 8043708243428550230044) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 9298140911126400680014) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789159081) (lf 1157533969039278148) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907429036952849055752) (lf 3506545) (lf 130853024677926) (lf 82209907429036952849055752)) (node (lf 11437512784544570728470) (lf 8043744273325080887326) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 7583965201) (lf 141296639754252) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 630578722407284744) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87421711769747) (lf 8043555114444149587984) (lf 135255768875116) (lf 87421711769747)) (node (lf 4228341807) (lf 7527109346167288709164) (lf 4228341807) (lf 4228341807)) (node (lf 103972048106303450790821912) (lf 17247928340) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 114852675792886373586534460) (lf 9395585036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315075283132653572) (lf 7822320290746845429784) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 118211393167559) (lf 9150539922645040398388) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054815) (lf 11141390374) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 10066509844) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 2483101701) (lf 3408159) (lf 127550328487956) (lf 2483101701)) (node (lf 1384489) (lf 8043492070646436053020) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 8043681238323460374586) (lf 119310502125765) (lf 119310502125765)) (node (lf 761937) (lf 1318954) (lf 761937) (lf 761937))) (node (node (lf 95118293049477) (lf 3342667) (lf 909817289648717860) (lf 95118293049477)) (node (lf 61026049777679) (lf 9371720695450234617886) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139599) (lf 10805583988) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135039063399170220) (lf 1126008769299300422) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10182981046451145187332) (lf 3473789) (lf 16778215466) (lf 10182981046451145187332)) (node (lf 12416639145) (lf 8855256902879259574312) (lf 12416639145) (lf 12416639145)) (node (lf 1744981) (lf 738678859104550926) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 127552476479496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51131384569877) (lf 9150512881256066826256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1056831) (lf 9372026947921477763116) (lf 1056831) (lf 1056831)) (node (lf 12765696389844770185242) (lf 747686059164614682) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 140204578889967) (lf 1044912087149379596) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13745036271621) (lf 3457321) (lf 6125012669280108625942) (lf 13745036271621)) (node (lf 101716168335497) (lf 9297933718055750565916) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 9150666026733141884986) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2105561) (lf 17247928362) (lf 2105561) (lf 2105561))) (node (node (lf 1216014783430656015) (lf 3490139) (lf 8560172045895129923620) (lf 1216014783430656015)) (node (lf 3288702993) (lf 7379517371482252951582) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 17248092168) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 1108013062487457896) (lf 16040714415) (lf 16040714415))) (node (node (lf 819742003801809042) (lf 7600743184681767469072) (lf 108864805060676) (lf 819742003801809042)) (node (lf 11585104751533025091610) (lf 9150566937645734903848) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65426780905495) (lf 1062938032275816462) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523849851) (lf 747674506507747340) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915351) (lf 7895918115857467949080) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515697) (lf 9371783754641110941742) (lf 1515697) (lf 1515697)) (node (lf 1810525) (lf 1157554856941944858) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 7453223274187839537166) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900803498022609028) (lf 3359035) (lf 130851950936086) (lf 900803498022609028)) (node (lf 1417261) (lf 7600896313666168111132) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9372062992111659581512) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 15972966510) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3309933) (lf 882796790993469478) (lf 1187857)) (node (lf 31339638464533) (lf 7600959365160463040542) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 1157503178955145228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818463007429755056) (lf 135250735710324) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972865490711134344) (lf 7526983229984559317008) (lf 129755928952906) (lf 972865490711134344)) (node (lf 8389107741) (lf 6862999537914772619308) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061472918) (lf 91270269943828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138555311210682) (lf 7231862344203410636812) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 8191210140627843072142) (lf 7379508360984463310872) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 9150548926545760272430) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353237) (lf 891802896977936420) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 108861181181966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 42333143932933) (lf 3293509) (lf 108861986488346) (lf 42333143932933)) (node (lf 130303739076749) (lf 9150566931048665137180) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 9372081009808703979598) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930637) (lf 1157552660737228868) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059465) (lf 3539315) (lf 7453367402570055188518) (lf 114908697059465)) (node (lf 1107989974287311014) (lf 9150566932148176764958) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027448465) (lf 909815644810723340) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511255) (lf 9126969352) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407060603019) (lf 6715398548333900709904) (lf 137454926381166) (lf 120407060603019)) (node (lf 4228309023) (lf 9297996777246626889772) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 738678859641421846) (lf 14564384921) (lf 14564384921)) (node (lf 139104127525053) (lf 1107962482066276364) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 95119098552453) (lf 9371846792941266337816) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661570236615) (lf 7896044233139708969014) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967070935) (lf 1157532867514368038) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 882790193923571732) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 4630618117) (lf 3522847) (lf 13288128532) (lf 4630618117)) (node (lf 57727112241189) (lf 9371657643955939688476) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 8855355991966666555450) (lf 119310502125705) (lf 119310502125705)) (node (lf 1056849) (lf 141300398063658) (lf 1056849) (lf 1056849))) (node (node (lf 6346382602072256233604) (lf 3359055) (lf 1125990074983727140) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 7600842271570151194654) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330891) (lf 1157503178686709768) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129856700463) (lf 1157554860163170378) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 3383707) (lf 1126007667169984554) (lf 30238650343447)) (node (lf 12416622745) (lf 8855274917277769089064) (lf 12416622745) (lf 12416622745)) (node (lf 64327672045589) (lf 88520215838734) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 135249057988616) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280076) (lf 6346382606463792283672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056825) (lf 6863008546213539004462) (lf 1056825) (lf 1056825)) (node (lf 14832853147) (lf 10805788698) (lf 14832853147) (lf 14832853147)) (node (lf 9445881521099197104318) (lf 693632409685622798) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 7453223278585886048278) (lf 40134926082057)) (node (lf 128104447385737) (lf 7379481341585722294300) (lf 128104447385737) (lf 128104447385737)) (node (lf 181424653697099) (lf 9372080998813587701818) (lf 181424653697099) (lf 181424653697099)) (node (lf 9445732885817342951584) (lf 141304022384682) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96217938927759) (lf 3408225) (lf 891802893958037540) (lf 96217938927759)) (node (lf 7583703057) (lf 9150404802561591132190) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717255) (lf 1157533965012746248) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 1071986464491683948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851410) (lf 6420169578360718196752) (lf 130855037943876) (lf 963870386419851410)) (node (lf 137451705696443) (lf 9298275998224501112872) (lf 137451705696443) (lf 137451705696443)) (node (lf 103367511432038939215052822) (lf 88520216444942) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727731871803) (lf 909804095509004300) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696838159) (lf 6641584554839210524696) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105521) (lf 9371846805035894243374) (lf 2105521) (lf 2105521)) (node (lf 6241869853) (lf 141297579884570) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 9224110705267177717774) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597722763) (lf 3522875) (lf 8781532967083465801750) (lf 9597722763)) (node (lf 24741897609229) (lf 8855274910680699322396) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 9298086866831360507980) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500509225) (lf 2105460) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854089) (lf 3285391) (lf 1071947978161602598) (lf 26939175854089)) (node (lf 12617973941) (lf 8043699237328807100446) (lf 12617973941) (lf 12617973941)) (node (lf 5436465225) (lf 725162012774154252) (lf 5436465225) (lf 5436465225)) (node (lf 203417839386740) (lf 1157562559697469558) (lf 203417839386740) (lf 203417839386740))) (node (node (lf 32437673631771) (lf 7379454313390888255504) (lf 137452510462026) (lf 32437673631771)) (node (lf 16980091067) (lf 7822230229749414133804) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 2105364) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 9224110704167666089996) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270361) (lf 7600878297068635340824) (lf 270361) (lf 270361)) (node (lf 116561655931012) (lf 9371927869829187059758) (lf 116561655931012) (lf 116561655931012)) (node (lf 16980353181) (lf 1157552658589745188) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 130851414065166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9887797121270329483268) (lf 3227975) (lf 130852219371546) (lf 9887797121270329483268)) (node (lf 1062952877965025420) (lf 6420223629252828135454) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629957) (lf 9298276037806919712880) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441600868428) (lf 1126007669787672644) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7674638256168252850312) (lf 3408249) (lf 8781541983078813581350) (lf 7674638256168252850312)) (node (lf 1107989974220062870) (lf 6641602578033813061672) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16174948553) (lf 1071945231396356108) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 90169080578056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6862900449933387776138) (lf 7600842263873569800208) (lf 909834884653596740) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 8043681230626878980140) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 882794047717539862) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513899808129212) (lf 111060070252556) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 98967590576260) (lf 9372080980121890029592) (lf 98967590576260) (lf 98967590576260)) (node (lf 57729259987013) (lf 7896107283534492270646) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038159) (lf 1157536166049300518) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 11006148628) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1138821) (lf 3375389) (lf 91262283989012) (lf 1138821)) (node (lf 161631833489447) (lf 6715326497336932417564) (lf 161631833489447) (lf 161631833489447)) (node (lf 57730333745221) (lf 8855401025763917086774) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114587295) (lf 1157555957258895398) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 3457353) (lf 7453376403172240179226) (lf 112710479093899)) (node (lf 26941189316623) (lf 8043537107742221467678) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 88520082333708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 1062958374515998790) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15944596496389) (lf 3539321) (lf 13288128554) (lf 15944596496389)) (node (lf 3825639465) (lf 8855220874082240544808) (lf 3825639465) (lf 3825639465)) (node (lf 14430150803) (lf 1125988426924900364) (lf 14430150803) (lf 14430150803)) (node (lf 16712130743) (lf 7231871349203642138632) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539877081226) (lf 7600959357463881646096) (lf 1044946172009840714) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 8855355984270085161004) (lf 17114325175) (lf 17114325175)) (node (lf 51133398212635) (lf 1071945232067444758) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243663455) (lf 135249326424076) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 950292) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 6420241642551826022428) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 9371873833230728282170) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105567) (lf 127554154201130) (lf 2105567) (lf 2105567))) (node (node (lf 7527046286980976582788) (lf 3539285) (lf 129753378816036) (lf 7527046286980976582788)) (node (lf 8781505959783715618958) (lf 6715425577628246376478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 725164211529007112) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114734831) (lf 1107996569813041226) (lf 17114734831) (lf 17114734831))) (node (node (lf 1252047979033067543) (lf 3539327) (lf 1044946171204288554) (lf 1252047979033067543)) (node (lf 9150418326558640242840) (lf 8043681228427855724584) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832804037) (lf 1157532865903755278) (lf 14832804037) (lf 14832804037)) (node (lf 136905775456473) (lf 909801899304763400) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990879889489084556) (lf 8043483061248158040088) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564849) (lf 9371765740242601426990) (lf 1564849) (lf 1564849)) (node (lf 14967070875) (lf 891801247240732698) (lf 14967070875) (lf 14967070875)) (node (lf 1056889) (lf 82472901722126) (lf 1056889) (lf 1056889)))) (node (node (node (lf 84122371432581) (lf 3391789) (lf 10066673686) (lf 84122371432581)) (node (lf 8560118009301034123400) (lf 9371729701549977747484) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410282221707) (lf 8855365006862502707272) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023663) (lf 17248632906) (lf 2023663) (lf 2023663))) (node (node (lf 113811198697611) (lf 3539297) (lf 9076843009546522525732) (lf 113811198697611)) (node (lf 11879686313) (lf 7822257243650597011486) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 1071945231127920648) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107241) (lf 1157562559026380908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48932092846101) (lf 7895909104260166680592) (lf 127556637229126) (lf 48932092846101)) (node (lf 4094124061) (lf 7527055302971760164908) (lf 4094124061) (lf 4094124061)) (node (lf 14967038151) (lf 1157562552718147598) (lf 14967038151) (lf 14967038151)) (node (lf 140204713140443) (lf 7305586270103599759372) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 87421577519247) (lf 7527046284777389129752) (lf 87421577519247) (lf 87421577519247)) (node (lf 42336097181701) (lf 7896134300734210031662) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241755165) (lf 747687708901818404) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 9529802766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624369291) (lf 3473729) (lf 9224110711864247484442) (lf 13624369291)) (node (lf 26941055082509) (lf 7600977378459460927516) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 9150548944137946316878) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638012073) (lf 16778535034) (lf 15638012073) (lf 15638012073))) (node (node (lf 82209907356971112272592904) (lf 3441009) (lf 111061815083046) (lf 82209907356971112272592904)) (node (lf 31339772698647) (lf 9298086841542593069086) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448785) (lf 747686058225090572) (lf 5436448785) (lf 5436448785)) (node (lf 7852433461) (lf 7231754255613330292744) (lf 7852433461) (lf 7852433461))) (node (node (lf 1270064574955225115) (lf 7527046280379342618640) (lf 137454523727976) (lf 1270064574955225115)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 127554154201108) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 8781397853597086302220) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319057) (lf 7379535382582227583000) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 7896026217641687826484) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376087583) (lf 91270269976614) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 8781541969884674048014) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1089541) (lf 3490077) (lf 1107976775717404692) (lf 1089541)) (node (lf 12282306727) (lf 7600770212876601507868) (lf 12282306727) (lf 12282306727)) (node (lf 99135754527527676485877768) (lf 9372062982216054931510) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 778321) (lf 1125991177113255974) (lf 778321) (lf 778321))) (node (node (lf 95118293082253) (lf 3195211) (lf 9076545771971115532324) (lf 95118293082253)) (node (lf 34637770743823) (lf 7527046288075924013086) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898083468) (lf 10805583914) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 138554573168812) (lf 141300532674630) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 29139004465157) (lf 3391869) (lf 15972810794) (lf 29139004465157)) (node (lf 8120639529) (lf 6863008542915004121128) (lf 8120639529) (lf 8120639529)) (node (lf 14363033746) (lf 725162012908371982) (lf 14363033746) (lf 14363033746)) (node (lf 140204310192311) (lf 107761266884616) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237069845) (lf 7896125277042280857616) (lf 9076861061328427384936) (lf 51129237069845)) (node (lf 516157) (lf 8855419034664868462636) (lf 516157) (lf 516157)) (node (lf 67626341195803) (lf 1157560354231730198) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 8781541968785162420236) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 1107993268392067092) (lf 13221798021)) (node (lf 92919941079177) (lf 7600833263271384809500) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 9150566947541339553850) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105565) (lf 130852689133610) (lf 2105565) (lf 2105565))) (node (node (lf 43433863553039) (lf 3211609) (lf 137449960325156) (lf 43433863553039)) (node (lf 3288719377) (lf 7896017198347805163550) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 88519813185544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 1157555961688080488) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118208171548823) (lf 6420151563962208682000) (lf 1126029657402867754) (lf 118208171548823)) (node (lf 34638576050203) (lf 9371846801737359360040) (lf 34638576050203) (lf 34638576050203)) (node (lf 65426915254295) (lf 1157536164438687758) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445854497302006923448) (lf 675616911396077580) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1302559) (lf 6862900447727854010392) (lf 1302559) (lf 1302559)) (node (lf 1548465) (lf 8855274920576303972398) (lf 1548465) (lf 1548465)) (node (lf 16846119067) (lf 1157536165243994138) (lf 16846119067) (lf 16846119067)) (node (lf 2105593) (lf 693632415725469710) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261177481) (lf 3457327) (lf 108861718052886) (lf 110512261177481)) (node (lf 163830319906859) (lf 8043600157037493141532) (lf 163830319906859) (lf 163830319906859)) (node (lf 113263389532298) (lf 9298239987019668127816) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023591) (lf 17248911468) (lf 2023591) (lf 2023591))) (node (node (lf 927837190414786698) (lf 3342697) (lf 1125990074984333348) (lf 927837190414786698)) (node (lf 16174686377) (lf 9150422816960100646942) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 1107974028146950152) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014896) (lf 1157560360137310318) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84628054252200188107194376) (lf 6420178585559972954128) (lf 135253218738246) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 9297942734051098345516) (lf 8389107765) (lf 8389107765)) (node (lf 14430036119) (lf 84671052595220) (lf 14430036119) (lf 14430036119)) (node (lf 139654890217658) (lf 7305604284502109274124) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 8191075032088930599054) (lf 7600842268271616311320) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463857246212) (lf 9298086850338686091310) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16980353243) (lf 11006910500) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 78073110544398) (lf 3211529) (lf 3211529)))) (node (node (node (lf 24740957921293) (lf 3178821) (lf 1107970178647670810) (lf 24740957921293)) (node (lf 130304007577765) (lf 8043735265026314502172) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 9371927887421373104206) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835670185) (lf 909834887673495620) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 79724190736521) (lf 3539313) (lf 11141021734) (lf 79724190736521)) (node (lf 101717107859607) (lf 8855401012569777553438) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448525) (lf 10805673996) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 9076428662987640897544) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102814874558611) (lf 8855211853688846254096) (lf 137454792163436) (lf 102814874558611)) (node (lf 4228341791) (lf 7600896322462261133356) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 135250735710228) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180253) (lf 882782497342308364) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1315079681179164676) (lf 7896107267041817853976) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 13893181639) (lf 9372026952319524274228) (lf 13893181639) (lf 13893181639)) (node (lf 8523604047) (lf 11141128230) (lf 8523604047) (lf 8523604047)) (node (lf 3227925) (lf 882787994900283412) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 4630585349) (lf 3440927) (lf 135247849406484) (lf 4630585349)) (node (lf 26940786663461) (lf 8855148809891132719132) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 8855337977568157040698) (lf 128106595147973) (lf 128106595147973)) (node (lf 1056861) (lf 1056810) (lf 1056861) (lf 1056861))) (node (node (lf 112710479093893) (lf 3457357) (lf 1062939679261016100) (lf 112710479093893)) (node (lf 91277957943850287122137102) (lf 6715398556030482104350) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534087) (lf 725156514947497992) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 1157562556476244038) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720644) (lf 3506557) (lf 891820483057057834) (lf 10182981059645284720644)) (node (lf 12416639129) (lf 9150404808059149271080) (lf 12416639129) (lf 12416639129)) (node (lf 64327403610133) (lf 1157515273717448718) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440393817) (lf 129751499767816) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85835946946058649289785356) (lf 9298086833846011674640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499769) (lf 9372080991117006307372) (lf 499769) (lf 499769)) (node (lf 104576584825608357357895706) (lf 1157516374034399258) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578889951) (lf 9076842996352382992396) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 22541666230281) (lf 3506473) (lf 84672461881366) (lf 22541666230281)) (node (lf 128104447402121) (lf 9371720694350722990108) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 9298239979323086733370) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1777825) (lf 135250735710250) (lf 1777825) (lf 1777825))) (node (node (lf 1216014783430770703) (lf 3539291) (lf 882795694703280164) (lf 1216014783430770703)) (node (lf 7583703085) (lf 7600878300367170224158) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 882794046778015752) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 1157560359734657128) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 963857191877664914) (lf 7895891089861657165840) (lf 111063828348996) (lf 963857191877664914)) (node (lf 138001394393243) (lf 9150666016837537234984) (lf 138001394393243) (lf 138001394393243)) (node (lf 12618104422856315822150) (lf 1157554856136638478) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827377979483) (lf 9395404812) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870927) (lf 8043492068447412797464) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515681) (lf 7600959373956556062766) (lf 1515681) (lf 1515681)) (node (lf 6241869909) (lf 1071945232335880218) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 8560027918612425900046) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294115631236) (lf 3391803) (lf 10067279894) (lf 900812294115631236)) (node (lf 26941055131685) (lf 7822257242551085383708) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688581) (lf 9372081006510169096264) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642313) (lf 17248927854) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9346855575561) (lf 3342701) (lf 891803990382428198) (lf 9346855575561)) (node (lf 64324987297813) (lf 7896107270340352737310) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092016033906830) (lf 88520081440780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974965) (lf 137449758998644) (lf 974965) (lf 974965))) (node (node (lf 972878685320454294) (lf 7600770206279531741200) (lf 130855440597066) (lf 972878685320454294)) (node (lf 12685107381) (lf 7379508371979579588652) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 141298384551956) (lf 1777753) (lf 1777753)) (node (lf 139654822838458) (lf 7305649320498383061004) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1318945) (lf 7822230218754297856024) (lf 1318945) (lf 1318945)) (node (lf 116561924391109) (lf 9371909855430677545006) (lf 116561924391109) (lf 116561924391109)) (node (lf 14832803997) (lf 909817295487451172) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 111060204470286) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42334217805837) (lf 3342661) (lf 111061009776666) (lf 42334217805837)) (node (lf 846773498580074636) (lf 9298140883638609985564) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886871693) (lf 9372081013107238862932) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 1157555959272161348) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114910844559503) (lf 3252619) (lf 8560172046994641551398) (lf 114910844559503)) (node (lf 1107989974287310998) (lf 9298140884738121613342) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14027432137) (lf 1044923633632083980) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511223) (lf 882780298318872584) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407194820755) (lf 6862972500923845558288) (lf 16509747316) (lf 120407194820755)) (node (lf 8523341879) (lf 9371783753541599313964) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 1157515274254319638) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606910172) (lf 1125976880844193804) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 98967590600869) (lf 7896134288639582126104) (lf 98967590600869) (lf 98967590600869)) (node (lf 1646665) (lf 8043618185729653817398) (lf 1646665) (lf 1646665)) (node (lf 14967070927) (lf 891803996489564198) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 909811792090447892) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 2483200005) (lf 3178789) (lf 13556596756) (lf 2483200005)) (node (lf 57727649128487) (lf 6641584557038233780252) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 9298077849736501100602) (lf 128106595147913) (lf 128106595147913)) (node (lf 106390194915959185433296928) (lf 108862456250410) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7526974222789667537028) (lf 3457359) (lf 107763145932836) (lf 7526974222789667537028)) (node (lf 855780697969049742) (lf 7895990176750040891422) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534031) (lf 88519813005320) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826438094895) (lf 1071967772794011722) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47830836387863) (lf 3408255) (lf 1062958370958917674) (lf 47830836387863)) (node (lf 16711622837) (lf 9150422822457658785832) (lf 16711622837) (lf 16711622837)) (node (lf 64327135043605) (lf 141296773971982) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 137448081276936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736230924) (lf 6862891440528599253016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056817) (lf 7600878309163263246382) (lf 1056817) (lf 1056817)) (node (lf 138003542139083) (lf 10335821850) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881518900173848766) (lf 9529622542) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740061028098951421956) (lf 3244331) (lf 91269531746326) (lf 9740061028098951421956)) (node (lf 6789194545579406164104) (lf 7527055294175667142684) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459003467) (lf 7600977402648716738632) (lf 181425459003467) (lf 181425459003467)) (node (lf 1958121) (lf 13154656324) (lf 1958121) (lf 1958121))) (node (node (lf 113810124972175) (lf 3440993) (lf 8781559996377811468324) (lf 113810124972175)) (node (lf 11879702701) (lf 9371765731446508404766) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 909815644542287880) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184976) (lf 1157555961956515948) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1253401) (lf 6862891436130552741904) (lf 13154287684) (lf 1253401)) (node (lf 1126004373065261210) (lf 9372062974519473537064) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384967) (lf 141296774578190) (lf 14564384967) (lf 14564384967)) (node (lf 8523833435) (lf 1125976880844013580) (lf 8523833435) (lf 8523833435))) (node (node (lf 52228882882575) (lf 6715371531134182948888) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105505) (lf 7600977388355065577518) (lf 2105505) (lf 2105505)) (node (lf 6241820749) (lf 1107974029354909722) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 91268994875406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403029131) (lf 3350935) (lf 882787998121885718) (lf 10403029131)) (node (lf 59926403964965) (lf 9150422815860589019164) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 8855419052257054507084) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551554600) (lf 16509747233) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 26939175837705) (lf 3309935) (lf 91267250077734) (lf 26939175837705)) (node (lf 12349513892) (lf 7896134291938117009438) (lf 12349513892) (lf 12349513892)) (node (lf 7583965263) (lf 725164211797442572) (lf 7583965263) (lf 7583965263)) (node (lf 8389599349) (lf 630578715964833800) (lf 8389599349) (lf 8389599349))) (node (node (lf 50029859676187) (lf 6420241635954756255760) (lf 129757942218856) (lf 50029859676187)) (node (lf 12685058221) (lf 7896017206044386557996) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 107762944606228) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 747674506776330252) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270353) (lf 7896026202248525037592) (lf 270353) (lf 270353)) (node (lf 116561924366468) (lf 9150666020136072118318) (lf 116561924366468) (lf 116561924366468)) (node (lf 1826911) (lf 1071946882073083940) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 9530408974) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9887797121271134789636) (lf 3260743) (lf 10335715354) (lf 9887797121271134789636)) (node (lf 1062952877763625100) (lf 6715371534432717832222) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 9372063014101892137072) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441600868396) (lf 909835987185123398) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 8781559997477323096102) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 8855211866882985787432) (lf 3825655861) (lf 3825655861)) (node (lf 14027399313) (lf 1157555955514064908) (lf 14027399313) (lf 14027399313)) (node (lf 13798732086666477617206) (lf 7231862342004387381256) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 8043492070650799079562) (lf 8855220860888101011472) (lf 9076707919149887209540) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 8855337969871575646252) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 909815645481811990) (lf 14564270233) (lf 14564270233)) (node (lf 1153060608667254972) (lf 127552744914956) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1368103) (lf 6198817663272125448220) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8855337975369133785142) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587351) (lf 1044926383820439590) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 882795691481792532) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1204357) (lf 3391773) (lf 11140382740) (lf 1204357)) (node (lf 161631833538599) (lf 6862900449926877265948) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259970569) (lf 9150548930943806783542) (lf 57729259970569) (lf 57729259970569)) (node (lf 9371950412022486253726) (lf 91270270582822) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 112711552835723) (lf 3490121) (lf 91270471270436) (lf 112711552835723)) (node (lf 34637770743847) (lf 6420241643651337650206) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707800064226900869260) (lf 88520216551438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 1071965573770756166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 29139004497941) (lf 3187075) (lf 13556596778) (lf 29139004497941)) (node (lf 3825639449) (lf 9150368779262130241576) (lf 3825639449) (lf 3825639449)) (node (lf 14698586259) (lf 1157562552583929868) (lf 14698586259) (lf 14698586259)) (node (lf 136905775308983) (lf 9076545756577952743432) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 7822320286348798918672) (lf 9076843030437243453514) (lf 1286173)) (node (lf 12819226783) (lf 8043708252224643252268) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978075) (lf 88520753315862) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243663423) (lf 137448349712396) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 16509747220) (lf 13221568645)) (node (lf 89464347826477860678565896) (lf 6641602571436743295004) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595131529) (lf 8043735281518988918842) (lf 128106595131529) (lf 128106595131529)) (node (lf 1826977) (lf 141302814277674) (lf 1826977) (lf 1826977))) (node (node (lf 1171471) (lf 3359063) (lf 130852890460196) (lf 1171471)) (node (lf 1071961176664227982) (lf 6862999530218191224862) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61029271330831) (lf 738678858701897736) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175194287) (lf 1157560357721391178) (lf 16175194287) (lf 16175194287))) (node (node (lf 1252047979033116695) (lf 5756068777307456864272) (lf 111058459639850) (lf 1252047979033116695)) (node (lf 1531963) (lf 8855337967672552390696) (lf 1531963) (lf 1531963)) (node (lf 120960776315076) (lf 891801246435426318) (lf 120960776315076) (lf 120960776315076)) (node (lf 1153058410315186392) (lf 9076707886164538376200) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 990895282853224602) (lf 6198817661073102192664) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564833) (lf 7527109347266800336942) (lf 1564833) (lf 1564833)) (node (lf 138003676356811) (lf 1157533966220705818) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 84671925010446) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261111941) (lf 3457325) (lf 882787994900447254) (lf 110512261111941)) (node (lf 8560118009301034107016) (lf 6862999529118679597084) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416439435) (lf 9150512912042392404040) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958087) (lf 15570575464) (lf 1958087) (lf 1958087))) (node (node (lf 113811198828687) (lf 3211625) (lf 1071946879053185060) (lf 113811198828687)) (node (lf 11879686289) (lf 7896044219945569435678) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 1157555955245629448) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856721) (lf 130852689182830) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054144109948558278664) (lf 8043483056850111528976) (lf 129755660517446) (lf 84628054144109948558278664)) (node (lf 8389107771) (lf 7600842279266732589100) (lf 8389107771) (lf 8389107771)) (node (lf 16577716439) (lf 88520752545812) (lf 16577716439) (lf 16577716439)) (node (lf 139105067032763) (lf 6125012663782550487052) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122606218076303) (lf 7822194189957278826520) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953868503918762827780) (lf 8043708253324154880046) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8389369885) (lf 90170758348836) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 882783596853936142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 909811796654784651) (lf 3506497) (lf 91269800181786) (lf 909811796654784651)) (node (lf 59926403915789) (lf 8043699236229295472668) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 8855419053356566134862) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803273) (lf 17249026170) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 127554489745446) (lf 82209907429036952849072140)) (node (lf 34638307581975) (lf 9371873817837565493278) (lf 34638307581975) (lf 34638307581975)) (node (lf 7583965257) (lf 1157516373094875148) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 7305541231908302716936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1270064576834273307) (lf 7600833256674315042832) (lf 130857722298476) (lf 1270064576834273307)) (node (lf 16980091037) (lf 9371756731943835041836) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 141302814277652) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 747674511742386188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 8043618169236979400728) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 8043618184630142189620) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376054863) (lf 141298384584742) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 747680004065902612) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 872488965) (lf 3522845) (lf 344084) (lf 872488965)) (node (lf 12282355879) (lf 7822131141761518780444) (lf 12282355879) (lf 12282355879)) (node (lf 99135754527527676485861384) (lf 9372080996614564446262) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056863) (lf 1157562554328760358) (lf 1056863) (lf 1056863))) (node (node (lf 112710479126669) (lf 3244363) (lf 11006197796) (lf 112710479126669)) (node (lf 61026049810447) (lf 7600833264370896437278) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 108862456733766) (lf 1695823) (lf 1695823)) (node (lf 131957301805228) (lf 1107994370789785670) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 46732801187861) (lf 3416479) (lf 950314) (lf 46732801187861)) (node (lf 8120639513) (lf 7379517376979811090472) (lf 8120639513) (lf 8120639513)) (node (lf 14631469202) (lf 725164211931660302) (lf 14631469202) (lf 14631469202)) (node (lf 16577650871) (lf 108860778528776) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537051025421) (lf 8043699229632225706000) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 9298140892434703007788) (lf 516153) (lf 516153)) (node (lf 67626072629275) (lf 1125988427595989014) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186097745982) (lf 891789699818504204) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 882795696314450053) (lf 3326247) (lf 1126007667169984532) (lf 882795696314450053)) (node (lf 128104447402149) (lf 7822194192156302082076) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 9298140900131284402234) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1810593) (lf 141303216980010) (lf 1810593) (lf 1810593))) (node (node (lf 43433863667727) (lf 3359067) (lf 7305793448880598712356) (lf 43433863667727)) (node (lf 7583703087) (lf 8043591150937750011934) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 141296371318792) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 127554154299496) (lf 17114718415) (lf 17114718415))) (node (node (lf 118208171532435) (lf 7379382255796850196496) (lf 130849669234730) (lf 118208171532435)) (node (lf 67624193450011) (lf 8855364989270316662824) (lf 67624193450011) (lf 67624193450011)) (node (lf 65427317907527) (lf 1044923633766301710) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153058409375531192) (lf 693631310173995020) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 17044242358287) (lf 7379409281792660979736) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548449) (lf 9150422825756193669166) (lf 1548449) (lf 1548449)) (node (lf 138003407790235) (lf 1044923634571608090) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105585) (lf 6125057700878335901710) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261243017) (lf 3506479) (lf 111060741341206) (lf 110512261243017)) (node (lf 163831125213227) (lf 7379535384781250838556) (lf 163831125213227) (lf 163831125213227)) (node (lf 119860459298954) (lf 9372026963314640552008) (lf 119860459298954) (lf 119860459298954)) (node (lf 1630375) (lf 15972810785) (lf 1630375) (lf 1630375))) (node (node (lf 927837191354318991) (lf 3178861) (lf 9224480012531250675748) (lf 927837191354318991)) (node (lf 16174686353) (lf 9297996769550045495326) (lf 16174686353) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 1125988426656464904) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107209818288) (lf 1126030759531855982) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119307280507017) (lf 6862900443329807499280) (lf 137452242026566) (lf 119307280507017)) (node (lf 4094009373) (lf 9371729710346070769708) (lf 4094009373) (lf 4094009373)) (node (lf 16577650839) (lf 90170758299668) (lf 16577650839) (lf 16577650839)) (node (lf 1144052860663316666) (lf 8559982881516640485388) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191210140627843104918) (lf 7895990173451506008088) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 9371873826633658515502) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 17248321572) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 1125977980355821582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42333143965709) (lf 3195205) (lf 1125984577425588250) (lf 42333143965709)) (node (lf 103915460010125) (lf 8043744272225569259548) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 9150666037728258162766) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621220008) (lf 1157536168062566468) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059469) (lf 3391859) (lf 135251071254566) (lf 114908697059469)) (node (lf 105015642742935) (lf 9371909846634584522782) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027448521) (lf 882782501436162060) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 78074452492296) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 9150359758868735950864) (lf 15972860014) (lf 120407060603027)) (node (lf 8523341883) (lf 8043618180232095678508) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 141303753916436) (lf 14564384969) (lf 14564384969)) (node (lf 139105067180221) (lf 891789696731267084) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1315079681447600132) (lf 8043681219631762702360) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14430052551) (lf 9372080995515052818484) (lf 14430052551) (lf 14430052551)) (node (lf 6375989279) (lf 17248337958) (lf 6375989279) (lf 6375989279)) (node (lf 3277077) (lf 747682203089190932) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1409392645) (lf 3473695) (lf 137447141097492) (lf 1409392645)) (node (lf 31338833174565) (lf 9150296715071022415900) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 9150485882748046737466) (lf 110514274869385) (lf 110514274869385)) (node (lf 729169) (lf 2105386) (lf 729169) (lf 729169))) (node (node (lf 112711552835717) (lf 3490125) (lf 90167738449956) (lf 112711552835717)) (node (lf 97318524477583) (lf 6862972508620426952734) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 1157502079175065608) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 1044946175029739594) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10182981059645553156100) (lf 3539325) (lf 1071964470836232234) (lf 10182981059645553156100)) (node (lf 16711622839) (lf 7379535391378320605224) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045637) (lf 747686058359308302) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393785) (lf 130851011411976) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127537679366701088780) (lf 9372080975723843518480) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 499761) (lf 7379508373079091216430) (lf 499761) (lf 499761)) (node (lf 14832853195) (lf 141297579278362) (lf 14832853195) (lf 14832853195)) (node (lf 140204578824415) (lf 1071933684913651724) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40133852274697) (lf 3522857) (lf 6125057705276382412822) (lf 40133852274697)) (node (lf 97318121808009) (lf 6715398554930970476572) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 141303753916458) (lf 2105553) (lf 2105553))) (node (node (lf 96216999387275) (lf 3318163) (lf 9224254832549881741348) (lf 96216999387275)) (node (lf 3288670225) (lf 8043600158137004769310) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 1157532865501102088) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788145326) (lf 1126027460996972648) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 963870386017198226) (lf 8043465042451602014224) (lf 127556503011396) (lf 963870386017198226)) (node (lf 138001528610971) (lf 9298239969427482083368) (lf 138001528610971) (lf 138001528610971)) (node (lf 12617996333166656798742) (lf 1071945231530573838) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 69827377979451) (lf 882782497342128140) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915343) (lf 8855148807692109463576) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105529) (lf 8855337970971087274030) (lf 2105529) (lf 2105529)) (node (lf 6241869901) (lf 1157555956453589018) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 738668411999256590) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294652502148) (lf 3473723) (lf 135249997512726) (lf 900812294652502148)) (node (lf 26941055131661) (lf 7896044218846057807900) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 8043708269816829296716) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 950305) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175854093) (lf 3211631) (lf 909818389160345638) (lf 26939175854093)) (node (lf 103366442524836) (lf 8043681222930297585694) (lf 103366442524836) (lf 103366442524836)) (node (lf 1712209) (lf 76974471151628) (lf 1712209) (lf 1712209)) (node (lf 1007733) (lf 141304022384756) (lf 1007733) (lf 1007733))) (node (node (lf 972878685320454280) (lf 7895918111459421437968) (lf 13556940874) (lf 972878685320454280)) (node (lf 12685107373) (lf 7527082324569524437036) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 10804871188) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 738667312487628812) (lf 2072701) (lf 2072701))) (node (node (lf 270367) (lf 7896017195049270280216) (lf 270367) (lf 270367)) (node (lf 954875284611965060) (lf 8855419035764380090414) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16980353229) (lf 1157536165915082788) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 127552879132686) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9887652997286160605188) (lf 3162439) (lf 127553684439066) (lf 9887652997286160605188)) (node (lf 1062952877965025444) (lf 9371927859933582409756) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323589) (lf 9372081014206750490710) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 141300398456900) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674566190327676371080) (lf 3309943) (lf 8781532975879558823974) (lf 7674566190327676371080)) (node (lf 1107986675685179542) (lf 9371927861033094037534) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16174948557) (lf 1157552656979132428) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 82472499068936) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008776331) (lf 7379481334988652527632) (lf 16778215540) (lf 102815008776331)) (node (lf 4228243487) (lf 7527172396562072010796) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 88520752709654) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606910140) (lf 107761535320076) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 94569275629700) (lf 8855401009271242670104) (lf 94569275629700) (lf 94569275629700)) (node (lf 44535120453701) (lf 8855274924974350483510) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587355) (lf 1157533967026012198) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 1062934181702746132) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 4630683653) (lf 3195173) (lf 15570108436) (lf 4630683653)) (node (lf 57728185999399) (lf 6862945485923151052828) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 8043708259921224646714) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827037) (lf 141300532297770) (lf 1827037) (lf 1827037))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 108862657576996) (lf 7527046280383705464964)) (node (lf 1071961176731410598) (lf 8043564129339985739806) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197556239) (lf 74775447896072) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740367253582) (lf 1157555959674814538) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47832447000599) (lf 3441023) (lf 1071965570347876394) (lf 47832447000599)) (node (lf 12416524441) (lf 9371783751342576058408) (lf 12416524441) (lf 12416524441)) (node (lf 12544200349672429617172) (lf 10805690382) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 113643749955258445950812216) (lf 7453367386077380771848) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230797) (lf 7379400274593406222360) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788214909369626001440) (lf 7896026214343152943150) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139035) (lf 17248239642) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105473) (lf 891790796242714638) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205143287027277828) (lf 3260715) (lf 7231871356900223533078) (lf 9740205143287027277828)) (node (lf 8560118009301034123428) (lf 7600842270470639566876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459019851) (lf 8043699260418551283784) (lf 181425459019851) (lf 181425459019851)) (node (lf 2023657) (lf 13288874054) (lf 2023657) (lf 2023657))) (node (node (lf 113811198713999) (lf 3473761) (lf 909817292467552292) (lf 113811198713999)) (node (lf 11879702697) (lf 7379535385880762466334) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491851) (lf 1044923633363648520) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991998988336) (lf 129753177555052) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13745439023113) (lf 7379400270195359711248) (lf 135253084520516) (lf 13745439023113)) (node (lf 1548349) (lf 9372080988917983051816) (lf 1548349) (lf 1548349)) (node (lf 16577667287) (lf 1107974028549603342) (lf 16577667287) (lf 16577667287)) (node (lf 8523833403) (lf 6124994649384040972300) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550798358) (lf 7379454317788934766616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9445588753034933305504) (lf 8855355985369596788782) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369941) (lf 1157560354500165658) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 7231871352502177021966) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624254603) (lf 3375425) (lf 9076680872263355498518) (lf 13624254603)) (node (lf 33538124898317) (lf 9297996768450533867548) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344237589254090412032012) (lf 9298140910026889052236) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621361843598065704) (lf 16510099574) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 44531361882121) (lf 3342703) (lf 1107976775717437478) (lf 44531361882121)) (node (lf 12617949348) (lf 8043708244528061857822) (lf 12617949348) (lf 12617949348)) (node (lf 5436465169) (lf 1157509776025010188) (lf 5436465169) (lf 5436465169)) (node (lf 8121131061) (lf 6051162634893771505672) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738724379) (lf 6641602564839673528336) (lf 130857453863016) (lf 50031738724379)) (node (lf 12685058205) (lf 8043591158634331406380) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 108862456250388) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019293) (lf 91268860657676) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319071) (lf 8855256894083166552088) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 9298239972726016966702) (lf 1630279) (lf 1630279)) (node (lf 6376087639) (lf 1157555957124677668) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 135249460641806) (lf 3375377) (lf 3375377)))) (node (node (node (lf 95117487743115) (lf 3293511) (lf 135250265948186) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 6862945487022662680606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 9372081028500401651824) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639371844329504812) (lf 1157536168196784198) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10403111059) (lf 3449251) (lf 9076843010646034153510) (lf 10403111059)) (node (lf 3825655849) (lf 6862972514117985091624) (lf 3825655849) (lf 3825655849)) (node (lf 16174948497) (lf 88520082227212) (lf 16174948497) (lf 16174948497)) (node (lf 17114800375) (lf 738665113464373256) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043618172539944263826) (lf 7527109330774125920272) (lf 1071964471239229508) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 9150485875051465343020) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 1044923634303172630) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 129751768203276) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 6346391615862070296604) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 9150485880549023481910) (lf 57730333745223) (lf 57730333745223)) (node (lf 14967038111) (lf 1157552658723962918) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 891802890870751252) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1204363) (lf 3440925) (lf 882796790993436692) (lf 1204363)) (node (lf 100617059377319) (lf 7379409283991684235292) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 9371909859828724056118) (lf 57729796874249) (lf 57729796874249)) (node (lf 778333) (lf 1107976778603741222) (lf 778333) (lf 778333))) (node (node (lf 86321394720901) (lf 3539273) (lf 7231871364596804927524) (lf 86321394720901)) (node (lf 25841409253391) (lf 6641602572536254922782) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 88521021857818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1157555959406379078) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190542357) (lf 3219847) (lf 15570108458) (lf 46731190542357)) (node (lf 8120639541) (lf 7379508369780556333096) (lf 8120639541) (lf 8120639541)) (node (lf 14698602643) (lf 88520215658510) (lf 14698602643) (lf 14698602643)) (node (lf 17114783959) (lf 9127149576) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944730714125) (lf 8043681215233716191248) (lf 1071967769774112842) (lf 15944730714125)) (node (lf 17114325167) (lf 8855364991469339918380) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195851) (lf 141297311449110) (lf 67626341195851) (lf 67626341195851)) (node (lf 115457138711704186634747998) (lf 7305793435686459179020) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 16778215444) (lf 11074117765)) (node (lf 97318121824421) (lf 6862963500321660567580) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906121) (lf 8043744288718243676218) (lf 128107668906121) (lf 128107668906121)) (node (lf 1810649) (lf 129753177489450) (lf 1810649) (lf 1810649))) (node (node (lf 25840603766799) (lf 3424599) (lf 11006804004) (lf 25840603766799)) (node (lf 3288719405) (lf 7379508364282998194206) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 747686057956655112) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 1157562556744679498) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87421443301523) (lf 5829855753602429288464) (lf 1107996566926999594) (lf 87421443301523)) (node (lf 33539064422427) (lf 9150485872852442087464) (lf 33539064422427) (lf 33539064422427)) (node (lf 1761367) (lf 1157533965415399438) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 5682236762817187397644) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939724) (lf 6420178589958019465240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105535) (lf 7600896323561772761134) (lf 2105535) (lf 2105535)) (node (lf 16846119115) (lf 909815645750247450) (lf 16846119115) (lf 16846119115)) (node (lf 2105599) (lf 7231817309306648477710) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92919001391241) (lf 3506477) (lf 82471157055510) (lf 92919001391241)) (node (lf 32438747504683) (lf 8043591149838238384156) (lf 32438747504683) (lf 32438747504683)) (node (lf 119860593524939) (lf 9371873840927309676616) (lf 119860593524939) (lf 119860593524939)) (node (lf 1958055) (lf 17248878696) (lf 1958055) (lf 1958055))) (node (node (lf 783713206245908618) (lf 3228009) (lf 9224443983734231646244) (lf 783713206245908618)) (node (lf 16174686381) (lf 8043618172535514284062) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491791) (lf 88519813791752) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057660081) (lf 141303217029230) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84628054252200188107210772) (lf 9371648630159615164432) (lf 130855172161606) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 8043564137036567134252) (lf 4094074925) (lf 4094074925)) (node (lf 14967038103) (lf 141297310679060) (lf 14967038103) (lf 14967038103)) (node (lf 140204578660539) (lf 84671790792716) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 105014031999119) (lf 7895981166252251250712) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459208065542299652) (lf 8855364992568851546158) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832853205) (lf 11006148641) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 891790796242894862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3522881) (lf 10335109146) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 8855355975473992138780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 9150566958536455831630) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 891820489163980868) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 129753513033766) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 8043735266125826129950) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436416017) (lf 88520081621004) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 8559919828922833928200) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1270064576834289691) (lf 7895981161854204739600) (lf 15838642284) (lf 1270064576834289691)) (node (lf 4228341815) (lf 7379535393577343860780) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 130852689133588) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 9076545758776975998988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 24741763391493) (lf 7527172385566955733016) (lf 24741763391493) (lf 24741763391493)) (node (lf 179226167328839) (lf 8855364995867386429492) (lf 179226167328839) (lf 179226167328839)) (node (lf 8523604055) (lf 11140382753) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 82466190835732) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1409359877) (lf 3359007) (lf 108856349114388) (lf 1409359877)) (node (lf 100067236446375) (lf 7895918118056491204636) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614661) (lf 7527172404258653405242) (lf 114912455614661) (lf 114912455614661)) (node (lf 761945) (lf 344097) (lf 761945) (lf 761945))) (node (node (lf 112711552868493) (lf 3293515) (lf 891802890870800420) (lf 112711552868493)) (node (lf 34637770711055) (lf 8043555122140730982430) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139655) (lf 141302814277665) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554371571884) (lf 1157560357452955718) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 10182836931263069331460) (lf 3441021) (lf 16509747242) (lf 10182836931263069331460)) (node (lf 12416639157) (lf 7896026211044618059816) (lf 12416639157) (lf 12416639157)) (node (lf 14631485586) (lf 1157509776159227918) (lf 14631485586) (lf 14631485586)) (node (lf 1144050661371592886) (lf 111059801817096) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 51129237069837) (lf 8855364976076177129488) (lf 51129237069837) (lf 51129237069837)) (node (lf 516145) (lf 9371927868729675431980) (lf 516145) (lf 516145)) (node (lf 12765570287955624935450) (lf 738678859909857306) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 115457138711701987074490430) (lf 9076689873965052117004) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1122313) (lf 3424553) (lf 1126027458379579412) (lf 1122313)) (node (lf 97318121824393) (lf 8043555121041219354652) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 9371927876426256826426) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1777873) (lf 10805477418) (lf 1777873) (lf 1777873))) (node (node (lf 1215997190170869775) (lf 3391835) (lf 7453367401470543560740) (lf 1215997190170869775)) (node (lf 3288703017) (lf 6863008537417445982238) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967755) (lf 10805641224) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718383) (lf 141302814376040) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782210711) (lf 7526956208386795044880) (lf 1126030756914511914) (lf 118209782210711)) (node (lf 67623924883483) (lf 9150512894450206359592) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232641372183) (lf 1157552657113350158) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056315) (lf 738667307118788620) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870935) (lf 7600770210677578252312) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105533) (lf 9297996778346138517550) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029609626) (lf 1157552657918656538) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 90169483231246) (lf 3162371) (lf 3162371)))) (node (node (node (lf 756688309946753156) (lf 3359031) (lf 127553416003606) (lf 756688309946753156)) (node (lf 163831125229611) (lf 7527109337371195686940) (lf 163831125229611) (lf 163831125229611)) (node (lf 119860593516682) (lf 9298276015816687157320) (lf 119860593516682) (lf 119860593516682)) (node (lf 1108016365787725990) (lf 15973228654) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 927837191354310794) (lf 3244397) (lf 11140415526) (lf 927837191354310794)) (node (lf 1482805) (lf 9371783745845017919518) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 725157614727577612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464106941382832) (lf 1157562559160598638) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 828750302635278472) (lf 7379409277394614468624) (lf 127556905664586) (lf 828750302635278472)) (node (lf 8389107757) (lf 6715425585324827770924) (lf 8389107757) (lf 8389107757)) (node (lf 135804116066455) (lf 141298250317844) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052860663316666) (lf 90169349013516) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191210140627843104910) (lf 6715425574329711493144) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 8855401021365870575662) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832804045) (lf 882795697723179044) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 107761669537806) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42334217707533) (lf 3227973) (lf 107762474844186) (lf 42334217707533)) (node (lf 130304812884133) (lf 8855419025868775440412) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629963) (lf 9298239990318203011150) (lf 130306960629963) (lf 130306960629963)) (node (lf 1941613) (lf 1044942876494856260) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 3473779) (lf 137450094542886) (lf 97316511015049)) (node (lf 855785096552431766) (lf 8855419026968287068190) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16174948559) (lf 891801246301208588) (lf 16174948559) (lf 16174948559)) (node (lf 8523817079) (lf 747672307484491784) (lf 8523817079) (lf 8523817079))) (node (node (lf 102814874558603) (lf 9371720687753653223440) (lf 135255903092846) (lf 102814874558603)) (node (lf 4228309039) (lf 8855274919476792344620) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 137449758998548) (lf 16711885015) (lf 16711885015)) (node (lf 139105067049149) (lf 76973598916620) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517413531813) (lf 9298059816646293913624) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430101703) (lf 7379535399074901999670) (lf 14430101703) (lf 14430101703)) (node (lf 8523603999) (lf 882796797234806822) (lf 8523603999) (lf 8523603999)) (node (lf 3326229) (lf 10334978068) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 2483134469) (lf 3490079) (lf 13153894420) (lf 2483134469)) (node (lf 22542605918217) (lf 9297870667660967264284) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 8043699252721969889338) (lf 114912455614601) (lf 114912455614601)) (node (lf 1056857) (lf 107762944606250) (lf 1056857) (lf 1056857))) (node (node (lf 112711552966797) (lf 3539277) (lf 1107975676205809700) (lf 112711552966797)) (node (lf 105015105872015) (lf 7379481342685233922078) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 725157614459142152) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 1157552661139882058) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 3359103) (lf 107759924707370) (lf 1237015)) (node (lf 12416622761) (lf 8043618178033072422952) (lf 12416622761) (lf 12416622761)) (node (lf 51132995510293) (lf 1157516373229092878) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295481) (lf 9127755784) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663781805736280084) (lf 5829873772398985314328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 466993) (lf 7600869301964008489006) (lf 466993) (lf 466993)) (node (lf 16846135515) (lf 10335035418) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099733975230) (lf 9076870017950147264524) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 90170020102166) (lf 40134926016521)) (node (lf 101716168319113) (lf 6862972507520915324956) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 9372062984415078187066) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 137449758998570) (lf 1712289) (lf 1712289))) (node (node (lf 113809185431691) (lf 3375457) (lf 8707755005684329529380) (lf 113809185431691)) (node (lf 7583703081) (lf 8855256897381701435422) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 891801246032773128) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 1157562558757945448) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419859607) (lf 5829873768000938803216) (lf 129755526299716) (lf 963870386419859607)) (node (lf 104466222637210) (lf 9372026945722454507560) (lf 104466222637210) (lf 104466222637210)) (node (lf 12618104422856315822102) (lf 1157555955648282638) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 8389615675) (lf 891789696731086860) (lf 8389615675) (lf 8389615675))) (node (node (lf 52231030431771) (lf 9371657641756916432920) (lf 52231030431771) (lf 52231030431771)) (node (lf 1450145) (lf 9150485876150976970798) (lf 1450145) (lf 1450145)) (node (lf 8389369947) (lf 88521021751322) (lf 8389369947) (lf 8389369947)) (node (lf 3260675) (lf 9076536752677232869390) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900812294652559497) (lf 3506491) (lf 137449020801046) (lf 900812294652559497)) (node (lf 33538124898341) (lf 8043618171436002656284) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 8855365009061525962828) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 1319028) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898509) (lf 3244399) (lf 1062940778772643878) (lf 44531361898509)) (node (lf 103366442524836) (lf 7600977379558972555294) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436465229) (lf 141296639574028) (lf 5436465229) (lf 5436465229)) (node (lf 1007735) (lf 1126035157578367094) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 8043492064049366286352) (lf 135253487173706) (lf 1269787)) (node (lf 12685107357) (lf 7600869300864496861228) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 1318932) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 9076536751577721241612) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270365) (lf 7379517368183718068248) (lf 270365) (lf 270365)) (node (lf 112163609419908) (lf 9298140893534214635566) (lf 112163609419908) (lf 112163609419908)) (node (lf 14832738461) (lf 1044925284308811812) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 129751902421006) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9887797112474236461060) (lf 3211591) (lf 129752707727386) (lf 9887797112474236461060)) (node (lf 1062946280693858444) (lf 9372080982320913285148) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 9372081016405773746266) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 1157560357318737988) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 7453376409769309945894) (lf 7674638256168252850316)) (node (lf 9076653869361651826838) (lf 9372080983420424912926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027432081) (lf 1157554856002420748) (lf 14027432081) (lf 14027432081)) (node (lf 8523800631) (lf 84671522357256) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073868939) (lf 7527055287578597376016) (lf 137455463252086) (lf 120409073868939)) (node (lf 8523341871) (lf 7896107278036934131756) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 10805755926) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606779068) (lf 108861046964236) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 98967322140804) (lf 9371909843336049639448) (lf 98967322140804) (lf 98967322140804)) (node (lf 48933166964805) (lf 9150422830154240180278) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070879) (lf 909818394999078950) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 747687700647411732) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 4630814725) (lf 3227941) (lf 15838576660) (lf 4630814725)) (node (lf 57727112241161) (lf 7379454319987958022172) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 8855364999165921312826) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827033) (lf 111061479538730) (lf 1827033) (lf 1827033))) (node (node (lf 7527046286980976582794) (lf 3424597) (lf 111061680865316) (lf 7527046286980976582794)) (node (lf 1071953480082833550) (lf 8855220868584682405918) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61029271330887) (lf 141296371138568) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648379043718479918) (lf 111061479882826) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47832447049751) (lf 3473791) (lf 108859436351530) (lf 47832447049751)) (node (lf 16711622825) (lf 7527172394363048755240) (lf 16711622825) (lf 16711622825)) (node (lf 12544308438262711230484) (lf 17248141326) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955258445145505848) (lf 8560172030501967134728) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730843) (lf 7526974227183351070744) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564861) (lf 8855256906177794457646) (lf 1564861) (lf 1564861)) (node (lf 14967070923) (lf 882794047985975322) (lf 14967070923) (lf 14967070923)) (node (lf 1056895) (lf 78073110364174) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9740205152083120300036) (lf 3309867) (lf 7453232285785140805654) (lf 9740205152083120300036)) (node (lf 8560081976655523119240) (lf 8043564128240474112028) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120410416455883) (lf 8855355999663247949896) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908935) (lf 17248600134) (lf 1908935) (lf 1908935))) (node (node (lf 96217938911371) (lf 3490145) (lf 9076707901557701165092) (lf 96217938911371)) (node (lf 11879702673) (lf 7527109338470707314718) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 1157552656710696968) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991730552880) (lf 1157560360003092588) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 31337759301653) (lf 7600761199080276983824) (lf 137452107808836) (lf 31337759301653)) (node (lf 4094124085) (lf 6641611587432091074604) (lf 4094124085) (lf 4094124085)) (node (lf 14564384919) (lf 1157560353694859278) (lf 14564384919) (lf 14564384919)) (node (lf 69827243499579) (lf 82472767504396) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550798350) (lf 7895963151853741735960) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 9298077843139431333934) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 1125988427864424474) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 7305658328797149446158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10403045515) (lf 3408193) (lf 90170288537626) (lf 10403045515)) (node (lf 59927477723179) (lf 9371783744745506291740) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114947084) (lf 9372062994310682837068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081641) (lf 16509837430) (lf 16712081641) (lf 16712081641))) (node (node (lf 44533509398537) (lf 3375473) (lf 107763280150566) (lf 44533509398537)) (node (lf 103366442524836) (lf 8855364983772758523934) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436448841) (lf 738678858970333196) (lf 5436448841) (lf 5436448841)) (node (lf 8389566549) (lf 6124949611188743929864) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738740763) (lf 6862963493724590800912) (lf 15570206824) (lf 50031738740763)) (node (lf 16980091061) (lf 8855247897879028072492) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 111061479538708) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 7231871351402665394188) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319069) (lf 9150404799263056248856) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 9372062977818008420398) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087631) (lf 141298250973220) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 137448483930126) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112709673787531) (lf 3342663) (lf 137449289236506) (lf 112709673787531)) (node (lf 1433647) (lf 7379454321087469649950) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 9372081032898448162936) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639378441399271468) (lf 1044943976006484038) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1237139) (lf 3473785) (lf 1125991174495961126) (lf 1237139)) (node (lf 3825655833) (lf 7379481348182792060968) (lf 3825655833) (lf 3825655833)) (node (lf 8855378520966094717072) (lf 141296640360460) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672215) (lf 9076536749378697986056) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8043618172539944263818) (lf 8043618164838932889616) (lf 9076870048736472842308) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 7600977387255553949740) (lf 12819292335) (lf 12819292335)) (node (lf 9150562459341049888920) (lf 1157552657650221078) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243729007) (lf 130851279847436) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1324087980348211239) (lf 6420178592157042720796) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259986953) (lf 8855355989767643299894) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114587343) (lf 1157554857747251238) (lf 17114587343) (lf 17114587343)) (node (lf 3244315) (lf 909817289648668692) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p37970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c28f52fd829620140cd52f780b64a6a97accb5080a4bd25c8c7ad0f521e9c5c892f718f92cde32c8b369657195459552fb806e32fa97cc7ab0f521e9c63f86f518e94bde33a8b9297231eb43d38b90a5eb0fec7404b918ce219dc5c852f3884a0f5a978c3cb257f4afc0f552ef8f8e1f9a72cc033197d317e3d387ab18be1ea463086db1cb14bb61e392bf03d12016402890d0fe94bae32a8eaea5d31f0c47252e7804209f2972c18504a219cc03580a319ed4b8e3d687ab1d5e377c11c866c996b32e465a83f9197d4b86390840d11fe4b7e4738882a5bb0ee41da823d0486008c00452db83ca0b7a96cc7c71069302e6058e58a5af08e40fa52d581fa0022969c05d00114b463268242a59f018c00452cd87ca4b2e1e4887590d621d2964c6310c561492963c2b909d21b02962c34b0ed14b0e1a885c50e421da4960c8f9121724344854c0b8f521e9c3d58c0b0db6303295fc821257b22d443852bb8486193421852b98f8e1ff26b6cd6d0e22359295bc3af076a0b6216bc3b5075e0b5a95ac15d0e723702959c6e71cb14ac631583bb075e06a2957ce93092a3b3a956c05f0305258e0e1817a920b115c12c80d312c51f2648287c8a5571eb43d486891c9548163d487a70e9216ac8d2482d905a48141f252a98202017c00451a785a6469a953c7ad0f521a22952c7a70bfe18e20b8c5cd02e2069a0bac37b02ea073a951c6670e5928c62dc85dd25390d3e1a78345068228c21a7ca27069e2972950c7a30ab2177430d436f8ab21e8c180836f0dea4a7e1ce871f24e22182947c4f3251d4a76929819aa5370e9c31181cea533016c04e52958c364a543c552978c3648f494ac917116d4a4e1ae81df02da0692930c05b020200221bfc37f057a081c14d416f8f5649820b5c16b02de002293bc37f24ed4a4605580a9134d4a3e1e6842aa50f016c004417f83de0b520bec17f000e05f2568c4ed0be64a1c5688639087e4a362b983daa51719142655289879a173c24146d18f5a1b42943c5c70b920f6a6a7cd4f1a9a0ef2942c9af014e272a42fc85f07394a0635c869e9083210490283e295a313b49408638952f2b4405580a9152d2b4656880a717654a0e2b885770a1549a6934839c8f8b202c19887c510ad4a0620884caa4ff04040c0527d85e6192c177527b8ab2494a93cc7c7118549de10382eea4eb0a6c32382a0a4e71a4c15052718f8223ea929c61b100a243445c4193a4a6064a421c90d1085025e0ef85d7012e069a937c61b0a3a22e444ec90d113922fe3e288bf0c3549b61e68524912b230444a526b873a48f4934c85d122f246448b47f1920e1fc2933c6630489499633184328fff23cc3ff5263873e0b62930c66b0e593386161835b03de338466f83bca4bf0b0c1ad81ef04e5496e0f7925aa4bb00447fc525b86b60b5a92cc2d903f1053e0f0814e839307740e45257879a10ca92ac0850011494e405839d0f8a21926a9cd511aa60ef2928c31d03ed493e0ee81e11349493670a8e110779492e6f18de5077949263239152a4571d443d485d50ef51ece3d9922a907b200446c883ca48f42fc85ec6d32179491621c91d50499490e0ee837b03911f5e3eb8907111549060598827247f23cc3ec48519232214222ec43708b91e3e3cf85eb0f1d48f63cf878ea477243440252398f4a1afc91bc39d11ca239c431467b8f421e9433d52358c3622b448c88b6914b2464452489992322262919c837119b24144665231a3aa10ea917d1df107148b614391df245720e412552299efe489e3218f82905320a43f9c8d90fe548963d687a90f4e31c434b8c6ea4470a241488d1aa443188c1dd83a702e603fc0e64b1b8c6a18ac0048025163300842454b158f5a1eac58d8b150ca62c6290fd1ff07c521f645a887ca43b478c21e47b58f6a000290dc7111c61486610081eb242f206c4115215802a47c400091e10ffd484e02c91e8a42306ac0b347bf8f7e2102907c83f0f7700043dcc7bb0f71483621e91d5049d482e8e483e2a4131efc4165207905a0f9c902c7bf10fd480e48387d6a403152c09c51ff90fa22d441551fd804a00228fdc7ad0f56195c32c8c08911b23cc44651f9803e07b28fbc02908da0f6a8fac81b106d47ce0c3801500f546c600091b103d91fa648287e8a3e3061c0b251ef8512092a8f6c29104093a3e76584951d1d47ae1fc83e2a3d300a400451a58f521e9c8d2874aa3cf14140044115830e005408a51e58da634ea40dc90510351f3e48287cea3c7000444691e191e61ed28efd1930401477631e8ecaa3b71be45ef51d9803e07a28ded1d308792d2e3d687a9237a2d2a8ebd1c5078d475641f91d3916a223a8e8cdd504323a5a8e7c495239b10f48e5c3e72393467c44551c788760f2c8e2c88910d7241443551c38da63b1a8e0c05901d6032a8dfc6d305ce361a8dec7ad0f5219d433b8bdc96972d2c3388b48a3773a943698ea0a373467476351a1a34238c28dbc2e7040546d60f591b3800246c640d89050f5d46be0c3807a9bbb096c6ee51ad80b200228d5c455079546a66de86d31b71469e00d81eca34b0ebc1d38336a34708148ca824ea3431b4c71a519f920e21da8cec6d31d9520ee479883aa337098422c8b80a333152c2875197840a465641c9193920e20928c8c49507cd463e144824ea31b139415b86570d7d) (ReplayFast.packedGroup 6 0x22c4ca812d181a10946898883005e1eac63f8beb0f3a20cc47486bf0d2614640fd8233167a0c2c111408b825a30342128883005e1ea43d387ab18fe0eec31a83b901ee012c0248067167a27e418581d90ace35949648c731ae62e4c0458a77020e351c0a583490ff62fb446082d7106607941124d738f4e1ea46308beb0f5a094433a86911c9535963d487a70f5631fc2b380670c6218ac047808d172629dc1a693451a8f041c2df92fc9a2700bc3d487a70f5631fc5f583bb0c6a18c431583b90c2a184427484e1132a318407b804b0092023c0468067167a27e45c98a7706160d3497e810726893036096888317d61ea43d3879d077618d43188623077234bc2148e811636303435f84e909b613844ca8c7118c203dc23684ca981b04b47578883005e1ea43d387ab18fe0ed41d788e511d6239c4348835181a27e40268b3d061608940f28c8f9aca0b7c1698bec981b1fe447f8c8f1d021ea43d387ab18fe1e743188623061a159c38f81490dda14c408b933891072fac3d487a7056e0ae459e804b132904b601787a90f4e1eac63f8beb0f3a314c2728563025a27e44418eaf1a5e3a046b288fb081a221446088e916361afc8c682b9167a011c4ca4b1b8f521e9c31a86230d26128c2688c7091f71ea43d386310c560efc28d934491071e9c3d4812d13f21eac3d6866d0466011c4ca87fd8c76146631a862307720e9c9a1412d8a32045c3d487a70f5631fc629856317d6139401787ad0f3a076418681490ff61ff446088691202221c390840d077e04b433682390a5b1ea43d387ab18fe18c431583b5075e0b7c29284a197da1ba4639412d8f521e9c3d58c7f0f3a0c346298563005e146408b81d902921fec46089010e3e2fac27287fd10d2221c20588c311d20eec31a8623074e34bc441861b11f612842968af718e231d409681cf0996134403185a90d26113435d866f163523ee69787a90f4e18d431185ed0bc606d46388c771b5e16a4265488397d61ea43d38c5309ca00bc3d58c7f0ac6045c0ec830d02921ff44348887081a0efc3ce87fb1182240439086310c5614549a245198f521e9c629802f0776188c1d381d115ee4c3c4fc88831d5e34bc28c8d7e91071e9c3d4930f13f2314c01787ad0f5619b411c88fb0f521e9c3d58c7f061a2fac3ce86310c560ed41d782df17da220c6068d69077e04249a248fb8f4e1ea498789f90c460e9c1dd81d115ee314c01792e31ae6146468948838f521e9c31183a70776074457b82d31a8e342428cc1bb03aa1ea43d387ab18fe158c5f5865309ca1e74318862b0c460c3408d8c750aa21bb438f88fb11fe240447e88e7118222ec44187fb0c3610340a58519077e4d162928c72a687134415187a90f4e31c45f58be10d321ea43d38c710f5a2f8435a80ab1a6d4d06474933f91821f9299ec2b909d2039299dc1d103762bda99cc55118e94cde07f854b001231ec0994a758f521e9c1da83a714e911762da845c9cb3396459e533588b6122c63052e186160c3459e804d13f1303627286530ac64b8253ac2f314ea303297ad2f518a54cce2a58132a6531eb43d4932918bd4cc65f587a90f4e19cc0358a76a5f3009420a83d694eb1ea43d392f914ea31d2405c8c110154ad61f8863f0865362e20a805494eb04746c54a5f8f5a1ea4326863f0c8a1a2c7018dfd0d7237fa50cd23714ea297c0af8a18a46f4ad4567815b185d46666da86b91b5d38565f587a90f4e29dc53a8a5f0e7219c47614d9d99ea36bc0c38d6497230f342454b8f81fe46625a6cd9d1cca0cbc70a4a9182be37023a7c7a90f4e1d3a40cc7a90f4e18ac311874b0b5d1f1e3e38818946718ac1d783bb034e2fac3d487a7152229dc3398a3295230eec94d8635077203dc5f587a90f4e2a44339899517c231c403580ab19a12a465f587a717122d345488b8f0d32056c6da496f8f5a1ea462f8691172225ba61bd2370d812c765f587ab0f4e30dc32a8b1ca56b05740ac8af494871e9c95a8a42a65f38346c98de5265b0cbc12652b58f521e9c5f08bd9256a2ec267bc15d1b8125be3d383b9075e33dc13c8947a65a251c039896ea65b01b40378a32a657105402853298d222e4467b5327a63e083a66ecdab08b23372402c1d710094c962af81d7061a041c402c14b100a065a991c0a91a654c86139868aa63f0ed41d3927ca5830d442e2876525821c7298ec07319ed4c6e33786350c560ee41d7806304f2121c5c88c5ea5ab017c96a5317a4c24c5a98cc1d90b8a041496253178c560eec1d781a4a61336bc3888dbc9adb35b46b4483191ce20c297ec1d925f94bde07e928690c30e740a488610fef23f43fb4e8ba6123a2a63ec861073931ee1dd805925ed05a631583bb075e05a40d24beb876a0ebc16c87ad0f4e2fac3d487a70f5a31f43d592b318f54c560ec814b01d24c4e3fb88fd0fc14c461468e02909f2464427530f87760ed43188152a4a7075c0ad85e324a60662986c8c10ff54c2e15686c09ce737d470e82891d0d37c670c8e73051237c2984ccc907f639d297dc06100114bd632b92faa58b0d440cd4cb58dce4b1259bd2f5196a39a41ff8e7096571eb43d38b2b0ca62cda595c7ad0f4e2cac6264e598caa3962983c61b01ca1f0c45e5305a5fe22da981c61b26031fdc47e88ba8f871f0c3f152ff9232203a3e0c90f0f82)) (q (ReplayFast.packedGroup 6 0x314a3a7c74f00111f8e41682028e9f1f9c09687a90f4e1eac63f83bb0c620ed41d7874f1ad210940aa89f90fc623923f3c12d0f521e9c1dd86310c560ed41d7874f084a05544fc87e318e6041c53b931703511f8e28180ff0c7a29d23a7c12d0f521e9c1dd8631076a0f6431e850301fe29d40a989f8825b011405287a90f4e1eac63f8beb0c6a18c41da83af0e9e04b4639855f0fce194c32a8c53167a10c4025804d005e220c4ca89f903b613a4073830d0fc6239c3fc814b0212022a3f3c7a70f5204b463987ab18fe3abc37492b717d904b6723812d0e9e011405287a90f4e1eac63f8beb0c6a18c4329865518a62cf421883cd079e012c017888318c200244ca84e103b6039c3f388691186140c2828c7518ee16d4950412d8e9e011405287a90f4e1eac63f8beb077618d4318862b075e016402f81a714ee075c72386530caa314c59e8431009600bc441804d132a27e4274830d0ace039c3f188e70ff2052c0838105025a31cc5f683cd03de25ba3a7c74f17d61ea43d387ab18fe314c3298e468e9f1ea43d387ab18fe2fac1dc83b5082a391c32a92d11679064640c874e808b011431f81908ff71ea43d383bb0c6218ac1da83af05be0554296852517da27e46b4810918e506463d487a70f5631fc5f587fb0caa2cf40c883b9076a01143fec64d04791fee0c88eaf1bb21ea43d383b5075e323a348cd3b1a5e1c4469f4519861608920c8c1e5008a1ea43d387ab18fe2fac1dd863507720ed41d78191132a03e407b80230d22314c32992e30ff618fc28c47fb87ae023c92c46918f521e9c3d58c7f17d6105420d804b0a324bac59e4191808a1ea43d387ab18fe2fac1dd86310c560ebc0c880230d2206a453b87fb082a106c292851918e63abc6b48cff021a19540358bed167a07bc5c947fb8f521e9c1d7862b077606440118691035229dc0178beb09d2034402283dd0f5631fc3ce8631076a314c02880530ca6158c0a982391b3a102c07e88850012230498d88e9258d1a460178beb09d20ae40ed804507ba1ea43d387ab18fe019c07487e70fc621a447388c3110e1fe43488c530ca6158c2054691805e01143d487a70f5631fc5f5879d077618c43158623074e105420d852518e6157c3fd85191a763abc73a86550a2e2cf430d804d13f24cdc186933b029114663d487a70f5631fc3fd88fb1ce21c443248e76832301143d487a70f5631fc318862b076a0ebc0c88067004e1a4462985191ad21ff4209852511cb31cc41ac6e901151ff63d487a70f5631fc3fdc6491ad914663d487a700ce1a4462983bb076a18c40aa89f901a201143d58c7f17d618ac98b8a77020e31cc29284130a323962348c7a70f520eec1da863102aa27e43d58c7f17d600d43488cc911f6327a0c8c7a70f520eec1da863102aa27e40f2804517d618ac1d781a9032229dc083810518e62fb429287fb00d601b45c98c6103de0f3459e863f25e91fee1df87a90f4e1eac63f8beb076a0e9c64a86910066314c59e83cd19c24ca2045c2d917d901163d387a90c6a0ee41dd804501f22654318808b0ff610c2045c08b0f4e1ea431a83b90776011407c89950f5631fc5f58c530ca61ff46978cbf01a633d23fec7a70f5218d41dc83bb008a03e44ca87fb8c821ff20c8ccd7193e034c684408b808a1ea43d383bb0c460e9c0458af703a2073c0c892f685af11b402e809a81171ea43d3808b14ee019c31a83b90776011407c89950f5631fc5f58631076a05544fc82d7077e1a4462984310ff600cc3318b3c8ff701143d387a90c6a0ee41dd80f9132a326465c80a701522c6c5f08c710d623312348c56709d20ae40ed8653006a03a420687e710d2221a16bc7a70f520eec1da863102aa27e431a862b085614946298c73006a041c64f41918f521e9c31a86310052009c215852d1d16314a045c7a90f4e06443488af701160b5c00446918f521e9c1dd8623074e07440e792f705af024c0488d73172506461dd862b075e04040d2408b8f4e1ea431a83b90776011407c899517d61eb4311805d0102020c2658b930d2231846388675264501163d487a70f5631fc5f583bb0c6a18c431583af005e022c32886530caa314c59e888308520134025804513f226540ec830d0ace13a416b80e9262a1f943f387e3118221a4473886511861fe40a481910a3249840d245198f521e9c1da83af14ee041c0828c7317da0f3416f81ef014506463d487a70c460e9c1dd811703a22bdc3ce862b075e33440d481b9037629dc1ce81910c350b5e3d387a917d61eac63f808b0ca6314c32a8b3d0096265402689f90c6a18c43288429110600bc1dd862b075e019c16b822b0a321a4c3fd81a914ee01ac0828b9303de2fb23fdc06717d613a43d487a70f5631fc4fc8567061a07643ce814b0ff6230447486bd256229dc998806d172631840f783cd17da31cc3748d6885af019c5f587a70f521eac63f808b0ca6314c32a8b3d009a27e46ac812d8f521e9c1dd862b076a0ebc0d482df14ee04145f6408b8f521e9c3d58c7f025a4b840968883181a109468987a70f52022c4ca81db005e0b5c46087e501ce03a46bf88eb10d220d447288e711fe1eac63f879d1aca2cf4026823913f2159c29687209aff019c5f587a90f4e1e7431a862b0d7e1b0458d866f266a39a26b2c22303f61ff216bc7a70f52) (q (ReplayFast.packedGroup 6 0x121c5f6845900be36548d28e390b5e163462e8c5b0ce62e0261cca330c8638d40318c0da34a1b5c71c4a33877201f41d7866f04f22dd400187a90f4e0eec31583b5074e38b4606806100c6346c1508d95034e314c62084430e9228cc71c877f1c6a192c324924b1c3a128c61c4c419a360ee41dd863501ee0ebc33782790f5a25bc62b8e1d094630f45a586971882489262bc7ad07720ed41d783a70c7e193497c8e25249632b412186b92446087c5814c5380c2000c31a862308821344623c3eb07ad303671683b9075e19bc13c8ce90c6a18ac3118e21090e11641eb8c0d187a0fac2644c3d98be1eb43d4898f18ad30367168c3d092a389431f8e1c931f1a545bf867318b101f65ba86350c460ee41da83af074e017402c8e211a362fb471684cf054212746078e2900fa1ae471286410c7a303203ecc7b0f5a1ea45e38adf18de029c4c7807f00fa315c620c677170d303e3d687a908fa1a225f6c6350c46303a5bac6350c462dd402e805917da303e9458bd097db2dd402c8d1b00ba38845f68e251c321eb43d386350c62188c1dc83a71c5a133c150849d181e387421483f9187f2ecc62386971885303e1dc8059074e0a841da83af0c9a1924606d24b181a38d25bacbed1c4a38643d687a90c6a18ac1dc83b5075e0e9c6748c0f1c42120c22b868918be38a413c8b750c8a19343248e2d24960a7471a86b9177a1dfc9118e3900be46925bace251c321eb43d486350c62387421483f918822dd43398c3e987b1eb43d486891c52317c1dc83a71c5a1ae424a869b1c3a1ba45de4c0f97da38943d587a7077618d431583b9076a0ebc1d3806100c603dc68d81a7181e2f446298e2d0542128c70e864d0c92492c71a9223234a38e43bf921b17bd303e31583af0776018c0d383b90c6a018407b8ce917da389470c87ad0f521e9c31883a70882111434487491c5209e471c833b08b625bc63084b91c3a10a41fc8c3d18821ce46074c618c6a188c71684d10efe192471a4c539b2a346c1dd929b1c4a386431a863107720e9c5e88e2d054230e46f2864d1c3a10a41fc8983952e260a61cc3bb25360ebc1d39223234a2a6451e833b02b22e9a5f6ce190f4e18d431183b9076a0ebc1d3863b0c7e190431e829d1c5a38749258e35181a33a461c8e2100c2018c68d84d1244646942518bec98731eb431a862b0c4610d424a84570992120c62b8c5f0d2e2eea606ce2d0f4e18d4311805d00b2016c71084cf1a36488c8d2849d17db2f343bf8e3897d306b43ecc0b3000247843ec4be18c5618c429283b5075e0b7c3d58d611d2e3a947368dd51d420b4c28d871117d12f463d687a707720e9c35a864705352e860eb81070612052a5c9c035056201ac98a4b3d86c206a2162c2c501ed2c6e34f843915ef474c46d4a778bea1e6a217cba123b62f42216c42d0c5e10ba53ac4f30b9218e235fc7a50d7d27e60f0812b03a1265627d80f691f70ab435e48e58ba21dda0d4c1df0351220e1628278906b0d443b3482d804a4bca407c56d0bf213b431c47fb8782137c23047e78c364c140e047e583ae0d0c0ae81968a5b156c08d81468943076c03685c3033505b60eb834d00d6066a0b5c2d3203105a618685670c364c040a3412d80ba1122077c57102a5022e077823500a50116250852d008a016405287a90f4e2fac1dd862b075e04b401780eb0012265404581db057213a40738a770fba06940b5816902da24640ab8c3915ee31dc407836b0bc606fa096c3b5075e1e9c3d48631025a18ac2928c730f5631fc41a87a70f520eec1da863102aa27e4096862b0a4a31cc29683af199235a4083813d14ee361c97b81a48a5b04b401080270ff5128609687a90f4e0ee41d784a10fca008c139852d1726377c67f82591c611f963158635025a1f94241804500c2128401787a90f4e0ebc1d38009256229dc3f3833718721d2c5a6408b825a1ea43d386310c560ed41d7852518e620b4086808a905b1ea43d38631025a18ac2928c730f5631fc1da83af106a35a23f3c12d0f521e9c3d58c7f077618c431583b5075e055c07e81530a4a0b644fc8c7317da16fc1a493248fcb1ea43d383b9075e3184953827917264ca403992b114ed1d3e75582891bf912863d487a70f5a0eec31a83b9075e03ec4ca84a10e9e1e7634482788e9f1e9c3d48c61172601bc99444a18c6a0ee41dd80fb025a011431583a70906122c03084a10976032c32286e98c9a0a72250c66f17d61e9c3d4863507720eec07d899509d20ae40ed812d008a02943d58c7f0f3a18c41d3842b18a6194c59b92c70c8218ec474829d11822f843f28df11ce60fec073412d808a02943d487a717d61eb43d5879d077618d4318862b07720ed41d7812d0ca218fc374874f00b2017c03081a714ee075c3f380fb132a0ae427488190cde4b1c47488c10fca039c99e806d18c212840aa89f9006a041c629928f18e5206631a862b07720ebc13c848712dd1f9e212866d07ae08e4990848689430114374874f00b2335c6b487a90f4e18ac02f83af0776069c53b812d0c7e1eac63f86350c620ee41da80fb02aa327c4ca89f9006600d4036806b167a314c6308b93251e497c25046e98f521e9c3d58c7f077618d4318862b07720ed41d78025005200ac0d480fb05be055453b899517da27e40828d69193e1ba401a8c73079e) (ReplayFast.packedGroup 6 0x2ea2548c4350c56188c2d783bb014a4a6c3d487a718ca0a3424e8ae5179a2f2c5e2897d8e6a2a42060c97d00be469406046918c6a188c323864d099103064be806100b218d431583af00be1a440618dab0776069c06087a70c460e9c19d85af1d4e28645c18e9d09921dfc3248ea49707190c8dd497d8d22030c03e87ad0f521e9c1dd86350c560ee41d783a71a5601740318441088a03dc66881a71a1e1a243a482791a66350c19d896f04c206461978b8d0e662dc2061c48d00fa000c3d687a90c6a188c21a887100b2017c05b80c101862e0c264864d12fa01f421a87ad0f520ee41d7825104f21a242288439111e22d441f824d04960c940c88c66970701f400187ad0f522e0c4bec68b234a25f25dfc45904c231fa4bec4350c560ebc1dd81a7103218d424387ad0f52188c1d3833b0b5e31745df8c61187a25f45278c1925ca306a61ec43518e2163461e4c618f5a1ea46474bbf98ba18d421a862b090e1ea41238c0d177e1cd464a4c5d886a18ac31185af0f5231746388c3d0b1a2e3262ec4350c56188c2d78635090e326464a4c0d886a31c41978c3c9707190c03e84350f5a1ea41dc83af04a209e434484510872223c45a883f049a0c940c88b73a3520cbc62c48718c6a188c5f684ce8d231a4443880611c85263e6d58ea7065e18ac31185af0f52263c3bf8ea50c9637e41448b6b97521ccc5d7498f8f4e2fac52186991845251e170820490e31a4403e87ad0f521e9c1dd86350c560ee41d783a717a20a8469b8d2b00ba018c07b8cd1034e21c43458d3304c2251c5b58749088625bc4c78b8296d7343c3d383af074e350c19d832f16822dcc34d8b6a928f1eb43d3894716961a6c34b8b8690e3018c68783bb253618ac1d7805d034e334403e87ad0f521e9c1dc83a704a209e4344846b08a2110c69187490032350c19d832f143209343bf883f1a7e22d431e864910e234bc693898d87f20f1a348c691181a017c8d2898c98b733ec1308eba98ab08ac0fa4a3399f6116475d498d98ba18ac1d783bb00b2017c0d387ad0f521a2c31a8435090e01f4001862307720e9c19d85af18c231546398a3314820a7405a80bf0c962632519c7ad0f521a2c31a84350c56121c62f8a3316e9315662f87ad18b6305c62a869518c9318621a862b0c4616bc1d783bb034e1eb43d38c3d18e20cbc2c68c1d1852295c6178b6d0d2a01cc67d4c5d80be01643d687a90d1601f400187a70c861ad405a80bf234a263621a862b075e0eec0d388190c6a121c3d48623074e0cec2d78c61192a32644c687330e7e306a4c6c7ad0f52316c5328c5d25ca263264ccb690e7e2e0264ac4350c56188c2d78635090e34146e08ec3233609845b4815f1515318621a862b0c4616bc1d783bb034e18d424387ad0f5230f46308c71065e1634647cc2914ae30b4972897e98e333746d84c61886a18ac31185af0f522e342c691a8971b2db439a8b8c987b341422c8ec2981b1a4421a807d07720e9c5f682a11a6e30f402d91a500fa1a441dc843517da0e9c1508d37187a016c687862b0c460ebc6064c3d8f5a1ea43458d33086a18d43158c3d090e3344144826108b22d0a348c69100b64694348805900b6343c630843500fa18ac31183af074e303619d85af1a863034197858d18391a46630825100fa1eb43d487a707720ebc13c868908a21a44638874b0e920c942c08c7fa4620932638c05f0f5a1ea41dc83af04f21a242288c6104a201f41d38c7104fe0a74125864d0c9620fc45a888f087610e48d4858d255d31c6315805f075e0e9c19d83bb034e1eb43d483b904f21a242288c6104a201f463b888f116a20fc6384c7b802a01e263bc4350c56188c2d7843b087231cc520ca4118eb1a6c34c8bea94831eb452186951756290439f8cf698e736d42c68ece98e32d341264c67a65e0a24632cdb5065e3b3a348c07d086a1eac3d383b9074e01941508d371872350c6328439092a349c31f864d0c92345c69f869105121dfc5ef4c6580fa223c45a883f0496488c68b864b23ca34fa630c25100fa10d43d687a90f4e0ee41d7864317da1ad402c805f04fe09e41258689107e114445a888f087616043a491a90b1a316676c86d31da925de4bb8989015a254261ec6350c561eb43d4868b090e188c6688d2b1a2e34cc323864d08b2133c69b8d27092a30f262bc77f1d49314e05480ab153930363d383b9074e34dc6878d43092a1634693864d0c920a8c69f877f17d61a645ec4b759a0a1eb43d486350c561a2c2438ec308b230f2572c7ad0f4e2b9456f8697153128ce3998c5880fb1eb43d48b7500fa28cc714868908d630340328c39188338e436a8e3098731ea43d3874b02ee1d22606c7ad0f5228cc714868916ea11ac7108c0d1c5a0ebc31a8623074e017c61c8de50c9a192c70e84c91c6a12546208337032131066ca8e210f4e18ac3118e390b5e16343bf8c6a987318ac1d783bb00fa017c0d38d950f5a1ea45198e290d122dd42358e21181a38b422887ab0c6a188c1dc83a703f6469414e8e39067616bc2c6843b1116241c43b8c390efe38d431e86491c4a3874264849507c631943298c669873017c3d38beb1486286434c80c118d530363d687a9146638a43448b7508d6190c5f68e3500be3032519c07d19d21eb43d486350c56188c1dc83af0cde09e45198c391c42)))) (q (q (ReplayFast.packedGroup 6 0x57c37886f3153e2f3c5cf812f039905c676787ab0f4e18d4318862307720e9c26492af01861ae475b86410c7a0a7476c8bc9179a2f1437886f302be2f0c5cd8a99025e1542061c7ad0f521a7c58d8c6f11aa19dc3d940c18c8646ec31586230b5e030432183af074e0cec3d687a902e2093c41f88b5111e05dc2c6843b185230b42288671255503063238e0d0c863b6431d8eb7075e0e9c19d80c1049e20e448388250402081410886f71639020631586230b5e0ebc1d3833b010238e47108d950b1a030c7168c750e62111460e47318c6a188c26486490d231b5c71a444598ea1e9c912873518d5030e32191a0810309fc1d783a706761eb43d48081088a030c344868b08a2025c1288c77111e22d441f824d18ca0a24997864b16e5111631586230b5e3a9c6d58e9d065e0a2463a8df90d221e72061c0810c56188c2d783af074e0cec3d68635018611143988819051231d43ce84c90d22297c6c989738b1a30a240cc7ad0f523aec6398b6d185219cc616479d8f521e9c60e8c230e663082398c7ad18ca091c19782891b62364c320864d0d2246646d28495170d030e040827f0c56188c2d783af074e0cec12884450e62093441f88b5111e1e7463b809701851e763ce843d18e616341448d930c9646a23cec7ad0f521e9c21b8c2f185230b434d86711d751cc63d687ab0f52319419782891b62364c6dc86410c961d5c984919918f1111604083af074e0cec3d68ecf1d860a2470686410c9a1a4475b92af0d722d3460f408184fe0ebc1d3833b0f5a1ea43d386350c620ee41da863b0c8e190c32286b5091a020422286890d16303c138845104a210a411e87311d4e36ac74b8df923a20cbc58a473196e64912222c6430c760ebc1d3833b0f561ea42228ea71b563a5c7528e99065e3a843ab87111869111631583af074e0cec32187a70c4616bc3d48c59018205dc2c68c2f03231cc461641778dae36f20b8c32f2351030e3d48c5f18361ccc60b408184fe1eb43d386b5091a2fb43d480810d121a2c2288251018249145c140c18c862dca040c62b075e0eec0d386230b5e0e9c19d87ad0f5218d41dc8279090e02040608247018605dc39981711866306c33a8e9882ef1eb452b8c29182e19d498e41718f5230f43998c1a818734141308ec2818318d431584870c4616bc3d480c116da2dc45b48c3d0e663a9a060c6350c56121c1d783bb034e188c2d780c118e230341978ea6818332645c08cf71451020631a862b090e0ebc1dd81a70c4616bc1d3833b0f4e206462f8e15017648dc638407d80fa30e48d2407d8186020403e40838f4e01145ec8739176102060318ea70daa3a8203ec3b9018202941d38177054201f400187ad0f520eec31a862b0c460ebc19d80810d16020c02e80f7034e1e742688441088a19344b7819102e20a345a689728f3b18ac1d783bb00ba069c05283b90c6a03dc1d3833b25360a8400187ad0f5225ec221897d051a2904521879d12f228f45d38c6700d634124bec62b075e0eec0d38db518ca316c5138a8902b62db24bdc62b075e0eec0d380a5077218d407b83a706764a6c15087ad0f5225bc0c8828d0f3a21c45e38bcb12f24b9451e48718d2a25ec0548a9e8f3b2d2434a8b44832318ac1d783bb034e319467d8c5b16d2289c036895e81071eb43d480810d160ebc1d3833b0772030405281770542030c03e8dab10e23a7475380651d320a344c7832f1696020c5d24081818202943d687a907720ebc040887100ba11043ce408183220ebc1d3833b07760304052929b077205dc150807d0f5218ac040805d034e2a445218b4114822b945e58bc512fa2e9a5a0c7a91d9e31945b54a4194861eb4520869517a92a460bb80c100fa0a341438ecf1c06192c36b8eca81030ebc1d3833b0772030405281770542030c03e8e9d00ca02044c741918f5a1ea4315862307720ebc2d7844300ba1e720bbc0c1014a01f400187ad0f521e9c1dd86350c560ee41d783a70c8e2fb45e886b100ba018c220844501ee069c344874904f20cec4b7817102ee0a1c0c88973975628dc5d792e512e5064606080a517da1ea45e88063088a1e9c3a48b4c82ef33941308dfe82e30eec052929b02e20a1c5a18b47150a2d045a5815f1b6105c63d48e0d0322364a061c0c1014a01f43d687a90f4e0ee41d3843501862fb41508a9100b630e40b881770d162e345c48c5b051a2dd45e68bcb0e662f125c4c7a718c22e220bbca9100b60304052843517da01f43d687a907720ebc12882790d1211440bb8c19087105de06080a5086a2fb424e84971d0e19248dc4171818202941dc83bb0c6a2a4402d80f718720e9c21a8bed0542030c03e87ad0f520ebc0b8817718ba1a2c40c8b8d18c2316c5ba8c67051a2e9a633c2470e6a2f2a630c635086a18ac24387ad16fe2e1c5a2869714652e36548805b0c6a10d431587ad0f521a2c24383b9018202941d38bed054201f424e8b8d1466316c1438b4298bb10d4548858100b603040528bed00fa1eb43d483b9075e094413c868908a210ec60cc88f116a20fc125828d050e380c763864b23392a4606080a5086a2fb4061807d234a2a425c6c49d092e380c3268e8695230ee405283a7054210d43158623075e0cec2d78a91171a2e9c60e828d18e52e3621a862b0c4616bc1dd80a5253612746398ac7015a) (ReplayFast.packedGroup 6 0x38321ddc3bb0c6a0ee407c802101ed2d06236844a967703fc993497d8c9a190406048778f5a25f443b86590caa310a43bc7ad0f5631b432b8c448e1f01140b892050f561e9c3278e811d563adc74b8733087a222c4838877104a0f9c8f6852705c21c3a59cc63b23b92cd610f820296670bc4598cb9b0f561e9c5e686f317912cbe3d487a70b4e1d220fec7ad0f561ea422281fd0de62ce45998b0d0e663992596c01f07952cae3d687ab16022f2432a8bc696473acc178842e96270ed41d782d50f5a1eac3d48c6d18de4acc5f34b119d02128c75540978f56025a4bec7ad0f5625f2582c7a90f4e0ebc1d38339066e16b43a44a9180fa4b72521cdf50946380a0b8ca9114863a1a04bc09702e22c143298afe961b2cc43298b2296172c2c14382911c592c2e9888de496070f9c57ed19f107102361dd86350772023407b4a91893a128c73e4a43892e3a72520c649074e0ed4178863f07da152c33b84451c8d141e3d587a70a0d25ee1f3869f12e7206443c48d78f5a1e9c61f474f8e9e21e240cc8f311ad1ee68c9886c812f1eb43d580968f6700043dc882a8e9f23cc46b86a08dd30cdc3a54045a40a011233bc9731bd905de0bb8e46808b011462040c382ee1eb43d580c30e6a2c5461886591825030e3d687ab0f52030a0bbc7ab0f4e2fac595897b0cae31420b8c6550cae2eda04bcbdb160619645da40818b52143a022c097010201f40228d1f0976020e2d4844e808b020404b83af074e0ce4022864b02e2347a022c08102ee025c1d783a706720ee414e8e531cca020c31e8e470f521e9c40c86e90f5a1ea402286770e6a2f745eb86950d722f2c725843f0d1119de3d687ab0f521e9c31a863117d62f7c35c86530cee392a374cbb1175e1ccc2d48ba8810702040bb8097075e0e9c19c83b9053a399472987b31cc21dfc2d480828cef1ba45dc41718b5219da04bc74f02e2192c04b474f8e9e05c246ac53115c91d3e3258c588dd32354344417182ee05c4374874f07720e9c14e8651075e0cec03e87ad0f561ea43d383b5169a20645d78bad17562ec4399865517522bf411e824300460024283c50701fe4c7c387481982ee206246ac46b0851223e63a87ad0f4e307c34b8c228e9f0ee41d3829d075e0cec7678e0d11aa2d343d687ab175a2eac8c78655245d05c60b886410c96223a0b8c3af074e0cec0bb87ad0f561e9c1dc829d0dd218f43248eb71d5636bc3a78dfd1d020cbc1278a4317622eac41c82e10d2a241c387887702e11ba61dc83a702ee0a741d7833b01022d3462c8a4115221ba46f64ae587ce2a7e0008877120e1ec2548c7ad0f521e9c5d88baf17561ccc5d4843f0d122e943388e4a8dd31ba414491c294830e9c1da82f10f4e297c3748a411c061dfc63a8c2294bf1eb43d587a7174e2ec45d68bab17321bcc34a8eca94830a247294177810229040bb44458f5a1eac22291fb17f619545fe4a439d6e36bc19791a2948301f4260844f0b52191c1d38643076a0bc41d783390c762d344478a431482025c7064a438c8e18ec03e87ad0f560ee41da8bf517ee19543298b0b17de4b74121922100960322520c6450c86191c31d807d12e603fc00492dd01822c5410c821f1b9a008c6584973a37e3982447c0971d6d11163d687ab16222c4c3298b0c82ef350c32186d71a7d020604083b9074e0ed41d7924c8103390c040844502ee25cc447498f8f521e9c5e68bcb0e6a1ccc906488f87720e9c222864b053a18d43118649099218f408080c11ca6391c44784951c7d25f65968b2f0ca62c824bdc7ab0f4e2cac59d49738c96206246acecf05123832217c7ab0f4e10ba447c7ad0f562f245e38653176510be217888f0de61bc45ce488f8f4e1eac2178c0b0dea2f4a40cce530f670a246f6479d920e2352398cbf517ee195458546e99d960a247044691a40e081233bc07d0c62188c080850f0306070c2a844458c8605de04b8c5882e3149c1f340c398f22cd432c8c4a818301f431a8631085247f421840978dae3982022c73f0e720112040c62b0c460ee41d783a7067616bc04080971c7238846ca858d018238b4061864d0c920a740bb8e34818738b471087a90f4e18d43118e1d099212543ce8c6b0e6a31a2060c6430d21025e31586230b5e0ebc1d3833b0f52030404b8ea71b560cbc0618e9702e22dac04141719d3a0ee41d3829d0412192c62b8b1c81873a741dc83a70c8218f414e81771d49025e06083af074e0cec3d687a9077205c406186890d16114404b8251049620fc45a888f087210ec63b8c730b1a0a7424a864d1b49030e0b880c10c56188c2d783af074e0cec3d683b9018618fc3268649053a020c5a0877f1d7e3acc6de86b9065e25ca061c171018218ac31185af075e0e9c19d86350992030c3ce87a707720e9c36b8e8f0c960a745d4873b1761030e1d783a706760ee4632832f1b62369424a80c32332190431e829d1b7a05de3bf808282e303041d783a706761eb43d483b902e23b0c344868b08a2025c128824b107e22d4447843918ee1ba4957417181823b3c1d783a706761eb41dc8171049e20fc45a888f02ee18fc3268eb7053a1ae45d541778f5a1ea431a862309924abc6108c1f0ce210e20b8c0c11d9e370431586230b5e1eb43d583bb07720e9c0b8863f0c9a192475b829d1db21ae45ea8beb17b6)) (q (ReplayFast.packedGroup 6 0x28c246cc4e7172521c634d887091af1e84960416983b205a2467c7a1258523162dc925291870c4493b48c18ac2351a45ec5bf264922ee94892848107018c04148b98ac22e8245bc7a511f51fee0128d8a8a5b076429645bb8b761fea41ac7a1106922d63d18cb491631e94985486983ae4b123d5c7ab25451c863d187208e3f1e8c38f419983ae06620cbc1d7032d06560eb81948337075c0cd478b8f3e1e2a3c6c79f0f191e1e3cf87868f131e7c3c440e183b60382071c1db01c51c763d1871c81d3076c07440e583b6039235dc7a50d751b063d286c0829707640a5414583b205120a3c1d9028d05260ec81488ecb1e843b247698f421da23b3c7a10ecd1af63d286bc90b321a442c480d90d22032442c8c11161216e4608884902f230440b47bd90b61ef23f7c85b0fdd1f5642d87d48f9b216c3e647d3916a1f4a44dc8e71135224e47388929097239c425484591ce2112453c8fd114d227e47e889e910323f44404867921a219a457c90d115d214e4868852915b2464456480191b220023f6c8d90fd922ae47988ce8fa323cc3e84569920e15a2447c90711891f2e48387ca8db323bc36c487791e21b62433c8ed0db1186e461861a90cb22f430d48639176186a42ec8b90c35212645b861a8ad322ac2b4439d90ca0e723d7c863073900063d780008f7b1ef400047b18f6200020dec1d5037906fe0ea81be81cf076c07341c183aa0702417c5fd13f102460488b3c8f4f1e9c53b47a98f522392162c1e3058920960f1899485af00a416b40ef83c203ba3f2c02b07b1022e011808a8fb7076c99e47b78b721f923d6c7a5258d1e6e2b9928e82eb07740ba479989e64a223cbc31724b503ee0f180fa81eb078c07a40f983c603e20d2c1df034903de0f180f68347077c0d141a183be06820d3c1df034d07460ee81d0839b07740e646cf8f5a1b3a366c7ad0d991b2e3d686ca8d931eb4364477b8f4a46320aac1e102a905460f0815082a707840a947798f521dea396c7ab0e591dde3d3879a8e571eac39547298f561ca2393c7ab0e4d1c963d58724839707740e541cf83ba073a3bac7a70f311dce3d387968e631ea43bc470f8f521dda33bc7a90ee918d63d487728c631734949462b91fa20ba311c7550ea1141e1ce861b24f2219a269c85d073913361ce886910cd111602c80eb013910be07e81c325590eee148828d21a50a96269862109990a7e14f83a305490ee60d68a98876b246442443afa33e20721d3c7b7000107f696583e282ef007c1e4417181a602c2061c02125ed030645a87da811b007c978407d8a620f9a022c3b9076a0ebc1d3807d008a029404680c10c8a18fc3268649054608f4121844505e2008c33b8009020248145858337169a2e62060c08d008a029403e87ad0f5218d4315862301821904323820909a2030c0808083001225f40b88177045607c401580270d162cdc24188d7187628cc74e41778c4618d402280a50182191c268808d0416082403e80c3010605c4325920502ee2cc40808009077619043d687a90c560ee41da83af048a0094010848317c22c4c13981a90d1225bc34b8ebb1712377471641779c6a3b2c14681fc81870ebc1d392050672188c31a8045014a030432384d1011a082c104864b169a297c4478e52818302341088045014a01f431a862307720ebc1d3829b240a0ce406184d1161605dc0b88a430106030410041778f521e9c5d38bcd17961cd473240c3a40a05dc3288445075e0e9c19c8045014a18c4311864301862fb42a8842f169a02060808080888b023407f8a90885f0e9c1da82f10f5618c431186770aa2302c5f886f117ed025e57080a71321023602280a507720e9c04686410c8e0a84217844512fa025c723444587720e9c02280a5011a191c1508b3a885f02343238641008a10bc046864d0c4618d402280a50c8e134403e84450202020c4be817110ed11161d783a7240a0ce4046864d0c4618d402280a50c8e13443258b4d111e46e2217ce25051a3aaa046c045014a0ee41da83a70536023490281770c8a18fc3248a4116162c8a0bbc045088a2c2c3118635014a13441dc83a7053601f43d487a7076a0ebc19c8177010605c45e68bcb174e10bc39a863d16663b620bbc3af074e0ce402284451616188c31a80a509a20ee414d87ad0f561e9c5a68ba717562eb45d88b1102ee1a543798b38888b18ec723442f8e1e37f20fecea51db2263c71a4177808a2c2c521820501832094483883901823a4c2518ece818305dc1d783a706760304632832f094636920bbce1d094638b2060cb0b07720e9c052829b0f5a1e9c5d58bb10d2a093c716408d811a03043248e6081830ee41d38045014a0a6c04680c31616025c328807d0c6a188c268864f165605c422785070181030e3218e60811b0ee41d38045014a0a6c1da86ed05e202343228b0b012e0fb4217408d8e621bb41d383b505e219441dc8045014a0a6c03e86230c9e2fb45828b2f01862d3404085a9089a060c0c080c113f202340bb8097088a07f402b8b490de637d465483ff1695030e02280a50ca21bb43278bed165e2c1439883a7076a0bc41dc829b0f562c740608097088a2c545a486f30186195c60a47318dda0e9c1da82f10f5a1eac3d487a7075e03fc0808677066e1d2c5a6873096971eac3d48c4f0e6631225a4ce39050e) (q (ReplayFast.packedGroup 6 0x391e63a8764967b115c59e83ca9c8707e418b81f49c7f13e43674e3986be37d271ac02304560d6a3e6c7cd007d12268a183fb22690d6e0fa835b03ed1216244862909091f363e688729c630fec1e34c698bfe31a2716c77d0ea538a609e80409c4b169c2874e218ada29d270ec49d08790c5618a872c9c330e0409785fd03a1385624e8e0d887a1f5c0594e098a360f22701cd71194237f60f181e11bf935466c881871aa137f60118dfc9bff061c64d4dfd8456013a0bcc33902f127ce0f181dd018d26c60f181dd03c227cc49980a9136137e616084ef0d9e132415282cd0c02031a160c4ef0d560b043674df58d1e1a2c27a86ce8d9313e43644df18bfa072a6f6c56b1bcb17e41de4ddf800a002c8cf87cb23260f9402082030a4e04ec17081349bbb169c2264dd9a326467c1f286f50405375602c80eb0042111404d836186c206926e6c06108991c0e3818bde82df0c7c0b742fb86ce0bec42f4dc18b8a242c91d88430ece066419782669b7b04a40a94307860e1b9c38e43838bf60e0c38587729b7311ac2254c99843e197464c82029b6b15f40a94b0982a60554416852501fe15342e3850e943715f439649b993722c240838a1a9b63169c22680070a192ede23e8bb6978717242e7850c969b1b0c3464045808a2d325d3c045174d2c460228bc295a301145884a75808a29d2407c045101d18e60228ad0877b011431c42dd808a0ef216dc2dd07520b6a6d7c451091a112a6d5cd1b15e536960ad8a5c9b3b206c0f44d95803e364e95f83c89b17196c597867c9b0f11b44164d7f8976113a6b9c5ef06f24a526b6c3790f1935a6320829c9acb299456c8159182d2da608085ab02f528a65b48a2902b22a2a544c9fd151e05745444d618152029c5cc4d5981d601426a3c1991a871f6c3e188089a7f0c342b3871f0d7e34ee97488fe9a6f00ac0fa4d3380424982697c32f049d34ae01391ac9a4f14c417387e29a4729ec587811b1375347e10882008a9f153c1784d1b985a05645394d17804e4982689c8cd1111343e1308b989a13096c22a8c9e888b00842224ca9803632a2682c01f078d33fe938886299f722ac33e4cf7818202ca67ac0630b521132674cba1016533965628aaf023a26aa567c733159d2d0602e8b4099c309d404c4cdd8ec6141a66bc49719a3482c21c4cc98dde1e2a662c6ed0f1532fe47b89170f1532e6011822b00a931560118c54996b06f43e3861a996307bc13a4cad84320802654c2d303d5327e00f92ec993348244654b99973210e264acc6f0d79323e0d680b298ff08448ec4c798432080a63bc291040131d6485885c981346f441f4ab78e2230224eec9dd02362ada639c7b3040531c657e824a98df4ba448f4c6d80ba11cc2254c6b87f20f1c3c2c87507c51c6e15c84e906a217140eb891311d21d9c3b486bd0d821c6c3c2839c98d31acc3bb40c3857e03dc06180f898cf076c43288630f861fdc07383970295069e2e98357034d319601583d698c30e140e74c5f809a0c740aa4c5d8b5604042864a9f953e0f8a62dc2bf01f5316624a843898af242c42f46759032223441d849d051a19d41254c5188aa0f2c21d8511189f16042864c4ba41e0932624c18700f631163e887b4988703fc8284c418a22142a61ec5110a1130ee2d581010a1d2cbe1288b2e98730e9c4008162986b16ac3a94c33839a033a618c319061e073c0984c2f8ea61d2c2e58be098471c4432e4bdd97ba437a610d20f0495307e27a86d09837116422a8f749833000443591aa982b15dc0a94c13858e1b32607c251165e080a606d2350b21302e3b185b70a0d2ff6934878c952310145484bfb862e090a162c4f705892fde00e851b23552fd6130807897332e644484675887219d434f4bf18f7e23725f7c425170d2fb6288850c8147004c3da409f8146000c04f4beba36607a25f3c7530e920d643bc4be186be1de25efc3150e512f761fd8a9097b7125c48642f98a1a1424002852707b20fcc1f242f585f20e8417a490d921a0f8a5ecc01d1ff12f5e0af80b297ab1d543be874897a714445e8cb3b07952f3e2c08bc58a4e143a5d8cbb10a192f0e2cb85a10c712ee600d9006976f00a41eb4bb38ea21de41cf8776976300141ed4baf96760f1a5d6c00f074d2eae35c865a974f05ec0ef819d0c712e96394866c9743030441f47d58faa21ca5cfc2e704092e663df824a9727009420a83d8971b0c342834a41842e29025c4c28d04952e1e01283d8970700443dd4b81902e0e725bac58108792dce143820496e3465c1254b6b913621925a6c02907b20f5c2b585cf0c712d2e2b78728969347d41254b3da38a10e259dc86b00012ce600a87ba966f0a1c1254b33931e1e32598c3ff07c92cae015825116562cbe10881f49657114433a83d707e6196a591c497239610e258ec13d001e2c5609187f3074d2c4e00787bc96230ccc19a83bc961717641b281a888f711ec1ed4b05801e1eea548c45500260f1a53bc0d300f1297e12d8a438442290600881e894670ab463e4a3186c61de24fcc21100a92656069800d0f6a1f4403c499180b647a24c7c8bf124125f601583da92df098422c867e923300ac0fc490d8872241e1f9845107ad23f63d888fba33e0f92479c459087123c624b83e691df1af4476d2e910c9239e0eb929c8327075c0c948e583ae) (ReplayFast.packedGroup 6 0x74c31b83b703c21d7436891e106522b1c4bf8c2d13ca30ac61487a106a20c342b382b909d228d497792b9099a06cc0d791db8fb6061c0a3432983c607740e98329065a26cc0ac8af115e6255c8ed8aeea3c3078c0e981df03c2295c5398a71128a268c5378329065a476e3d0830d0ace0ae427484cd146b240c475871d0eae1af23aec72f0c4a0e940c887730dda1dd431683ad0e6207740ef865123b60ca4196875d146a3af6538815915e128d64d986ed03c6074c0ef87a3061a159c38f88f711fe240c42792e9099a3af467f91e102b217b42f481b1128a29a453682e905561acc3858a34a3c31a4c0f181dd12ae3a3c1558aef0d522a7275ec69303c6077475e815912ae3a3c26e8aef0d4e2b7275ec69303c6077c4a28e8f09ba29bc3538a688ebb18b41d6872f0e6207740ef91dd14e61d643ae8ebca3bb05642e28af2936707740ef81e1136605644d14cff8f460c342b38cff0e3d476e34981e303ba074c0ef81e1158e25fc6168a5713ca30ac3d085c5061a159c38f88ff12024ba47478c290d4e30742f684dd117d474631b83b72397199c368419183ba077c0c88a18a387039c3e187ae832318b41d6872f0e6246fc8de81909703046417f8b81038146fe0ee81df0e7e1cd46d551bd83ba077c3998da59b4a2b3273ac46d00522d042268e750c720f5a670c01d021a0f2a2e6c3b7075a077c0f18ce086c317341b051bb84b207a28dcc1d703b601d28d5c57702a946a6146869ea34b005c00f8460825f04bc2fe81cca347155c2f2861aa3430c6c396519d88d611328cdc4ad089d383624e82911c19466696583e099d333a41275197889a13ac227518d804a0f52803c82f0ae204ac1d081529db310141108a430cb62076447881c9dab13bc3674e31802638c2767c49d2439258e002800312c511ee014847a9d9711b42244ec78c3e188495a4ded89d62f0c2878ded0a193b0e29083d89d7f00848d64ebb9b7217cc2264eab83c6077c1d686370c5a0edc240809f180609d2603c0050135300e0f181df004e026a2a7c3b303ba0e940f081310a9e04ca576c051004608f2575c1e303c2008402849f583ba07846018aeb023227d24fbc1dd03c2301c576811913ed3a9e0ee81e1135e047456d4e3790fa0f8a6dfc1e303ba03226b8c63303c618dc0f0804f00ae00942144d5b83c6077425d80c8960f16a46864aa787e601424f8c5a71b7e1b546db49ef999a1b5466349eda42e07a24f1c217193d26160f181dd03be00144c2809a93a31cdc33f499d9b460fec6514985887e0322496c1dd03be0eb41d2892c927b0fec0ca492d82022da40bc486983ba078407f93328e8f38dc36a8e2e85ab386c1fd8caa832b18cc0f181df0c5a07847538195127a24b416a810713091d163fb8c7c85ab0ecc67583ad074a0edc0138d4f0042326c0058ea71ab60b5410b8d53044219046b146eb8bde0de40df42d5875a0ecc1db83a50dd6353a0cacceb00420b5464d819500660eb41d98027076e0e946a78ea71ab6002c375c1e303be00045d7881b08a22a9c0f441959d4e0b5400581df03c226746b885bf19d60b540ca815703c207744d681df133a056c0ac89e30e8e27b401386eb13a21d1458389ef1226202c43449d183c2077c4ce81dd135a06540ab815913c60eb41d2833a8dd70ecc1d6862d03c20b7c4e885a70dd61c3c4f7474783c227b40ee89ad03be2674312862d0b5e1cbc3a3874513e227bc2f7837910d2200c405891712261e2c3698b06832b07840ef899d05aa3a9c0058d710b7e06526b8ceab1ab506560ee81df000a000c67582d51a9205ec2d5802707660eb431681e1032a0b7c38789d10dd627ba0cac2d503c2077c4ce819510121f0c403889f10064bfc6a481dd135a0014001800b0a3e182430a8d71037e0e3c0724d7183ba077c0bd85a91abe16040f089ad01524872583c72f0e8a27bc4f4c3510ec90b5616a8ea719d6009c0f081df133a18cc3168b07021a14944f44b958f920002583c3b3075a078416f89d0954f094404f4a398c661894325864d0aa10b567538e3b19d6000c002802700420b5400581e303be1ef40008baf10e6206c22883c9013e042412881ec85ab0ecc0f181dd03be0edc0f08ca5027a00cc6b8813105aa281c50f823b040e031c75d8a3885ab07840ee8ca5027a35c409880330766078c1db810505aa2c1c553823b040e031c5ca8ebb814e344216ac3b3075a0b5275bc36907393ace435881b079204240f54eaf83c60784108803300ae324a6c9c107020a364a755cb3b0791261629289849d4f00a46754ea5880a0fe465b4c6989e231a273bc4050e220f2473b865c9d43009c13881f89d3b0fec693495592aa0464499427b9bee0b9c6bd427784ee0eac13d4e99892e2b9274bc055009e15b427d83bc9d27128c8f54e8f857213a435f4e8b861a159c0a4931301cd3a1e053837503810af618882bd040e090a740c60303a139f6137826b05b939de95e88c89ceb018425d844a9ce7130422547ef8fde21ca738c13d021d33de67b88da9cdb21e41f14e69804639a418c81f69cd3013c4128cb89cc33984732ce65093a128c8a04e65a2a6125c8a34e619fb23f4424a8fd298d30afc05e80f6870f0e1c6344e5980560f6c2268c650ae617cc2e384ed077938862f88e209ca71ae433e4e4b88ae0f1a630c5fd18c1))))) (q (q (q (ReplayFast.packedGroup 6 0x89613e819103c227940ef8a5703c625fc0ee8ac701be18cc1d981d3075a18b4112830905fe2c5c5f991d10e0230a450c84e90ef21ca40b78d1b0dda30442e285651ae509f60c881dd158e077c1d6862d0f4229ca112c19116322bc42c581e113ca077c52b81e312fe077456380df0c660ecc0e983ad0c5a0edc1ce885f18fa4cfc46b890b0c5630445388b1700661de43968d1b0ca219942e28835044a30a40f284e90ce603a45b6806704f929c60c88b1915e2162c5384b1983ba2b1c0ef837906e228643808bf295e3077c0c88a5703ba2b1c1d6862d06a229ce3bc8d1a94e307844f281df14ae078c4bf863303a60e7446b816f1821235e986933f0aca1d522c5c1e312fe0ad415c8b1723a230a20c8c0df03c607740e981df136606440ac834312ae162c30486170ab615942b38ae915aa2bc4311875f143220c445484cd056a0ae4541875b15dd22a631981dd061205bc54148318c660ecc49187e18f161bb4394475f8c660ecc37f87288c4707740ef836706da2ad43808a188b1707740c8815903c6255c1a189b301be0ecc0e981df075a162c5418033056a0c243af8a1911522bbc3d284e90a6e0d9c55a870115e21954311931501d204143f08aad0c564b6c28c462386120ad401981dd03be0eb41db806700d6061c544814b04fa1fe40f288310a3114de18482b500660e7429b933f0c4522a60f181dd12ae074c31b83b70d9a1a9c3b08add019a2a7426e8c5306d232148e1475f93660c240f181dd02b2255c15a80330686074c31b83b70f3e0db429b84cd073a061c491933f01d2182c274878d15de1a4c366458b83ba06440ac81e312ae26cc06f81d303be0eb4316858b0ebe0e3417f830d156a2bc48e88aef09d21c0450c884f0dda1c1457485e70f16248445f877923b9213e3198bde8e0318cc3808bde8ebf06440ac81dd01be077c3af836706da2ad450c878915e6213c174c625074a0ba2427c1dd0dda1c0457886db11ad1e5e1db83a505391e261d6862d0ef11d8631b83b70d521b323afc19102b2162c0f181dd12ae037c0e981df075a18dc31683b70ebe0aac15c8a9d15de1b343ad86930d561aa456a8add14321d4c27385eb0e621e348ee898e8ebf06440ac858b03c607744ab8343136618cc0e98c7d073a1fdc99f875515aa1d7c0b78af08ebf06440ac81dd1366078c4ab81d30b160d0c63e87f7073a4cfc3aa8ad50eb62bbc2668915075a18b43bc81910686056406f81dd03be477457988350eca1b9c3398aad0f2e2a223adc637076e19a43684755806a139c3a2c14b0c47061c074458b83ba1e943d18aef23a22bc20c8c1df075a18b40c8877914e514de01982b50e8a052a183c02f086106460ee81df14220dac4d98345032229c418685670c461e840ef81e3128a077450880df0c4a074c31b83b7074a3b041838773143217bc29b86510da229bc15c86b917f914de0ee81df142217bc3d081e3128a074c29b8a6f057213a4266850712061d84390453783ba077c50885ef0f42078c4a281d30c6e0edc36686930f1a2474490892324e2133439082ab0ec228fc45f86ab09ba29a2183c7a103be078c4a280df03ba074c31b86ed060e194438f88f71206245c26682b105560ae45178a3f14de304c35486930f122862183c6ed01be3b043d081df03c625140e98637076e1b4475a8a6f0572195433984cd144228bc48183070f2e291a0c8c755136618cc1d981910e9a1cb406f8ec103be078c4a281dd0a6e29bc33886731aca28bc2c28ccd006a00cc530866b144116160f186370c5a07842c2866b084a2c64027458583c60eb41db81e100ae014411c92e68a6f077c0f1894503c247443328a210653015c0198ccc83231d5431283a503220ba63a8877283230d143d081dd03be28441b581e3128a26cc06f81d30c6e0edc0f086ed0e021bfc525813702320bfc6c687910d9a29bc15c84d3109e0ba206fc62503ba077c1d6862d074a0784397873103221dcc19487010dfe04dc06f858b136614dc0ac8d1b14da1614525453783ba078409b862d075a1cbc3988af3156a2ba408e85368b1707740f081370c5a0eb43978731158e30b46138bf30b0b047c29bcd810eae361206fc72f0c4a0e943b986ed0eea18b41d6873103ba074c0f085850b160e443ae8da50f42037c0ad89ab19ca2b142ad8863114e14da06fc7a103ba078409b81e303a6077c502893b1492295408c82ff06e2156c29b8d81115222943af92b909a6212406f8148872307740ef875a8653064431683ad0e5e1cc40ee81df06520e443adc15f02ba1ce450b43918e5e18941d287730dda1dd40f181df14b60e443ad89ab02b624ec27484dd14b21a9c528475b8eba159c186862d075a1cbc3988da50f42162c2c281e303a6077c31b83b719fe22fc32889010da21c743ad8507146a056c49d82b914b128d60f181dd129a0ae456443918c5a0eb439787311b4a1d7431283a50eea1a4c3b986ed146a0e4252dc1dd03be2b2c0ad8a5a9b4b07740ef8da4946b078c0ef89ab02b60dd449d8a3709d21aa452c49ab83c607744a684e909ba2b243538ac08ebb07740ef81e11336056c4d54391871e0e341c8858b0b0a07740e981df0c6e0edc2b38cff117e194448088e90da21c743ab86bd1592056c52c43298e5e18941d281910eea1a4c3b986ed0c5a0eb439881e303ba) (ReplayFast.packedGroup 6 0x18941d6862d074a178450c862b03fe06440af815d03ba077c2f08a190bbe1ab45054225832207fc0ae815f03ba077c31b83b70d9a08942f085df14321a9c5054225832207fc0af815d069608940ee81df0c6e0edc36686d10f12285c1a285b70f4219440f1893703c2265c06f86330766074c45f8863122620cc44087650652281c01a840d077e0e2c50a91d10e52015c66687910e990e2e0ee81df0c6618b4372852514190ca60ee81df0c6e0edc3688789142e19440f1893703c2265c1d983ad06521d6c50a89fb0dce00cc15a851925b628021a5c1dd03c2077c4cb85650ace281c1948a14844b07fc0ee819102be05740ef8637076e1b343c48a17068a1e8434981e3126e07844cb80df03a6182c26e84e71416281c2c286ab065228644ff8a1506da0aac1868bfc83ff064406f81e303ba074c0ef83ad0c6e18b41db875d03fe28144a6822505d2296c186834b0c1613a426e8ac915821b342c286ab0ef21a4c50c8a951b4a0ddc155835117f90d2e0c8875d05d2296c2b3830d044a07740ef81ff140a16e40f1894d01be074c31b83b7069628642f088bf0c36248497792b907161b34349878d071e1d543398abd00661d6c53e438b83221d741748a5b0ace074c0ee81df03fe28142dc8225069628642f088bf12262404490830d01be0eb431686db0ce21a4c3a9878d0f0e1cc41c587110eca369236dc6ef0e3d19c60ee81e303fe25340c8875d03be28141748a5b0ace08942dc81d3069628642f08ac9117e037c1d6862d0ef207740ef8a191b4a1d3438d86b91d990d2e0c8875d05d2296c2b3830d044a07740ef81ff140a16e431281d3075a18b41d28671117e24041a587770dda1c743bc86db1b490d2e11281910eba0ba452d856703ba077c0ff8a050b72074c338861b25724bbc45f8901061a078c4a68637076e1ab456087130da21d843288789152a1c846d282ab01561b943aa80e515860d2c55e471383ba07fc11281910eba0ba452d856703be28142dc81d30ce2186c95c92ef061a078c4a686330c6e28d431d87550ce62af40178645086119ce95c92ef0e8919c60c881dd03fe177c56086ad0cd512e60ee83e909722af43298e948cd718941d6862d074a18ae3ba87790ea1161631b83b70d4e1b32112c1dd03fe0eb431687a104490d2e0ee81e3129a077c50286370c5a019c0368b91157d0ca631b83b70cca1b42174c633076609f6396863d0e5108963bc8acc83ff0eb4316877905d2078c0ef819102b624ec13e8a5909d20ae40ee822514321e7c0ff85e30eba037c0e98da50e9a16dc7608ecd0ce619c435c8a27149e3ad41948a5b061a159c28388bf0ec62404390432983c6077c49d8585199a00d40198a4d0cd62872174c1e303be06440ad893b04fa296427482b903ba089450c879f03fe178c3ae80df0c660ecc0e983ad0c5a1a4c3c6891f12424ba435f86510ea61cc46d285b7117e159c3968a5a84fb07740ef822514321e7c0ff81e30322056c49d85e30eba037c31b83b703c21b3436886930ca21e243c68da50e9a247449089230b6e3b04938827d14b647443328329143909f60f181df1276074c18685670e4222fc3b184dd099a294415586ab146d08960ff81e303be06440ad893b0bc6037c31983b303ba074c31b83b7044a296436687610d4e1e2451b8a51019a0ba46d282ab014e13746988d410f421e4469e87291a72296c389871519b908960ff81df0322056c3ae80df0c660ecc0ee81e1044a09f41a58a5b0e021d7c5248137023236343c8872886971a4c0f181df02b624ec51b80a709d20ae43d285e30eba074c2b382e9117e212430d884d11d24bfc97782930d7e3a1c07386550232080c01887b284fb06440ad81df03fe18941d6862d074a09f2112c1ff0322056c31281df075a18b41d2822504fb1ddc376862b14b609f40c8875d0ace0c340f181df02b624ec27482b90f4a07fc2f181d3075a18b41db8cff0a0e195450e87791b4a0d3c1a58cb1148918ae0f181df02b624ec27482b90f4a178c3ae81dd03a60eb431681e10e021d7c524813714aa046417f8d810ab61de46c28c0b1b4908960f181df02b624ec27487a50bc61d740e986930d66294405482e9044a296c380875f1492295408c855b0fcd08962b3822485d3077c1d6862d04fb16dc3bc8a5c844b078c0ef893b09d20ae43d2863303a618dc45f88490c3623a444c92ef0d7e12ac07386510ca60f740178431149907fe0f181df0322056c49d875d01be07741c78379036606bc1ba8371143228dc52487610e02296452d84e91d1600cc01887bb143a20ac3c4820703fe1e5c705879105d106460ee81df03222b1c3158c29044a0de41ba8a190ec22ea2112c1df0322295c0ee8ac70c6e0edc3158c290d9a1e2468d83510b8a1a4c0f089e5044a30ac2b3830d04fa078c4bf80df03a629cc50c85ef0f1a248449188bf099a13741558c1d0d562ea2539c637076e1b340f1897f03ba2b1c0e987610d4e2ea460e82ab0bda13742834a718bde35b2315c1e1032227941128c2b04fa077c52b81e312fe077456381d3075a18b42c58a72836f06dc27482b90a0e0e740c5818f267e4c343ed81ad028d06de15c81b68b170ae42b3830d06a2162c0dbc1b7036a06c41ce933f261a476a2c5c3510b8a13a415c8567061a141c30d81b3035e4bbc3ed818702d1)) (q (ReplayFast.packedGroup 6 0x28640c587e923ba1d348df88351226242448b818f0bce2ba4382884e831f078c0ee866b02de05644ab81d3117e13a43c588ef0dda21320c5c3ad0c5a06263a9870e82db078c0ee866b02de05644ab83431366037c337863303a6077c31b87af099a217c1ce884511264ba448a923b261a235c56a818f0a6e06240b6850723ba170c0c585bf1aca052c5738681005e0f3447784330ca2247a0b6c66b02de05640ee8a8315aa078c4ab834301be19bc31b83b70c0e06cc35e88ef0cd21b3c0b687e90ece064435386a918a62b720b6c1e303ba19ac0b7815912ae0d0c4d980df0cde077c341868115122b64035826902da11848d28d92836702940ee866b02de056431286370d26129456e83eb09a106260e9816f0686217c0c784cd122a1ebc97487c303c60774335815912ae037c337862503be0e940c480e50c0e01ac0368a891aca1a1c34287e911de1d9c377872f03221a4c3ba418f83c60774335816f02b2255c1a180df0cde077c27184e91aca23bc34086850fd22a240358dc083131ebc28387c3031e03920b7c1e113ca1b9c3b185670f46185c0c481e312fe0774563866b03a605bc61482b909d206dc0d981af06ea0dc47458ba90ec200bc0198035162e304433182bc82df0774563866b0c4a077c31b83b7074a05bc1bc837514322ea435486cf069318f43bb416f83c2279437387630ace1e8c30b816f0312078c4bf80df0cde074c0ef8637076e1c0c32886cf069213342c5891516da01ac67e809f0d021fa42e28768869307844f286e70ec6159c3d1816f0312078c4bf81dd158e19ac06f866f03a6077c15882ab16da2ea41a486850d521fa460b8a190b8a1da427185ef18e91c0e3d1866f119e1c8461689030d0613341588b6c8dcf185c0b7818903c625fc0f089e50cd6037c33786330766074c58c8c910e5a194448f8c290f56199458b80570066331a30bc1e113ca0c343b182ff0ec218cc381416f83c22794319816f05fe0c343b087030ec505be1d681e113ca0ecc0b78105106505be0f1897f0dce2db4158818903c2279433581d302de185c307856702da1d8c4058b19073905be0f1897f0dce2db403582b103c22794335863303ba077c31b88d9182205bc30885c30b7e4c546b28c25005e00cc1e69265162d05be0f1897f03c227943738b6d11b2304403582b103120774563866b0c66074c0b692fd100e202c01987f7162e051c0b781af0ec61e8c1ce46e783c625fc31983b3075a0d243f4858b056a0ae458b8c290f561d8c373817f17c9162e1a487e90b8a078c4bf81dd158e037c33786250c6e162c6148685182e138c03689870f86224c072845f014a029c05484351752307435584ce930f078c4bf80df06921fa42c58c290d0a305c03681e113ca0ecc1d68809263220ce16c8be48b1717143d0818903c625fc0f089e503ba2b1c33580df0cde18cc1d981d303be162c27487630e5a2c6432887ad11d223ac974933f099a20cc17f8b170ec205bc3808c11143215942f78864869306240f1897f03c2279406f86830d0e30a460b806d0b860d24404819b072604145f2439387660eb416c434983c625fc27482b901be19bc31286370f86224c97487db08be1af4052849d086a1a4c2678c1c831319ac06f8393072a0d340c6834903120d445b68be5185a1a0c614898703c625fc27481e113ca037c337863301d24c5499f856711d21d8c36086512341261e5b68be503c625fc0f089e507660edc0178033006a2c5c60881ef24cd247e15c84e9186d24760ef81e3128a295c33580df05620ae4517868311dd23b627488ed0f5923be0ee81df14de0564577484d83ba077c3358625074a1dcc50c863307661cac4d980df03c6078436186670cca015c426877f006600e44c3484d83ba077c5108159150520ce019830901d20634266477f999a332c3bf8cc28ec719ac3b18c2a8fd319ac0ee81df1b551e261b6878a8f0f04543f480008ef30564523476383ba077c75e47618cd607740ef8bf3155e056c524475b80ba11323a2c7530e7318941d2864b0c8e1dda398c5490a1d1c6e31d872c8e2b13042274713876e0e9493a46a58c6e0edc1d286a51ad21b3a377c2b90d791b9615c84e911dd1b6e2b38b8c8ce30174239844c8cd707740ef817d1b31037e0ee81df02fa037c6cc462ba5de22ca2c2c1df03c60b5c319863703c2356c6ac804f047210a228cc03516cd0e2e6cf86330c6e267421581948697478c21c4329892e0a1c5cc4225893a0a345cc41ff861a159c94f419183221ce439a8af483232b3c56340df8c660ecc0f181dd03a6077c1d6862d03c2037c0c881ff02be05744cb8937044a284c3d282b909d20ca41a58693071628643a9836d0e621e3450b891f122e16dc97488490d7e159c328872d14290e2e0c881ff02be05741a581df03ba08941c58a12871f242c3b3438b83be078c0ee893709d20ae40f089970c660ecc31d86450c8e190c35786ad0e5627fc0668a0b142a02ac69e8d251a5a345432986551bb2349c3d880311d150d2e19481df032207fc0af81e303ba057449b8225142613a415c87a503c2265c06f863307660eb431687790cd6285c3a88a190b6e0d147608ecd06da1ae41a58eb50ace18f43948a14869707740f081df132e18cc0e988490a0e245c17f830d0f16280c50a86ed17bd0ca60c881df03ba) (q (ReplayFast.packedGroup 6 0x369454a834d0ece0ddc62b41898cd600c40ee81df14320ba42f08a050b7203643ae85670f46037c33781d3075a18b445f8913106a06246d242e9875a18b4397870f2379081e0ee81e3129a074c3288669040d06de01a84e70ce6186a0c7c03103ba077c50285b903c6253406c866b0eba0c342b387a301be19bc0e9818f036e1944330820791da2b220dbc1dd03be28140f1894d0c66074c31b83b7036e2b2436781b30d2626ac3548ac11092186c54a889925de4ae433980ab09561d5401783dd08622af20dbc66f0c4a0ecc0e983b7074a13a4372861b0d2619cc3bb802f0c96090a0c7c1dd0cd600c43ae80d901be19bc31283a50c1616242ef85dd15822b140c781b3159206dc0e0c7070eed06de0ee81df140a078c4a6830d0ace18cc31b869309721bbc47488eb11ae19cc1838abc836718dc1db86a70d9d063e0ee860b0cde19440c786c10cc22b220c7c6510eba0c342b38625074a238c938871f0dda05be31d877681b319ac01880d902ba07740ad82e915950366018866b05d20362070c73f0f1103660ee81df14b6057c50a40318cd618cc1d981e303be038452b894500620ad415c8a2111de03643d5876281b3037c07080310cd6077c52b81e3128a0ae447780d9056a28841558a3f072e077450881e113460ecc1d2856702de052408b81190236292c53682070e1a0bda0b7c0e1006224743f481df03c625141588a2f01be19ac52b82b911de1a1453285c109c60e541cd81dd142219bc0e987f50fee242c43187670bda05bc534418b835a06d4981814881b3077c0f18945056a28841558a3f056228bc0f089a3076618dc1db802f006a036c06c8a610cd2091412186cf04e20a64667403183be0384018818f014a077450881e3128a029c51f80a914d206440c541b18ace0c344304191876e0e9435982a0831f00c41d6862d031e1cbc387418f83c2077c07089a303c625140c78033144200d4530802f0c660ecc31b83b70cc64aea0c7c6330766064417f81df03c603844a2818f03ba28440f089a307660e94745811702320bcc525419183be078c0708945031e039c3ee891714ae0774508836b03c2268c33586ed03221d8c7458119023606c45258a6d0f161c2c50c419180621bf40c54031831e077c0708a570cd60774508836b03c625143f481910c0e17042de8d6514d606cc0db8a190e9a070401880e70fba0c5448b8cc4806307840ef89a303c6251401a803114c22ebc1e68e78862b077c0708a570fd20d143d081dd14220dac0f089a30c660ecc0e9933f073a0c3417fc7290ec507060db874d03ba077c33581910366038450881e3128a189431b80a5035a02a46c68a69038221a426841c181c2077c0ee8a1103c625140548a69014e28fc33581b7143206440d9818f14ae037c33786930d5629c464a88ee836f077c0ee80e11422078c4a28625074a06dc53481c1014e28fc35987970e8a1dd20e0c0e103be06dc53487e9032216f453581dd0cd617046b2860714ae0d143d0818f14220dac0f089a303c625140e98b8114961c043b1830d0f5e0e743e1881701ce070401780350236298453683e90f3506de0ef80e10fd206442de8a6b03ba19ac2e08d650c0e295c1a287a1031e28441b581e11346078c4a281d301522e0452587010ec60c343d787c31136039c072802f006a019c53087990f3610d41ee84a683671fa40ef80e114ae19ac19787591c5d06460ef80e114ae1fa41a287a1031e0774508836b03c2268c0f189450cd6074c0c88735143205bc53480a90bda2e0436d8a4b0e021d8a0b7c72f0c4a0e940ee81df0cd61fa40708a570e6a28643b986ed0eea1a4c31983b302de1c6c8f0419183be038452b83450f420774508836b03c2268c33580df0cde18cc1d981d30ece242448a8917099a0bfc1868a4b0ec61c0450c85ef0fc1063e0ef80e114ae0774508836b03c2268c0f189450cd6037c337863303a6186430884e309d213746b288ef14d21a1434087e9069e05bc3b38915099a0c2417f830d1442292c3b18667062905be335862503ba077c1d2872f0e6a05b650c86a70ee9038633580df0cde078c0ee816f136605644ab818f032205b41c6832d06d2188c3b1856703661fa48ee8835121e244448a87f70f8606dc0a586730292061c08184dd17d203820dbc66b02de05640ee81e312ae26cc0c7819102da0e3406f866f065a06cc8ee87e9106a244c46b8ad512224ba41b48a9d06ce2ad4017803315060af432886690f5a23ba0d9c66b02de26cc0ac818f032205b431187630ace07740ef836d14320da454e8367156a0cac0f189570686037c337862503a618dc0d988ef09d206dc544868715b201b42e184a511d24cfc44a88bf01ca117c24d80a5086a2b7435984ce894b078c0ee895709d20edc1d286c10dde19543498a83040e0a720dbc4e900d6099c4238843267e238407486c1005e00cc32882bd150506ce0ee81e312ae077c340868315b2027c0368ce68323078c0ee866b02de05644ab80df03be1e943d088ef15e61a043418ad9013e01b4641418f83c60774335816f02b2255c15c88ef05561a9454e416d83ba19ac0b78159068626cc0e981df075a18b40b686090ab6159c2b28ae90ec62b543af88a914321334418872f0e1e46fa0b6c1dd0cd605bc0ac89b301be19bc0ef816d05fe0c3455a87630e02) (ReplayFast.packedGroup 6 0x171c2e7844c8d5f169c6ee86ab9bda113a353c47107791a9602e85a71bba19c42388be68ce7061412880a08cd711441f98bae8ccf076436d4623802639da30cc7a511d906c60ec81b08c2f076c48f41ff83b207fa305c5771611170602d8ba68b0b008c2c245b783b233fa2d9c05d1ce9162e26c91a28a6f08ac73444b9803e3aca17dc33f05f512ae72c844a82d31e8c0b441b3857206ca253c017237512962358eba8937001c4c24461801a29da22fc0211ab1117626b845c81b3159c06c439589d21bba120c5c513d108fe12083b1047d0e462108ec2871b01747654379862636f21bbc261049504be1c0812e869f01846ad432d87123a0218ec32114350c561908db4860f15ec62f40918ba6024217fcdd90cb90ba6009840507910b0618e8152857713c407b41c187f234120dbc4a305221a420d9c4e901ca4d0437741af8a620f920c8c819104d063e2b186530e3d062e2e5870e83130aec14d417f804e09c40fa416f855a1afa0b6c46307ae13b422540df8c4a0e9431e816e81b30c3438f403183ba077c3358189143200c40b6815f02ba037c06c85df141617745078625074a1ab40e040df875a18b4397870f07210366335803102da05740af81dd03be03640c48a1906ce280c1b489ff0d5e18941d287090eed03660ee81df0cd6062450c80d9006205b40ae81e102be265c186856703c624dc3d180df0cde18cc31281d30c6e0e940c588eb031e2a241a082b102fe18442db85b50b66285c5048a0d0d02284c48f86bd0ca2194c3498a070eee0f34324842882ff245433781dd03a6077c30d876702fe285a0c7c1df03c6077449b81d3031e186c27184e914121a14509418f83ba077c0c8418b81b219ac018816d02ba07740f081df02be265c18681e3126e1e8c06f81d3031e2a240c581918b6e16d450b86871411062e33581df03ba00c40b6815f03a603643d1815d03c624dc0f08997061a063c54481891432159c06f866f0c4a0ecc1db83a50316285c0bf886525d21a0c50982b90dca23b40db85070d2619444fd833f0eee28040f7864b0479063e1a082b10999062e06c866b006205b40ae81dd03c2077c0af8997061a159c0f189370f46037c33781d3068a1d9c266891305720ac445f8a131512138c3428a0883130364335803102da05740ee81e103be057c4cb830d0ace078c49b87a301be19bc0e9873f0bc20db40c48a170b6e0d143b38913122a22fc26684e309d20ac45048a130d0a2a220c4c16d06da00c42f0873f01b219ac0ae81dd03c2077c0af8997061a078c49b87a301be19bc31981d30c6e06242da85b314122834340868714262a2415c8341123e133432886531246281c3c6878b079a1a54378842914160fa4507418981be19ac018816d02ba057c0bf836d0bc21cfc06c81dd03c2077c4cb85670f46074c4248917199105fe0ef81e303ba24dc27184e914121a04509416d83c6077c018866b0312056c49d875d02fe16d42d98a5302da00cc0c58a1c82db037c335803102fe16dc6d2818902b6077c2da8a4f075a18b438785b314a6078c49d816d14b20364337818f014a029c0548a3714a206443a9418b83be293c0f1893b006a062c3318a4c831f078c0ef893b09d20ae4319862d01ce4cfc47487ad0ca614941e68a4c8317078c0ef893b0c6618dc017803524ae29320bfc1e303be00c4335818902b624ec0b68a5909d20ae42f180d90eba0c342b387a301be19bc31983b303a618dc1db82c111da186c50e86510ca64bbc526817f005e4aea0bfc18b01cd05b60f181df006219ac0c4815b1276178c06c875d061a159c3d180df0cde18940ee81d3074a0bfc0b68a1d031e186c43288bf25de224c489817f144e0ac40d98a4f0d0206bc6d2834f0e5e1ccc2838a1906ea1dd43548a3682ff0bfc0ef866f07660eb43418da5116a05fc52241b383c6077c49d86330c6e0ac403780e908c200bc01a83bf149a19a421941af85fe19bc0ef86850d020d3c3b38da4831f00c4335818902b6077c0b68a1d03c624ec06c875d061a1e8c06f81dd09c613742738a4f14a229343428669144e06cc1588a1906f20ba40c7416d81be19ac018815b05fe078c0ef893b0bc603643ae830d0ace1e8c31281dd03a60e9416084e309ba293c52886811b4a06bc397873302d906be0ad81df03c624ec0e9875d0bc60bfc16084e3149e1a046d28685069e00cc15a866f031e1d9c0d7890f0fee052217fc1df0b6e16d46d28681149d0b0601982b50316081e30d92ef01cd063e0f181df127619bc0e9861109c6293c3428681069e369426689150ecd062606c866b00621d7418680df0c66078c0ee81df0c5a2534502818f14fa00cc1038a1903120ba427184e9157e2b24342868115121d341a6806b1a06230423e85251585081e0ee818f14fa078c4a680d9006219ac06f8625074a081c27184e913562afc56487750d021d42103c75d03ba078c4a68033056a077c50285b9061a159c3d1866f0c4a074c1d2867311d6186c2ef8ac1036e2b240d986a7069106de32a87ac831f07740f1894d0cd6037c0ef8637076e063c51a82b105562a2454a8685157e138c0c486610d521b3a0c7c03103ba077c50285b903c6253406c866b0eba0c342b387a301be19bc0e9818f143217840db8abd040e0ba40c484e309d2137455f8ac915821a1434082c11512)))) (q (q (ReplayFast.packedGroup 6 0x2fae2c6843a899b133443b4bbda0fe1b5483d408b8116192431f8ba9a2c21b4c8af4b1b9fbe1b547ed4abf984a4152533c63f21411eae1be87768f431754245467987960fbc61e408b8cf2022c364c6452041022e33c808b000e1934324900d14ae409480286d70512409c5cf85a7104e113c40c8abe814720ec0514679811619143248c170c9203fc326801d000e1ae40d08c1908061b5c82b8bd5222106866ee84510341126620184858da61b5c8ba4403a2ee1b548b941a18b4e113c24683ef0a1214443d5408b8116406c22a8a57022e19443378005077e04047fc8fef15ba3bc4322864d0c92408480282f5204a1ae41738a9d18563e6c00c8f330932403420b86c903422ffc30e84808803409412fc6d32045068635c81011fde115408b8a9d17aa0a247cd801900262c6c79987a11de1022e5f58bf30c921934322801d01161154002916f21d2310c61582e70f622ebc8c986570405022e324864d0c8a115400e86510d722ea41f984050802100c00e81010116296c83e906517aa419a045c0ff0202115433783bf1852097c77a903b20860a2458d849d1f46022c24c86cb143612145de8187053a299c1cf81a084bf1b5c3698455003a00146158deb1bce097c867449981fe0404555425f88aa00743de8bd11122234c28b84390cfa19e424c825f1c8d30ae17387bd0f62234c8c98c0f0cf930a600e800521da309e5f2910e984b1b5c82b4c1d9fba1b5c7ef4c19a1de1b5c8764c17a2de3046369916c981745bc36b917097e7007453986450c9a1924852908521522f548464beb803a1914326864914b2454c871915717aa44125f2c2890fba1ec412891931a3e07d25f1d15717bf1b4c8aa4bd585121ecc5cf4baba2b21b548aa4ba9800a0f1c436886f111e22ac6c54ba7a41e463a5c6c0ff20952e0622a91c696cf0ba458ccb1310e52c5e10c8ac296130d4c16c47a1891a1e8254ec1ad093a2a7257ac2e720492bce0808fa495e30a1c5f44add80262b72577c6d321512ba68758ae78da643b256ec405175d2b663698fdc95ab1b548a64acfa46619f23f7c01f05a6146c3f74acd84b6092a528c25114a11fbe22b87ee95971234564c28d17d12b1e2028e28903b20745d54ac5851a093a561c7b318ed2b0626184b307792afe2469280957b0a1c6564ab58b5a1132557c01d08b6061c3ea83ca929b1eec4a6484f909e0f2a54ec29115392ab624e8b1a955729f444c4aa5a21643a412d8a5c8ef31de42d2859b0f112a8e1468c20953b33dc9404779889e1de42264a8387fe04f410f804094fb189c31784811ba929de10f820094e703fc81b4a718d961b2416682cb00a529be22a8a6d803a146c5e84a6b81fe413a534c49724392996080907494c303fc8244a5d84322faa52dc10101fe40ca52cc0ff2099295e07f8fe894ab146c60c4a53892e47320c8c6b9032129462288444949f03fc7f34a4d81fe3f92525c1011fd92926385832da4860cb43a94a47a38a2632522c89118b11fbe08a87ef079528fe00c8a3787f22eba51aca111ea1281e00c8a06945f098403d4a2784c209324d5c1ad1355288607f90528fab1f5403d49158036245250ec01704b246c250dc0ff1e7d2866501900c942f18040e64a1582023d1a3c8c7910ea5284e10c84a69423005c00a8ffa93db08644f68cac941f0b4c8b34a0d84b2469a503c01d1e5d1e1e1698786940b116c5e84a0384ca469a15dc05100aa0b2415d48eb91d6006400a8fea91d73d0400e8f2a8447088c96c88ea9403116c4c649fba1ae09947ad445f8ae615dc22f4831800e20c422749e9a136006c80b49e58daa41fa4eac4a3139f0a445f449b3803e2f624d5c531024926a600f801d1fed2676251828d035a33a23c2c3fb0f09261e2288bae930b37742d38451089e2f44246897f8a222b94293850892f70fe443f887307c636bc0e0494d907e2cda4a2c4a315c924ee14684a312f5247e12d8b36923b123457247e9891a1fa248ac2d32361244e3be86a0921f03ac04c47858f0a38c2485c211009d240e850821f210923be36a913e91db3774471c6d52155236636a8f1a91af014402783f30422327a2e6c0070b99233e211918c916b003c1fd8e08915315c40a8489981d6001444c489b87f60f8a44cc45f05830b0402948958c3a18a4264486180360b4c28d81130fde2cb242fc797009d20c60038830909f33ec437484d865e312a421c3f90f0a070241ac2d30ec520ce1fd81fc83231a7c0c88cac906303ac3d085f701911fd6008801b1de51e8600387a08fd309fc8e047e180360ffc1108e288fbb0a2461047af96760ba23d5c3cb10da21bc3ce88ab0d3a2f5433c47a181d647040648385870a07323cbc14f02a615ec02945d7813202742eb81a48f13017423383bd095a112a3bcc4b708cd1da61fc88fc8ec7096c8d84761880a08846ca475f83be078c04c475d8ad61492353c3af07c518c631880a088cf119c353475987f60f923aac71b0b811d163a2875514020574556475582be1de23a2ca4517ca056c5524735889e465c6f247338c3a187c292471b8c5218bc292470d97c62a8c08d89ce8e1717dc0e547058e0a2aac08c89d48e130c4c0a94705823e04744d447038a161c0c28746e78dce3f6a381c5c70a491c062e586348ddf4a0c0a946e785a63e6a372c28919591b6e197918e8d7b) (q (ReplayFast.packedGroup 6 0x8c0f181e1154e2eba2c2c2870401126e00e801919a50ca61df8251074a0254042832904e23aac24d87470b0a062461f83bf1d5616a41d283ad0b4e0cec2c2863303c618dc0f0800900a2013c07f82390852022c7138a95003a1eec41f8b071b224cb47054b07960e2cdc6a04b07a65a25345834a95876607741d683b7074a341c6a98d6f1a8a3524143832f035a2a5261fc339006207740ef83ad074a30fa3a3c329010a07740ef83ad074a1d1c626c031067230fe5b48336867300c41d683a506711d1e1388251077e3aac2d385a90e8e2ed46cc884d1cc51a6e72b86d51cc5126e04283bf065209c475580950d364bec24d8031075a0e9495483368d371c4c326869a98273a9465e83fb1cfd2ed6009801d19352a5e74689e38da63a2234dc637065209c434d864718251a6e31b83bf0c6637f42158625074a191c26889750c82192c3bb89e30d3634b465e8e7f1307128c1fd89828d3718dc1df863308563a9435c8c3f176a1a6c62649758c6e189426883bf0c6610ac0f181dd1d0a330c69a83fb129f2a5c4c18975015a253a4c1c1e303ba260a4f1c6370c4a13441df8633085634c46608e831d720fec2518c3e865302541948451075a0edc13a8473193d0ca61df86370c5a10d4240848304e2025404289e306513d0631281e303ba18dc06380c9053213226e2c43b15d70934520c581064a00c24f1c64d086a0efc3198625076618dc1db86410c96191c21484c915d636fc122871300120ecc1d2820f01fe0bca262c6330c4a07741d68637074a00c42e08336865318b431b83bf086a120c0428095090209c41288451148213141df86330c6e18ec322842915d60ca400f89e31e82093419280310b0210ec8e38889103621ac0f68dc5078d3d0600f883f106e4af440d83c7079607b46e2c6e31d4a3ab2194cdc31b8a34441948dd0898b18b431b83bf086a120c04281e303ba032422886370c5a0efc21a8481090609c404a80851482094424684c513e609fc5cc8dc51e82278a520c1e303ba0edc1d2829d018e09441d983b71fca3d0411d8a409fcb37146ed82251a2129063128637086a133c1db83a5053a0ecc1d68a411c5632ac9258d19093a0a4410b8b0094832d241128cc31c0229048fa8b36969334d464b8d1505122d2452049e387660eb41db83a51956492c16a89e29e83094446b4f2f9e5e3a1469282251c353cbe1d981dd075a0edc1d281e11e5638ac9258d191aea12741488b231396046c54c4f2b9d9634d468a8ecd851212545cc4ecb892e08945cc82871c01327e1288dd311ae374c765864d197639ec1fd8c9f0442190474a48d783c6078446b4ecb9976374c6fb89e3080a0fec74a863f1cf53b0616182429d7b0fe49664ebb88ae471a759c4a30d413a2e2e887489d0f10a4218802507b53a0616480fa9cf30cbc82f4e778ad617441de4e7580b601742d74381870204d40e54e698bd61e7c15c869524d522be21b85b510ba22bc2c94c6f8d2a1afc637878c9cb3246c4578590859b13f416647eb8fa21faa723c5270a1522de1ae81a8908b007c159c3f9153d099e159884525d2099c14488b69c5300543d84ded843e0ffc6934acf85120802386cacf04951c16382870c8b8f171c2fa83bc9bd7004410b92189bcf00ac0fb4de58b9210fc2d74c138d0a304a6ecd2e910a9370618c81309b7b149c5294a17818e285c0654db58ba60692166c2cd01ed12e600e87c9042e12e40204dab8af21c92089c13d001e044a3d4c68d0d120d8c3d446ab8d5611326d2c3ff153d367e24a81b29b2b171c2b585f1077936066c083d89b27115c21d4d8da32e4a942274d8b9c4211a4407844e9b030f6c710850c9ae717cc1de4d6d88da0f5a6b4d115052243426b2c2870522442a6adc25912992a0e0078a8294030064500461983b6186230bc7a50c2d35660078e288b0b01742c24537876214da508c0191421347e012932a956b018c55a4d1b804203ac0294183864a06ac0c1435586aa0cda681c7b905d104463f6811099ff08e467dc02303ed25ce940897307c518c600280070c6133de22b8bd099d30b9c5b941a183423e0a672c0190f7933764158c76999b085c664d1df0f6133163148dd48c6319c423982710c623a82658c2c901f1244e4898752992b16048f84ac7803a2b1a1c4c3890eed3246128868c990b1ecc8f64c758f662dca552c1ad05222a4a33cc22d03e9059e0d6816688070014003827102fe012c04e41a1842205fa045c0070116007c552863f1922068436b840305ce19e463a91628cf3001c045801f0cf22a92201c63f0c92193432290e921ca321460c41a18c7e19243228aa50116007c003916122de1ae40d084028cf32cec33c4c9181fe18fc3248645154a022c00f8007188629ac82a86b90dae068482b4c858d720682629c2d314412a96045801f154a314c324863f14b2455c8a78c7d85ce31d610c8c7298bf1b5c8ab4c53954a30ae32690e2954b022c00f8c530c8a192431f8aa518be1ec48c9910f1856441a62fc0ff20aa1b4c5104aa583f6007c12d87dd1549314e22a808b0c8a193431f90e921ca1ae4629867d04b6433a629c8d3003e1ef261bc32f21dd30b61448acc8cf3169c6ee844f08a219e2552caa522b930ae1738c78985306b4612c3a70fe60492502c01914092ffe144824b165e08025f9c32f174d) (ReplayFast.packedGroup 6 0xa7412881e303ba0eb40f080031a3a017c0668337091a0fac01880510b023844657827b1c0e1b4c702427b8512092c41c883f2326474c567843d043e3a5213ac289049620e48c9883f03c6078458287dd159e325c005890a8477192431b8693076e21a411d82458c7e1b3a11dc3a50c4a1a4c3bb81790c6e029426783b7053a18cc1d981dd03c20bdc13d89cb15322f345cd81191b121bcc3948bc882f30ecc1d683b7074a25d2042c2510c4a0ecc0f181dd03be0eb431b83b7074a078413a8273010a05e406f8029176e026c02d80590e26091419c823b0dd2104c1f686490c8a0fac09986cf0eee0b543fe89750c660ecc395827b12b22f1c5808bc90caa32f213dc3b3074a0bdc0f181dd093a21c4751827b17451ff67158ddb19863aa4700801113d91ba61db83b3067208ec38986330c4a18dc21884cb0c7a18ec16a86e91d3638ac6618e851c02125c14389588dd30b54312863709961ba43fe83b303ba0e940f0881f05e204c24bac28d0522492a4acc1e303c2272c4bc80331601207e319862507660e942a882f7103e36143698d88903f06b41dc47fd9b761b4c6db43b983ba3a9c55943398c6618dc3268994848b078c0ef80290136016402d81790e262edc1f986330c4a0ecc0ee8637076e078420a8425009e132c11e864b0c8e082c3958131048a388c74a8dad1a5a3aa46be828d0d060ee2122c6470c96189431b84cb03ba091474d8d351d0a3b246c18db31d8a125c38881ad15c1091651c864b0c4a18dc2658713048a0ce4374c4a30d0639ea19cc64b06720f8c70d8e891d1a0a343888bc8867321e441d83391712387a19cc879111a20ec21e858100620c941268e10848b189431b84cb1a52349469e8d0b1a721a0c388853118c505e60f181df000e301a06fce3b010a0edc1d6827300ce09d412886330766078c0ef863703c205e404d805901be0914028804f0ffa10a2122c7130cde18cc31283b303c618dc1db824508660ce460984cb129e344464b8d291a5a349476c822112b2367c59043398e26189431b864d0c92191426782d5129e0ce42028b0c86733ac43698eac85ab34645a48d1081bf0edc1d68273010a078c0ef81790136016413a805b13de1c4c71d82510766198c31d83390c82037c2c0823b13a61d2c34483250d6e18fc31986250c6e132c21582d512ea30fc341843d111622443ce87bf0d3e0a4450f4683892a1274692466383c607840288663009d0b5673d8d290c4a18dc2658633085632ec1fd8713129d05e671d83b7075a09cc03382510c6618dc0058003004226e440f81790c7e10ac49e8e7a832b30241254179937218f41db83ad04e6008400189b906721604128800b103e18ec31281dd03be0e943bb819502f227ba0cac3b7075a09d431d82730042000c71d80670c6618941d981e303ba18dc1d286410c7e08ec14e842b09921ba40638975032a1a0c61f83fb05aa1d2c1448d25064a12749064339876e0eb413a83b30672190406f823b0e92274e34186e8903f18ec6528cbb193632ac66189d3164e07b4410881f23a620ec575843c93a7078c0ee848d093a032464b49b9876e0eb413980211c76019c12886330c6e10cc0ca89b9080a329464d89d3164f0b4c66349d3801646c24dcc3b3076e091465e8d631bae18cc1d981df075a18b40f0852505be3ab4169851b13a600e44dc4b25a366290a4f6c28713d92c3666386d319952bfe280803093df189431680958b5e0ce2042c0a3076e0eb413a827308fa021404a84510c66078c31b81e113de32cc57f8051009e08cc326842895ff39ac1d981e3076e0784028804f07e608f420d8e6719ae3344690848d1b7d27be05183b7075a09d4139847d1b9e0044051825108a20eb41db827504e611f47358e170f7a1eec448883f1b891e9e07f87a6932b190421847a7812a49523a3c01f03c607845d7800107e6206c63f80568e73128c1f343758442087c6e140a3877e07740ef83ad0c6e18b41d283290906028c21f8441189907c601883ad074a0cda051c747065218b431b83bf0906094422881e303ba07c4003844f019204042d383751a32325c6868d4101464cb21bacceb132a32ba0f8c1e303ba1ce400180c9076e0eb4194827303e21d1c13c86850c6e0efc31983750e261ba4326864b0866304c4a785ad9a721b4c69e437583c6077439c800301920e940c483ad076e0ca413c862d0c6e0efc241827303e21d1c34286870cde18cc1d985ad0dd210cc3968375182619244f784051d621b5c75a46e98c660ecc31b8ba48b5b0eb43168637077e0ca424183b704f21ce4001844f0b5a0e9434381e303ba03243d386e8943f093468c47a7874a06243a383ad076e0ca413c86850d0e19bc3168637077e120c31983b301be10cc39683751826191432487a68e731d1c3168637077e0ca424183b7075a09e434286870cde18cc31283b3074a0024967844300c200c419d87490e26037c219872d0e720dd460986450c921dda1bac3b3076e090c50f837494ff05ec19b4a1f874a06244a78d151a5a087c64b494f83c607744a7437583c607740ef81e1164a26f453f8a1f16522c9c4ac8aff0f4a0ae418685c506a213a41ba86670c2e178c2f68b0d087e2c8261fcdf3194e260c68a4ba58c7e18f42158ba48e8f0ca4228849b076e0eb43a38272960f078c0f080508e8f))) (q (ReplayFast.packedGroup 6 0x261c0f181df013e026c02e80de9257078c0ef82d700d239043af8a6900b23472485c8691c7a03fc0ee81e1004204cc583852707e6355c00d88fc91c30eb41d285a700620cdc3fe892c90e3017c49643eb87d637da40fc069013d1ff61d683a500c60cda3f1c003075a0e9402f833715fe0f623b3c46b07ad0f461e8850c8e2f0ffc6fd428f83c607740f08023026204cc02782e10a4e08e414746b18022085c8da4339892a334216ac21100ad09e622b8a6c841b11641438d0e83df3a7c6af8a6d1cd504de0f181dd026e07bc1068073129202b44ad420d83c607740ef8939015a24da0f7c1dd03be01bc054806d13f904de042806d026d02160f181df12ca01cc49f406980d2192c358808513de017c0f7408580d21ac40428dfd03ca18940f181dd075a18dc1db83a503c21d9c003805f00b2193419b82790c8e13243bb864106721d2c0668687041a0824632813114720b543f18e0319b235e438b84571af51f8e0ee81e10fc6275c4d6811f13d51f8e3f18bf902362ac23f1c11d02322b4a3b3c0690d6219347a0471783c6078458f89e700662602389c05f02f51c4665d813d1abd1ba63128637099607741c789b11802046456d42d585aa304c73341039a16040c64b46b59a4a3b3c74246b180d21934389808500d237f43208e3d1a3a32bc72285c58c66189431b83dd07fe132c218894e8827277c4ed86f113c1040e58e8d0680d301a40818de880d301a400383b303ba0e940f08131026615341784103820635da11dc4c9053a0332081c4130206190c042823b00d2000c1d981e3076e07841c981f70422090c02883f31c7a349c72e45ad85ce3972209c63b02050fae24b8d14872b1c4464c42d5982639bc1ff8cb2851f0ecc0f183b703c208441218aa70fc5040e034823b04a2040a13ac2871c55040e13a800703ba07840818133051e149c6fb8de31c0237cc478817918e1040e0f181dd0c4a18dc26483b7074a0a740668275071e0b540818395050e0a3470043958006078c0ee81e10496272c4bc8a991072467c1f183e707e600d408d80511941040e1db83a5053a077c0f08e850776357451e89cb02062a8a1c7c38f1cf61a0c742438f892e128c74d42d5876e0e9414e86250c6e13240ee81df03c2387c7158e1b1aea355424b8179147a272c54c810302362b92147c1dd03c204c409982e10a4e0a0c71581b71c350a0e59b919516e509d60f181dd0c4a18dc26483b7074a0a740668d151a6a346413a8d068503294c13dc43d0d0634d20f7c92d13dd01a603481e303ba031c13d86b10191025e07e817a80d301a469480971bee0a1c128824b00d234a404b8df7050e021441c883f2326080410881ef19762c146af41ef83c60784011804e8313047408f89a680d3025c11d86250c6e132c1d2818904f6021403480718c8616b2034c25103c6077c0f08069092e37cc14381ef127201c449541ef850e125c0ee81df03c222ec05489ff00e325340818d5c80d309440388137050649145cc84391ac20d0c1b482870502222c4468df3233e07bc03487b483df07740f088bb07c632240f181dd03a607841f9803509ce329c0748057267e07bc1ce830515510a0e09b81e103ba22ec1288451180601b46718cef166e0a1c41c919f2326104a09bc1dd03be28f40538a0a80e3078c0ef81e112f224c449f82871be604dc2288c0319c6115c03883951bdd04de1d983ad076e0e9421c888d0f6a040c6a940978476189431b84cb074a062413d80850766078c0ee81df075a0edc0f08e1f2496386c68c8497071e0b544a98931012e009c04d845119ae2c8c21c83f30a4e046c4458d75232604dc1708203042200e402b8caa812f386c24b81df03c624fc0ee8283051e0eb41db827919ce025c4bb845700e2385c1cac02b07ae0fcc54f40978c76388c33781df03c624fc64586330c4a0ecc0ee81d3074a1a1c34289930d6a0d442e286430ee61cac719872f012e1d9c38b8c5685ab0e3c24b86930c4a07740ef83ad076e0e940f088bb014e282c1ca827919ce19bc0368ad70d0e1a1457186b505aa2b7a1cac1e303be07841ca438f892e078c0ef81e1139625e41c78395804e026c2288cd707e600d40288caa871f078c4bc81df147a1a4c31283ad076e0e9413c8ce70cde01b45dd86870d0a2f2c35a8bc705ab0d442e28643072a1dcc470872f071d09ee11d80850c4a0ecc0f181df075a18dc1db83a503c2132414e8dbf05aa09c413d8e1f1c56492c70d8d1919ce1a0c1488a3d12f2034c0368cab19ae008c553427b810a0b5413886250c6e08ec2648dbf076e0e9414e825103c6077c13d83eb0dd23a147008d3519f2125c14387fc8dd30fac1db83a5053a078c0ef86830dd2345466782890ffb28f403689788dd30edc1d2829d03c6077c0f08179049628f44e58979107201b48cf919319c633bc209c2011d5e0fcc1f1427b8c4a18dc264827b1d350b561db8085075a09e401382d500110fae7958d25044a3a1216ac085075a0edc13c802703c6077c04d84510c4a18dc11d84c91b7e0e9414e825105aa387c07f8f2e85ab0b547428e9b1d9634d216ac6250c6e132413d82251e56349213dc1df03c239ec6fb8d2909460a444a68a3d1396040c6af423b84761914727423b84760edc1d28693053a078c0ee827b018e347213dc3a50d26192431f823b076e) (q (ReplayFast.packedGroup 6 0x78c0f082df0f7a21fc439897907e6015c10887bb10421ec48c98003094e01f42468dbf236e34546a88160894f37842538e3292f30b7c71d81ef08a234140d78de090c3008c96b448383e207cc0f784730716110c31e82df1c761ec48c987bd10fe078c0ee84830c820fec6538ccb173e0b9c298807d04fe30a424680cd192d198e71d81f303de11cc2288cd314da33f2221c1ef1c76028c005801f0032004c66f92d719250e2e0f981ef08e638ec24d81ef1c7611443de8873131a2ebc71d87b50ffe07bc2288c1317a2144431b863308520e2c0f981ef05be14342c08443087e169c6df8eb51a5a059c1978e228717078c0f0800500a107c671d81ef08a2368c1c58cdb03e2006451b8dac871707cc02e838a83e307c46d181f31c7618cc31b83b7074a218400180611a1a18ec3318db30542328c215898290c307cc0f8844f13e207ca241ce3b130e07ba1c5c1ef1c76028c03380df07161d7a0f8c1ef03e610fc0f844819c7607bc22882df027a0ca44308e8883e738ec0f981ef08a229b40f78e3b09022ed42288c9b15ba2ebc6b183fb0c7e35720f9c1f30c5a18dc0f78483090238ec0338451198e0ca456e8e890c7e3ab20f9c62d0c6e07bc24184811c762ed422881f3000e1ed444689810a22313c4bc4981890238ec5da81ef08a22f424bcc43b1d3d12061d6862d0c6e07bc24181e300420784028848107e60ecc4bc82d91d4125e671d81ef08a225e400f8bae92f338ec0f784511a9a00745d74951953604644e64949925e1a6c036807380e624a234dc1e303be0784497899900de24920b0c2df074e20040b041ef9c7607bc00c869b1301207e0f181df103d1a6e4a4869a83df1a6c0f789498b4e1ff601887fd089907be4c081ef075a0e944c487bd112225246d38979087525264c4869b17a6317233cc679129124be0ef81e1125e267a4a0c05f16d124be0f181e1138601ac49748d785be357c694818702c306b40b08a4111ad19e60f181dd03be19e4504806b12a119e60f181dd03be01cc037893683df01a44c0898b0c6618b429281e303be357c74f81ef030e146c33c8940931733944488157075a0e944bc8d929313115c720498183c6077c034809f19d525e62c08977866e00c24bac0611ce5259674886d51d1125260f181dd03be2a2c4fe806d1291256e056893c92b3078c0ef898916fe01ac531494f87f62a7a4a1c28d127b483c127493983c607740f080ad0156249a482c48d11a9235e0d68c3890d3378c6c8832f1c15171641f88d113a20932230c10108c1037e01085c501bd08ee015806903e9082631281e303ba18dc11d864d04121324066423b8c4a0ecc0f181dd0c6e0edc1d281e10486347c11d471780d628f2389c017236111860ee81df08c119e60378a2c8b8b028c3af454f804e07ca262c02903be078c16b806903f111862d4806302f510ce1f987e486ff277c08d8c0485bf025c6bb429b8766078c1db81e115da090a147c097076607741d681e105be35dc72b8dc91aae0b4c382422d83c60784012842500a104de5ca803e81bf078c0ef80210135025e06f80ff012e1314675409781fe037c01883ad074a025c19b81dd03be1c4a04bcd1d026e0a6c04b822d00d2037c01883250c4a078c31b8e111b9232bc12c80d3049a25a441f88370fa6206c2308a43086e0214722863b099d04de14d828f012e01a407f862503c6077431b81e10262009468f8133009e132c293837f1a3a38f409b8b228537025c720428f8c5a18dc04b8067090608b403480ff01be00c40f181dd03be0eb41d28e11066e390471d8dc91a3a05ec482845704b2000c46b8cae845b025c03480ff01be00c431981e303ba077c1d686370c5a0e94116828f1bfa0cdc72084c5195e38ec675817b00be120c22b80031a3a19e406984331c8a10144c0428f81fe078c0f0829b0046013c11c828e853703fc06f803103ba077c1d683a514fe000c14d422d812e01a401581f50b8a08b496b829b812e03fc06f80310c4a078c1d68637076e0e9470883371c8213146f4854f195e4b5467584cb1c7a347414d8497050e034c4bc45c5812e01a401581f501fe037c01881dd075a0e940f08131066e391496a837f1a3a0a3c6fe8caf0b8a21a471e428f87660edc6f4854f04860a3c71e437592720dd46fd42759be61c5c653417982f209d249cc217043e375a04bc0df006207740ef83ad074a0cdc3fe80969257250c4b380731315242e0f181dd03be04dc4bb890b168601ac51d490b814e02ac56b47e3803a1ef206fc58103ba078406f80fd0b5239044388d1d0266149c4348a531c790ca6319863707ba24e20f9c1e303be1d7c194809a81bf0eb41d283371b3238442c083b303ba078407f88691c7a037c675890b00d239040f98d57002a29a468e81330262149c2a682f11e821f8c1f988fc83e7390467583b303ba077c1d686370c5a38ec241801908ae28a421d825904c222246e48e4910d626343468e450cc20b640f9490b8b4e398c07f81dd03c204cc2a686d71cb9037e4348e3d01fe160406f8dc9004e242c4958d57001e32bc6fe828f1bd1242e71d890b00d20ca402e8c029217009c4348e3d01fe16040ee81e10ebe017402c81331c8236f468e40df80ce21a471e80ff0c6618dc4858caf01be00a471d8939885624f206fc01103ca16044958e3b07f6) (ReplayFast.packedGroup 6 0x36cc11682990199040e0bc809701be0b7c0dd83a70fda1ec48cf83b30c6605840c485110c4a15440f181dd074a01a4081823d00fa09d424680cd05320824179828e841305e47a080030146190410481f4847b340411e8ed084eb467c131c6d305be14c474f88f11a71040e06f817905be06ec3d8919f0f7620ac0b0826302063b447178e05045a33a469c426382f2058416f8ce719c63404674822d199d040e0b081bb00d205e404b80df05be0e9c3f687b1233e1ed43ff87bb1056062428881e303c208f429881af00fa08b41f983eb11ae0b9c8db88f105aa040a11ec0df014635ac3c381151bc20b3c48c422d85be028c0f181dd076e0e940f081af00fa0fcc24680cd04fe0a745cf863b04ea0094028418982c218cc04b862502f215440c48508837705e40b08a96831305e40b08633012e18942a880a30a16062431b800507b210c46b883b300d2001c1db8393123208f47a08647074a025c0b083b305e618cc31281790aa208b20c4c1610c4a05e42c080df05be18dc3dd87b50c7620ac4468641099209ec2d681ba82f318fc0bc83ad074a0cdc01883b701460a04014802b04e60ecc001809702c20bcc16f81e303ba19343228189053a0fbc06385a71b3206ec68e82630b5a2a920bcc9ef0c8a05e2140c3ad074a25dc31f86450501091612282ee8503028c0c4850107da0f620c4c3b702c20ecc0f080a303c6347c3268243031105e60518625074a05843b9834f03be078c16b809707660bcc0f08d1f05be0edc150864d1a3a0a040bc85ad12e22e8c67580d30efd091612282de86eb0dd465e8ca50432329a177c2df03ba07846914245848a047c08e924e848b0b7c0ee81e1137e0464540418987660e9404b82f70c4a0edc3bb829d048a18fc177837f07160ca434b818886ff18cc1d9872b074a18943bb82df06fe27dc5ce8c05161e1a5c32a8ea886ff18cc1d9872b074a18943bb81dd06fe2a4c55d8ab90d2e1bc4764437f8c660ecc39582df03c2046c1bf84131376195475842ef85be07740f082ef13ba27d2122c637076e09120c4c2df03ba07840c4895086530b7c1948e0087170b7c0ee81e113ee047c08e89b684c733e46d98e0104c634d2194c2e71d910bbe16f81dd03c227d408f811d1369062616f81dd03c2062213dc1e303ba0edc1d2829d019a06ec102817904f634a20ddc1e303ba0edc1d2829d019a06ec68a429b81be39c416f4281874a0eb419d82df0766077c1db81e119c6354c6538d5110d204f44cd423388d61a220b0c64304660e9432583b702c20a7414041618146077c0f182d7076e0e94151809701be0eb419b88e11a3a33ac6cc8161030e2a546aa428183c6077403080c684c70edc1d2829d05be078c0ee81df035a05e44a589ff00d62a12119c64b0146098c11983db07b211441f98649075a0e9419b80310b02037c3de887f11220a0429383e5087639ea140c09707660e94177862503c6077431b83b70c860a7426480cd045908ce1d683a5066e00c4325862503c6077431b83b70c860a7432484c9019a08ca131c3ad074a0cdc018864b01460edc00180050052190c14e89f304c6142c324823284c70eb41d283370062160406f85270a9233ac3da87ff04c6235c6d3426381be1ef444882810d6908ce04b83b3074a0bbc280822d845a34720f9c00507a107be002850507b5037e0f180df001607bc05181df05ae207c23e85cd03e508b61c786250c6e133c16f81e107721ba408f823283e708b400580df0146077c0f182d7103e025c0f081f300a20f3451c850a8467046c4ec422d83e607bc00580a30766078c1db81e1009e08b411e41f383de07cc652801b193507ce0f783b3075a0edc1d28011001e353a0f8cd5f093a359a0f7c0df01460e4c26241bb85be0ecc0ee83ad076e0e946fb8d912496380424e81ad051a2a620dcc2e71a7904268e98c5881bf33ac00a8d56814707cc23081f10c7e037c0f981ef014611cc0f8834f1c7604246798d2d003205840c38d628213037c0f981ef014611cc0f8834f1c76114456e810907e606e45838c93192e00640dd41b981be38ec0f7845115ba07cc051847303e20d3c00581b91926325c0ddcdff02c106e608483f303e2078c0f080570c9a0a6a090d2bd17da2cb2084c1f303de028c2398e3b08a2126c5d740df9c7607cc0f780a308e6336c00c82df03e20d3c6868c8708a2078c0ee81d303be07843de87bb10e6208406f8ca30242015c02882110046363c6a48d05165a07ac3a3855d0a2e0d1c168810919c2098c4cb8925037606e42738506824338ec0f981ef014611cc66d80190cd5037e71d81f103de114456e863f1b59028e0f78e3b08a2028c6a48a6d1b6d028e71d81f30c5a18dc0f7848b00ba037c5da81f108a22ebc0518add024218fc6b1412185be04f411981ad024108ce1f981e303ba078449380370c9a493c31f829a824307cc1a7863f1a59028e0f7845103e638ec05186370c5a122c02e80df176a07c41a78bd10a221ec43f8875f000a0b7c64d8c97035a05840838e47024107c60f981ef1c76028c22886370c5a07c4245806700ba037c3af854f176a08cc1948bd11936146c66342339aba32dc2408dd0821f04f45d687ed021d07c671e81f303de11cc0f88e3b0146078c0f0838b08861ef443f88730cc6120c31e886112f20fcc02b823300a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a44b0438f806a13944b5438b96ee00d44b3437f87560ec416c4375973e04e60d6924080d704cc09c857700d504961028829024908c6117823102c10d3e2ec836503490d3677c833b9e2e0b4c778432989d60c7e20e83d6808b0f5c23b80448637106c02940318062142a189c00701950bde903820085df087c31142df802620ca018c0311b010b760188e7685af00c46c642d580621cd214dc0310d550a6601885c6851f00c46ca428b8062362a140c031158109ee018877884eb00c435742638062119a12ec0310f11091601885b2847b00c473e423b80623a5a116c0311c4107c601884aa808b00c402241e380622c420f0c03115a1077e0188a7483bb00c440741d3806218e20ddc031254906e601883bc82c300c416e4103863e15d439640df88c6037c001844a81bf103c23183d6815b006475e40a380c21c5204bc02b03ea379c63283d90d0a19b431e857506361ca204ac26b059607d2042c8191076128c14691a9049601ce35b8c9080e30184252406f80424a1a035c31302a901a601880ff004a10542a583f1188e0f645c78bc309d614846b940318146077c0f1803105ae025402d802900d20262018c095045a017c031806919d6037c05182df03c6078403780311c3e34a40358e7b1a3e32ec38880d312521ec412c87cb1ba600ec108823a80d70254116806300be01bc0188d291c3e18dc67580df0c4a077c1db83a507ba1ed4265923f00d6190c1508e9b071e0a345518717016101ae06f8095045a017c3de887f00c6189431b83dd099601bc018806900060b7c04b863303c6078475185510a6206bc0dd83f300a21c42018c06b012a08b402f8d1901be1ef4448803108a210e424e84971c56191470d406b81be0254116805f0f7a22443dd883f014600c40318069000633ac22882df03c607740ef81e1087610e42c0817d064a0934127825d04b209540388d11123208ec167821100d6325c68f8dfd00a21a0c69283eb07e634d4693808480d7037c3d887cb074e1fb467582df027a0a6c035803a80e3177c05182df03c607740e981df03c2124424b828b015a02ac49c8937027e04f40a085b90a0e323468f8c8080df00c404a822d00c6017c22880df1abe341c3de88910872125c0f886451ab900c604a86250c6e040c0188073199e118403484cb1a5201bc34180711a6902163218d3c80e700c40818073037233bc6738c83012a037c16f862503c607740ef863703c211842658cf119a6125c0b087bb0f7a160441f889102fa10e4192893d049a029c498893f010a05041a684df118906e6018807319de339c6418103012a055c06f82df0c4a078c0ee81d303be18dc0f0846100d2132c6788cd3092e2b5c546816112a6282c3da82b1069a16d491f8199016626bc405828b027e0e72039c031020602542308072810b037c16f811b0f7a21fc1f04073812e18cc312863700d2132c33c806f071e02a40dc82df0cf201cc08d81e303be24aa018c08507ba00c42c081dd03be02540be832501be08f4673893d051a191467c423d810a0f74018858103ba077c04a817d064a078405181e31a3e037c11e8cab127a0a1c3268ca6847b0f7401885810ffa01a404281dd03be02540be832501be0b7c0698073027a355411e893c80e7078c0f0892f00e61a6a11ec08507ba00c42c087fd00d209fc48580a303ba077c1ee80310b020254080817b0006311a042c1e10146078c68f8103199e325c04a82df03c6078423080691a0e04f44a4406f83be2564042806f00da28aa018c031047a38f20b0c0df23c6058211ec64d012a08b403180690146149c31f800303c2078c68f809707660edc1d2824303ea0dd4122864905ed08b6496809482c310f46784031812a11840b0809503ba077c4a08161012a037c04b86330c4a00c473d8d250f7a224421e8c3b071e06e632185508063347470881e10146078c68f806903720c9401841b981be1ef4448809503c6077408085ab037208b421e893d0156255a0dcc2df0e2206e2116c7bd1122256c21e4031812a16ac0184161820625946ab806903c2028c0f18d1f012a040416f86250c5a058469487111c3e06e41168cf1005239d43af422d83c2028c0f18d1f19760b7c38880df01a624cc49487b10a0209643e58dd3086600f20dcc0950c6618940f181dd03be18dc0f085c1134624d44e4806b19e1058616f80df0f7a22440b0813d163a01a406f81e30f7a224416f81df087610f4228848d013e19340dd85490c8a0ca476781b91a2906ee0f181df03c2268449989c7136201ac667416183c2028c0f18d1f192e10f424e86451985040e43880958c4a18b408180950206058406f80a303c6077c1d683a505ae06ec76b8dbb1a021ed43ff8d6b067638cc018832f192906ee08186d70da63b4a0c4c46b1b72000c1eb410391c2040a0bcc0071c49040e0b0817901be028c0818029103e11440c481bb1a4a34f43de887f04c506ee0bc816101be1ef444881bb1d463a34104c497087106ee06f817903761ec43f887bd10fe189431b84cb02c218cc04b855113c60b7c06f81e303ba07844d58531035e255474c89b107e600d40288cba837705e40b082df1b76368c6d38d0d0a622c8a0c4c0a300520164034875e820705e40b080df05be078c0ee81031b76368c6d3853115ca1eec3d8848d092e1254415919f1a1a) (ReplayFast.packedGroup 6 0x2a40df881525d23a3c349869516ca1d0c3ba40d589aa0d8c1ac835f16a20d9451281590f46075c1d480d525fe21242b185590ace2d4c5ad89c109e603bc0a78b5481ab13543148b5106d605643d181d7037e035491d885d0ac615645a98b5b03ba13ec5ab80a912b903565a8836b02b206fc0de84d50f460cf40cc8197014e27043338567027e076406a890112ba13f427d8b5f16a6194c1e8818e83ab2d440ac87a303ae0cf45ac855f10ba186c91d87c7032e029c082411f86c60d641af8b5106d60d9451281590f46075c19e83ab03aa2d6c08f82cd100648ec48b92ff115a06fc05280a912ba03e4017838716b2157c45e885d138213640248b52870f0d8c1ac835f16a20dac1b28a2502b20a3c16e8b5d0bf62d9418ac73f0f1a12742c9411f86be0d8c0ea8b5b06ca28942df811f0ad62d62166c35f06c607545ad835916a20dac1b28a2502b21e8c0eb83a9067a065c1668b59020a157c07780a7022e010c31b895c859b0d7c1b181d516b61e8c1d4828f05ba2d742fd8b65059a159c4e0854701dd0b361b1835906be2d4439f836b06ca28940ac81d7067a0eac16683930f1a2d54349869516be0c2e34086cc83ab0d8c1ac835f16a20dac1b28a2502b21e8c0eb83a9067a0eac2ac830b10224bfc3e3923b062a06642c5884900ce2d4c26e84db09ae25745af8b5501f6075434085d517210c561d583a906be0d8c1b28a2506b22d440ac836b0616204c4538559073e16fc2dc8b5916ba047c30f85770ae627045a9811b07be14e437686f116ca1d0c3b9411f86c60d7c1b28a250b722d742d8811f03710c2e2ac87a303ae06fc0de80a50152045c08d895d138203e4023802f00922be45a9865909b20f7c20592df10ca16fc60a8b58859b075c48d89212476205c45f8199037e137403380a50ca9047e1b1835906be2d441b58365144a05642f885f516b62d942ac86f1059a1e3c4908817037a045c08f811b169e1c244e042cd86c60d641af8365144a1e8c0eb83ab0d261a545af86cd0d9e1a043288b550b86135c42485b725fe029c4e041cf8bb617fc2f985f916ca2d745ad873f0de21e2a0a7c11706c60d641af8b5106d606f4408923b0f8e4bfc26a8365144a075c19e85c3033201b44ae84fd09f613c45af8b5316ae1e942c5884916b6158c2b28b6113821534312410d82b205745438b5d020f17dc0e74043867a204491d819900ce1f1c97f836306be0434288810507520eac0a7815302aa01240218b530aba0c2c30d87a516be13f416692d5020e175434085c109150c2e1b1835f0756135426f84e516aa2d7c0eac5d50d02307c5f7848a829f18bc2be857b0ae203ec5b08b5316b6011c3d18af90b160c2c5ab84d318d20aa459f40a796a20dac0ac81d507520cf41d581bd037e045c0528153029e0c54077862f0aa615ec5b08b5b16a61e8c08f8b4f014e257402380f715f2019c18586590332201c405880d24e20e742c5871f05522d5c37686f1167e0e1c5b240a78f462d441b5815903aa0cf405384e7167e217491d819901aa141c18588c315f1198e26f885d24760664033806d0cab03dc4ae4107820a04345aa881125fe48ec0cc806701f601248c68b5309be0f042ae8da11091041608289c1020e2d62082c10d020a271231cc0a70556039a31bc1d509ba02a42f687e68c670dec0e841298252180c0e6462d92c64b52221c5cf0f3613cc22146258afa0c8439446238df21e2a08cc623023226fc08f89ba8233046408d8b0e8c472a044d2811d14f507660ec8567117d17663d28a328b9b1bfc5a5438f89d20e3a2e3c5cd0b8e446c1328f6c8b9b42dc7a98261211d171e12d82591f11170628883f3170d16ce08d81488b5b1514287459b85220a247e6454f9b7246740e987668a3314840dc45178442207452f44cf89da10c20f8c46d03e1132e24a82892419048e17385310245132600980191db9131627681b8895742a4254c6d3214d129e78b86d31e31126e481821704424392248cf0b07f23c32244c7950e91120e2408f0b1e1a0fe478844818912119e1ff840522610ade3d282b709a5118623e83da8887150c0dc441b842e0044664441384b2005c61041b3850e0a240d943818702073a1f6c2d31e650fae2cd844c87a31b4c39043bda03a0b4c8af43b9941e407a1dbc4d7086e12a21d9c2591ec10eb689b845722a10e967c2832f1e8d0e66349878c8727177c26b88ae87170e2c05d80bd15090e2e54680b916890c161568eb68073154c30f862f03b2149c01c8105020e2d745a88b5916a62d7c2ee815d0aea1e9430d886316c2203495c927111020c343298199031e019c1c581490a62102a01cc5530c5e0c14017803917160e4c3d280f901f6019c47385e90bca2a3c05d8b84807300bc2a9862f03b2177401c88e50c36019c40680fb0f6e14644af4039805e18bc3d28b6f16f6057401c803515f625ac6a58e8100b649fa182c55303b20e942ee83050c361e941cc8b6f02ba2012182c80d25721edc0a5830516a10e962a9861f03b22db45ae8b7917160c143d288050296055c0ac87f925722a243e1858b039e2e1405280bb12d20e3e15c80e68717076401780fb07160e3c1c985b90bba0e943d1885d24760eb40828b53006a25721d6c169022e046c0cb8157039a2a221d2cb7d006a25b21c9cb79006a25a21c7c38f16f6)) (q (ReplayFast.packedGroup 6 0x4342c540a98c3e176c30e836b01ae02a45ab81bb0bf22d945ad879f023632d206bc1bf102a4bfc3e188490736039a021c36506c60d7c512835916a200cc5a983a9009a139c2ed81d70756037454380a701ae205402187c316c20e3c0738b5f056a1a048e58af881bb187c2ed85f70c0617f41bc8b5d16ca2d6c5a7873f0f3e0db42ab898f0c45035e273861f0bb618740eb80a9014e2d5c97f81bb0bf22d945ad879f0aae2122026c61f009300bc01a8155138100ce1b2836306be28941ac8b5107520cf4024804d12ba00cc0dc81c901ba065c0cc806d16aa035c0178155020a0f3439940d7867a0d7c1b1835916a20d9451281d7009201344ae80330372072406e819900da2d5406b85db075603e45b2860303762a1c5ab836b037e137440a87c3071e18e45af8b3f0d520c2a07cc33d06be0d8c1ac8b5106ca28940eb8049009a257401981b9039203740cc806d16aa035c2ed879f01f217dc2f9822d150e2d5c5ad86eb023e137440a92ff16c221243e1855b071e27045af8665063903e619e835f06c60d645a88365144a075c024804d12ba00cc0dc81c901ba06640368b5501ae176c5ae873f0b220d8c1ac835f16a20db41d588b3110a4bbc490838f0f1a2d7c349830a81af06e42ed80d701f22a1c2fb860316ba2d941b6873f0b2222cc086c859066103e60dc85db06d602a45ab81dd037617cc5ad8b6516ba1e7c39f8591116622b444287c7109224840de852b0f1503765a88a25037207242ed8803122e22b407c810d150e02a45ab81bb0be60372086c5db0bee180c3008b5d16ca2d5c1b6831481f3200c45692ff16a228940e485db03be2a1c2fb860301bb2d745b2873f0b2100ce1af8363009a25740248365144a0d645a8833d07560e7c30f85530af215b42bd813f16c22d6c4e0830d01ba029401992fd0296019c03687f916aa1f0c1c78b5f0d021b44210848a81bb036c0cb88070fee051c296811703a22a1a06dc157021900ce1af83630af627042bc8b61061a1e8c2b68b5b06ca289409f85530c3e075c1ac8b5107520cf41d5839f014a00cc03680db01ba2d5407c81970f6e055c0ac8b5d150e073408b81690bca179c5ab8b650e86379207cc807101648ec3fb839d10ba14b41b485e501132a1c59f80c516ad00ce2bd89c100662be4017857916c20c342b68b5b027e154c0cd8803100e20241da87f70f86051c3ed811d16be2d3c33482bd048638fc59f81fb0d260da41558292809b0d941b1835f144a075c1ac8b51067a0eac1cf804d1382022430f85530af215b409f8b6116b61e8c1868149005e03ec07c80670336201c405880d0fee14b454380b901762cfc5ab8369060a17941ce8b5f0c360aa426b8af916aa19a43408c1e82930c343d1880525fa055c0ac8067021a2a1c07d80b9039a012c59f811715f20da415481b081130d7c1b1804d138201241b28a2506b20cf41d581b90112209407d80a5005e012c57c8309039e052408241cf96a228940e48805032e156c4018b5b25fe0b320e4c15902ba2a1c2fb8b5c82930d8c1af83ab011203ec025802f104a01240dc804d13820d641b283a9073e14941e6882d082a2d543968b610f46159c0e480710292135c2708b5716be02dc2638df882932be418480a50bb628940eb88490c364bfc95c82cd02922d6c08b811d24fa2d3a0e4c5db06ca0d8c1af8a2503ae0d645a883ab0c6a1b4439785a116be2d74270815d1819022602481b906be0d8c02689c100ce0224017804b01d62be41848d3306c60d7c19e8365144a23045ac835916a20e7c08681991006201c48b92ff115a1fdc0e78a870bfa07245ad81170ab605220e7c5db06c60d641af8b5106d606f40df811b16b617e41c38b568113012402683ab01f2073c0dc92130856150c04441cf809206e402c80a500ce0d7c1b189c106ca28941ac833d000a02840e78b59020a15840cd8803100e4bfc44f82cd01120efc28e4089811210aa166c5db16a217f42f88a870e8a077e1b581be839f110c3cd83cd0113130c763404d875215ec044404986ca0d8c1af8a2506b22d441d4833d0756189c2ea876f0ba21dc42e58b5516ba05740a78807101248ec3fb87c3009201340448b51144a2d740ae8b5916aa27040e780fb01f201640508005005206047f8842b1fea11547f984bb0891073e017804b11722be2026ca2516aa01245a88b5d02ba2d640eb809f12ba01b4271804d13823cb479d8cd50ac221742c38cf51e7101360aa802f009a03a415a8af8809304140aa8307005e012457c895d00da138c15a80e8829f06640cb806d020a2574044c04902a9010e03f836306be035408f8b5706b22d441b58365144a05640eb833d1022205c91d89210332065c0e7808916a604fc0dc85d50ba22d545ac806d0086257209fc5730af60412044c33d00fe0d8c1ac835f16a20d945128159102248ec0cc80670f8e035408f8b570f46075c1d585630c36139c26f84e512ba2d545af80f70baa1a0436684c1090d01fe1b1835f01aa047c5ab835916a20dac1b28a2502b20eac2d8860f0b7e170c2dc8b5916aa2d742f9828f03722d6c2bb857313822d4c08d830d037a204c3fb85b3005e00d44ae80fb011201fc8f340d586c60d641af8b5106d60d945128159073e188431780d50b8616e45aa8b5d03be13dc27a84eb16a625745af8b570ca6) (q (ReplayFast.packedGroup 6 0x15dc5a98b611382010c5af868101b9010e186839f06c60d7c1b28a250b722d742fa87430eea1dcc37686930c22194c0c788ff25d21aec01cc66f0e0100ce1b2836306be28941ac8b5107520cf41cf803316a6010c02680a916be022405e8b65007206e43b785d10b961dd43968b5d0d262d84329811f01ae2d5a01cc36306be02f45b2803316a602a45af84e500860d945128359067a0eac1cf80f90ade15f45ad89c100721d0c37e877281f30d8c1af8553017a2d940198b5301522d7c2728043009a0d9451281d7073e2d8432980f9117e212448088e9115a04343ba87730d261bb435f83970e3d04361b2836306be28941ac8b510e5e1d0c5ae815d0b2103e61b1835f00662d4c0548b5f16c2194c07c80bd16ca02240218365144a04345ad8571020a4072086c36306be2d4c5b0865306ca28940eb833d073e149c2ee85e50bd215fc5ae8b57150e1d0c3ba86b3167e0ab41b78b4f025205cc28540f986c60d7c05e8b6500662d4c0548b5f09ca010c1cf82dd0aea04342bb8b5b16c21d0c4e086530eea1dcc34986ed1a7e16dc15685e5167e1acc5ab40bd86c60d7c0548b5f008600cc5a980f9037202f42ba8b610ca604ba05ec04301f206e42a9808906c60d7c0198b5301522d7c272804d06ca28941ac8b51067a0eac1cf811b16c2194c05e866f0eda05142f38b5b0ae22704082902f0f021e0c06c8d3b0d75051633781d707560e7c45f81d50c3223a44ae86bb11621a4c34a8b3f07160a8208dc55303ae15bc2be8b5b138204142f388630c36239c3fb880d00ce065c0ab8159150e073408b8145005e00d407d895c81130d8c1af803316a602a45af84e5008601341b28a2503ae0d645a883a9067a0eac1cf86510c760224337876d0ee21dd40dc8b650aa6051c2ba811a828f2d441b6865116a62d7c2728b610c7a19041788b4f0de60c0438f8617120249c44ae88bf0bb217ac2f78b3f07160a8a08dc55303ae15bc2be8b5b020a179c45f861b11ce1864474880d00ce257435d88b1032e03dc34a81590715022631d836306be00cc5a980a916be1394021804d06ca28940eb835916a20cf41cf811b16c2051c5b2836d01f206e42a9856f0afa15d431a8b5b020a1cbc2f388bf0c362484406878d032e1a5434b81590112036a07cc04d06c60d7c0198b5306ca28941ac8b51067a0eac2ea85d10b962d545ac8b5d0aba03e20a3c39f0eea1ddc3b787230371046e31d865106c60d7c021839f017a0d245b240bd86c60d7c0198b530ac6010c0268365144a0d645a8833d075602f40dc85d50b962d5407c8b5c817b0d8c1af812f16b20d645a8836d00662d4c2b180a916be13940268365144a075c19e83ab073e189c09f8b5b0ae2270408281470bd617bc5ab8a8702362d3c37981ff01b20ae415688f912ba2cfc91d80bd01b6065a0a3c30d03ae218c33388e70fee0ae4033814b12ba00bc07d413f8bce1bc445f89210f161cbc31a412f86c60d7c0198b5301522d7c27280430ba20b740dc8b5b0aee179c37885b71381047e349836306be00cc5a980a916be1394021804d06ca28941ac8b5107520cf41d581b90baa17445aa8b590782157407c8b650d662cfc0b788e91016216c3db840d020a00bc0aa410d86c60d7c0198b5301522d7c272804306ca28941ac833d07560e7c16e8b5b0aee00e44e040d796b2157427281d702ba177c45f861b11d220343bd8e8f0f6e066457c895d020a019c0238e808153010c1b1835f01522d9435180d681df04ac07740dd8b961d0c31a40d787560e7c3ba876d0d9902a61d5836306be02a45aa86810d9a18ec36840a9808603740dc80d706c60d7c0548b6100662d4c1b28a25067a114408685ef0bd6179c5438b5716b60b742b88b59138204141e0811b169e1bcc1e9902a8237386409780bb02ae257401a88bc821b04341b1835906be1cf45a8410d86ca0d8c1af8a2503ae010c026803316a602a45b0856309be212448b845101ba06e41ac8b5106da0eac3c5878d0de21a4c5ad86cd05ba15c43b68b59020a0f4c1e0902c81f3137c0eb815d0e7e0e4c2f0866316ae186c052880d0f8e077c0cc8a8700da02ec4ae40dd86c60d641af8b5106da00cc5a980a916c2158c0268365144a075c1d585d50ee2172c5aa86cd16ba137c349873f0bc22cca06bc63d0756190c36740a987520eac32f86cf0c861c9a026c35f06c61e943cf87a316be2d945b0865f07561a8c367404386c60d7c0198b5306ca28941ac8b51067a0eac30e861f0392010c5aa80a9009a1e7c5b28603037617d45ab8b5d02fa10dc2238da88153187c1b1835f0752158c2ab8b6116b61514394404d89be07242ed81d70cc6186c05287c703be2a1c2fb86030c022d745b28b570e7e22ba021c35f06c60d645a88365144a072430f85db0c3a00cc5a981d7067a0eac021895d009a2a1c1b580a91246035c06e861b09b213945ab8b5f037617cc3408b6516ba1b3439f839881bb0d7c1b183ab0f4a1e8c5af8b610d02197c36840d78c3e176c1b1835906be2d441d485630aae2d845ad87290be217ec3768b5d16ca1cfc3c540a9867a0eac40687c70332077c03380a501ed01360e481d701ad010e1af836306b22d441b28a25039200cc5a981d707520cf4273804d008627042b280a9150e035e2fb86030c0217f45ae8b6516ae2d6c39f879f06da) (ReplayFast.packedGroup 6 0xd645a88365144a02a42df84d503ae49bc1b1835f006600d44ae84f116ae13ec5a984fd16be0d94512804316b216fc31084d503ae0d645a883a9067a0e7c2f585e50bbe17b45b28b5b16ba2a1c3a185cd07061dd43b98b61169e1a4c37683010ca60d9c0c7923911f20ab491d8b3f032e02e406d4035808600cc1af836306ca28941ac8b5107520cf41cf8089006a183401c8b5309e613b427c8b5516ae2d7c03684a10bd617942ef82b910122d945ad8b5d0f861d0c2e687db07062d840528b4f0602036c1b3819280730e7c19e83a906ca0d7c1b1835916a200cc0218089006a28940548b590b7e012406d8197100e49c444f803916be01345ab84eb16aa0f0428e404d806618841af836307520e7c2f585e50bbe17b45b28b5b16ba2a1c3a185cd1c321dcc5b08b4f0dda0c040c74039867a0d941b1835f144a010c5ac85bf06b200cc044839f16a2012406d81971012224c1d4803509de13d45ab8b550bd6177c0368b6516ba16ec3a1803880930e7c19e83a906ca0d7c1b1835916a200cc0218089006a183431084d50c5228940eb80a500922d5c2f585e50bbe2d945ad8b5d0e8617341c1877516c22d3c349830106ce01345af84f50d522d544ba8b3f00da16bc15581570325013615c86532471012627584ef16aa2d7c0368d43094100d651280a916b216fc317804d02aa270402487a5193a2d7c01a84f916a5012631784d503ae239c30d806d101a2d540cb84f301b62d4c052804918cd01365128b590b7e13540eb802f014e2d7c3d288650c361f0c406838f009a065a053c0d116b2289427c84f516a646345aa809f078201b479a408981a20e7c19e83a916a228940548b590b7e18bc26a81d7020a054c0aa802f014e2d7c27c84ef09ea2d4c8c68b5716aa027c1e080c500da33b4044861a814f04141d4862f02aa00bc0a98117067a2d440548b590b7e13540eb87a5017a01b45aa84f309d62d4c5ab80c510924bfc45280a7150e04ac5ad83df0a6903162f285ed16b604ac54340bd85722d642df84d501d21f7c91d819902b22a1c09581270a1502a65ac85bf0c5e18242ae855f0ac215545a98b6113822d6c27984ed09f613e42e68b5516ae25745af8b6506da1a54054814f02b203bc54340a99006202448b92e9247a3a3c37686510e55010e019862f06c60d7c1d4804316be13e427a8b530152158c2b28b6113821ca4305831c81530d941b1835f144a00cc0218b5f09ea2d542e184fd12ba01b42778b5709f22d4c31784d506b22d441d4833d073e01240448897017a221c1df840908ba0f7c0548b5c817b1c6c0194089901a4bbc0cc80e3009b029406d4043806618bc26a836506c60d7c51281d707521e940218b5d0b72013427b84f309d625745a98b570bbe02245ad855707be218c440804908120efc38d408986c60d7c0218b5d006601342758b570bbe13cc5a984f712ba0d645a88365144a05742dc87a50c4213540eb839f01122d842b18653117e212447488ad1d1e1a4c34a8b650eea1cbc2c8408986c60d641af8b5106ca28940218b5d01121edc019804d09d62d5c2ef84f712ba16e43d2862f09aa075c1d4833d0e5217343768b650a0615341b686950dde39a494b8143138102261b1835f00862d74019804d09d62d5c2ef84f316a60d9451285b90f4a18bc26a81d706b22d441d488032476245c42e856316c21ca42e686ed01c22d92026c36306b20d7c5a88365144a010c5ae815d0b7200cc26a833d073e2d5402685dd0bbe178c5ad8b57150e13c4276895d16a601b415c81991a8e202405287c3105e03a401a89c0809b0d8c1af8b5506b22d441b28a2500862d740ae85b90f4a00cc26a81d7067a01345b080d5150e02f44ae806d0112066493d8b5a817b0d7c1b1835916a20d94512803309aa1e940218b5d02ba16e40eb84fb09e22d4c5ab8563086e2124456858e81131e940eb806d0332351c91d80a510ba401c2b389c0809b0d8c1af804d16ca010c019862f07521734396862f0c521494287841d00ff00141eb404d86c60d641af8b5106ca28940218b5d02ba16e4019862f07520db439f85e1009a2d8439486ed1cb21e2a026c5e106c60d641af8b510e7e0db41b28a250b721e9401984d503ae0ea406a8a87009a248445f81d90ab227040778b5a809b1e2c3c686f10de61a5434b8b5b169e2d5c59f80c51c31010e019836506c60d7c512835916a2010c5b0804d0e5e1db43a18b6506da02245aa85c300fe02a62808b5a8113135427b84f309d625745a98b570572194c2f58c6e809b0d8c1af804316c200cc31084d50c520e7c02684f709e613ac4ae8b5316ae0ae42b186530c6a19bc36088df0a0222945ad83df0bca14cc37686f10ee62d9203fc5590f4a00cc26a862906ca0d8c1af8a2503ae0d645a8836d027d01361b186b7006618a43468634808700cc31783a904f900ce1af836306ca28941d480330b7e2d640218b610aea09f2021c36306b20d7c5a8804316ca0db41b28a25006616e45ae85bf16b20a3c5ad85c316aa184c30385b1067a0eac1cf807f0de22a1c2fb81b90ae615dc4e0808916be1a0460f804d0ca21cbc65f80d881130c345a98b5b0de22d441b68653031e07fc47b82b9055a245c4ae8b3f247a02e4939404d8d021c02021c36306be0d9451280330b722d742e18b550b7e2d6414c85730aea)))) (q (q (ReplayFast.packedGroup 6 0xe22bcc5430a76073c2bac0df079a111a2b7c1dd0731159e01392d28acb040418a40cd83560332078c025083e03c402844f789ee4be22b1c47b03711586291850c88f7148c23d455f84b648b22aecbe706422eca262c41f037111be00283d888cb073c2918309098a0f5a1c2c4d106110d56322855c863b0df41aa40fb819603ec62d83a3186504961738124839f11a40e74167865e34bc41e816685ab11bc232831d05a9024604883848abb1524190455b8be217e4223419b80c2066a2acc043037111d623a841f004a0f5a2aac3f3176d154e20f83d688f311e42918597176114e60dc81e30a8e143a283cc592392464218ac0630b520a6a0efc31503be141c11090f2879b167c1e6453588de11940dc4533a27e4404197906e8a5b0b9c614452b830e00643ea83c683e307c419d451d8a3a005c0068efa8a3b3d440088ee28a0f085c0ef4503a2023f3c14390de89fb0a1c53b44f5844e08a40b04121907e160409044f188ee00a494c44e58e5218942b78134824b06b4143812489c7416c369905c89c33dc43698f6e89bf3d5c3698f5489b73e0c3698f8089b31b4c7b244d585f60ebc59842bf8dba1972117cf810daa3e1205ac00300aa013c05a82bf104903e611780f889a7128c5818ac4828f06b40a344cf80c6040413a44c98b561cc21e0cbc515c90616228801f23620f540878251078206140c980d1013d131e22b87bd17a22244288850d0b02364a261c02125a50b163da87bd111a21cc628408f811e0b1225ac287199112ce130870c8943128c03e444988b2061c00a8a2e87bf125403e416d8892299c002800714e63fe484d90a1213a05b431d863d0c8242948549085036e14c41738faf09223d3c59c801511fa2c5458e882b07e604ec1ef8ef88923001c8fb839916821af42b98467897e06e2145c28b0a111176080905e8893299c850863d2152001c539909d1ff2007436b90ab0b4e24142274443843e2b3a219c6d3229500ce0198676885f12f40dc442b974202c2207c6d322d1103656c8fda881700541d3440984b22972201c25b03fd0fb617d8b8310410f7e4fc91b686f7001c075828f06f6031a1eacbad0fda044a1e8c3251c590e0e1e883831f790f466b48287051a43d21e6c59503710ef61488aac876f0ffc10f888f05fd0e961d28f6885f7088400881ea81df03bc17d4143861e050a094c01302510ed62338490873b15cc936430d804a0c321cdc01916790dce00f84c8809b0dcc0264095805602521ccc0291ad90e263018388872f00543c3439380261eba01acbb708fa09c40bf80350d19012e27d804b1961064e00e813d03250c8e16d83228717006c00e8a34870f3e843698f9e870b2c2c34743839fc20a247e243799f7e0a247e3433f8192131c19f40f5837215c407b80f5059208ea191c23f06450d962ef836482d745240b5909c86df3e041f68f4e86cf125c54f427d84b209f2093c367024d0d961db85b516d50d86369905286af0b9c8b9434983c6143a0eac63f03a90cfe25a81b8867b125c6d243218bf61eaa163c2c70d9d0c762e485f10371046e2de811a862b077c78f82191e050c3621187e50aee0142185c29106e90c262d38446860b11ac9468766860312745eb8e1c85f72edc23e8ea104e205fc20f84231d0e012c04f835d1b690bce4168bef084a218467f8239011e015c166c31918290b2e1288860857b078c28442ad976e11f420142a980ba009c318800885470fec24a8a9e853326a45dc9086851f01640758a16821f003c08740978472109404b427d959e46548f741b78a620b9c0db427b8d722f1a042c4a300061d9c23583f3010a39b2116c8390f3a1cec35042239bba169c228844f091a31aa065c0c9070a032a0ffc28d17122fc494041f184420ef20efcefb2162087c84341d99dba3b9c771821907f23b7c3268ee483af1e7c5fe41d58afa0c843954045805201120e8c4b3081e0fc20e7c463037107361fc80e0839336ac761872481bf12b406f41bf80c209d20dec5430363148c0dc409b81360d8404e419b8962112a054c0a907c9066607f853f029a04d20c9cb950079063e316842f06ae06a20b9c05d03e105a62e781b882bb004c0acc64b094d05563698f1682a737c4287414f894625ca0a5c09f0d1e4a641a74149803a004c778414785ce04920a2c145003a00640098eda828b0514779800d1e69051600a800f1dc5050e93182f2827f128c564412f90fa474c3dd800b17b504ae0308d7e82530fec5d74127867e0bec4298330823f058411e8e3903f1046e3e08764821b017413d410580ba09d207cc295041d03be23e882c81c7116c130867e81c3007470440dd805624640fa82cf0422044c6ac85110865036e5c480d98946210206bc45b1c61035624e8457087103161ff86a7148502f6841805d1e9502e60bd8633030102a62938c410791029e22a8cd6811321f495e83e31b5e0f1a036c5a70a1901362f38622809315b41f484ce808f088c3d640438a462ec201cc3d5000a143201ac2cb0cd238fa019c36306be0d641b283a9067a2d4451281d700661354317804316b216fc054803512ba13f427d84f109ee2d7c5a98b5716aa1e941e08039020a054c0aa80c5005e011c4328af925be195c206403986c60d7c019803512ba13ec5a9804316b213dc5aa83c109fa2d7c3d2833d0752) (ReplayFast.packedGroup 6 0x1eec1aa882b000e03fc5b98ddd089e162c1acc451091a29b4578905284e7014400f863b0b4e0d5400380ff1bba113c228848d17a22b941ac851b04e50d66527853120250d56712806d0a4e14445728bd1091a114418442d58a8205341c0428b9e0e178488542739f9644b44e7904683bf11b40cd849083b308642af41cb805211b45a0875b03a60f5a0d3d1431fa2440c10c84b4834718ec8a34179802e356a086c01f13d10146028810d061237741f78178821b19142d3815b000e113c8cb810d07de12dc28c850882b738941aa85430a7614d2086c4510c92191404685a7171e07ec17a812b0c7e055c227919707de12dc28481cb0a221af4292857705ae0aec11f814517a2138c0ef8118811b169c08686a50ce21d6c30f828280a3169c0fd81a300a20414352805d0eb60014227846d02d61ab42ff91310c9e023413940518b4e056c0038ddd232e01448ce846905ae03d6145846e80a3056c0038ddd08a205ac2d39197089e03fc00281a303f644c40d3801f0c9e028c25e808d057a1424313856d0ae203d402884e5143a2ebc35881d92369056e0ad81a30b4e06fc712827500da000c2b58637066e2f0c16a846b0caa119219bc5a7061210bc3568e8a85ab38940368bc30eb9056e0d185a703f61a4c327815b000e00146ee919702d6069c8ce846905ae2f9c139c7070a11069e2d3844f1bba069c898808d0a121c1c29e874905aa164a046c4510a221af41ce81690aee02341088219042e015479041a78a8a1ccc284415b8d26169c0ab81bf1c4a09d403685ad0e0e153429e8379053e072c3a98749034e0d6419b82dd02b60e8c29a8273061213bc34641a38b4e18f431d81a30d4a0174338875b089e17fc141c777073e0df491541a38c76451c31d85a703f60a0c0d18007000a37742279197233a0e4423481bb17cd068e2d38157037e389413a806d00060de42b58523053e11940d1855b0bfa11ac0ad42838b4e0a0c6e6845102d60e1422884e5a23e444c807851b0b8e2f448894385870a07b47c38f8d0a363cda1c2c2c31f0e007c5e842c3802e09643ee42bd82d2154415e4283a20618f42d382891fa20a0c00380ff089e104c2468f4306163e3a141ce2500da15ac288863b0c7a169c32b8547050618a45e18384850738942a3806d0ad618ec31e85a70a72157436285350d121a34184876d04a209cc16184ed05060ec433682e109c9195e2a8855b0bf611443a98325231e20fc95e8b2d226119563ca8be68c6f18dc8c0415b84ee056a329c51b072d178610b8b8319b90d560368e250b4e1cc42a1835483db005c12c85e103d9171e00f80171ed5056e2e38a23168e056c54243558aba17443a883550e9118de7f18f8b0bca4472319c523085d179600b825913d9172e2c08b8e84fb18cc839905f0b9641d431b827d0baa192c83245e388a20fcc03f427d87ba086483385d50c8641bc83c85e50c0209f41f985e320ed18e607f92128a7303fc29c46378c6e17522e5d0750b9618e400f90650c8e41e424a82b28c73172c83a83f907ba08642ea86430bc9172e2e586378c9241c22e5d0750b9618dc832864d20e118de31b864520e118de83c801f0be518d61db87b08c67173431e907c8c63085c13e462588ae0964766462387f6183230dc47d0889184e16983d48b97172c835461184a209fc125460f838221bc4468c588c1b07f41f1851110f214344468b748c1712543034609a33e226a303cae5179e4872301c49523220bee5e7843c857f088441088c9057e0bea093cd9b1b2e049a300c25b0bdd17de23b83d682a304f40a889bc8beb1ef452244b987f612e22f9c7b30dc917c683686d520d117be14491ef1072464c65645ed892a21122f5c28905d117a600c8c6a8bcf149c8c845e5a0f241c48338495243e2b3a2f1cbb71e8d177e10b85de8bc347d48f7422d85121254116873d0e821a8457b843c845b125414484cb045a093a2efc7b3159d177610c8f4c8413115410445db81fe0bd22ecc3f31a35175683e85cd8da641ea2e5c6d320d117260988c610269170e251829105ed048e09d81228b830fec0bb45bb8a224b322dbcd0316690ba617487b914ed16d643980e08b67464424a874e8b630fe405344c5884613122a9c553036116be83186d520c108c624a8289095d03e690980f9046200940048161041e0c6405a4593889a465c3d042c185820142275c5770ae6014216bc48b090e148416b8be682d313ac0b444d989b23d9a2c7c259002e312a2c5caf51fd1161e89382892311080e903820282a71c2c0a9457f84b609647be44f98daa4432258c6d520450e061c08132895f0ffc90f8a7682a34a0c0a8446784e22d3204fc2d906ba027a04dc05d013510be22384af085d062627784f90311062e119919d03161a321b1c4b108cd062e1b1818a8ab31564148828d21a915667e082891f911046208855887773b540c486ca86f301841dd83788afb03fc900457b805201742a740438b2a010a2bcc523079a06e4226855b000e143a2bac521119d1046290841107a5156606f8575079a12dc2ac45198b9e1462279c025255112ce29083cc88831ae414484b2887f440c838832f22990aee25d84b7088210fc239853508320a6c28480050aee0aea1f4c9191c862c220e7c4f3085106c62b581b0807315e42a1853b039e12b41f481bd079a)) (q (ReplayFast.packedGroup 6 0x14e2083c0bd070e3e6c00887bb1042085c6548fda80d72e3c2a585a10a160e0403591ab0742041a1c3c463003602f41c3801b1f39118e05e8eed017a118c16a8fd100d219242574463817a118c2a043878c920e1a2a0c1571fa219240ca84af9fba3f5463e8fa288c702f416ac63f1fa106565c7854b0b2e168428582d50a4902f60ca80bd00360044778445da3fe226a217d04f236e45820ecc6430921069e31f8f0c817b069c0ec80bd085e085c22e84630c8a0fb2248d10f236e410a1f6c16b07d9118e3dd8821203a32a48af445d8bc2085c3dd88212042114e654916c885f02f40ca842f1e2a1914786442f962e3c420d3c051032a1eec4108f0f042e07ac80d82d322a902f60d381d90179109e63b85c31056149c8e9850f0b02387205ec1950c76014405e80511e1d0c26369913a834f18fc1844195834e01440ca4371a21e0a2e369910c842718ec8a941958426007c00d900d202e406c1438195092e1604287852716460bdc2288219105a4072109c1d9220a0a1c66482130432454c31d914e83b3125c30341a7834e055c02881d9051507b624e86452271076600d801f0016403480b863f03da0762145c1a7003640620d3c28b06e2069a1f5cd65195a45721b8c051024e1ec48c98371050e057c656849d073319148ae4371a20e2c5c322910a824f1ec48c98126834f0a2c0d3435588664522194c49d02bd0a2e028828a86131ef446e80510c7618f48a58e65228e0a4435086f719090a2e0f3863f0f6a20ec3d892030f7a22448818287049e0c040d1415f850e150449e815f2439092624e830a83cf18fc8a04195892e0a1c0ca843d03ce222c8c9858483db10540048bb700c907768bd86d322f106de14885f51c3a1a7c058845308aa162430c4127a29e2af488240bd8bc2454a028c0bd0b4e1d6c2368051213601445ec85a7017a1d6c236810500a2077405e808d024d02f62d380bd037e37340b6812b00a2124422881b703bb03d484d41b79ffa42b453690b8817b02f4028845d017a09d4031805120bd05b62d38007000a3774227846308d214240ee83d8824717e41f784d0817b0144091816d017a169c14580070a1e0e64286416d80a2426c0288a07017a014484d805101ea0d5205ec5a7017a12bc09340bd80a2124405e81270b4e0144322816d000e29cc2278faf159642920b6c5a7171e014428787310a4e3ebc81b81252151049e028909c82470fac7a740f5800e088c0b640bd80a2423203ec00d1b49014626780bd00c201442d381bf1bba113c8cb812b000a03fc52d84bf00fa41bc28c80f480fb41c424684510f0a210c77b90750c7a41f415e807d0406109c43d821100aa1fcc091408d8c8a192404640bd817a01746ee846d020a04042d3867100a2296c579907720de04340459071044641d431d863d20f206dc83e40bd899e01441b882490b4e02f45798fa71e4e143c286852308c615ac7cc8fab085e0b4c0f640bd8b4e10d41438127142a3d24287850d04ea118c29380390ad6000c05e83090af2123419485dd05ed12be208803908c614221ccc52708c624741844371899e01441248371003e0e6457983548733007c0938a1506a90dc67d28f470bca0dc4532863f20e10dc62d390710e621752124c05120cd024e96a80930c59074e01481d30731085614384ae84272534251825b051225342a087bd096a1ec458b8c8504ae0dc446e8215240646a430b80b0824f005c3dd883f105609643978287096a2dcc1248213024e2872141c28317cd150614387d883db07b47d44491940e28d21f5c0151ff105e67db86d31f6901460bc855b07d618bc02e805104ea124408685408ae303ac275454187d618bc02e82750922169c05186710a8244e48809137241e30b22b6c7bd12f5080e173853104050fae02e83eb0896113c2d2826287d7017425f836304c60faa2adc17900ba01442ad856d0b4e377407f844f08da44047e79049091a27a4578456d820a05e22adc01f0a8301744c2452d81fe130a277c48d04fe0bda271cfdd13aa45ba0ecd01d03b2407a0d9c8311d7d05e60bc84e300a206cc0308f3300360a2a271c05102f206cc00b806105150be6654910c8367138c7ba817900a2007c17c403f8cb606cc01f44e382f2014400b87bb107e138c880825923de44e42d380a289c7005c17cc06113090a2e3de887f0b4e377423182f882f30a2c0bc8f291f86005c3dd882114263f52139ca13002e46ca0bcc28b04e6014427184ef02f23dec10c84b500363cca277cf69002e1eec3de882b10fe13bc65687bd10fe14b429ac6431ac914b61ee81fb0b4e0be432784630a420cda277c5a7202244a41cb851105f1138e88084e31ee913b6321916089c7179489a428b85163ca41458fc304b21b9c389428b851613b40bc82870836138c77044ed84e63dd40bc828b84e64404271863b0515138e4168bef08c7118c2e7846b0b4e138c00382d689cb14441cb44e38b4e38940d884bd8bf62f9a237c223000e0d521d1c63b1e290e163ac88750b810de64bf8bd086b314c4296427386f209cc00f80510b4e0d5400380ff04463774227901d06b23f521bcc273003e01441aa80070446441a17fc7bd0f62232c17f42738c7a007c02882730b4e1ef443f8355000e03fc227848d1fba01f47d1427384e6007c1bc805086fb18ec81043798b4e) (q (ReplayFast.packedGroup 6 0x3c540908f7e80e71ed441d87bd11ba21fc24a82890bea1f74039835887334434880910b201a22d424a82d30fde3c1c1cc8f6880e71a7c228807286b30f7c616863d22d105ae03f80bd018e0bdc08b800506b218fc881839102d61ac450e8f0d1eee0e8e212889886b3138c31f807f0c7604340b590192292440c1ac8a1d0a3604847bb42f794ae006c17b87bd10fe22441d18a61042618ec62143a394ae006c17b87bd10e6296c51080ff05a61fbc28d88b51dea048450d42f78c7e2e32109c49518b2178c1f140c9820209f2063c0bd00a218ec80d801b0c7a454c8828a5917aa455a05ec0bd18ba16ac03f805f018e032431f91fd0c760e1402880bd042631742888c3b0a4e0e8c1d7801b07aa085c17b916d08bb184c82843d58c163c521d7cef12042085c17bc289092a0bda1d1cc5d0a2213241d74385a426063a109d01b1e1e45548a982d3051237aa064c0c700a201fc05e80c918ba144461d85270b56084c22e84ed070a3c2c10b808720920f54169913a870b30ec2938c5d0a2213b400d83850c160e8a276d017070a3bc2271c63f2261117603f80bd075e3174288845d0c7e1326786904b02d60f5222ecc3b18ba15ac2d581c30a8e1d540c743afa0321324200421398ba144475f863f2552002c10983af08ba3dd43dd8821141a44ea22ec4c70c1611721d7d0171e6618941be4213a26233dc7bb40c9819231742888c3b0a4e44cc7878213070a4502109c4c917c5032675f92a900163de412c87dd0425031e05e8c3b0a4e01fc02f805109c6031c8fe863b220a4034783910d2216085c65483af2321031e27180bd18763174293807f00a213b4882408780be070c96a862d031e021c06384ef019113b6288900d2202006c2768ebf070a3c1a276c51119ee3da20c7c62d0ba6063a271c63f2205134e5679152895f1254144869088a73afc79943eb9d7e3da21ccd1b507322a7a090d1b114a22f4205ec1210036005c03f80bd0242004400f8f0b00fe048400f801700363afc79a41218242014413e807f07d612bc269863b0c161eec000902110421f3c2718f15042e114a271c82d1d7e11447bf8259235d134e028807f095e18ec305910a895f18ec1df910522a60a24209824e87d718ec31f910307d6451c1448ccd1e190fae028827d024218fc03f882d17de3afc228851102d640647bb8259022a1fac8d7412187d6048402891330c1618ec31e917d0da645fa1f5c12107d6182c08383a30c1601fc75f84c708bb18ec7bf43eb8242014403f83eb084f041c78743eb9d7e4414109828908263de21f3c6d323110f4624a845d159d0e6610885d8824318fc090863b06b33c3488185df228d048631f812086431d241908750824344c431f863b00fe0e6475f9103228e3ddc144845704b20d64090824a873318fc1cc418d831a046a1ccc05122810db631e916e86b309646c991d523dd093e89992131ef107ae88092131ed104e680b80bda4263cca03fc05100fe09f4080806f80a201fc13e80bd00de264409c41b79e32069e3218f148273006c00b8f3280df004400b801f1e1601bc7ba4103a21a1b4c321910e817b02f4028807f04fa040c7ea8c3b1f8604e47ed86d30c863f7209cc52704323f64144840d0a923f4473082f6820704e405e805100fe09f40d381030c8608641b88287195a20ac411887d103630ec29388f106b219148a44103834e08640fd829f1aca32b44118827103620ec40c81eb06da0e641278325036e1b8c36e84c91cc20a945808bc102062f221ccd10b0992109c881436d9aca32b441388191076208c40d821906e2093c19281b706b31b4c6549024836f45b42d5849d1225069e61d85271752132474c9142827302f402881a6824f1b4c89e40bd817a014403f827d0c76049c31e840c824f049c31e8c17052216ac1b88c3b0a4e134c1e885b2824f18f431f8354817b014403f827d1876149c8828fd30e5e0a1c31f9141017a454448f8839233e0f9c31d8e64817b45047e986510cde18ec8a98e6107ce21e491f883b1032128c5628b89235202c4350836d04ae1eb46ec833080ff014405e807f01fe049c0db801b20363e6c80e8a57092e086409c820303b340843219024836f069c0ec87bb1056125c0db815f06b20864656853509210d66535915d06b213b2093c0bd00fe0144093801b20363e6c80c901d14ae086409c86c8824f03fc09381d99faa12bc3218fc30be63f62093c0ff0f7620ac09381b70636086425a81d907d50c6e1cc914285ab44e4321913c82731274148813918ed079e8a38643229506de58b849d05222fa453541a7824e3f4a03fc0bd00a203fc31d81e7034e06dc00f801b00220f744f48e611f363fa48108ef1084a01fc1488451191e1f5c62c41b7834e079c05e805107ba18ec07f8e61036e3e8c46a863d09c506de328815f22161ef4448887f000a27540db8bdb14c1069e0f380bd034e006c31f9018834f0b5431d80ff000a069c31f9146834f1ed491f8291093a17845618c8f016208440d3904b01a20c6a0f3c05103ce006c80d41e780a202f40f38fd30c7629644ea9152836f0d9c74c8557092e1ed491f87bd11221eec46d81b68a83127421c410787f600443de88fd10e6149c62085c0817b02f4083801b1f35041e05e8051020e3f4c305840d0c863f62231c02508ea11e401883878a42) (ReplayFast.packedGroup 6 0xec21a90370a9630ec13e908d065242921dac06b073200ec854806b07321914173803b190a42921d1d0b30daa42d20a8c15121921b54866439da22e1b5488c43998c9212621cad0570daa414a1c8d16d0daa45c21c3d1630daa457a1b9d10d06db1b54888436591c6429a1accc8522ca022c89c4347a1ba1b4c86d4337851a38520abc6d702ad0c6e7cd849d20410bfe369916680d7193403542f9a2d61b5c8b442f7a2d61b548b3406b8c922ba2034c54b01fe01a461d806a82b719140ad42d1804a154a153c52108c909ce290857884cf135c1b240478572011a12bc3371b61094e23587a8831711ac0c5421781fe118a086c1e5021906f629081bc840738fc1dd4201803e281a0f5c46b0d1d010e2348042839f0dcc28e41a78b9e0e7201dc1e5007505ae00982a28117022c16241578da643fa0a8c6d70da6432a067c649019d04e6872863b21d10396320915c819f193460c40b980b6040430e819d0b3202e2063c3f912e500fe10f8405152200fc53b40b7a3ae10e2043c4eb016e0fc203fc00f1df101ce00280c680cf073c6628428807700ec033801b2019019e01d8073220e00ec033900d04321cbc3dd8a5d236a20ac7098e0f019d00ee0438067022e01cc03f803b002e006c008810d203a08640808f331de211ec6ea847d203e096c30090210c8619142c5902520322dc43f482028077021c002800700ce045c039807f0076299480e81570f762084415883f01ca084410b8f1102723dec506915e827303ac42f83a10752285c30885d681cb2b3c8db82468077019c08b87bb10561b9463c803b0b16029632190208077019c043810114ba1eec4158cad04fe08648db825304a200043e48821236a10240028007022e01fc052872f195221dc977842700760d34075828f073e175a01dcd590076101c072403b827a00ea067c34705a60b441008c79236e0a9c17284cc810f01cc03f8087002e006c008839904320f542134087810e019c39780cf027205ac10c815107fe37b45c188211056232415f8a5f03d231e4656865d0cb6219c36c825705c623e413386150e3905460b58219019e01fc2138ebf069a46d209cc139019e07ac03f4139819e021c1ee806700e601fc028872f03f60efc09c827304320fe469382f71d7e08fc21681a7108a0544684848f17060afc410882b11921b640f48cad0cb6095c1334151822e054480d41a79e1e3c642f681a685ef3de42f6922884e70e648a7821707a23a7412340cf819e10240b5c08700e601448a7915f0c161b4c12340cf85f2033a09cc08700ce0144067821907f2441469385ed221e190c88540cf80e6441a043c07f02d601fc1398067010e033c10c82f702721eec8da882b05a646dc1c8864922790bde10c811705ee1eec8da800110560b4c3e491b71f022b1c75f86491e310bde2298ef10c9210142c59025072a408a139c0cf010e01fc1f683a2819f033c2048086819f01fc067816b803e005c00d8138819f440c043836d00cd021e039901d00e6450c033811700fe006c88387bb1056021c12c87dd0635021e1cc82170c9210ba033c07300ce29ac52b82190036314c8da406780e6019c827821900a241340b5807f208609cc79f8ebf1dea004411883ff20a20bfc17b406782d601fc02880670432033c13e85ab187631742938086819f05ac03383eb070e01fc02880cf07d6086403f83dd084e01649098ebf00120ed478587f506b1109e799801b06de46d2067c3f9003e109c2f6860d092201645d78437019d12461fc801f04320bfc91444279ef23afc21343eb84e60e1e17c807f03d60e1c03f43d59d7e3bc21c3cf691d7e041c78342f98432403459c882105f101d622b8a3e80cf05ac039807f220e019c7bd83992426041c89a406780fe0144033807504fa03362d5818f18b901d60288073229e01fc80e8259002e061c00087b50c0e104c3e787ff091a09fc8d78075086e0344066816282d701cc0b58a6b171a03fc1c3864518850e1e82183d514ad05ae127816b070e0fac322905087d701fc03980510a962e3c3228c3b0a160c6c2c0827d0a22074489c801f22163aec7bf8059019d0e1e0b58361a28e190c1aa417786c241520b5c07f02ee05ac14485ef04b20e1c1eac01b0be50e8e7bb8ebf1e190e1e7f490191e66114c2a592131de2142c80b851105d105ae0bb807f201a0e1c82191030a96142c28881d102d62d9c8804387849e4034821801b00fe440c2a58b8f0c92142c2c0851103a23aec161c309227907465c785970a9607441c34177849e01cc03f91072286413c2a58b8f0a1616041618f7b235a14440058001243a21ac24683f107e60f3c0bb9134849f014412791410c8a454a127c3a300a2093c03f43af882e0fc2127c24f0be64412127ca59003e005c12743a380a201cc8a74247a2c2190c8ae40cf84321eec1d3921d104220ac400848d03d232b413f82472422033a1cccf7b1d7e3c421c8d2131f010db610c81170f7620ac324849086b3377c3d842f78c8641520b5c3eb1e0d032643e91d30425031e2b88898817b40841ef902480e7031c05e807f05ee05ac0398117000a18ec1c880c9002e006c0088f3307463bc2064c7bd10fe2244109916d0da60db2039c16b00a201fc05e80c7021a032417b87bd000221cc40d863b073201cc8b69139204222d450682d30a36))))) (q (q (q (ReplayFast.packedGroup 6 0x37c854802b011640945828b391e323e0c20a8b9300e6484a06fc2890076037c0168b9f104e20ec8f78251095200ac48c8d371c860dfc5fd82d917264be41cf8523059a047c14e828f01e2121a048c0910931037e01680610976037c08c812b048a167c07d4091805a4aa4015805f020213cc4c882f5187616ac62e853b0a8622a40de81f30a460f3c392828106461574048818103c21b1c07984fe81bb094406e412382ee305c091837109320b0c01680cf028a455c8b09173204a007428d827914da1f741c98f8308a209442228f18828b0a245cf882b0f76007412f41238c9a2ba208ecc3b0b5631743ae876b0641033e0168061097602362d3844e80df006475d406988ae475c6c94039988a1122016c649081a01a401686490072104423680b9093100b6324849900d21914016864d011a169c5c7864900de033c0038005089a113c475845107de14242888bd1208a41645f2903c80df01bc03485a7011a19143268565019e001c226844f232e114424683ef0a12144435e848b057605145e8838317d24202037c0690b4e2e3c04686450c9a1bb417a8565065a01bc0678007089a113c8cb845107de142428886bd09160aec0a48bd0819f169c712815b07de111a037c29f07d901a6037806917bd00b601680cf0c92014424c40cf823a01a40678069217a0476016803b07310466208803901be009420a83f107b212dc28c410d80761262067c649217d00b608c802d0c9a1924876406f80d219248ab402d805a01bc01c841108da02e43268156817305b4712406f80d21214326811c80d70cbc562402d8c8a01ac00180050c9200b403480b91fa500b6037856500de01ac002800304ea033c3248abf000a000c01640cf80d61924002800300d2033c0919152819f01ac002800300de09d406790ab021a04663269084819f01ac002800300de09d400580cf0232054a067c005000609d4067406f80d61924002806922ae427c32690e300de1b5c8ac402d8536167c2ca80050a960e0494183cd04ba00b425683ae824709d460540b984ea3072035c06b0172192460540b980d602e43248c1c817301ac05c90ab0c920352086c10d20be16a439880d4821b0a4406a87310b02059c84640b98c9a02e4035815502d2043400f81198dae2c5c324863f22c1043608c8101021a048a08cc2910bc23c2c2618119220105a63248c1882ab43bc89f801f02a72c5c31f9162828f192c06a4123a20214cc4a1411988263dd207bc64b181502e60358069175502be62f915880d702bc03580510b4e18fc5c7864d0172001c080844f233637743248a49096e048c2ed850905b6144435e816905ae15dc15d80f7149a3cf481a9031072e410207bc23f02321c1424d834c817301ac2d3806d1c4a1cc42a1832105ba056c256844680d701ac034864d213e01a407b40af811a02e4035c64d0c9201a47e980ff00d602ba08ec03b21c502be81c803b207d01ae03480ff0202051c52487b5247e01a413e806b035a0a7c17a91530ab22fa454980af091a047445d81d515421bd48ab4147853200ec7ff801d215d02e6324864d011a01a41ee80b9022e438c127909e81ef01bc87140b980d20234326814701ee317461d80b90a7614920a3cfc100de3ec207bc0f7011a09f4034864d02aa01ac29381ad02a6051c31f829f047e454c2ac8a7909363c3a0aad03900de40fa0a3c50b00d206b43da923f22a615645f480af091a03441f884eb082e0d22035c06b21c503de324808d00d2193407b803b248d03de844801f21e101ae01d90bb217e40e4148814680d319241cc806b02aa01a407b808f811e003c00a8ee0811f3bc40068f3280d30e640aa8069077e01ac00581951fd2006c00783b5011e3bd20cac64500d6055431f81a103da01fc0059261006a06540078f131e223c047768f15153a3bda0cac1951fdd07b60fd83eb07a901fe03f925d1de101fe00d807e83430e640aa806b001610d43268645011e498413e8195003642147d790a9049242920cacf9b204a4084802831b061503de034806b001610545c98521058213dc03480f707620b2460a87fa811f11ec034841517264be45db852108ee0b040de808f07e224641f481bb185d05561cc806b001605540d0801d00324094799864d24c240348028fef03da295c0ca8fe883db3e6c14383750c8a0c6a0d0c06b00163f3c80b913d002a3dd432692610a06437c83781ed0c8a06820f6c1ed06e90fb6837913921be0b9c55243099f5e007c7e7415580d6055418483ec82ab01ac1f6801302a90e2e0a48f0b001e405a194c3291e0600347af420194220e2c1008f34880b101400f80131df110163fa909a87db44f40098f1887d71b4c78b800f20450f5632690ec8653004c00c815d1dbd035636b90a880d71924035408b905620fc5ff406b881a1924194864500d60f54045802b184e45ba045c3d500d61914194913d011603520d0c1a120910f56035864507aa1eec46d8c11093a0a4437b86a087ab1eec41583d481ab45bc06a905486b307dc76081f8834344e406ac5cb05223874706888b0356464c4a3857c81171ef444887bb1056022c1ea82e722de03540d08c768117022c1df835905ce45a21eacd6504090f464a68b2f09690eee89f86d522750ca6035839900763ebc3248328876b40dc034909a865301ac3228399076a) (ReplayFast.packedGroup 6 0x3169098f8104b23c5c8b684950c8203148af41d5892a004430341c383862f8c03084990b4e042c6ee86410ce2113c2288201091a075401684330da60de489e41d58b4e113c246802d22be44ec1599148838707545f140cd987631742d581c3019a151c29f83850ea90776024909c83ab00b4030864703aa03fc24c85a71bba113c8cb84bf057a189c14141d5837e12620e7c221184503ce2ce81e101e5069643e82be834329640c18c42833f394c6898c58833b1254479419588aa04a20c7c1eb058e08ca0b2c58d17d611440028007065e4cb4339816482f3116c5d7402181d6008442f416981d60084027415184b24cb20a6c3fb035d051e78c889b227904b61ff8516825703fc0d2410b837e077c0b640a987f202a2022c029020200c429080450a1e168c2b18477063d01162a2810b008903d622d852a81b336e4252818b03121342024c089009206748528a73136603d43de909f10fe12541ef82b3215218f48504049811201240a683a3211a0404855905f13662fcc0a390848113429484680890092426c4d9860a81ab143c28683210ba21d72044d09f0112067402480d5003203640828f4e81b303640d08309206e42ac73c899d0b5d036600592fa81ab067406a812b01b242ac0288e250a4e251447e8fad07f219047d9412b8b523ebc5e2894481b339e44a18fae81ab06fc0308089033a159406a8ebf2156417c7a78ff91cf248542c0829a81ab06fc77c903721560fec73c8ba711fa4214298819e8127143c049850c81130674044801d1ffe012409684048113427c04480d901aa054409581d482a3192c0a8812b8b4e38940d28527128a05e206ac4c30b52069403182750b5203547ac8fb92002128c1468e29127a480c09540d98112130c0c781bf039e0752044c089213d024e29385ba8113067402481690112024c0ee81951df2417c7d7908507f6036436d41dd820a16a40d28150832b42ac028908481270654044c061037e0024044809303ab42ac8428e79174d022603081bf031e3be4855905f210a0fec36d8089107d05a60e78168812716a40498962839f051c0df90aa837b192c24c418f8b52063c286419d8092426a096c4c30401024e049819d010204b429f83628343002c9674195839e426c0b4cef91f5e0fec0aa410b883a06c2024d0a500924232026c00f0c0d0126024810b020229cc84f8dc720be1254064882b107e236c0de9085009a0a240ca8169159e1b6c8c785890d421a7c17182e5064e1e2c48b82b6833f192c854410b809206840cf83dd213e12540de90850512429c7fc82db0c1600547a78ebf054a0a7c5cb810b147a0d3c3708bca837b06f485341d18302323a0dec64b15dd0686024819f0342427a0d2c54d0a1d06867fc8d331e9e0054305417b8a0215442fe817a833f067c03f860a833f012484f404d892a372c8428289099605a456786db23de473c350832706560bf415792690099065629882e7095d060e3de887f1122084a0c0d23f240621e44458bda82a70d2c042c907153d0126852815308d64234042919d1bba01240f791fc810b01840428fae82ef11ac6ee8db104e6000c31082a6809311ac6dc919d031607bc0c483cd09660f4c21080490a150036006814482a7054c320908d21464284853817700ba11b447641778d721b5485580b902da149c0df893b1f5d059e00a816682a7054c8424169851208120b3d20f06ed056e25191a882af14841a4415589462a7a0a9c05106c9053686386d5218905161ff88fc82670a34209412b830602ca078c25908ae0892067c27102fe08d46fa40bba12600ec89540878a82474c0454073800e008c07582711d42111404c847f06ba0692037c0191c95015e35c83bc805b0e64016807301fe152c28581d10a22033c31f86490c8a015c0ee80bb0076491c043806f230a3c942c382e880df00b4039854b0c8a18fc06780ff0a16144402b864903a2077403780bb0076491c04386d32306461c2f58f228177033c02b8c2a80df00b4039854b01fe192431f80cf0c9a142c28881d100ae0774892912321aa449c177803b1e12021c8484057805a01cc07f80bb00ae34ac04380f1025601cc07f854b0a16144428785810c7e1924322806f02661b4c7c98eeb0bd63e5a099cf951f2217ac774412b80e603fc2a5850b0a22143c2c0864d0c9201bc26c40f180ae00b403980ff0a96142c05d8d2b0a22143c2c0864900de138202bc0bb01e2015c09580730c7e00ec2a5802d01fe142c0e885110a1e160432486450e064a0c2b9813507e20b84246843d1116464c09986d3218616dc77f4133a18a43042218efc825701cc01d854b01fe142c288850f0b0200b43248ebf00de137a02bc0730a9603fc28585110c9a18fc324805702561b4c87e908b1e0a1d84169900a8257193487540f18c9204ac01d80f1212d04ae3268649068d02ee016807301fe152c28581d10c920b0a02bc02d00e603fc2a5850b03a2193432487030332053420c813307e2071c05d82f10622015a043c02d00e603fc2a5850b03a2008c00487030832021a039c64900e5048e00c8015202d04660c3810e81f716341978bbe81e7067c0c040f18da64252034c01900d101ce31f80728123006426340738c8a1934091809100e5037e8758f5d200a283484240738932305c0bb864d02460dc4574803b005a)) (q (ReplayFast.packedGroup 6 0x44ec369864b2279011e323804680d70fe405681fd09463dfa023c06b01a607b401983dd008e398413e86410f62480c3de889110fe055454f83f922ba03dc8a74047805e06f43de887f0cde07ec2d386410ce20554237915d008e3dea035c0632272018c83787bd0f622244901806b226603dc880406b83da018c83789450a4e1eec41f84a3220201ac564913f14c23892023c2591712092406d8839106e0fe43ce881b02b647e48ec8303008d034e0f680630066034c3de87b11122480c072910922a2125c1a583ad1efa34cc13e820101ef0a34180894281cb1ef444887bb107e0394104910504b62e2492440d381a644dc10087bd10fe3a4c320915a81a7191c07280d300ba261407b40d381ca1eec3de883f10fe03dc0a3864b0c82001c069897b040a128453540f78f7620fc1b9825b171203da0aad10b1d26441a0a3ce2500da149c2888945140a3dfa072d1010f7620fc32381c281a7443c0d0916e80c7018c072408381a6020a031c033004a07b41ee8155028e11d403186471cc2040401885230a4206e42d183c082ab191c0f68033028e00941ee815504fa398454f855502662a7c8a9901b1ef20fcc11284e507b1055623a8641004a020a0a3c64703da051c0198641004a0f74730813302a9051e3238033028e075205cc5230b4e02e425e82a6828f051c26141d58f7620fc41081ef0afe46c45c483b906de45b45019020834b128c0ff4155a29e45448a98403220904ce3de887f11222f6a069c767060a11ac74383cd0c65020e0bb8767060a11ac0c78e870ba21c3c12983ab040500ce03f803280c7018c2a7403381ca034c0f680330106125c080813302aa188c01b415587ba30ec62e86410a4e144424191988267125c785913b11de0f7461d86410a4e44d424081a507c1020e32380d3006607b41ee813303aa0fec0418e6503fa144462e8baa81070554041886d091a18220eac101062a44ca099c0d302020c54787403791b23c5a019c1ed03aa034c0f683dd03d200cc0998baa806707b406981e90066191c0f482f706e600dc1c841efa21a442450c8f688067034c0f683dd1e2e3c3c78d808102660b6c19d82771dc23c4c132803283d3133c61d91551e1e149c80d82d309aa08d2099c0630265075606984970202181a0e7c4a3092e461a0aac5a902022fb42e0415188a204a2019c0330eae2d8a099c64701b1034e03f821301a63bdc0f687bd10e641ec099906f116a3fba099cfa503da09f45de864702ee41e401b907681a7034c072cfdb0da6192c7ee40d381a607b407287bd02b204cc24b8da510fe07bc1404127a276190c093413382b21ef44399155226622d480d40e581a6084c0f687bd0f76232c0ac823f048a2084072813302aa459431d815082ab2edc32383f306ce454a0a8d151067a456a099c1cf234e46c40f4837d03e10396410825b14be1b4c8d3837d048d034e10981ed01a63bb40728fcf0f7a04a443984510b8214446d88b1a81cb1ed441d80e51fae05dc2bd8fdf02a23ca2072c6e70ec5034e10981ed01a6055407287bd0266190402e887f07ba093c636848d03a9093e89b856d22b50806323916483df0f74251864103a904ce3dd88210f7a232c43f8133039e46c40f4864103e1073e12c8f810c82073a099c13303de3dd20aac1ed0426034c14180e59e16039478982010f7620fc12882591dc2017433884730ada169c7888f1b169a01ac78a40e59e2e096c3dd8c4b107e1b4c192832f17123c6478d8f150b4e1e42069c1ed0426034c127403784b62e2406d8249106e00dc6ce40d38c820a0c3dd883f01a603945928b8904bd03963de88cb04a209640aa81cf00ba15ec2368029013a456c06883ff01c9073e7bf8f7b039e489a0aac4a302aa36941f9915b176e3dea069d15f22ce034c2bd8f8085071eec41f882104b6297c5c482818c82097e323915c84bb457c31d916c849f080412c825b1dc215ec789424989460a342158b888427084c7e141cf87fe073a122d15522da125c6d2863b22bd08fe0f684a31b4a08d40c18606846b19048a7422583e64552109cf0703da084c323910a8427128c6d28641220d081689c897b22b9034e1ff80d284030cec8d841f38306182a069c22101a507be251889a8297453436a91488097012c0a540818b52040404085610ade0e320f6c02d03d745240e9c64b0865070e89c91370343096c5c4418580521182069c0d3026d05362358ab4828f001c5a0846d03a61132072c221026d0226325808881970cbc2c740c5830a04a205ec5a90125022601683550c8e0124044801b080102260448647017a01240e1864101ca032c3de887f018a12541ef8a9f22c20fe489e40cb81fe04040038435005a310c53590490c1e115c2288a1b1baa03ac30e88950195039604486470386060c60b40c5a2de44e48ae85310ed102f604486470092070c07f807f0f62467c05e80c51e323c541ef8ef4818b03148b78c43029a44e2062c49502d646440a3853114c102f63d887cb233e191c21a81a1030602f478a87e101c90226044802d06a9022632380c50386022475f84db002e182c60b41df8da645ba062c3710c8e070c24c8089018a190406a858103d6125421e81df11161b4c8cf814683d73c54083913883bf00b421e888b233e3c5c0eac48107c5031604481c3018a1b4c8b781d51e31) (q (ReplayFast.packedGroup 6 0x11e410b807d1c9a39448b690510c9e0f443de81531c5200043da8fd910fe2244249848f02821f3c3ff92a920f2061c03b845104ce0f5c2ba816307e613140f181ab0f2607a203ec01500461cbc32182030da639548298213167223542988c7318ea01f447a849311fa309410e821b0cb2059c193836b03ae1bea101c643002a008c017905522e6396c72f83d10f7a054c71480010f6a0504206887f1122124c24787cf0ffe4aa483e818700ee114413383d70aea058c1f984c503c606ac3ca81e880ef061c00a843b23e601dc2c18255040d07c60068f7703e23dec31e84da83e3008c0f88f7f03b608941fc8f74814b08bc0068023014a0eec09d84570212052a07dd173039a44f2052c0230276076c0a54039807244247b4910508b2403400a802d220617d40814039840600e47bc901b226645540b69150807300b4101825f0072406480b9023203e115c3698261204a3b340524039801a080c12f80fb007244dc13c9166807301043978c1b0071059e37685cd2552103201cc02f04c225343de80390002059c62588d30f9e0a144b7867d00f631ec1a8838f0662214c3ef425f80823ccc7c08f7d14aa3dd2101c00d01f6004c10182599ef2406c00a821f843e190c5f1421f826e454a101c02d040600b4011802f049e083400a83d1043d093e8a2916703b61b4c8b2864322d1087e3978459043e45248a186d30882079a10fc26108b200540a987bd000200e4249889111a61f3c21d867d17ea01ec2dc838f0c561642106d0192046076c0ecc6d303b1080e0118f7703b63dfc0f8c64309b503ee00681f117560dcc020802d004608bc07d9027229a45d48b5820300723f7c95489e481f708bc02083bb05ee1b5407d907b02020b120f8c373001a07c4016814b045e2eac17b8203163613cc5de80fb0072409a101c497041907c6117801503ab12c4813414982923c740a4800f2051068e22c819e82db116c53640dd975a1ec462587ed0f96037209bc02b17c904d60078634822b045420541238daa3dca04ac02703e20252047c01d096901f63dd8c4b1056303a029c47b0b42078c26285f68083048c799801d1ee9004e04b8012807f218401f86870ea20c743a4403f804608e44308cff06b6097c44183190f2d004e011823910c210941ad888300a50036009800d1e0e3c2c016802b1e1a00dc25380b90dda3c3c0ed81b6801b023c0098135005600341b9802d2206040c05c808522090036016808f002604d401583d102da02e400087bb0f9220ac045807d228e40847ec8f7f22da454c0a986d3091a45bc31e915d043e2cd453b83ff001a2a0c170827f026e0104293803f20a101f604787bb105600043e487b10c76190c26d840d048e075410f8b3514ee1b4c170827f229640941ff800d00fa2a0c09b80410a4e123401f905482db023c009813500561eec045813b80de0e4209ac24f011e44047ba87bb202e38a409d808b026904ee00283bb000644cc3058135a2720b5431d83b7226902e60bb816d017201b2042c495010a17d2057c753071205f201fc0d102760c4c09a4013802609640578013005a05248818f772032068c7149193007e451c5f280038006001413a41a39eee450422b809115ba00148a18203034509660168f0c815f004c016814a807f169c31d80a3228613f47e8401380263bc43f18873094e3bc431e8f17039a3c42009c3dd02920efc00980af1e663de43f187bb000205ac43988cb10561f247bf863b007d02be1fd80af1ed23e1436b8f830c8602f47bf83a5174d004e0a48013015e0fec672827710e6406c45a9154815f0fec2d38093000e377412c844e802705241b9801307f6339447e812910e6149c22b83c9015e190c28891530a160014101401387f6339400988fd025221cc246852708a20f24288850b000e112a05ec10101790a061118007010509de22b87bd11fa224443985271b260f142c08c3c822b1fb408a4273845e02445d5425f83ea0d6c441804e84bb190c1c8406f8c86126201fc48100de3da401f8f7a84b3123422887848027004c4a7425384a221320bcc01902f1093e016913084930fe419c4247848a1b4c12e4245a2de18ec8b0423f88aa16c45cc82cb22b9040e081910a846b004c31142338a22317483342258116125471b41098212022a109c35720a50826045887d23a6180a041c019010500fe009803e840b41f432190788407004c5f2420180322f9204ac47d04e205fc721868d012a090a0f8c03508fa119a0f7c61d0b4a1e4c5f341e987ca0f8c293848d0c0902a60548e3f07561c3a0edc08b092a21f48e9890c83ab45248af9173076e3c5a0e1c1f91bce0944108922c808f00b402340f3875203ca07ec02b07d1033607e80cc806714dc0194089811200ca0d6c1e50065048600f81208343076c983418f84c21712041cce5010505061fe85130a521c640a0856883130ddc91980e282ab00b40128046828f00b407bc1dd01e3190c25540e58f7a020a06cc02d01b211ac00183db0f52062413940d3892e0742054c2330312063a041c87310fe02a2019c1ed0066191c024406b835a125c1468337191e160491f850f10f2179a019c0330036018e81186d30c964092023c475010500ce325840d00c600cc0f680470aca06f46998641187631742938511015a191c035910722ba453c0788f7a815b) (ReplayFast.packedGroup 6 0xe4154800d004601dc043404780460aa4009804680ef0aa40bb80772271021e01780390552003404380970775021e0aa83ba80eb1a4c01c802f0552003431d8155024e0104321806f06c21ef43dd8873105601d47c0828122bd01d62d380a30d26073453682451faa11446748b7304ae413c1708198807300e403a8087005e023c258902700ba0f7480b90230d4a169c6ee844f232e114423886d30d5a17fc0dd90250252134429e8ef108be1422047d017005e003479980410046016602c82012041021e016901880eb00ac0178075010305cc05c40758072075202bc05723ed00e6017807500ba00e400e802d0102169c6ee844f08a212341bc8a6d22910206016814b005e01d401c8027003a01645f2839080eb00e4017802d00ea3ddc8a2914904c2146c55786d520e2133c8a64075801a008c01c801d00ea1eec0458f7f22ca05b48b64075807200bc00e80598c8612642378166807300bc01c8059005a44ec02e802707760b0c36982d50d4a169c6ee81ef0c861c1c227919704c614245f284d108be0e2a02cc173005d015e2908081008611b41b1838d096603b404d4039801a008c01c804122761b4c3dd808b05a900e6017800d004602e424c8643045e0e4400a8136805f00e48828039221a403402b91010a360074017802d220601647e1849703fa0b7c1fc8f07220e08e40bf808680b300e40169103221a403402b9101003a00bc0138059010e3a840bf827104220c5c16c835d00ea026478380d1116a0fec3e640878072443480680572202442422a8bf710de223401c802d22063164081407d810e012a02bc039220a00b403e802f009600e402b91028097009c0bf827108fa012c5db405780723f0c806802f004e44240818291011e03ec883814f120e015a047cf07001e021203ec039201a023c01c9103007244340178059004e07ec31c904300fa47f407d80ef055a069c8838a71221e072417a910922161ae41738ab680fb00e401780271e0e003c03e408f80720dca043c2710c36025201cc02f0072021c060817f0422028480d9133011e3f4a050cea102fe0c5c16c835f06ba08441bf8271004e07ec02c807501422fec228814920364554899851b079621b434591930d86134a060c0c1010e00e4017802722663f4c80d801d07a103060608087007200bc01392a91a5603fc55583f32036455409a9132819f03fc69540c1805a021c01c8f0f203645548a09133163222d2043c02f004e07ec043817f04e2025423e8bb7088a012a043c03922a2021c016802f004e07ec07d914f01823f4c5f181c3050e190c1bf9153053e399415286cb04f503065d580ef17c5021e01c8f0f2036003c10f407580b2243a01cc039005e01d4060808680e701cc75f40c19d4205fc11b82d906be0d4c11c8271004e03043a5868b0d46033a060c02d077604ec1c3814b07f20892043c075005a009c0439149226240648a286d317ee079c95e808a810f01d401380d3020203fc09283f315560304043913722ca0fe40b340c182020a2424a810917ca022c1e180c114c23f3c647906e824b08940929137203e459c09ac7e30b69049609282c308aa2ebc00e8400824b190c37682d5204229bc8b640d3804e3afc104808722ca459c321840e810f00b404382c3048e16c420640878dda190c16a8fd91cc20a1c11f407580ea03ec016802701a645248a186d32296079c3218035049e021c077c1631d7d021e7e88e61010e07fc33a88c71655034e03a802d004e034c09a824f24c203ba069c02703b601d408080d30dda1b4c2e6916d1442069c29881250819034e07f8101004e076c03a8205032a45bc82a81a71fba0a1c06941a781fe0404003847b004e03ac6ea830d05820cfc02981a7098a17f4284419581fe009c0ed8075005a190c82881631cc23f6414381d082c703fc080847b004e03ac6ea830d0582014c0d384c50a8a142209ac02703b63afc018852100a6143c29381350dda10340b18246826b149c09a864302ce3f740b1c8f1164621f441f88c916562cda09ac52722de3f642a28b2308a20b4203ac02d00ea052a07dc2f310c21e9c416407580ea126201cc02f03f600e4750817f04e20dfc18b8bfb05b219841af868a807300b40178027007203ec80f90191de2065480b40fb871600b40b180fb228a4524537913081f72f9407d8167026a44e20b3c6930c86091a07dc23101f61bb432182d5026b06548b240fb962621cc09a80fa82c700b47898f171e1a3c2c22a810902c500e60178039005a009c1064039805e059c007802d00724524369813703cd00e601381db0072009c0ed802d0356075c82886391fb2398410a41d7801e2e5454141b787620dfc1ac41ab801e009c32187b107a204d47ee87cb0c722a0c82a4167805a009c78b8f0d03b6058e36981b6828318f41c34075804e076c12e402f805e01d4052d1070c7a0dc203ac02f005a440c8828f69014a01d488040a5805e00340169103220a3da48068015004601f60428102805f00bc8aa807d226600b48a0901b1ef202948a7863d17c5029600a8b3b039901f612c802f805a003401181f1005e01f480c801500462f9203ec1db00ef022c02087ba805f00bc01cc2470c8618f48ae402f86c200bc0ec9022805f00e405281f1001a00bc03a913b0da60b52017c0150ca2008c01781fb08ea)))) (q (q (ReplayFast.packedGroup 6 0x438c0f980151eb9005e7dd800321c6060401680a1022e022c14680b1191e034405c8a4b1fda3cc40188c3b0b5601c429085271dde0b043cc80168173000c8718181051a323c0978153107e236c00a8ac50d423d14192877d1869022e804808b1ec5000e0858003039602e2061c02d18ba30ec06785210aa1018e0778063009f191c3258c17005602a471a82d9012e32e4115830f041e09fc1f98c5504a2192c0408be3092a013c1f188791076092c887404f845602a471a82d9061e083c13f802b012e32e420f83f3009e0e8462a82510da603e451080c320a503e60d788791076092c88640c381f2030c2e440f180c6191c8b686d30c9645ba077c02d229200340e990e080c700340168063019307ac870406380c602040068be30c96438a031c00d00c6004a03fc28b0c96443a031c159005612540a9800f00c501c624a828d030205c2026d0e3002743ac033900500e203fc875802d21c20324874849500260134780401380e200ac07f80310a42148c29c90cf005a438410b841f21ce319422884771eba004c130819f21c901c686790eb005a4384015805301a643bc064900521d2182c00780151e023d74179807100fa439435c90e680a700b4870903b21d6040480280530a46141403f818321d203263218ae680ff43ac00780151e023d7417982ad21ca439c03f86d521de1b4c876864321d2125406486b911b646a434f869d1f7609fc3be837b0e99014e802802d21c243ac015897d0fca11441f9833921d203c4007801501de3c047ae842300a6019a078c33921d21ef443f81af0c8643b2077c7e5200a43ac00780151e023d740c2847b00fe131436a848921dd03b60449004814b3c548ae902120a245bc00780a48023006c0088eee802f43ac080801701da31944be8523098a16b403a40179f76051c00b8e9881db00543d8919f0f6a223401292a917b63eea075c13d02222eb206cc04521c1034e36a90ea80c305dc03040cf8202168c0e292ac813705446ee408b802a054a038c0310a42014c75f850f1f76149c49d4061819e0364021c46b008601840cd8071031606e404d808a819f190c60c40cb93f6096c1d940a1814243dc24e90f88143128c24b90fa813f0c6418b8168806700cc16c406f81822c6a032c0ff005600c40048523014218840328d1708ee319427d809f04da032c07f802b0062148c050847718ca191c01a807f1a2e379c183806f0a020c82065c2d9074230c204fc02b1232390c04f406581fe00ac0188523014218843238065187616ac065891901fa390c45b817d05b20e241af874c819700ac190855d161609ac04380af03c205d404b813080df03fc037850e818310343258fbb017b003401d8146815308ac67d40a58a620512051c1f703f209bc27a407780ee434a050c0ff0a7214fc042409b884202a2043c2eb010d02661ac81b705b2090c1ad409786324942047c30f1b8102060018080811711ac29083d280a30034028408785da08f2042c1570a1501fe5188be1123101de006908f0076448203ac6d3201501be2d0838080cf1b54877405784ca068a023c03b07390116016802980020114000800d2139000602b802900fe019c01d8499003e07540008b1b096a08640a040018076007c03787bb000220ac41f84b9006e14b40238391159e01dc8f7406f820202f475f83fb006d019e03f803b045e015c0148075019645d4329902680af01fc01d8bab0052007c02b8bbd00ce01bc58d80850f761ef43da883f112221cc3ff816522ea409c45a82d30a36048401b406f892e057a033c07f0076015c5de822f00de019a02bc07f007600a40808273010e015c58d40878202021675f8107006d01fe00680f1009101de128821100e7007c68d866b088900a6014800d028e017601d83ba805300340a38029008b00ec0a54029808a00a402e800d028e00ec039806f01b101ce143800d028e106c209803b05ee00dc117855f1b0e08641c3405d808a00a402bc287001a051c01d81fb05b62eac24c813b092e190c116829f054a409c8ba82d3172d0116014800d028e00ec58d40298052043400684aa80530114014800d00a20eea014c05d0052015a02ec00d0c860144006839105120774209822e808b011402cc03b001a190c0ee40458c8601148999131227e08b489c4045801a190c0ee80450052009402e40458c860164039847d08f601149548dd4808b0034039863900b211f41ed8511176e15cc0ee80770512003403f8045127a2eac042843e808b011421880ed09e209442f7838680ef45b478a845d204101ce00692a904fa08bc033c00d03ba163c209832f051245c202ec22f027618c401b40598c7a00340ee82f7070e18041c84047898206ca01fc027019e4aa4075807314fa019c1604039892e21fc44882fb11e100be00a8c48801b00b401c900d007200bc881800d00ba00fc0b99101003a088c052400d8072440c886802f001a00fc0118f69002a133c05c90672202146c08a8281059e33fc883403f86e600e6016802f00720aa40068023008e010401f90172032016479940758aca2ef201fc075005e00e4154800d008e021c26785a700ee18f406a800701fe00fc6ee4077805e00e4154808700ee01d400680470082008c3dd808b1efe451c140915c810f01dc017803905520034011813b040208ba03bc075005e) (q (ReplayFast.packedGroup 6 0x169c2c0805b004e025c32190e321ca43a404583f9092a01a421e8f5d111600fc8cf8e930181005e04a8027001a005c875805f055200fc87180c115ce190c09590cf20ca43a4045806b00e1017e04a800d00b6025c8728f5d00fa022a02dc095001a017a02ac02304560212013c055004e0254006809700a6144402d8ba90726129a02ac027012a003402a864715d101560138097012a00b402a815d06aa2f8c04c84a70546077a04ccf17054645b202ac00d15d1009e04b80950c9618f43218055004e09c4721809880ab0034194809b00aa00f4060852721d22514045409b801a438c78090e90546022a04bc0ad012a003486f4095828e00ec04490df028e025401d808915d10256044863d003e00ec87280010115024e780803f1eb9023e1b980450029021e36a808e810b07d41ad81f7010e083c04980bf010900861158227045200ac01891ab0416047c0e3802081270a5414b8160812308ac00480a902860b3405a820e811f438c02a90ee811700b4045408d88ae1254283839b0a4e144401b400180020392042c001011d020e00080848073000401c4081800208d203ec001010501ae000806a80e7000406a406d8002182a030c0010121017600082c480b300042b34055800206fa029c00100d9012e0008104806300040184043800234aa020c00125f500fe0008ebe807b000471240378002142a014c0010a1900860008130803b000490940098002002200ac0d321dd004e05e859a801f00348714007808a037a000c001008a0016016807d0051000601f8001008604040028015200a4194842801d1e02003c0038f5d0232061c16780eb03f207dc2888251042200bc02c845107f60f6c86f4007a00a0074780803f000e439c04a817f21be08441fd8058800f00fc802801d1e02003c0809065219e1ef4439801321c6001c86f80dd010230da003c03f200a003c08090650f7a21cc002800707f6064c71880d10136114487782530139004e0098bdc803b433c00e87bd10e6008486f9005000a43ac0e680e121ca0fcc11c8cff00aa0d6c04b82d8804300fc08b8020803b401401f8117003a437c010c05321c643ac0408066802b01fc0448015004200dc007803d071500de0108015011219040038037203a369401e901703aa191c1119021092a406a01ec0f103a900de01080150112190401f8101005a00dc24083ff01e203748b1832f14c900de01f813d0f621f2c1d387ed0f7a21fc3da883b011200140d78059007a084415a81f503ee0944167824b0226043c32585bf07ca2a7c83e8e5f0a5e14a426e80ab02320682010c015011200dc3de8873011219047888ef11e2e07340108f0a806f0e2c010c0f1006d0056325840101123154128864b045602a401f8117009600543da883b049609fc0a1820e802b022432586471c6a08ac0548101007e045c00e80150082013c1bf814305b20e9410783a100420a82020c08918aa0944323822b0c8200fc08b9135008244e4010817f1f9e069489b404b81123154128864b0c8e00fc08b8c4b049a007441c919f037a013c89e80412272128401080c0808700b40644001800207940444001a00a006c000804321da1b5c877802d21c200fc29880070f7a235447e887f091a0fe4872863b21d20f7c04690e28087401400090cf00860b4c8754043807e00b48709005003604048328a1d236246d47ae82510422190c874813f1f7601cc0628f0080030794000808900ba437a000c01b03ca0004049808900961a4c030803b013e010c0c18baa80c3439c030818321c5012e0f28089009600ec09d409f80760bda049c02d2292024c01681e5013d000601681e500024524049809f81124382049c03b15a9022e06c9102800300040f28089003643ac41a90ce800300b4000807d80760dca03bc26101e900fe07f803e80eb291c62c403f80e200fc3238c42807f01f4824807700e20224320904f00ea413452b801d07f20d9c7d1802d092a05ac05b8ef508ae00fc79f407d80e2288404486d520ae191c031905080e301c481d407580ea000c82b86d51441010e0018005000e010c2a7407580ea01de016904a804302a4115809f004101d603880072076412452b801d0c8229ac111839480e3011482140599ab2003c5ca401780b2005c02fc63d00b719045744059801a00ec01681dd0c76005a014c00d0052423200bc02d00b6005c26780bd21c2438c86f8071210a016402f8f5c80e343941fc81010b56007c049405f8202024202dc0170c8e192c08e405998ba30ec2b58101002e016c01382711d42390c1bf852501e60b6200bc071011205340168c3b0a4e01d400b84f300be18f43218059009243ac07690e51e020b4c26a4017817a005c871405f98ba148423c8c3b020200b402f80cd018605ec1999213035101d6016872f01b201da038c14d001a013461d85ab0056191c32592a9006a0c843b68b0b015e03f419a826b0146058427a82a1061e083a00bc017009743a43218ae8802f401434980171f76125c01686070036004c0ee4017805a001407f903b00ea1a4c0c1900500360774025801700e101d6875807d2012190c03a407d9f76125c045807d176e051c1f9801b153d022e875808b21c605dc04081470143032c48a408b9f76125c045800b000a181a045cfbb21d2190c26c8015026501c686c90050006) (ReplayFast.packedGroup 5 0x9e1fc80a700dd003e021800d07f23eec053800f0047012c033401988aa092200bc00322b6000c884800b002e0fe40f280031efa45940218fd701b60a3474984a310f248fc41d881901622b140ad8eb305620d04274873d04d245ac423804b267e454404080e8802f000c04490e700060114884400b802a002c001915b20ee45942b28019077e0eb403a9150802b005c130801508b6002c00c86d5004607ec01383cb109e21bc3e8883b11562fd403d8377144e038c15584e906a20da4198885710aa4cfc42592e90052039c14986990f0900a62748b89015617a40b7402784c2116c00c86df0a2a146c0c480e311a2234c3e987bf00f6289c1a183690f8a065a011c017004600540228ae70c8602348744023802e00540058023008a4192011c6d5008a43bc26790e2802f002c0118581002e00645c0823306e5008e0118028804b1b5489740238032116c5e94017802e16a48824017a0e6169c2f84015a21a116c005801904c2281400a807b0fa6234407185bd107e0ddc5138369068a063c3b2890910a20cc200ac019002a038c3dd88d0802b00540bc824112224ba43e1845b025200641fa83f9002e31145fa4017a41e09841bb82ab01ce1eec5c488d11d1e19f200ac0190e6e483c513400b8032008c22d8bd1002a005c011845b0016006428880370a4e00941e388fb10d90096369845b04c200641fb87bd11a6038c01287d3107e289c193802f023500968f9818d00f5008e00b800305fd005e01180170c96006400186410002462a011c0170c9600543209161204a0fe403b401780460054005804521de0064502805d002d008e00a80450006439a00ac07f002a433a00bc51100a6438a00ac00b001a018400a909900a2424200ac00b0022116c01d8265005e4052008c00d000602ea005c01909f20cbc005826108b6289c41c883f106e480c3e992bd119a46e403c807b23e6280406b83c70796038c33d867d09ce16fc1fb87570572147c45188a1113a4bbc974885d071e1afc24f81b5051a02ca005c4f90e5e000c02290e70c960be2004c00b0081000e0048003002a011400183728013192c24c8003805a002407b801700120224001803b21d6438c008802508ea00c404181b10a8a2b9a008c03b21d60044780808b200a0b4c03691b5044204e2004c01700120034010c0030099002600b802b0062192c3238641006a00240488063014a03ba004c641002e191c325802b0006019400480210109005e04a8027002e191c019822b02fe02a471a864b004601cc16c80910b2e168418c823b006d00ce115817f004600240548e3500aa00ca00bc095001a2ba404a800d002e))) (q (ReplayFast.packedGroup 4 0x7b4000c0090016004400780090c96005c36980012275005e000913c802306f4004400f80c60222004c009001e000400890df0daa00848774009801e000c873800b001e005c87180090022004c02490e5025a015c04940178012002c008800f002610d404340138092000c7dd828d0daa43bc009804b007a032c2938b8915fa1ce2009cfbb0006438c01c87bf159a439a008d0eb001f0114004400b8012000460b800b0c96011487a400b8012008c0448391009e03c2004c0090092003403f90ce8013441c00081e5011244340058009001e43440339003003600440f990e28023000c02580a0801f1b5405e8fcd0026004425181908017436401d80248013002402390d08013000c00e80090016435c02b8086801700ec1b640099eb600ec09140018012000488340098002011487280010c962ea2000c00f00163da400783f9002e002c7bf802900323ca47bc80090001008e02290e8801f0fe400b800f0046010c03780a700b2009c8924029851a053a013c3f9014e073c013918680470124044802b21d5003e00b800f009200a4044802b0046438a014c3f908aa029c0e0860f257a0afc014802d83f600ae01d808e805300a401f8f14805306b47dd4027851a031a007c017001e010c1fc8059004e01bc014814f051a4412014c64b07cd) (q (ReplayFast.packedGroup 2 0x240068f5d21d20004867800321ce0674444881b000d0036005800d0012433c874800121be43ac00e8012801b002c00080490012000c00f800d21ce003c02e90e2801f002c00680090006439c00a8f5d0096023a006c00b000200b40244001801200348758ae70c7a0002005c08b00131904000c0010116) (ReplayFast.packedGroup 1 0xc002800080070114000c00321d61b4c87686430001000e323800180160004024802d0016000400490cf21d243ac00980870016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37970 : (runProg 6 (evenMask 217) (s37970,get4 s37970 0) p37970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h57 h67 h74 h85 h89 h105 h115 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s37970 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3446,(R Z7214 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5060,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1830,Z5681,Z1830,Z1830⟩,⟨(R u112 Z2436 112),Z6434,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z281,Z3654,Z7451,Z281⟩,⟨Z1151,Z5202,Z1151,Z1151⟩,⟨Z1971,Z5875,Z1971,Z1971⟩,⟨Z2774,Z6580,Z2774,Z2774⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3863,(R (R (R Z7633 u25 25) u85 85) u89 89),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1420 32),Z5332,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2110 105),Z6094,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3032,(R (R Z6807 u25 25) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z669,Z4859,Z7783,Z669⟩,⟨(R u96 Z1604 96),Z5476,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,Z6274,Z2295,Z2295⟩,⟨Z3223,(R (R (R Z6989 u25 25) u89 89) u122 122),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R (R (R Z7244 u25 25) u74 74) u89 89),(R u65 Z62 65)⟩,⟨Z1005,Z5083,Z1005,Z1005⟩,⟨Z1858,Z5730,Z1858,Z1858⟩,⟨(R u112 Z2474 112),(R Z6464 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z298,Z3712,(R (R Z7516 u25 25) u89 89),Z298⟩,⟨(R Z1198 u85 85),Z5232,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1995,Z5966,Z1995,Z1995⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6620 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3885,(R Z7659 u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5374,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2164 105),Z6130,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3078,Z6850,Z3078,Z3078⟩⟩,⟨⟨(R Z718 u74 74),Z4915,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1644 96),Z5529,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u105 Z2333 105),Z6311,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7051 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3525,(R Z7329 u122 122),(R Z165 u3 3)⟩,⟨Z1039,Z5111,Z1039,Z1039⟩,⟨Z1901,Z5759,Z1901,Z1901⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R Z6502 u25 25) u89 89),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨Z341,Z3763,(R Z7554 u122 122),Z341⟩,⟨(R u96 Z1236 96),Z5260,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2019,Z6010,Z2019,Z2019⟩,⟨Z2866,Z6686,Z2866,Z2866⟩⟩,⟨⟨Z569,Z4761,(R (R Z7697 u25 25) u89 89),Z569⟩,⟨(R u32 Z1521 32),Z5420,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2224,Z6166,Z2224,Z2224⟩,⟨(R u57 Z3124 57),Z6922,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z749,Z4953,Z749,Z749⟩,⟨Z1723,Z5559,Z1723,Z1723⟩,⟨(R u48 Z2362 48),Z6348,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z7099,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3616,(R Z7408 u122 122),(R u65 Z233 65)⟩,⟨Z1105,Z5152,Z1105,Z1105⟩,⟨Z1950,Z5816,Z1950,Z1950⟩,⟨(R u115 Z2661 115),(R (R Z6528 u25 25) u89 89),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z374,Z3827,(R (R Z7579 u25 25) u89 89),Z374⟩,⟨Z1360,Z5289,Z1360,Z1360⟩,⟨(R u48 Z2044 48),Z6048,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2953 57),(R (R Z6720 u25 25) u89 89),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4803,(R (R Z7721 u25 25) u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5440,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),(R Z6204 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,Z6966,Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5001,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5586,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2404 48),Z6394,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,Z7133,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3455,(R Z7223 u74 74),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u115 Z969 115),Z5064,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1840,Z5702,Z1840,Z1840⟩,⟨(R u48 Z2457 48),Z6444,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z286,Z3661,Z7493,Z286⟩,⟨Z1161,Z5211,Z1161,Z1161⟩,⟨Z1975,Z5903,Z1975,Z1975⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6590 u122 122),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z475,Z3873,(R (R (R Z7638 u25 25) u85 85) u89 89),Z475⟩,⟨(R u32 Z1430 32),Z5345,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6104 u74 74),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u115 Z3043 115),(R Z6821 u85 85),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z677,Z4868,Z7813,Z677⟩,⟨(R u96 Z1608 96),Z5487,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2310,Z6286,Z2310,Z2310⟩,⟨Z3233,Z7004,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R Z7249 u74 74),(R u65 Z68 65)⟩,⟨Z1017,Z5093,Z1017,Z1017⟩,⟨Z1865,Z5743,Z1865,Z1865⟩,⟨(R u112 Z2478 112),(R Z6476 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z309,Z3724,(R (R Z7520 u25 25) u89 89),Z309⟩,⟨(R u32 Z1206 32),Z5239,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2001,Z5980,Z2001,Z2001⟩,⟨Z2822,Z6658,Z2822,Z2822⟩⟩,⟨⟨Z544,Z4736,(R (R Z7675 u85 85) u122 122),Z544⟩,⟨Z1476,Z5380,Z1476,Z1476⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,⟨(R Z3101 u122 122),(R (R Z6890 u25 25) u89 89),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z723 u74 74),Z4924,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1648 96),Z5537,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u105 Z2339 105),Z6319,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7078,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3536,(R (R Z7343 u25 25) u89 89),Z185⟩,⟨(R (R Z1063 u5 5) u17 17),Z5127,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1919 u97 97),Z5780,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R Z6514 u25 25) u89 89),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3799,(R Z7564 u122 122),(R Z348 u67 67)⟩,⟨(R u96 Z1244 96),Z5264,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2024,(R Z6020 u122 122),Z2024,Z2024⟩,⟨Z2887,Z6694,Z2887,Z2887⟩⟩,⟨⟨Z590,Z4769,(R (R (R Z7702 u25 25) u89 89) u122 122),Z590⟩,⟨(R u32 Z1531 32),Z5427,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2229 105),(R Z6174 u74 74),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R (R Z3152 u117 117) u121 121),Z6936,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z771,Z4961,Z771,Z771⟩,⟨(R (R Z1736 u33 33) u50 50),Z5563,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),(R (R Z6358 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,(R Z7110 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z258,Z3620,(R (R Z7431 u85 85) u122 122),Z258⟩,⟨Z1121,Z5167,Z1121,Z1121⟩,⟨Z1955,Z5830,Z1955,Z1955⟩,⟨Z2673,Z6536,Z2673,Z2673⟩⟩,⟨⟨Z379,Z3831,(R (R Z7584 u25 25) u89 89),Z379⟩,⟨(R Z1383 u25 25),Z5298,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2050 48),(R Z6056 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,(R Z6728 u122 122),Z2962,Z2962⟩⟩,⟨⟨Z645,Z4808,(R (R Z7725 u25 25) u89 89),Z645⟩,⟨(R u32 Z1574 32),Z5455,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2266,(R (R Z6224 u74 74) u122 122),Z2266,Z2266⟩,⟨Z3184,(R (R (R Z6971 u25 25) u85 85) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5014,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1796,Z5635,Z1796,Z1796⟩,⟨(R u48 Z2408 48),(R (R Z6406 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3412,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3462,(R (R Z7232 u74 74) u85 85),(R u1 Z38 1)⟩,⟨Z989,Z5068,Z989,Z989⟩,⟨Z1846,Z5712,Z1846,Z1846⟩,⟨(R u48 Z2462 48),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z290,Z3670,(R Z7504 u85 85),Z290⟩,⟨Z1167,Z5221,Z1167,Z1167⟩,⟨Z1981,(R Z5943 u122 122),Z1981,Z1981⟩,⟨(R Z2786 u114 114),Z6598,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z481 u9 9),Z3877,(R (R (R Z7642 u25 25) u85 85) u89 89),(R Z481 u9 9)⟩,⟨(R u96 Z1444 96),Z5359,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨Z3054,(R (R Z6833 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z690,Z4880,Z690,Z690⟩,⟨(R u32 Z1631 32),Z5505,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2318 u41 41),Z6298,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3248,(R Z7024 u122 122),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z152,Z3512,Z7294,Z152⟩,⟨Z1023,Z5100,Z1023,Z1023⟩,⟨Z1869,Z5747,Z1869,Z1869⟩,⟨(R u112 Z2482 112),(R (R Z6484 u85 85) u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3739,Z7525,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z5248,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,(R (R Z5988 u25 25) u89 89),Z2007,Z2007⟩,⟨(R u115 Z2832 115),Z6666,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R Z559 u67 67),Z4743,(R (R Z7688 u25 25) u89 89),(R Z559 u67 67)⟩,⟨(R Z1489 u25 25),Z5409,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2209,Z6150,Z2209,Z2209⟩,⟨(R u57 Z3106 57),(R Z6904 u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z737,Z4931,Z737,Z737⟩,⟨(R u96 Z1652 96),Z5541,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2348,Z6332,Z2348,Z2348⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3589,(R (R Z7349 u25 25) u89 89),(R Z189 u67 67)⟩,⟨Z1095,Z5140,Z1095,Z1095⟩,⟨Z1924,Z5787,Z1924,Z1924⟩,⟨Z2628,(R (R Z6519 u25 25) u89 89),Z2628,Z2628⟩⟩,⟨⟨Z353,Z3816,(R Z7568 u85 85),Z353⟩,⟨Z1321,Z5269,Z1321,Z1321⟩,⟨Z2028,Z6032,Z2028,Z2028⟩,⟨Z2892,(R Z6702 u122 122),Z2892,Z2892⟩⟩,⟨⟨(R Z613 u74 74),Z4775,(R (R Z7707 u25 25) u89 89),(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),Z5432,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2240,(R Z6182 u74 74),Z2240,Z2240⟩,⟨(R (R Z3156 u117 117) u121 121),Z6949,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z775,Z4981,Z775,Z775⟩,⟨Z1756,Z5574,Z1756,Z1756⟩,⟨(R u112 Z2386 112),Z6366,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,(R (R Z7119 u25 25) u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z265,Z3639,(R (R Z7435 u25 25) u89 89),Z265⟩,⟨Z1140,Z5184,Z1140,Z1140⟩,⟨Z1959,Z5837,Z1959,Z1959⟩,⟨Z2748,Z6548,Z2748,Z2748⟩⟩,⟨⟨Z386,Z3841,Z7589,Z386⟩,⟨(R Z1408 u89 89),Z5304,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2065 112),Z6070,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3005,(R (R (R Z6753 u25 25) u74 74) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z653,Z4814,(R (R Z7729 u25 25) u89 89),Z653⟩,⟨(R u32 Z1578 32),Z5462,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),Z6238,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3204,(R Z6980 u85 85),Z3204,Z3204⟩⟩,⟨⟨Z921,Z5020,Z921,Z921⟩,⟨(R (R Z1813 u67 67) u97 97),Z5657,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2428 112),Z6412,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3424,(R Z7192 u74 74),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3467,(R (R (R Z7239 u25 25) u74 74) u89 89),(R u1 Z42 1)⟩,⟨Z993,Z5072,Z993,Z993⟩,⟨Z1853,Z5721,Z1853,Z1853⟩,⟨(R u48 Z2468 48),(R Z6456 u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z294,Z3680,(R Z7511 u85 85),Z294⟩,⟨Z1193,Z5227,Z1193,Z1193⟩,⟨Z1991,Z5960,Z1991,Z1991⟩,⟨Z2797,Z6612,Z2797,Z2797⟩⟩,⟨⟨Z518,Z3881,(R Z7651 u85 85),Z518⟩,⟨(R u96 Z1451 96),Z5369,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2155,(R Z6122 u85 85),Z2155,Z2155⟩,⟨Z3066,(R (R Z6837 u25 25) u89 89),Z3066,Z3066⟩⟩,⟨⟨Z695,Z4906,Z695,Z695⟩,⟨(R u32 Z1638 32),Z5521,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u105 Z2328 105),(R (R Z6306 u25 25) u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3261,(R Z7038 u74 74),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z161,Z3519,Z7312,Z161⟩,⟨Z1031,Z5105,Z1031,Z1031⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5752,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R Z6492 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z334,Z3759,(R Z7536 u122 122),Z334⟩,⟨(R u32 Z1221 32),Z5255,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2015,Z5996,Z2015,Z2015⟩,⟨Z2841,Z6674,Z2841,Z2841⟩⟩,⟨⟨(R Z564 u67 67),Z4754,(R (R Z7693 u25 25) u89 89),(R Z564 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5415,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2214,(R Z6158 u122 122),Z2214,Z2214⟩,⟨Z3115,(R Z6909 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z741,Z4939,Z741,Z741⟩,⟨(R u96 Z1656 96),Z5550,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2352 48),(R Z6340 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3325,Z7094,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3596,Z7358,(R u65 Z221 65)⟩,⟨Z1101,Z5144,Z1101,Z1101⟩,⟨Z1934,Z5794,Z1934,Z1934⟩,⟨Z2648,(R (R (R Z6524 u25 25) u89 89) u122 122),Z2648,Z2648⟩⟩,⟨⟨Z359,Z3823,(R Z7574 u85 85),Z359⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5280,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2035 48),Z6038,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 (R (R Z2916 u25 25) u41 41) 57),Z6712,(R u57 (R (R Z2916 u25 25) u41 41) 57),(R u57 (R (R Z2916 u25 25) u41 41) 57)⟩⟩,⟨⟨Z621,Z4789,(R (R Z7711 u25 25) u89 89),Z621⟩,⟨(R u96 Z1549 96),Z5436,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3164,Z6958,Z3164,Z3164⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4994,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5580,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2390 112),Z6380,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3385,(R (R Z7124 u25 25) u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3645,(R (R Z7440 u25 25) u89 89),(R Z270 u5 5)⟩,⟨(R Z1145 u85 85),Z5194,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1967,Z5869,Z1967,Z1967⟩,⟨(R (R Z2755 u50 50) u53 53),Z6566,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z404,Z3859,Z7601,Z404⟩,⟨(R Z1412 u89 89),Z5314,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2073 112),Z6086,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R (R Z6795 u25 25) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z665,Z4818,(R Z7745 u122 122),Z665⟩,⟨(R u32 Z1582 32),Z5468,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z6254,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3208,(R (R Z6984 u25 25) u89 89),Z3208,Z3208⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5056,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1821,Z5666,Z1821,Z1821⟩,⟨(R u112 Z2432 112),Z6420,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R (R Z7215 u74 74) u85 85),(R u65 Z20 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5061,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1832,Z5694,Z1832,Z1832⟩,⟨(R u112 Z2437 112),Z6436,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z282,Z3656,Z7453,Z282⟩,⟨Z1154,Z5203,Z1154,Z1154⟩,⟨Z1972,Z5879,Z1972,Z1972⟩,⟨Z2775,Z6582,Z2775,Z2775⟩⟩,⟨⟨Z470,Z3864,(R (R (R Z7634 u25 25) u85 85) u89 89),Z470⟩,⟨(R u32 Z1424 32),Z5336,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2113 105),Z6098,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u115 Z3034 115),Z6808,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z670,Z4860,(R Z7805 u122 122),Z670⟩,⟨(R u96 Z1605 96),Z5477,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2304,Z6278,Z2304,Z2304⟩,⟨Z3225,(R (R Z6990 u25 25) u89 89),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R (R (R (R Z7245 u25 25) u74 74) u89 89) u122 122),(R u65 Z64 65)⟩,⟨Z1014,Z5088,Z1014,Z1014⟩,⟨Z1859,Z5731,Z1859,Z1859⟩,⟨(R u112 Z2475 112),(R Z6470 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z299,Z3715,(R (R Z7517 u25 25) u89 89),Z299⟩,⟨Z1199,Z5235,Z1199,Z1199⟩,⟨Z1996,Z5970,Z1996,Z1996⟩,⟨(R u115 Z2818 115),Z6622,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3886,(R Z7661 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨Z1463,Z5377,Z1463,Z1463⟩,⟨(R u105 Z2167 105),Z6132,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3086,(R Z6860 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R Z719 u74 74),Z4916,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1645 96),Z5531,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u105 Z2334 105),Z6314,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7057 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z178,Z3528,(R (R (R Z7332 u25 25) u85 85) u89 89),Z178⟩,⟨Z1040,Z5114,Z1040,Z1040⟩,⟨Z1906,Z5764,Z1906,Z1906⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z6504 u25 25) u89 89),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨Z342,Z3764,Z7555,Z342⟩,⟨(R u96 Z1238 96),Z5261,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,Z6014,Z2021,Z2021⟩,⟨Z2867,Z6688,Z2867,Z2867⟩⟩,⟨⟨Z581,Z4762,(R (R Z7699 u25 25) u89 89),Z581⟩,⟨(R u32 Z1522 32),Z5422,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2226 105),Z6168,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3134,Z6923,Z3134,Z3134⟩⟩,⟨⟨Z761,Z4957,Z761,Z761⟩,⟨Z1725,Z5560,Z1725,Z1725⟩,⟨(R u48 Z2363 48),Z6350,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,(R (R (R Z7107 u25 25) u85 85) u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3617,Z7410,(R u65 Z238 65)⟩,⟨Z1107,Z5157,Z1107,Z1107⟩,⟨Z1951,Z5825,Z1951,Z1951⟩,⟨(R u115 Z2664 115),(R (R Z6530 u25 25) u89 89),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z375,Z3828,(R (R Z7580 u25 25) u89 89),Z375⟩,⟨Z1368,Z5290,Z1368,Z1368⟩,⟨(R u48 Z2045 48),Z6050,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2956 57),Z6721,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4804,(R (R Z7722 u25 25) u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5441,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),(R Z6210 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3176,Z6967,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5002,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5592,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2405 48),(R Z6402 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,Z7141,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3456,(R Z7225 u74 74),Z35⟩,⟨(R u115 Z971 115),Z5065,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1843,Z5706,Z1843,Z1843⟩,⟨(R u48 Z2458 48),Z6446,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z287,Z3663,Z7499,Z287⟩,⟨Z1162,Z5213,Z1162,Z1162⟩,⟨Z1976,(R Z5907 u85 85),Z1976,Z1976⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6592 u122 122),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z476,Z3874,(R (R (R Z7639 u25 25) u85 85) u89 89),Z476⟩,⟨(R u32 Z1431 32),Z5352,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6106,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z3044,(R (R Z6829 u25 25) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z678,Z4870,Z7835,Z678⟩,⟨(R u32 Z1627 32),Z5499,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2311,Z6288,Z2311,Z2311⟩,⟨Z3234,Z7005,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R Z7255 u74 74),(R u65 Z71 65)⟩,⟨Z1018,Z5094,Z1018,Z1018⟩,⟨Z1866,Z5744,Z1866,Z1866⟩,⟨(R u112 Z2479 112),(R Z6478 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z310,Z3726,(R (R Z7521 u25 25) u89 89),Z310⟩,⟨(R u32 Z1209 32),Z5241,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2002,(R Z5982 u85 85),Z2002,Z2002⟩,⟨Z2823,Z6660,Z2823,Z2823⟩⟩,⟨⟨Z545,Z4737,(R Z7681 u85 85),Z545⟩,⟨Z1480,Z5381,Z1480,Z1480⟩,⟨Z2199,Z6140,Z2199,Z2199⟩,⟨Z3103,(R Z6901 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z724,Z4926,Z724,Z724⟩,⟨(R u96 Z1649 96),Z5538,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u105 Z2340 105),Z6320,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7079 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3540,(R (R Z7344 u25 25) u89 89),Z186⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5133,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5784,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z6516 u25 25) u89 89),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3800,(R Z7565 u122 122),(R Z349 u67 67)⟩,⟨(R u96 Z1245 96),Z5265,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,Z6022,Z2025,Z2025⟩,⟨Z2888,Z6696,Z2888,Z2888⟩⟩,⟨⟨Z591,Z4770,(R (R Z7703 u25 25) u89 89),Z591⟩,⟨(R u32 Z1532 32),Z5429,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 Z2230 105),(R Z6175 u74 74),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6937,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z772,Z4971,Z772,Z772⟩,⟨(R (R Z1737 u33 33) u50 50),Z5564,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2377 112),(R (R Z6359 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,(R (R Z7115 u85 85) u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z261,Z3632,(R Z7432 u85 85),Z261⟩,⟨Z1134,Z5173,Z1134,Z1134⟩,⟨Z1956,Z5831,Z1956,Z1956⟩,⟨Z2674,Z6538,Z2674,Z2674⟩⟩,⟨⟨Z380,Z3832,(R (R (R Z7585 u25 25) u89 89) u122 122),Z380⟩,⟨Z1394,Z5299,Z1394,Z1394⟩,⟨(R u112 Z2058 112),(R (R Z6058 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z6729,Z2965,Z2965⟩⟩,⟨⟨Z650,Z4809,(R (R Z7726 u25 25) u89 89),Z650⟩,⟨(R u32 Z1575 32),Z5456,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),(R Z6226 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3192,(R Z6972 u85 85),Z3192,Z3192⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5015,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u115 Z1797 115),Z5649,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u48 Z2409 48),(R (R Z6407 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3415,(R Z7178 u74 74),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3463,(R (R Z7236 u74 74) u85 85),(R u1 Z39 1)⟩,⟨Z990,Z5069,Z990,Z990⟩,⟨Z1847,Z5713,Z1847,Z1847⟩,⟨(R u48 Z2463 48),(R (R (R Z6451 u25 25) u85 85) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z291,Z3675,(R Z7507 u85 85),Z291⟩,⟨Z1173,Z5223,Z1173,Z1173⟩,⟨Z1988,Z5954,Z1988,Z1988⟩,⟨Z2787,Z6600,Z2787,Z2787⟩⟩,⟨⟨(R Z483 u9 9),Z3878,(R Z7643 u85 85),(R Z483 u9 9)⟩,⟨(R u96 Z1445 96),Z5360,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2152,Z6116,Z2152,Z2152⟩,⟨Z3055,(R (R Z6834 u25 25) u89 89),Z3055,Z3055⟩⟩,⟨⟨Z692,Z4881,Z692,Z692⟩,⟨(R u32 Z1632 32),Z5508,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2319,Z6300,Z2319,Z2319⟩,⟨Z3249,Z7025,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z158,Z3514,(R (R Z7296 u25 25) u89 89),Z158⟩,⟨Z1025,Z5101,Z1025,Z1025⟩,⟨Z1870,Z5748,Z1870,Z1870⟩,⟨(R u112 Z2483 112),(R Z6486 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3741,(R Z7528 u122 122),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z5250,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z5990,Z2010,Z2010⟩,⟨Z2833,Z6668,Z2833,Z2833⟩⟩,⟨⟨(R Z560 u67 67),Z4745,(R (R Z7689 u25 25) u89 89),(R Z560 u67 67)⟩,⟨Z1502,Z5412,Z1502,Z1502⟩,⟨(R Z2210 u41 41),Z6152,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3108,(R (R (R Z6906 u25 25) u74 74) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z738,Z4932,Z738,Z738⟩,⟨(R u96 Z1653 96),Z5543,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2349 48),Z6334,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3591,(R (R (R Z7350 u25 25) u89 89) u122 122),(R Z190 u67 67)⟩,⟨Z1096,Z5141,Z1096,Z1096⟩,⟨Z1929,Z5788,Z1929,Z1929⟩,⟨Z2645,(R (R Z6520 u25 25) u89 89),Z2645,Z2645⟩⟩,⟨⟨Z354,Z3817,(R Z7569 u85 85),Z354⟩,⟨Z1327,Z5271,Z1327,Z1327⟩,⟨Z2029,(R Z6034 u74 74),Z2029,Z2029⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z6706 u122 122),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4776,(R (R Z7708 u25 25) u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1546 96),Z5433,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2242,(R Z6184 u74 74),Z2242,Z2242⟩,⟨(R (R Z3157 u117 117) u121 121),Z6950,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z777,Z4984,Z777,Z777⟩,⟨(R (R Z1759 u97 97) u114 114),Z5576,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2387 112),Z6370,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,(R (R Z7120 u25 25) u89 89),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z267,Z3641,(R (R Z7436 u25 25) u89 89),Z267⟩,⟨(R Z1142 u85 85),Z5185,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1960,Z5852,Z1960,Z1960⟩,⟨Z2749,Z6556,Z2749,Z2749⟩⟩,⟨⟨Z389,Z3854,Z7591,Z389⟩,⟨(R Z1409 u89 89),Z5305,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2067 112),Z6078,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3006,(R Z6754 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z657,Z4815,(R (R (R Z7730 u25 25) u89 89) u122 122),Z657⟩,⟨(R u32 Z1579 32),Z5463,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),Z6240,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3205 u122 122),(R Z6981 u85 85),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5030,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R u112 Z2429 112),Z6414,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3427,(R Z7194 u74 74),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3488,(R (R (R Z7240 u25 25) u74 74) u89 89),(R u1 Z43 1)⟩,⟨Z996,Z5075,Z996,Z996⟩,⟨Z1854,Z5723,Z1854,Z1854⟩,⟨(R u48 Z2471 48),(R Z6458 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z295,Z3684,(R (R Z7512 u25 25) u89 89),Z295⟩,⟨(R Z1195 u85 85),Z5229,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1992,(R Z5962 u74 74),Z1992,Z1992⟩,⟨Z2807,Z6614,Z2807,Z2807⟩⟩,⟨⟨Z519,Z3882,(R Z7655 u85 85),Z519⟩,⟨(R u96 Z1452 96),Z5370,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2156,(R Z6124 u85 85),Z2156,Z2156⟩,⟨Z3067,(R (R Z6838 u25 25) u89 89),Z3067,Z3067⟩⟩,⟨⟨Z697,Z4910,Z697,Z697⟩,⟨(R u32 Z1640 32),Z5524,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2329,(R (R Z6307 u25 25) u89 89),Z2329,Z2329⟩,⟨Z3262,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3521,(R (R Z7321 u25 25) u89 89),(R Z162 u3 3)⟩,⟨Z1036,Z5106,Z1036,Z1036⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5753,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R Z6494 u25 25) u89 89),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨Z335,Z3760,Z7542,Z335⟩,⟨(R u96 Z1229 96),Z5257,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,Z5998,Z2016,Z2016⟩,⟨Z2861,Z6676,Z2861,Z2861⟩⟩,⟨⟨Z565,Z4757,(R (R (R Z7694 u25 25) u89 89) u122 122),Z565⟩,⟨(R Z1516 u85 85),Z5416,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u105 Z2217 105),(R Z6160 u122 122),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u57 Z3117 57),(R Z6916 u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z742,Z4940,Z742,Z742⟩,⟨(R u96 Z1657 96),Z5551,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2359 48),Z6342,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3326,(R (R Z7096 u25 25) u89 89),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3613,(R Z7359 u122 122),(R u65 Z225 65)⟩,⟨Z1102,Z5145,Z1102,Z1102⟩,⟨Z1943,Z5807,Z1943,Z1943⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6525 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z365,Z3824,(R (R Z7575 u85 85) u122 122),Z365⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5286,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2038 48),Z6042,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2947 57),(R Z6714 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z622,Z4799,(R (R Z7718 u25 25) u89 89),Z622⟩,⟨(R u96 Z1556 96),Z5437,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),(R Z6194 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,(R Z6959 u85 85),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4996,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5581,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2401,Z6386,Z2401,Z2401⟩,⟨Z3388,(R (R (R Z7125 u25 25) u89 89) u122 122),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3647,(R (R (R Z7441 u25 25) u89 89) u122 122),(R Z272 u5 5)⟩,⟨(R Z1146 u85 85),Z5196,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1968,Z5870,Z1968,Z1968⟩,⟨(R (R Z2756 u50 50) u53 53),Z6570,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z405,Z3860,Z7608,Z405⟩,⟨(R u32 Z1414 32),Z5323,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2074 112),Z6088,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3024 u51 51),Z6796,(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z666,Z4822,Z7746,Z666⟩,⟨(R u96 Z1601 96),Z5469,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z6262,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3210 u122 122),(R (R Z6986 u25 25) u89 89),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z936,Z5057,Z936,Z936⟩,⟨Z1822,Z5668,Z1822,Z1822⟩,⟨(R u112 Z2433 112),Z6426,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,(R Z7205 u74 74),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R (R (R Z7216 u25 25) u74 74) u89 89),(R u65 Z21 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5062,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5695,Z1834,Z1834⟩,⟨Z2453,(R Z6438 u122 122),Z2453,Z2453⟩⟩,⟨⟨Z283,Z3658,(R (R Z7490 u25 25) u89 89),Z283⟩,⟨Z1159,Z5208,Z1159,Z1159⟩,⟨Z1973,Z5883,Z1973,Z1973⟩,⟨Z2776,Z6586,Z2776,Z2776⟩⟩,⟨⟨Z471,Z3866,(R (R (R Z7635 u25 25) u85 85) u89 89),Z471⟩,⟨(R u32 Z1425 32),Z5337,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2116 105),Z6100,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3035,Z6816,Z3035,Z3035⟩⟩,⟨⟨Z671,Z4861,Z7806,Z671⟩,⟨(R u96 Z1606 96),Z5483,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2305,(R Z6282 u122 122),Z2305,Z2305⟩,⟨Z3226,(R (R Z6991 u25 25) u89 89),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R (R (R Z7246 u25 25) u74 74) u89 89),(R u65 Z65 65)⟩,⟨Z1015,Z5089,Z1015,Z1015⟩,⟨Z1860,Z5733,Z1860,Z1860⟩,⟨(R u112 Z2476 112),(R Z6472 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z300,Z3716,(R (R Z7518 u25 25) u89 89),Z300⟩,⟨(R Z1200 u85 85),Z5236,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1997,Z5974,Z1997,Z1997⟩,⟨(R u115 Z2820 115),Z6624,(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4733,(R (R Z7664 u85 85) u122 122),(R (R Z538 u3 3) u9 9)⟩,⟨Z1466,Z5378,Z1466,Z1466⟩,⟨(R (R Z2188 u74 74) u122 122),Z6134,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3099 u122 122),Z6861,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z720 u74 74),Z4921,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1646 96),Z5533,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2335,Z6316,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7071 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3531,(R Z7333 u85 85),Z183⟩,⟨Z1041,Z5116,Z1041,Z1041⟩,⟨Z1912,Z5765,Z1912,Z1912⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R Z6510 u25 25) u89 89),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨Z346,Z3794,(R Z7561 u122 122),Z346⟩,⟨(R u96 Z1241 96),Z5262,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2022,Z6016,Z2022,Z2022⟩,⟨Z2878,(R Z6690 u122 122),Z2878,Z2878⟩⟩,⟨⟨Z587,Z4763,(R (R Z7700 u25 25) u89 89),Z587⟩,⟨(R u32 Z1523 32),Z5423,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2227 105),(R Z6170 u74 74),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3141,Z6933,Z3141,Z3141⟩⟩,⟨⟨Z765,Z4959,Z765,Z765⟩,⟨(R Z1734 u33 33),Z5561,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2364 48),(R Z6354 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R Z7108 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3618,(R (R Z7412 u25 25) u89 89),(R Z244 u85 85)⟩,⟨Z1114,Z5160,Z1114,Z1114⟩,⟨Z1953,Z5828,Z1953,Z1953⟩,⟨Z2671,(R (R Z6532 u25 25) u89 89),Z2671,Z2671⟩⟩,⟨⟨Z377,Z3829,(R (R Z7582 u25 25) u89 89),Z377⟩,⟨Z1377,Z5291,Z1377,Z1377⟩,⟨(R u48 Z2047 48),Z6052,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z6722,Z2958,Z2958⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4805,(R (R Z7723 u25 25) u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5442,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),(R Z6212 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,(R Z6968 u122 122),Z3181,Z3181⟩⟩,⟨⟨Z883,Z5007,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5603,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2406 48),(R Z6404 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,(R Z7175 u74 74),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3458,(R (R (R (R Z7227 u25 25) u74 74) u85 85) u89 89),(R u1 Z36 1)⟩,⟨(R u115 Z980 115),Z5066,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1844,Z5707,Z1844,Z1844⟩,⟨(R u48 Z2459 48),Z6448,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z288,Z3665,(R (R (R Z7501 u25 25) u85 85) u89 89),Z288⟩,⟨Z1164,Z5214,Z1164,Z1164⟩,⟨Z1977,Z5919,Z1977,Z1977⟩,⟨(R (R Z2783 u114 114) u117 117),Z6594,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z478,Z3875,(R (R (R (R Z7640 u25 25) u85 85) u89 89) u122 122),Z478⟩,⟨(R u32 Z1432 32),Z5353,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6110,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u115 Z3045 115),(R (R Z6830 u25 25) u89 89),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z679,Z4871,Z679,Z679⟩,⟨(R u32 Z1628 32),Z5501,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2315,Z6290,Z2315,Z2315⟩,⟨Z3235,(R Z7006 u122 122),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3506,(R Z7256 u74 74),(R Z87 u74 74)⟩,⟨Z1019,Z5095,Z1019,Z1019⟩,⟨Z1867,Z5745,Z1867,Z1867⟩,⟨(R u112 Z2480 112),(R Z6480 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z320,Z3733,Z7522,Z320⟩,⟨(R u32 Z1210 32),Z5242,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2004,(R Z5984 u85 85),Z2004,Z2004⟩,⟨(R u115 Z2830 115),(R Z6662 u122 122),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z551,Z4741,(R (R Z7682 u85 85) u122 122),Z551⟩,⟨Z1482,Z5393,Z1482,Z1482⟩,⟨Z2206,Z6146,Z2206,Z2206⟩,⟨(R Z3104 u122 122),(R Z6902 u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z735,Z4927,Z735,Z735⟩,⟨(R u96 Z1650 96),Z5539,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2341,Z6326,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7082,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3542,(R (R Z7345 u25 25) u89 89),Z187⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5138,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5785,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R Z6517 u25 25) u89 89),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨(R Z351 u67 67),Z3810,Z7566,(R Z351 u67 67)⟩,⟨(R u96 Z1247 96),Z5266,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2026,Z6026,Z2026,Z2026⟩,⟨Z2890,Z6698,Z2890,Z2890⟩⟩,⟨⟨Z600,Z4773,(R (R Z7704 u25 25) u89 89),Z600⟩,⟨(R u32 Z1533 32),Z5430,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2231 105),(R Z6178 u74 74),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨(R Z3154 u121 121),Z6940,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z773,Z4973,Z773,Z773⟩,⟨Z1749,Z5565,Z1749,Z1749⟩,⟨(R u112 Z2378 112),(R (R Z6360 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3359,(R Z7117 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z262,Z3633,(R Z7433 u85 85),Z262⟩,⟨Z1138,Z5178,Z1138,Z1138⟩,⟨Z1957,Z5832,Z1957,Z1957⟩,⟨(R Z2680 u114 114),Z6540,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z383,Z3835,(R (R Z7586 u25 25) u89 89),Z383⟩,⟨Z1403,Z5302,Z1403,Z1403⟩,⟨(R u112 Z2061 112),Z6063,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,(R (R Z6737 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z651,Z4810,(R (R (R Z7727 u25 25) u89 89) u122 122),Z651⟩,⟨(R u32 Z1576 32),Z5459,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),(R Z6228 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3193,(R Z6973 u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5016,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u115 Z1799 115),Z5652,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u48 Z2410 48),(R (R Z6408 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3417,(R Z7189 u74 74),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3464,(R (R Z7237 u74 74) u85 85),(R u1 Z40 1)⟩,⟨Z991,Z5070,Z991,Z991⟩,⟨Z1848,Z5714,Z1848,Z1848⟩,⟨(R u48 Z2465 48),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z292,Z3677,(R (R Z7509 u85 85) u122 122),Z292⟩,⟨Z1180,Z5224,Z1180,Z1180⟩,⟨Z1989,Z5956,Z1989,Z1989⟩,⟨Z2795,Z6606,Z2795,Z2795⟩⟩,⟨⟨(R Z484 u9 9),Z3879,(R Z7648 u85 85),(R Z484 u9 9)⟩,⟨(R u96 Z1446 96),Z5363,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2153,Z6118,Z2153,Z2153⟩,⟨Z3056,(R (R Z6835 u25 25) u89 89),Z3056,Z3056⟩⟩,⟨⟨Z693,Z4903,Z693,Z693⟩,⟨(R u32 Z1633 32),Z5511,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u105 Z2326 105),(R Z6304 u85 85),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3251,(R Z7031 u122 122),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z159,Z3515,Z7307,Z159⟩,⟨Z1027,Z5103,Z1027,Z1027⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨(R u112 Z2484 112),(R Z6488 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z329,Z3756,Z7530,Z329⟩,⟨(R u32 Z1218 32),Z5253,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2013,Z5992,Z2013,Z2013⟩,⟨(R Z2837 u117 117),Z6670,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z562 u67 67),Z4746,(R (R Z7691 u25 25) u89 89),(R Z562 u67 67)⟩,⟨Z1508,Z5413,Z1508,Z1508⟩,⟨(R Z2211 u41 41),Z6154,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3109,(R Z6907 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z739,Z4933,Z739,Z739⟩,⟨(R u96 Z1654 96),Z5547,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2350 48),Z6336,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,(R Z7092 u122 122),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3594,(R (R Z7351 u25 25) u89 89),(R Z191 u67 67)⟩,⟨Z1098,Z5142,Z1098,Z1098⟩,⟨Z1930,Z5791,Z1930,Z1930⟩,⟨Z2646,(R (R (R Z6521 u25 25) u89 89) u122 122),Z2646,Z2646⟩⟩,⟨⟨Z356,Z3820,(R Z7570 u85 85),Z356⟩,⟨(R (R Z1354 u74 74) u89 89),Z5272,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2030,(R Z6035 u74 74),Z2030,Z2030⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z6708 u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4778,(R (R (R Z7709 u25 25) u89 89) u122 122),(R Z617 u74 74)⟩,⟨(R u96 Z1547 96),Z5434,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),(R (R Z6186 u74 74) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z6956 u122 122),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4985,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1760 u97 97),Z5577,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2388 112),Z6372,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3380,(R (R Z7122 u25 25) u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3642,(R (R Z7438 u25 25) u89 89),(R Z268 u5 5)⟩,⟨(R Z1143 u85 85),Z5186,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1962,Z5862,Z1962,Z1962⟩,⟨Z2750,(R Z6560 u122 122),Z2750,Z2750⟩⟩,⟨⟨Z401,Z3856,Z7593,Z401⟩,⟨(R Z1410 u89 89),Z5306,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2070 112),Z6080,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,(R (R Z6768 u25 25) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z658,Z4816,(R (R (R Z7731 u25 25) u89 89) u122 122),Z658⟩,⟨(R u32 Z1580 32),Z5464,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),(R Z6246 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3206 u122 122),(R (R Z6982 u25 25) u89 89),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5043,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1819,Z5659,Z1819,Z1819⟩,⟨(R u112 Z2430 112),Z6416,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,(R Z7197 u74 74),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3489,(R (R (R Z7242 u25 25) u74 74) u89 89),(R u1 Z44 1)⟩,⟨Z998,Z5077,Z998,Z998⟩,⟨Z1856,Z5727,Z1856,Z1856⟩,⟨(R u112 Z2472 112),(R Z6460 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z296,Z3708,(R (R Z7513 u25 25) u89 89),Z296⟩,⟨(R Z1196 u85 85),Z5230,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1993,(R Z5963 u74 74),Z1993,Z1993⟩,⟨(R (R Z2808 u51 51) u53 53),Z6616,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z3883,(R Z7656 u85 85),Z522⟩,⟨(R u96 Z1456 96),Z5372,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2158 u41 41),(R (R Z6126 u25 25) u89 89),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3075,Z6840,Z3075,Z3075⟩⟩,⟨⟨Z706,Z4911,Z706,Z706⟩,⟨(R u32 Z1642 32),Z5526,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2331,(R (R Z6308 u25 25) u89 89),Z2331,Z2331⟩,⟨Z3264,(R Z7044 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3522,Z7322,(R Z163 u3 3)⟩,⟨Z1037,Z5107,Z1037,Z1037⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5756,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z6498 u25 25) u89 89),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨Z336,Z3761,(R Z7543 u122 122),Z336⟩,⟨(R u96 Z1232 96),Z5258,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2017,Z6006,Z2017,Z2017⟩,⟨Z2864,(R Z6678 u122 122),Z2864,Z2864⟩⟩,⟨⟨Z567,Z4758,(R (R Z7695 u25 25) u89 89),Z567⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨(R u105 Z2218 105),Z6162,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R u57 Z3118 57),Z6919,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z747,Z4942,Z747,Z747⟩,⟨(R u96 Z1658 96),Z5555,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2360 48),Z6344,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3327,Z7097,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3614,Z7360,(R u65 Z227 65)⟩,⟨Z1103,Z5146,Z1103,Z1103⟩,⟨Z1946,Z5809,Z1946,Z1946⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6526 u25 25) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z366,Z3825,(R Z7576 u85 85),Z366⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5287,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2039 48),Z6044,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2950 57),Z6717,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z628,Z4800,(R (R Z7719 u25 25) u89 89),Z628⟩,⟨(R u96 Z1557 96),Z5438,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),(R Z6198 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3166,(R (R Z6960 u25 25) u89 89),Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4998,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨(R u48 Z2402 48),Z6388,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,(R (R Z7126 u25 25) u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z276,Z3649,(R (R Z7442 u25 25) u89 89),Z276⟩,⟨Z1147,Z5197,Z1147,Z1147⟩,⟨Z1969,Z5871,Z1969,Z1969⟩,⟨(R (R Z2757 u50 50) u53 53),Z6572,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z443 65),Z3861,Z7621,(R u65 Z443 65)⟩,⟨(R u32 Z1418 32),Z5329,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2076 112),(R Z6090 u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u115 Z3030 115),(R Z6803 u122 122),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z667,Z4850,(R Z7763 u122 122),Z667⟩,⟨(R u96 Z1602 96),Z5470,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z6270,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,(R (R Z6987 u25 25) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z941,Z5058,Z941,Z941⟩,⟨Z1826,Z5669,Z1826,Z1826⟩,⟨(R u112 Z2434 112),Z6428,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,(R Z7206 u74 74),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3454,(R Z7217 u74 74),(R u65 Z28 65)⟩,⟨Z967,Z5063,Z967,Z967⟩,⟨Z1837,Z5697,Z1837,Z1837⟩,⟨(R u48 Z2456 48),Z6442,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z284,Z3660,Z7491,Z284⟩,⟨Z1160,Z5209,Z1160,Z1160⟩,⟨Z1974,Z5895,Z1974,Z1974⟩,⟨Z2780,Z6588,Z2780,Z2780⟩⟩,⟨⟨Z472,Z3868,(R (R (R Z7637 u25 25) u85 85) u89 89),Z472⟩,⟨(R u32 Z1426 32),Z5342,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2122 105),(R Z6102 u74 74),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u115 Z3042 115),(R (R (R Z6818 u25 25) u85 85) u89 89),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z676,Z4863,(R Z7812 u122 122),Z676⟩,⟨(R u96 Z1607 96),Z5484,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2309,(R Z6284 u122 122),Z2309,Z2309⟩,⟨Z3232,Z6992,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R (R (R Z7247 u25 25) u74 74) u89 89),(R u65 Z67 65)⟩,⟨Z1016,Z5091,Z1016,Z1016⟩,⟨Z1864,Z5738,Z1864,Z1864⟩,⟨(R u112 Z2477 112),(R Z6474 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z308,Z3719,(R (R (R Z7519 u25 25) u89 89) u122 122),Z308⟩,⟨(R u32 Z1203 32),Z5237,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1999,Z5978,Z1999,Z1999⟩,⟨Z2821,Z6628,Z2821,Z2821⟩⟩,⟨⟨Z539,Z4734,(R Z7665 u85 85),Z539⟩,⟨Z1474,Z5379,Z1474,Z1474⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R Z3100 u122 122),Z6886,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z721,Z4923,Z721,Z721⟩,⟨(R u96 Z1647 96),Z5534,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u105 Z2338 105),Z6318,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7072,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3533,(R (R Z7340 u85 85) u122 122),Z184⟩,⟨Z1044,Z5122,Z1044,Z1044⟩,⟨(R (R Z1918 u97 97) u117 117),Z5767,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z6512 u25 25) u89 89),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3795,Z7563,(R Z347 u67 67)⟩,⟨(R u96 Z1242 96),Z5263,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2023,(R Z6018 u122 122),Z2023,Z2023⟩,⟨Z2882,(R Z6692 u122 122),Z2882,Z2882⟩⟩,⟨⟨Z588,Z4767,(R (R Z7701 u25 25) u89 89),Z588⟩,⟨(R u32 Z1530 32),Z5426,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2228 105),(R Z6172 u74 74),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3147,(R (R Z6935 u25 25) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z767,Z4960,Z767,Z767⟩,⟨(R (R Z1735 u33 33) u50 50),Z5562,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),(R (R Z6357 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R Z7109 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z247,Z3619,(R (R (R Z7423 u25 25) u85 85) u89 89),Z247⟩,⟨Z1119,Z5161,Z1119,Z1119⟩,⟨Z1954,Z5829,Z1954,Z1954⟩,⟨Z2672,Z6534,Z2672,Z2672⟩⟩,⟨⟨Z378,Z3830,(R (R Z7583 u25 25) u89 89),Z378⟩,⟨Z1380,Z5293,Z1380,Z1380⟩,⟨(R u48 Z2048 48),(R Z6054 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z6725,Z2959,Z2959⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4807,(R (R (R Z7724 u25 25) u89 89) u122 122),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5454,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),(R Z6218 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,Z6969,Z3182,Z3182⟩⟩,⟨⟨Z895,Z5012,Z895,Z895⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5628,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2407 48),(R (R Z6405 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,(R (R Z7176 u74 74) u85 85),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3460,(R (R Z7229 u74 74) u85 85),(R u1 Z37 1)⟩,⟨(R (R Z983 u67 67) u81 81),Z5067,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1845,Z5708,Z1845,Z1845⟩,⟨(R u48 Z2461 48),(R (R (R Z6449 u25 25) u85 85) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z289,Z3668,(R Z7503 u85 85),Z289⟩,⟨Z1165,Z5217,Z1165,Z1165⟩,⟨Z1978,Z5930,Z1978,Z1978⟩,⟨(R (R Z2785 u114 114) u117 117),Z6596,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z480 u9 9),Z3876,(R (R (R Z7641 u25 25) u85 85) u89 89),(R Z480 u9 9)⟩,⟨(R u96 Z1440 96),Z5357,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6112,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R Z3048 u121 121),(R (R Z6831 u25 25) u89 89),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z680,Z4879,Z680,Z680⟩,⟨(R u32 Z1629 32),Z5502,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2317 u41 41),Z6294,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3236,Z7007,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z141,Z3510,(R Z7282 u74 74),Z141⟩,⟨Z1021,Z5097,Z1021,Z1021⟩,⟨Z1868,Z5746,Z1868,Z1868⟩,⟨(R u112 Z2481 112),(R (R Z6482 u85 85) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3735,Z7523,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z5247,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2006,(R (R Z5986 u25 25) u89 89),Z2006,Z2006⟩,⟨(R u115 Z2831 115),(R Z6664 u122 122),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z557,Z4742,(R Z7684 u85 85),Z557⟩,⟨Z1486,Z5394,Z1486,Z1486⟩,⟨Z2207,Z6148,Z2207,Z2207⟩,⟨Z3105,(R Z6903 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z736,Z4929,Z736,Z736⟩,⟨(R u96 Z1651 96),Z5540,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2345,Z6328,Z2345,Z2345⟩,⟨Z3317,(R (R Z7084 u25 25) u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3572,(R (R Z7347 u25 25) u89 89),(R Z188 u67 67)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5139,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5786,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u115 Z2626 115),(R (R Z6518 u25 25) u89 89),(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨(R Z352 u67 67),Z3813,(R (R (R Z7567 u25 25) u85 85) u89 89),(R Z352 u67 67)⟩,⟨Z1307,Z5267,Z1307,Z1307⟩,⟨Z2027,Z6030,Z2027,Z2027⟩,⟨Z2891,Z6700,Z2891,Z2891⟩⟩,⟨⟨(R Z612 u74 74),Z4774,(R (R Z7706 u25 25) u89 89),(R Z612 u74 74)⟩,⟨(R u32 Z1534 32),Z5431,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2235,(R Z6180 u74 74),Z2235,Z2235⟩,⟨(R Z3155 u117 117),(R (R Z6948 u25 25) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z774,Z4979,Z774,Z774⟩,⟨Z1753,Z5573,Z1753,Z1753⟩,⟨(R u112 Z2385 112),Z6362,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,(R (R Z7118 u25 25) u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z263,Z3635,(R (R Z7434 u25 25) u89 89),Z263⟩,⟨Z1139,Z5183,Z1139,Z1139⟩,⟨Z1958,Z5833,Z1958,Z1958⟩,⟨Z2734,Z6546,Z2734,Z2734⟩⟩,⟨⟨Z385,Z3839,(R (R Z7587 u25 25) u89 89),Z385⟩,⟨(R Z1407 u89 89),Z5303,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2064 112),Z6066,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3000 57),(R Z6751 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z652,Z4812,(R (R Z7728 u25 25) u89 89),Z652⟩,⟨(R u32 Z1577 32),Z5460,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),(R Z6230 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3194,(R (R Z6979 u85 85) u122 122),Z3194,Z3194⟩⟩,⟨⟨Z920,Z5019,Z920,Z920⟩,⟨(R u115 Z1808 115),Z5653,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u48 Z2411 48),Z6410,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3420,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3465,(R (R (R Z7238 u25 25) u74 74) u89 89),(R u1 Z41 1)⟩,⟨Z992,Z5071,Z992,Z992⟩,⟨Z1851,Z5720,Z1851,Z1851⟩,⟨(R u48 Z2466 48),(R Z6454 u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z293,Z3679,(R Z7510 u85 85),Z293⟩,⟨Z1191,Z5225,Z1191,Z1191⟩,⟨Z1990,Z5958,Z1990,Z1990⟩,⟨Z2796,Z6608,Z2796,Z2796⟩⟩,⟨⟨Z512,Z3880,(R (R Z7649 u85 85) u122 122),Z512⟩,⟨(R u96 Z1450 96),Z5368,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2154,Z6120,Z2154,Z2154⟩,⟨Z3061,(R (R (R Z6836 u25 25) u89 89) u122 122),Z3061,Z3061⟩⟩,⟨⟨Z694,Z4904,Z694,Z694⟩,⟨(R u32 Z1636 32),Z5513,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u105 Z2327 105),(R (R Z6305 u25 25) u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3260,Z7032,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z160,Z3517,(R (R Z7309 u25 25) u89 89),Z160⟩,⟨Z1029,Z5104,Z1029,Z1029⟩,⟨Z1873,Z5751,Z1873,Z1873⟩,⟨(R u112 Z2485 112),(R Z6490 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z330,Z3758,Z7534,Z330⟩,⟨(R u32 Z1219 32),Z5254,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,Z5994,Z2014,Z2014⟩,⟨Z2840,Z6672,Z2840,Z2840⟩⟩,⟨⟨(R Z563 u67 67),Z4751,(R (R Z7692 u25 25) u89 89),(R Z563 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5414,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2212 u41 41),Z6156,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R u57 Z3112 57),(R Z6908 u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z740,Z4936,Z740,Z740⟩,⟨(R u96 Z1655 96),Z5548,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2351 48),(R Z6338 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3323,Z7093,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3595,(R (R Z7352 u25 25) u89 89),(R Z192 u67 67)⟩,⟨Z1100,Z5143,Z1100,Z1100⟩,⟨Z1931,Z5792,Z1931,Z1931⟩,⟨Z2647,(R (R (R Z6522 u25 25) u89 89) u122 122),Z2647,Z2647⟩⟩,⟨⟨Z357,Z3821,(R Z7573 u85 85),Z357⟩,⟨(R (R Z1355 u89 89) u122 122),Z5277,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u48 Z2032 48),(R Z6036 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6710,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z618,Z4779,(R (R Z7710 u25 25) u89 89),Z618⟩,⟨(R u96 Z1548 96),Z5435,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3163,Z6957,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4992,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5579,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2389 112),Z6378,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,(R (R Z7123 u25 25) u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3644,(R (R Z7439 u25 25) u89 89),(R Z269 u5 5)⟩,⟨(R Z1144 u85 85),Z5192,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1963,Z5868,Z1963,Z1963⟩,⟨Z2754,Z6564,Z2754,Z2754⟩⟩,⟨⟨Z403,Z3858,Z7597,Z403⟩,⟨Z1411,Z5312,Z1411,Z1411⟩,⟨(R u112 Z2071 112),Z6084,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3012 57),(R (R Z6782 u25 25) u89 89),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z664,Z4817,(R (R Z7732 u25 25) u89 89),Z664⟩,⟨(R u32 Z1581 32),Z5467,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),(R (R Z6250 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3207 u122 122),(R (R Z6983 u25 25) u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5046,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1820,Z5660,Z1820,Z1820⟩,⟨(R u112 Z2431 112),Z6418,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,(R Z7202 u74 74),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3491,(R (R (R Z7243 u25 25) u74 74) u89 89),(R u1 Z45 1)⟩,⟨Z999,Z5078,Z999,Z999⟩,⟨Z1857,Z5728,Z1857,Z1857⟩,⟨(R u112 Z2473 112),(R Z6462 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z297,Z3710,(R (R Z7514 u25 25) u89 89),Z297⟩,⟨(R Z1197 u85 85),Z5231,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1994,(R Z5964 u74 74),Z1994,Z1994⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6618 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z3884,(R (R Z7657 u85 85) u122 122),Z531⟩,⟨(R u96 Z1457 96),Z5373,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2159 u41 41),(R (R Z6128 u25 25) u89 89),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3077,Z6842,Z3077,Z3077⟩⟩,⟨⟨Z707,Z4912,Z707,Z707⟩,⟨(R u96 Z1643 96),Z5528,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u105 Z2332 105),Z6310,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7050 u74 74) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3524,Z7324,(R Z164 u3 3)⟩,⟨Z1038,Z5110,Z1038,Z1038⟩,⟨Z1899,Z5757,Z1899,Z1899⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z6500 u25 25) u89 89),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨Z340,Z3762,Z7544,Z340⟩,⟨(R u96 Z1235 96),Z5259,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,Z6008,Z2018,Z2018⟩,⟨Z2865,Z6684,Z2865,Z2865⟩⟩,⟨⟨Z568,Z4760,(R (R Z7696 u25 25) u89 89),Z568⟩,⟨(R u32 Z1520 32),Z5418,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2219 105),Z6164,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3121,(R (R Z6921 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z748,Z4946,Z748,Z748⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨(R u48 Z2361 48),Z6346,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,Z7098,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3615,(R (R Z7400 u25 25) u89 89),(R u65 Z231 65)⟩,⟨Z1104,Z5147,Z1104,Z1104⟩,⟨Z1948,Z5815,Z1948,Z1948⟩,⟨(R u115 Z2659 115),(R (R Z6527 u25 25) u89 89),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z372,Z3826,(R (R Z7578 u25 25) u89 89),Z372⟩,⟨(R (R Z1359 u74 74) u122 122),Z5288,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u48 Z2041 48),Z6046,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2952 57),Z6718,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z634,Z4802,(R (R (R Z7720 u25 25) u89 89) u122 122),Z634⟩,⟨(R u96 Z1558 96),Z5439,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),(R Z6202 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,Z6961,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4999,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z5585,Z1770,Z1770⟩,⟨(R u48 Z2403 48),(R Z6392 u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,(R (R Z7127 u25 25) u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z277,Z3651,(R (R Z7443 u25 25) u89 89),Z277⟩,⟨Z1148,Z5198,Z1148,Z1148⟩,⟨Z1970,Z5872,Z1970,Z1970⟩,⟨(R (R Z2759 u50 50) u53 53),Z6578,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3862,(R Z7631 u122 122),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1419 32),Z5330,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2079,(R Z6092 u122 122),Z2079,Z2079⟩,⟨Z3031,Z6804,Z3031,Z3031⟩⟩,⟨⟨Z668,Z4854,Z7764,Z668⟩,⟨(R u96 Z1603 96),Z5473,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2292,Z6272,Z2292,Z2292⟩,⟨Z3222,(R (R Z6988 u25 25) u89 89),Z3222,Z3222⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5059,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1828,Z5676,Z1828,Z1828⟩,⟨(R u112 Z2435 112),Z6432,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3445,(R Z7207 u74 74),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37970 ok37970)
