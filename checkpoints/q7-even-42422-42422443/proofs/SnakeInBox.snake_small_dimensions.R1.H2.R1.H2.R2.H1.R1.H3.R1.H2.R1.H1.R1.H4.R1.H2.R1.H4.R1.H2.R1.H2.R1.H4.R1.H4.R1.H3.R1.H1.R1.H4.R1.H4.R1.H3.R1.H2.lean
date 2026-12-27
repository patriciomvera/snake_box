import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s37681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358756543) (lf 8117414146134136815628) (lf 57349)) (node (lf 1351843) (lf 1144021518340046878) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 9150539910550412492830) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971941) (lf 1112510063367127048) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1677795335) (lf 3195157) (lf 846754802251038734) (lf 1677795335)) (node (lf 102266259734690) (lf 954870336271843392) (lf 102266259734690) (lf 102266259734690)) (node (lf 1646789) (lf 1026913080728879144) (lf 1646789) (lf 1646789)) (node (lf 8255299691) (lf 891811142845382682) (lf 8255299691) (lf 8255299691))) (node (node (lf 117108525670547) (lf 3293511) (lf 7231970438291049119770) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 9298023787849274884120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16107815116) (lf 7896017207143898185774) (lf 16107815116) (lf 16107815116)) (node (lf 70926084202601) (lf 8117197971152999383048) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 51129237069845) (lf 3219847) (lf 9445624786226239815748) (lf 51129237069845)) (node (lf 16845873339) (lf 7084387479601361141788) (lf 16845873339) (lf 16845873339)) (node (lf 16846135515) (lf 9372081002112122585152) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 8191246156226359771144) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204359) (lf 70927023743041) (lf 8707754992490189996044) (lf 1204359)) (node (lf 99517145063587) (lf 1135014319756378152) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953559225) (lf 8412490009113151242280) (lf 12953559225) (lf 12953559225)) (node (lf 1099008066820260036) (lf 1112473779751305228) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 900812294652502148) (lf 3408159) (lf 9445624756539425865742) (lf 900812294652502148)) (node (lf 12684992677) (lf 1035944475614822484) (lf 12684992677) (lf 12684992677)) (node (lf 1794253) (lf 9298239969427482083368) (lf 1794253) (lf 1794253)) (node (lf 110016824881924623630630988) (lf 1112511166368432188) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5838725143) (lf 3178845) (lf 846766896878944292) (lf 5838725143)) (node (lf 466967) (lf 711654509474201628) (lf 466967) (lf 466967)) (node (lf 12544308438262509879316) (lf 9150611976940543574062) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 679987) (lf 8781289765007005958152) (lf 679987) (lf 679987))) (node (node (lf 121506572230805) (lf 107214463729675) (lf 8707854103567829532742) (lf 121506572230805)) (node (lf 35738221977645) (lf 9150485866255372320796) (lf 35738221977645) (lf 35738221977645)) (node (lf 105180088500219139439820828) (lf 9298185950421209350228) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599019) (lf 1152996279988322312) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 141304359002305) (lf 9445795892225754628108) (lf 4630683653)) (node (lf 8412526040113757855876) (lf 878307492130979886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681079912863791333380) (lf 9371756729744811786280) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 1062926485121556492) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5301854223) (lf 3424565) (lf 6051225691885624573972) (lf 5301854223)) (node (lf 16040583343) (lf 138551552344160) (lf 16040583343) (lf 16040583343)) (node (lf 1679557) (lf 9297996777246626889772) (lf 1679557) (lf 1679557)) (node (lf 9298240007368016167116) (lf 1071964475467087940) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261038683667218452) (lf 3539301) (lf 9445732855025110859812) (lf 1261038683667218452)) (node (lf 2023591) (lf 8486258964412544385052) (lf 2023591) (lf 2023591)) (node (lf 52232641372183) (lf 8855392020763685584954) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7305604282303086018568) (lf 1728691) (lf 1728691))) (node (node (lf 17044242358287) (lf 1135014318682636312) (lf 1153051255569743976) (lf 17044242358287)) (node (lf 103916399665309) (lf 9150611967044938924060) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825498701915) (lf 1144050653250650208) (lf 69825498701915) (lf 69825498701915)) (node (lf 114852675792889672658288700) (lf 5682263784414951669772) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 693632414920163342) (lf 2617319431)) (node (lf 7046766629) (lf 1035935128759353396) (lf 7046766629) (lf 7046766629)) (node (lf 127007083520135) (lf 9371810772940340330536) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500738633) (lf 1062947927880466446) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 3350935) (lf 882786897804951572) (lf 10403094675)) (node (lf 532525) (lf 1144050657881211000) (lf 532525) (lf 532525)) (node (lf 7449731087) (lf 9298122878036193493036) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735783) (lf 1112519964743286878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 32437673631771) (lf 3285391) (lf 8191345264005464424508) (lf 32437673631771)) (node (lf 16711622837) (lf 9150359765465805717532) (lf 16711622837) (lf 16711622837)) (node (lf 14295834777) (lf 9372062984415078187066) (lf 14295834777) (lf 14295834777)) (node (lf 16712114357) (lf 7231970428395444469768) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592719) (lf 1135014318951071772) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697964) (lf 9150341752166807830558) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1144036915261587614) (lf 1112467182413004808) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 139104127525053) (lf 8191048000041778364428) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 548869) (lf 9445881521099733975230) (lf 8781496932788888633356) (lf 548869)) (node (lf 1351717) (lf 878304193193394216) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 1134993975838244894) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 135798813687816) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 4899282953) (lf 3408153) (lf 7305793436785970806798) (lf 4899282953)) (node (lf 128655344124066) (lf 1035935129564659776) (lf 128655344124066) (lf 128655344124066)) (node (lf 647245) (lf 1134999473396383784) (lf 647245) (lf 647245)) (node (lf 1941739) (lf 1112496871106445348) (lf 1941739) (lf 1941739))) (node (node (lf 99516071190661) (lf 3244363) (lf 9445579727140221845530) (lf 99516071190661)) (node (lf 103916265447573) (lf 1143997876692320280) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 9371756733043346669614) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 8781280757807751200776) (lf 7584194665) (lf 7584194665))) (node (node (lf 33537050976269) (lf 3441021) (lf 8781641078763290329156) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 8486340029205837201436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070875) (lf 1135017065582428232) (lf 14967070875) (lf 14967070875)) (node (lf 13872528070710259515448) (lf 9445624753240890982408) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1597587) (lf 70926889590849) (lf 990868890815528972) (lf 1597587)) (node (lf 125905692598437) (lf 878307491996762156) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 6641611585233067819048) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 846753703746043916) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3178789) (lf 8781641049076476379150) (lf 1155085)) (node (lf 15906349229) (lf 1144030866671910996) (lf 15906349229) (lf 15906349229)) (node (lf 1925327) (lf 9372080988917983051816) (lf 1925327) (lf 1925327)) (node (lf 110016824868412175078228012) (lf 1153024870713393212) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14429659287) (lf 3293533) (lf 8117450188125295378468) (lf 14429659287)) (node (lf 1515699) (lf 9297870667660967264284) (lf 1515699) (lf 1515699)) (node (lf 121510330785941) (lf 7084387492795500675124) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007267) (lf 6936642379230459625480) (lf 2007267) (lf 2007267))) (node (node (lf 10537312397) (lf 878296495538143256) (lf 999920070535397468) (lf 10537312397)) (node (lf 68723839311917) (lf 9150539909450900865052) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715324264476) (lf 1135024762163822678) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 17114816731) (lf 5460875833932270125068) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074084997) (lf 141304224751857) (lf 7231790287708884205582) (lf 11074084997)) (node (lf 11342766243) (lf 1026927929101942830) (lf 11342766243) (lf 11342766243)) (node (lf 7822338331541218279556) (lf 8412553059507934543912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 1071955127001006092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 113260302033030) (lf 3359031) (lf 9445426601454356086804) (lf 113260302033030)) (node (lf 1071961176664227982) (lf 1080989267981631588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738501) (lf 8486367059599694495788) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007367613317292) (lf 990900781685899334) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893333) (lf 3211625) (lf 9445795905419894161444) (lf 10268893333)) (node (lf 4362543157) (lf 9371702679952213475356) (lf 4362543157) (lf 4362543157)) (node (lf 14430134471) (lf 963872581281824826) (lf 14430134471) (lf 14430134471)) (node (lf 8121131109) (lf 8707556831907562078216) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960982613777399830) (lf 878296495806578716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100906021021) (lf 9150620974244193681436) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701903) (lf 9150666049822886068324) (lf 69825498701903) (lf 69825498701903)) (node (lf 139105067180253) (lf 7305577262904345001996) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4765048839) (lf 3326217) (lf 7231862345302922264590) (lf 4765048839)) (node (lf 92919941079177) (lf 1144021519816441908) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 8486403086197690269736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 1153057303823384590) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7748434236364146507923) (lf 3522881) (lf 990873288862040084) (lf 7748434236364146507923)) (node (lf 925761) (lf 7084306412609045069848) (lf 925761) (lf 925761)) (node (lf 1695887) (lf 1135001672419639340) (lf 1695887) (lf 1695887)) (node (lf 131407411994799) (lf 135805524607080) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590957989897410068490) (lf 3391859) (lf 999902478349353020) (lf 85232590957989897410068490)) (node (lf 12416524441) (lf 7379481341585722294300) (lf 12416524441) (lf 12416524441)) (node (lf 117661972889752) (lf 1080969471202164800) (lf 117661972889752) (lf 117661972889752)) (node (lf 16443547861) (lf 846751503716155400) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953313433) (lf 878296495940796446) (lf 12953313433) (lf 12953313433)) (node (lf 9298023808193998979228) (lf 7895981169550786134046) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 193522637217886) (lf 1112473779482869768) (lf 193522637217886) (lf 193522637217886)) (node (lf 9445872513899808129212) (lf 9445426597056309575692) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 286739) (lf 70927023841401) (lf 8191237151226128269324) (lf 286739)) (node (lf 55528357437477) (lf 954870334661230632) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 9298275992726942973982) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304034852) (lf 1112519958971924488) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 110511187370119) (lf 3162395) (lf 8707745986390446866446) (lf 110511187370119)) (node (lf 7315234853) (lf 1144021520621748288) (lf 7315234853) (lf 7315234853)) (node (lf 647235) (lf 9150611973642008690728) (lf 647235) (lf 647235)) (node (lf 1925347) (lf 1062947929356861476) (lf 1925347) (lf 1925347))) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 9445615755937240875034) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 9372026936926361485336) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 9297996778346138517550) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 6051171642093026263048) (lf 17248952559) (lf 17248952559))) (node (node (lf 10478164998020038606868) (lf 3383707) (lf 8781650085962545086532) (lf 10478164998020038606868)) (node (lf 35738222026781) (lf 9371783744745506291740) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 9150611991234194735176) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 8781641045777941495816) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 872488965) (lf 70926621089889) (lf 999876090070286348) (lf 872488965)) (node (lf 99517413499013) (lf 1026927928967725100) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 8486285992607378423848) (lf 1630403) (lf 1630403)) (node (lf 61029942616135) (lf 891811141905858572) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 94568470126724) (lf 3326245) (lf 8781650056275731136526) (lf 94568470126724)) (node (lf 130303739076749) (lf 1117010368419266646) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173398220994) (lf 9150368781461153497132) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507057873069) (lf 1112497972765573188) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14429708439) (lf 3318163) (lf 8781532974780047196196) (lf 14429708439)) (node (lf 2023609) (lf 6641584557038233780252) (lf 2023609) (lf 2023609)) (node (lf 16443416773) (lf 7896161325630509187124) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 8191020976244990836744) (lf 2023651) (lf 2023651))) (node (node (lf 14832345229) (lf 878307490654584856) (lf 1153042459476688988) (lf 14832345229)) (node (lf 68723570810909) (lf 9371909845535072895004) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763703500) (lf 1080989262411497568) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9372081034554964132026) (lf 7231763265011608305676) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221601413) (lf 1157564759124410560) (lf 666610817155891214) (lf 13221601413)) (node (lf 11745419427) (lf 1135014320159031342) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 9371783751342576058408) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 806225706689396750) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1006739465) (lf 3359035) (lf 8707601874500905631764) (lf 1006739465)) (node (lf 4362461225) (lf 1080990367493259366) (lf 4362461225) (lf 4362461225)) (node (lf 14832738445) (lf 9371810775139363586092) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291535) (lf 1062958375723958342) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416393365) (lf 3244397) (lf 882808888037507132) (lf 12416393365)) (node (lf 4362543129) (lf 7084324429206577840156) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 1080966172667281466) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 7231862342004387381256) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966579355) (lf 900827138327379996) (lf 14966579355) (lf 14966579355)) (node (lf 106115557073053) (lf 9372026939125384740892) (lf 106115557073053) (lf 106115557073053)) (node (lf 105784551419033653416149022) (lf 9372063008604333998182) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719069) (lf 8707529812508821061644) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355786375) (lf 3260685) (lf 738668411193950222) (lf 13355786375)) (node (lf 92919873962120) (lf 107214866743354) (lf 92919873962120) (lf 92919873962120)) (node (lf 40136939708425) (lf 954855486422417448) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 882803943187972116) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801155093) (lf 3227973) (lf 1062930883168501780) (lf 46732801155093)) (node (lf 417827) (lf 7084324427007554584600) (lf 417827) (lf 417827)) (node (lf 16040845519) (lf 9298185928430976794668) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 1112519965682810988) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 837756402579759250) (lf 3375481) (lf 1062952873401057340) (lf 837756402579759250)) (node (lf 1531963) (lf 8412499009715336232988) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9298185939426093072448) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 7305793433487435923464) (lf 991351) (lf 991351))) (node (node (lf 105563720745112) (lf 878307491057238046) (lf 105563720745112) (lf 105563720745112)) (node (lf 4362592287) (lf 9371720695450234617886) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 1112492471180820488) (lf 15772459235) (lf 15772459235)) (node (lf 70927023726687) (lf 8117306059743079727116) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1106053) (lf 70927023808625) (lf 9445615748240659480588) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 1026927928699289640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806492703664705601592) (lf 7084324435803647606824) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134706081079493) (lf 806222408020246540) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 900803497552822404) (lf 3293467) (lf 8191246159524894654478) (lf 900803497552822404)) (node (lf 33538124849165) (lf 1080973874818842696) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 9150620980841263448104) (lf 876635) (lf 876635)) (node (lf 59930565189677) (lf 891816092325429308) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 1153006175592972314) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 6420178592157042720796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995625029) (lf 8486403089496225153070) (lf 51132995625029) (lf 51132995625029)) (node (lf 958547) (lf 8117206978352254140424) (lf 958547) (lf 958547))) (node (node (lf 12684861595) (lf 3178881) (lf 1153029265337155652) (lf 12684861595)) (node (lf 68723570860085) (lf 9298023790048298139676) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 1026937269984690260) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 8781650052977196253192) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409392645) (lf 116061638510497148122693696) (lf 1062926485121990668) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 1135014320024813612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042054213) (lf 7379508369780556333096) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 999897532962947084) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828892453707908) (lf 3211569) (lf 1152999578523205646) (lf 918828892453707908)) (node (lf 7449468943) (lf 126456924258400) (lf 7449468943) (lf 7449468943)) (node (lf 5167947789) (lf 7084387488397454164012) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091597) (lf 107764152860740) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13745439023113) (lf 3514795) (lf 990882084955062308) (lf 13745439023113)) (node (lf 1564839) (lf 7822176177757792567324) (lf 1564839) (lf 1564839)) (node (lf 121510330671253) (lf 9298059835337991585850) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056403) (lf 9445399573259522048008) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730837) (lf 1026927927625547800) (lf 1071978764487688286) (lf 121508719730837)) (node (lf 106115557187765) (lf 1134992876326617116) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298154428528259072156) (lf 1117024657037197408) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889492541) (lf 639588119879991308) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 7231862348606289805445) (lf 3162371) (lf 6936669404126758780942) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 954870335466537012) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768159698950) (lf 8486367057400671240232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273269289) (lf 882803942785318926) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 149534520999944) (lf 3522875) (lf 8707709960891962720276) (lf 149534520999944)) (node (lf 925743) (lf 1117024662070427760) (lf 925743) (lf 925743)) (node (lf 7449731143) (lf 954857685445673004) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 1153057309057876060) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12416393353) (lf 3162479) (lf 8191246184813662093372) (lf 12416393353)) (node (lf 8120639513) (lf 774704904257503260) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 9298185936127558189114) (lf 16711868617) (lf 16711868617)) (node (lf 7852433461) (lf 738665112659066888) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966579343) (lf 1026927927893983260) (lf 14966579343) (lf 14966579343)) (node (lf 139100905971885) (lf 6346436652957855711262) (lf 139100905971885) (lf 139100905971885)) (node (lf 1144036915530088654) (lf 630578718045208584) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304224522429) (lf 6936669403027247153164) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355901063) (lf 3211535) (lf 7231970431693979353102) (lf 13355901063)) (node (lf 12550791341) (lf 1135014320964337722) (lf 12550791341) (lf 12550791341)) (node (lf 110514274869385) (lf 963862685677174824) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 1071955127537877012) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 3162439) (lf 7231862351899992031258) (lf 83418980840614172431630340)) (node (lf 1466515) (lf 810731502253277208) (lf 1466515) (lf 1466515)) (node (lf 16174915785) (lf 9372026947921477763116) (lf 16174915785) (lf 16174915785)) (node (lf 1974385) (lf 6051162634893771505672) (lf 1974385) (lf 1974385))) (node (node (lf 981886983952621714) (lf 3473785) (lf 9445804925813288452156) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 6862999529118679597084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869851) (lf 9298239982621621616704) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 8707745983091911983112) (lf 2040055) (lf 2040055))) (node (node (lf 1335331) (lf 1026927928028200990) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 9150422816960100646942) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 1112497968739041288) (lf 1876069) (lf 1876069)) (node (lf 115457138711701987074490430) (lf 8781388846397831544844) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))))) (node (node (node (node (node (lf 90117) (lf 140203773386943) (lf 8191201122429109239820) (lf 90117)) (node (lf 15235063971) (lf 878296496611885096) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 9298113863140357341214) (lf 12953575599) (lf 12953575599)) (node (lf 57731139018789) (lf 999897532694511624) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2751537157) (lf 3227925) (lf 8707709957593427836942) (lf 2751537157)) (node (lf 128654538801314) (lf 963877535526600768) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490495625) (lf 1035920280117837864) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 98416626303002) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 3342663) (lf 8117414153830718210074) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 9371810764144247308312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16107815112) (lf 810743596881182766) (lf 16107815112) (lf 16107815112)) (node (lf 7584211049) (lf 8190984947447971807240) (lf 7584211049) (lf 7584211049))) (node (node (lf 33537051025421) (lf 3375485) (lf 8191345268403510935620) (lf 33537051025421)) (node (lf 138001394393243) (lf 7822257242551085383708) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853147) (lf 8486457146985404858440) (lf 14832853147) (lf 14832853147)) (node (lf 70926621122665) (lf 891787499989942280) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1335431) (lf 70927023611969) (lf 8781541968785162420236) (lf 1335431)) (node (lf 99517413499043) (lf 1144021519011135528) (lf 99517413499043) (lf 99517413499043)) (node (lf 17248559293) (lf 8855211866882985787432) (lf 17248559293) (lf 17248559293)) (node (lf 1099008066820260004) (lf 806234502648332300) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 106507) (lf 3440927) (lf 8191345238716696985614) (lf 106507)) (node (lf 11611185293) (lf 1080980471888609364) (lf 11611185293) (lf 11611185293)) (node (lf 1925325) (lf 9372026945722454507560) (lf 1925325) (lf 1925325)) (node (lf 110016824881924623630630956) (lf 103366106349628) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10268893331) (lf 3195229) (lf 8707709969688055742500) (lf 10268893331)) (node (lf 516135) (lf 8412426952121298173980) (lf 516135) (lf 516135)) (node (lf 14832804051) (lf 9298185929530488422446) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 9445372551661757775880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 878287699444989976) (lf 9445723866517553774662) (lf 103914386186381)) (node (lf 35738221977629) (lf 954848889352650780) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715726983196) (lf 9298239993616737894484) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599003) (lf 8781713103371979554824) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630814725) (lf 141304358969585) (lf 9445804899425009385484) (lf 4630814725)) (node (lf 1368103) (lf 954870335063883822) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 7084387486198430908456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 1062947927746248716) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81605370723245044522893318) (lf 3473717) (lf 6936669407425293664276) (lf 81605370723245044522893318)) (node (lf 16040452239) (lf 139646433230915) (lf 16040452239) (lf 16040452239)) (node (lf 1810637) (lf 7379562415175108132908) (lf 1810637) (lf 1810637)) (node (lf 8855504637150434525356) (lf 1112519962998456388) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330428896601853558792) (lf 3359079) (lf 1062939679261524004) (lf 10330428896601853558792)) (node (lf 2023575) (lf 8855193845887406506012) (lf 2023575) (lf 2023575)) (node (lf 12618104422856248672278) (lf 9150539925943575281722) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056518695862450) (lf 8117261021547782684680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915351) (lf 1144021517937393688) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021045) (lf 9298185919634883772444) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001999) (lf 1144052852273938528) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304224768237) (lf 6051198665889813790732) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 8707556835206096961550) (lf 4764803079)) (node (lf 57727112224777) (lf 1080971125033140276) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 7822320299542938452008) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500738601) (lf 1112518859862933518) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161191059) (lf 3375425) (lf 8707745989688981749780) (lf 14161191059)) (node (lf 925741) (lf 1144052856904466556) (lf 925741) (lf 925741)) (node (lf 1695943) (lf 9371909854331165917228) (lf 1695943) (lf 1695943)) (node (lf 132507192058031) (lf 1153043562411065438) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590831888008332066826) (lf 3309935) (lf 990895279094595644) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 9297933718055750565916) (lf 12953526441) (lf 12953526441)) (node (lf 16711852185) (lf 9372080998813587701818) (lf 16711852185) (lf 16711852185)) (node (lf 16980549861) (lf 7305757404690416893960) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140077751713934) (lf 1144000075715338268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697948) (lf 9297915704756752678942) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371950412022486253726) (lf 806225706286743560) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131228) (lf 693631315408535564) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 155655) (lf 9445881518900173848766) (lf 9445579719443640451084) (lf 155655)) (node (lf 29140078338083) (lf 878307491728326696) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325087) (lf 9298185920734395400222) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 1062947927477813256) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 40134926082057) (lf 3424537) (lf 8117450176030667472910) (lf 40134926082057)) (node (lf 1417261) (lf 1080971125838446656) (lf 1417261) (lf 1417261)) (node (lf 630851) (lf 1144006672785342504) (lf 630851) (lf 630851)) (node (lf 16040943843) (lf 990890335318802468) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 3260747) (lf 8117450182627737239578) (lf 117110136316053)) (node (lf 101716973625493) (lf 9371981900930087698456) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698586323) (lf 837765194645454894) (lf 14698586323) (lf 14698586323)) (node (lf 8657969261) (lf 9445363544462503018504) (lf 8657969261) (lf 8657969261))) (node (node (lf 51129237020685) (lf 3506557) (lf 9445723865418042146884) (lf 51129237020685)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 1144024264971386952) (lf 14698569883) (lf 14698569883)) (node (lf 13872496543863466164280) (lf 8191345235418162102280) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597603) (lf 70926889525345) (lf 8707854071681992327180) (lf 1597603)) (node (lf 99517145063557) (lf 954870334929666092) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 6862972514117985091624) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 1112492471449255948) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 3020136461) (lf 3195173) (lf 9445723835731228196878) (lf 3020136461)) (node (lf 15906218125) (lf 117660831187030) (lf 15906218125) (lf 15906218125)) (node (lf 1794243) (lf 7379481350381815316524) (lf 1794243) (lf 1794243)) (node (lf 110016824881924623227781164) (lf 1153024867290767420) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10671546515) (lf 3342685) (lf 8191237164420267802660) (lf 10671546515)) (node (lf 1564857) (lf 9371657643955939688476) (lf 1564857) (lf 1564857)) (node (lf 14832804037) (lf 864790090944610356) (lf 14832804037) (lf 14832804037)) (node (lf 2007251) (lf 7231790284410349322248) (lf 2007251) (lf 2007251))) (node (node (lf 12684861589) (lf 878297595049787416) (lf 9445732885811436437596) (lf 12684861589)) (node (lf 68723839311901) (lf 9298113862040845713436) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 9298185951520720978006) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816699) (lf 5682236762817187397644) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221568645) (lf 141304224751809) (lf 7305577264003856629774) (lf 13221568645)) (node (lf 11745435815) (lf 1035935128356700206) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 8855274917277769089064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 1112519959240359948) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113261375774854) (lf 3408183) (lf 7231862348601457147924) (lf 113261375774854)) (node (lf 3154485289) (lf 1117018065000661092) (lf 3154485289) (lf 3154485289)) (node (lf 15906480325) (lf 8855301941074556616748) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 1112510067527876678) (lf 1957999) (lf 1957999))) (node (node (lf 10268893321) (lf 3309929) (lf 7305793462074738245692) (lf 10268893321)) (node (lf 3825639465) (lf 6420241642551826022428) (lf 3825639465) (lf 3825639465)) (node (lf 14967038151) (lf 9298122885732774887482) (lf 14967038151) (lf 14967038151)) (node (lf 8121131093) (lf 8781343808202534502408) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579287) (lf 878297595318222876) (lf 10671579287) (lf 10671579287)) (node (lf 106115557138605) (lf 9298194926834138529820) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701855) (lf 9298276031209849946212) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 8117234002149041668108) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9597689991) (lf 3178765) (lf 7305649321597894688782) (lf 9597689991)) (node (lf 101716168319113) (lf 878307492936286266) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489704943750) (lf 8855337967672552390696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129453998121) (lf 806234503185203220) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3547567) (lf 9445723839029763080212) (lf 1220629)) (node (lf 11216124835161132335144) (lf 756688306724732952) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14966972615) (lf 1144008871808598060) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485231) (lf 130853897093224) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102815008792731) (lf 3506547) (lf 8707863105269526151228) (lf 102815008792731)) (node (lf 16711622825) (lf 7822203199355556839452) (lf 16711622825) (lf 16711622825)) (node (lf 136353804877976) (lf 1116998268757999680) (lf 136353804877976) (lf 136353804877976)) (node (lf 16443547829) (lf 8707709954294892953608) (lf 16443547829) (lf 16443547829))) (node (node (lf 12953297049) (lf 878297595452440606) (lf 12953297049) (lf 12953297049)) (node (lf 1564735) (lf 774706003769131038) (lf 1564735) (lf 1564735)) (node (lf 193522637217884) (lf 806234502379896840) (lf 193522637217884) (lf 193522637217884)) (node (lf 9335178535360133824700) (lf 6936714439023520940044) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548883) (lf 70927023841393) (lf 882782499758440460) (lf 548883)) (node (lf 55528894308389) (lf 963877533915988008) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 9372062969021915398174) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681093) (lf 1153019920025387016) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 92919001325701) (lf 3195163) (lf 8781532962685419290638) (lf 92919001325701)) (node (lf 4094009357) (lf 109964249792584) (lf 4094009357) (lf 4094009357)) (node (lf 745551) (lf 9298185926231953539112) (lf 745551) (lf 745551)) (node (lf 2056427) (lf 1112518861339328548) (lf 2056427) (lf 2056427))) (node (node (lf 7822122132367603810436) (lf 3490133) (lf 8191345245313766752282) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 9372080980121890029592) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569875) (lf 8412580084404233699374) (lf 14698569875) (lf 14698569875)) (node (lf 17248952557) (lf 6936615357632695353352) (lf 17248952557) (lf 17248952557))) (node (node (lf 10478164998020038557708) (lf 3441023) (lf 9445732872617296904260) (lf 10478164998020038557708)) (node (lf 68723839311931) (lf 864776896805077020) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 8855473093253559795784) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018041) (lf 9445723832432693313544) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1409359877) (lf 70926621089857) (lf 8707863078881247084556) (lf 1409359877)) (node (lf 125906229502117) (lf 1035935128222482476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 8855220874082240544808) (lf 1728707) (lf 1728707)) (node (lf 57731273252903) (lf 1112497969007476748) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112160656171140) (lf 3457321) (lf 9445732842930482954254) (lf 112160656171140)) (node (lf 130304812884109) (lf 1135024766928781398) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 6862999537914772619308) (lf 1679437) (lf 1679437)) (node (lf 139104127639781) (lf 990899682174271556) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429642887) (lf 3375457) (lf 9445615761434799013924) (lf 14429642887)) (node (lf 1564851) (lf 6862945485923151052828) (lf 1564851) (lf 1564851)) (node (lf 14295802005) (lf 1080962874132398132) (lf 14295802005) (lf 14295802005)) (node (lf 2023635) (lf 666607518621007880) (lf 2023635) (lf 2023635))) (node (node (lf 14832607389) (lf 954870333587488792) (lf 8781713149551467921500) (lf 14832607389)) (node (lf 68723570745373) (lf 1026906483659112476) (lf 68723570745373) (lf 68723570745373)) (node (lf 995415378645057692) (lf 1135032458745249888) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 2072701) (lf 7305550241306580729868) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 1157564759124345024) (lf 8707529813608332689422) (lf 11074183301)) (node (lf 15503515811) (lf 1144021519413788718) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848834) (lf 7822284270745919422504) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129454243881) (lf 806234502782550030) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 122893) (lf 3391803) (lf 7231970434992514236436) (lf 122893)) (node (lf 385065) (lf 1117019164512288870) (lf 385065) (lf 385065)) (node (lf 15906480269) (lf 7896107278036934131756) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 1112518863621029958) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253525) (lf 3260781) (lf 8707746011679214305340) (lf 1253525)) (node (lf 8120705081) (lf 7379472334386467536924) (lf 8120705081) (lf 8120705081)) (node (lf 14430150857) (lf 1116994970223116346) (lf 14430150857) (lf 14430150857)) (node (lf 8389566517) (lf 7305649318299359805448) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546511) (lf 954870333855924252) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472877) (lf 9298275991627431346204) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424664121374) (lf 9298276037806919712880) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719037) (lf 8781316788803793485836) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134610055) (lf 3293453) (lf 8707601871202370748430) (lf 10134610055)) (node (lf 101166412513416) (lf 1026927929907249210) (lf 101166412513416) (lf 101166412513416)) (node (lf 57729259986953) (lf 8412670153098246389800) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 1112511163684077588) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 46732801187861) (lf 3260741) (lf 1153002877058088980) (lf 46732801187861)) (node (lf 1482931) (lf 774702705234247704) (lf 1482931) (lf 1482931)) (node (lf 14966972559) (lf 9371972904725949218860) (lf 14966972559) (lf 14966972559)) (node (lf 8855513644349823500462) (lf 5239505895649074839560) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981871590655615122) (lf 3408249) (lf 1153024867290644540) (lf 981871590655615122)) (node (lf 34638710399003) (lf 9150368772665060474908) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376104027) (lf 8855473088855513284672) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 8117450172732132589576) (lf 1040503) (lf 1040503))) (node (node (lf 12886196380) (lf 954870333990141982) (lf 12886196380) (lf 12886196380)) (node (lf 8523358271) (lf 9297942726354516951070) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 882803942382665736) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634747998) (lf 8191093036038052151308) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204357) (lf 70927023808609) (lf 8117459182130410602508) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1035935127954047016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575613) (lf 7379472340983537303592) (lf 12953575613) (lf 12953575613)) (node (lf 134706081079461) (lf 639588120886624268) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812293645844612) (lf 3326235) (lf 891790798524825614) (lf 900812293645844612)) (node (lf 59927477723173) (lf 1135017070347386952) (lf 59927477723173) (lf 59927477723173)) (node (lf 99740291233317385855844362) (lf 9298194933431208296488) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 68726792478765) (lf 990895284127760444) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822230220957885309060) (lf 3424599) (lf 8781713113267584204826) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 6862900449926877265948) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327672045637) (lf 9150485876150976970798) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007699) (lf 8190993954647226564616) (lf 1007699) (lf 1007699))) (node (node (lf 14832345243) (lf 3211649) (lf 8781713136357328388164) (lf 14832345243)) (node (lf 33539064438813) (lf 9371810766343270563868) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057693) (lf 1117009263874277460) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 9445732839631948070920) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 116061638501487749844697152) (lf 1071933684510949388) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1144021519279570988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 810740298346299432) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1112511163147206668) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3309873) (lf 8781713106670514438158) (lf 1171471)) (node (lf 11745419407) (lf 131954482479200) (lf 11745419407) (lf 11745419407)) (node (lf 7315628109) (lf 7379535393577343860780) (lf 7315628109) (lf 7315628109)) (node (lf 139104396091565) (lf 135802840219716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 31337759285257) (lf 3375461) (lf 8707854084876131860516) (lf 31337759285257)) (node (lf 1564823) (lf 7895963154052764991516) (lf 1564823) (lf 1564823)) (node (lf 9003002017000365523092) (lf 954865382027067450) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056371) (lf 6051225685288554807304) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730829) (lf 1035935126880305176) (lf 1153043558988316766) (lf 121508719730829)) (node (lf 106115557187757) (lf 1144000075715575836) (lf 106115557187757) (lf 106115557187757)) (node (lf 1135028616360984732) (lf 1135039055815114848) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 70926889361469) (lf 8707502790911056789516) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1105927) (lf 3318163) (lf 7231817309306648477710) (lf 1105927)) (node (lf 8486285992611741450374) (lf 963877534721294388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 8855301938875533361192) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 1112496869630050318) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1204243) (lf 3244349) (lf 9445579723841686962196) (lf 1204243)) (node (lf 4362444841) (lf 1135039060579942512) (lf 4362444841) (lf 4362444841)) (node (lf 5302181903) (lf 9298113870836938735660) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332299202606) (lf 122057804021854) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1253513) (lf 3211631) (lf 8707755018878469062716) (lf 1253513)) (node (lf 12953526453) (lf 8412490002516081475612) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 9298194943326812946490) (lf 14430052505) (lf 14430052505)) (node (lf 16980582645) (lf 8707601867903835865096) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966841503) (lf 1035935127148740636) (lf 14966841503) (lf 14966841503)) (node (lf 139100905971869) (lf 6862945487022662680606) (lf 139100905971869) (lf 139100905971869)) (node (lf 1004422578034032798) (lf 806221308240166920) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 139104664527069) (lf 7231817308207136849932) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13356032135) (lf 3244303) (lf 7305757407988951777294) (lf 13356032135)) (node (lf 15772016813) (lf 1144021520219095098) (lf 15772016813) (lf 15772016813)) (node (lf 1646791) (lf 8855401018067335692328) (lf 1646791) (lf 1646791)) (node (lf 7315742819) (lf 846775146571595802) (lf 7315742819) (lf 7315742819))) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 738675008263716890) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 9150395792063801491480) (lf 1482805) (lf 1482805)) (node (lf 131955221430472) (lf 9298276000423524368428) (lf 131955221430472) (lf 131955221430472)) (node (lf 62129856946281) (lf 6936606350433440595976) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 3506553) (lf 8117459212916736180292) (lf 1286173)) (node (lf 11585104751532957909018) (lf 7084360458003596869660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6376087579) (lf 9372026958916594040896) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 8781532959386884407304) (lf 2089207) (lf 2089207))) (node (node (lf 2617548835) (lf 1035935127282958366) (lf 2617548835) (lf 2617548835)) (node (lf 4228243487) (lf 9297996769550045495326) (lf 4228243487) (lf 4228243487)) (node (lf 57731139264581) (lf 990866690986631176) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358985951) (lf 9445471633052583362572) (lf 141304358985951) (lf 141304358985951)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099734106334) (lf 846753702739410956) (lf 155653)) (node (lf 1368227) (lf 878297596123529256) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 9298122870339612098590) (lf 12953575583) (lf 12953575583)) (node (lf 64328745918533) (lf 1112511162878771208) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 2751668233) (lf 3277077) (lf 8781496933888400261134) (lf 2751668233)) (node (lf 128655344124076) (lf 107215269396544) (lf 128655344124076) (lf 128655344124076)) (node (lf 13490495625) (lf 1080956277062631464) (lf 13490495625) (lf 13490495625)) (node (lf 15906726115) (lf 846775147242684452) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516339658901) (lf 3162443) (lf 8191201130125690634266) (lf 99516339658901)) (node (lf 93091568007182266614972436) (lf 1116976278525444120) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16107798728) (lf 8412526041208705155118) (lf 16107798728) (lf 16107798728)) (node (lf 8657969263) (lf 630578721601978376) (lf 8657969263) (lf 8657969263))) (node (node (lf 51129237069837) (lf 3391869) (lf 990899677141106756) (lf 51129237069837)) (node (lf 12819325083) (lf 837755299040804892) (lf 12819325083) (lf 12819325083)) (node (lf 14967070931) (lf 9298122893429356281928) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515496) (lf 8707754990291166740488) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1597575) (lf 70926889590897) (lf 9445624755439914237964) (lf 1597575)) (node (lf 125906229436579) (lf 878297596391964716) (lf 125906229436579) (lf 125906229436579)) (node (lf 17248559289) (lf 9297933724652820332584) (lf 17248559289) (lf 17248559289)) (node (lf 1062975421309026468) (lf 846753699786547212) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 122891) (lf 3490079) (lf 990869990327156750) (lf 122891)) (node (lf 15906218149) (lf 1117009268907638868) (lf 15906218149) (lf 15906218149)) (node (lf 1695939) (lf 9298275998224501112872) (lf 1695939) (lf 1695939)) (node (lf 110016382146554406048989228) (lf 1071960077420576828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671562903) (lf 3244381) (lf 9445579732637779984420) (lf 10671562903)) (node (lf 319511) (lf 8855148809891132719132) (lf 319511) (lf 319511)) (node (lf 14295916741) (lf 9150620984139798331438) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 5682263782215928414216) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230797) (lf 878288798956634136) (lf 9445732873716808532038) (lf 121506572230797)) (node (lf 68723839311925) (lf 8412670146501176623132) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715726917660) (lf 9298276022413756923988) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980598971) (lf 9445795890026731372552) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9463472261) (lf 141304358969537) (lf 6051198666989325418510) (lf 9463472261)) (node (lf 6912548903) (lf 963877534318641198) (lf 6912548903) (lf 6912548903)) (node (lf 97926681115943859833552900) (lf 7822257249148155150376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870067985174806694) (lf 1062926485860220940) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96217938911367) (lf 3506485) (lf 7231817312605183361044) (lf 96217938911367)) (node (lf 131403384938639) (lf 139651063988320) (lf 131403384938639) (lf 131403384938639)) (node (lf 1941709) (lf 864785692898099244) (lf 1941709) (lf 1941709)) (node (lf 9298240007368015970476) (lf 1153029268759904324) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1261038683667218440) (lf 3457383) (lf 1071946878650482724) (lf 1261038683667218440)) (node (lf 9076653869361316282518) (lf 9150341751067296202780) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12618104422856248573974) (lf 9298113878533520130106) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 8191047997842755108872) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 878288799225069596) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 9371972895929856196636) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 8855473108646722584676) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768221) (lf 6936642381429482881036) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 9445426598155821203470) (lf 4764852231)) (node (lf 7046766601) (lf 1116999922052169780) (lf 7046766601) (lf 7046766601)) (node (lf 8486466157489772093634) (lf 900812290893873192) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731139051561) (lf 1071955127135223822) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403111059) (lf 3408193) (lf 9445615752638705991700) (lf 10403111059)) (node (lf 532521) (lf 6346382606463792283672) (lf 532521) (lf 532521)) (node (lf 1827023) (lf 1080958476085887020) (lf 1827023) (lf 1827023)) (node (lf 140203907735759) (lf 1153057309192093790) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590957989897477251082) (lf 3482023) (lf 8707854098070271393852) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 9371720694350722990108) (lf 12953526425) (lf 12953526425)) (node (lf 16711753881) (lf 9298059838636526469184) (lf 16711753881) (lf 16711753881)) (node (lf 16980549845) (lf 8117414143935113560072) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671595673) (lf 1144021518205829148) (lf 10671595673) (lf 10671595673)) (node (lf 9298023808194401632412) (lf 9371702681051725103134) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329693) (lf 1112470480947937288) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131196) (lf 8707556834106585333772) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 286727) (lf 9408965512754617893054) (lf 7305793435686459179020) (lf 286727)) (node (lf 55528894275619) (lf 900812289282998283) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 9298194927933650157598) (lf 17114325179) (lf 17114325179)) (node (lf 107598382910851810972958756) (lf 1112518859460280328) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 79791760605869319544422404) (lf 3490073) (lf 8191237152325639897102) (lf 79791760605869319544422404)) (node (lf 4094009381) (lf 1116999922857476160) (lf 4094009381) (lf 4094009381)) (node (lf 745549) (lf 8486529186987256873000) (lf 745549) (lf 745549)) (node (lf 16846282987) (lf 98417297391652) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525670533) (lf 3293515) (lf 882790196339834906) (lf 117108525670533)) (node (lf 103915996881045) (lf 9150666008041444212760) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 8412553062806469427246) (lf 14295916691) (lf 14295916691)) (node (lf 8657969257) (lf 5460875831733246869512) (lf 8657969257) (lf 8657969257))) (node (node (lf 51131384569877) (lf 3539325) (lf 999906876395864132) (lf 51131384569877)) (node (lf 35738222026805) (lf 9150422815860589019164) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 8486529204579442917448) (lf 16846119067) (lf 16846119067)) (node (lf 13872528070710259417144) (lf 990866691792273416) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 873787397950718084) (lf 70926889525313) (lf 8781641047976964751372) (lf 873787397950718084)) (node (lf 125906229469349) (lf 963877534184423468) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 783718700582027304) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 882803942651101196) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3227941) (lf 999877189581914126) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 1026938375871692886) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925315) (lf 783720899605282860) (lf 1925315) (lf 1925315)) (node (lf 132507057873125) (lf 1153057306910392380) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429642899) (lf 3162463) (lf 882795693897973796) (lf 14429642899)) (node (lf 1515687) (lf 6346436651858344083484) (lf 1515687) (lf 1515687)) (node (lf 16443482325) (lf 8412580087702768582708) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 7305577260705321746440) (lf 2007219) (lf 2007219))) (node (node (lf 14832345237) (lf 878300893584719896) (lf 1062970465587101788) (lf 14832345237)) (node (lf 33538661785629) (lf 9371900838335818137628) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053766813) (lf 9298276023513268551766) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 6051171644292049518604) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000375941) (lf 141304224686273) (lf 8117234003248553295886) (lf 10000375941)) (node (lf 11342766215) (lf 1116999921649516590) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 9150422822457658785832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 1153019920293822476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 113261375897743) (lf 3424567) (lf 8117306064141126238228) (lf 113261375897743)) (node (lf 4362461229) (lf 1135032463510175844) (lf 4362461229) (lf 4362461229)) (node (lf 13758931085) (lf 9150449846254446313516) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574823) (lf 1112511167039520838) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1253527) (lf 3178861) (lf 8117450201319434911804) (lf 1253527)) (node (lf 3825639449) (lf 6641602571436743295004) (lf 3825639449) (lf 3825639449)) (node (lf 14967038103) (lf 1026922976333529146) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 9445426594857286320136) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671579279) (lf 878300893853155356) (lf 10671579279) (lf 10671579279)) (node (lf 106115557138589) (lf 9150666010240467468316) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364418591) (lf 9150666050922397696102) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 8191020978444014092300) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 8117306060842591354894) (lf 10134560903)) (node (lf 828755251310133384) (lf 954870335869190202) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 9150485872852442087464) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 846775146168942612) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004497941) (lf 3178821) (lf 999880488116797460) (lf 29139004497941)) (node (lf 434227) (lf 8412471985918548705304) (lf 434227) (lf 434227)) (node (lf 16040714439) (lf 8486529189186280128556) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 140749501890664) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120409073901723) (lf 3539315) (lf 8781650081564498575420) (lf 120409073901723)) (node (lf 16711622809) (lf 7895990175650529263644) (lf 16711622809) (lf 16711622809)) (node (lf 136353804779672) (lf 1135012667535917120) (lf 136353804779672) (lf 136353804779672)) (node (lf 16443416757) (lf 8781496930589865377800) (lf 16443416757) (lf 16443416757))) (node (node (lf 105563720745112) (lf 878300893987373086) (lf 105563720745112) (lf 105563720745112)) (node (lf 4362592315) (lf 9150359766565317345310) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 1112479277041090568) (lf 6913040483) (lf 6913040483)) (node (lf 9445872510601273245884) (lf 7231862344203410636812) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 548899) (lf 70927023841377) (lf 8707745985290935238668) (lf 548899)) (node (lf 55528894341157) (lf 107213658783784) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 6641602578033813061672) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 1153057303420731400) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 110512261243017) (lf 3244315) (lf 9445615749340171108366) (lf 110512261243017)) (node (lf 7315365933) (lf 1026930679290298440) (lf 7315365933) (lf 7315365933)) (node (lf 876623) (lf 9371972902526925963304) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 1071955128611618852) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 3539285) (lf 9445723842328297963546) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 6198817663272125448220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8043744303020015894674) (lf 8486367060699206123566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541484) (lf 7231763262812585050120) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537361557) (lf 3506559) (lf 1062957271447568452) (lf 10537361557)) (node (lf 33539064504365) (lf 8855301932278463594524) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605853) (lf 9150620998433449492552) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284664) (lf 999873891047030792) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2483101701) (lf 70926620958785) (lf 8781650055176219508748) (lf 2483101701)) (node (lf 125906229436549) (lf 1080971124496269356) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 6862999535715749363752) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798886) (lf 990890333708189708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112161729912964) (lf 3522857) (lf 1062927584633618446) (lf 112161729912964)) (node (lf 1062952877763625100) (lf 1144031966183538774) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241755205) (lf 7084360466799689891884) (lf 6241755205) (lf 6241755205)) (node (lf 139104396091621) (lf 1112510067393658948) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 891802893152731172) (lf 7895918115861830975622)) (node (lf 1466535) (lf 7084306414808068325404) (lf 1466535) (lf 1466535)) (node (lf 16443416725) (lf 9298185932829023305780) (lf 16443416725) (lf 16443416725)) (node (lf 2023603) (lf 8707529810309797806088) (lf 2023603) (lf 2023603))) (node (node (lf 103914386137229) (lf 963877532842246168) (lf 9445804943405474496604) (lf 103914386137229)) (node (lf 95507501207548606221221916) (lf 1080949679992864796) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1135028616763703452) (lf 1080990361923141728) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889607261) (lf 8117206980551277395980) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 13221666949) (lf 1157564758855909568) (lf 8781316789903305113614) (lf 13221666949)) (node (lf 11745419399) (lf 878304193998700596) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 864783493874843688) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 846775145766289422) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 122889) (lf 3440955) (lf 8117414150532183326740) (lf 122889)) (node (lf 7583686697) (lf 1135033563021803622) (lf 7583686697) (lf 7583686697)) (node (lf 1695823) (lf 900814489917128748) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834702) (lf 1071965574978715718) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268876937) (lf 3309933) (lf 8781532987974186729532) (lf 10268876937)) (node (lf 3825541145) (lf 7822194192156302082076) (lf 3825541145) (lf 3825541145)) (node (lf 16711868629) (lf 1135009369001033786) (lf 16711868629) (lf 16711868629)) (node (lf 7852564565) (lf 8117306057544056471560) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966579351) (lf 963877533110681628) (lf 14966579351) (lf 14966579351)) (node (lf 139101174472861) (lf 9372062967922403770396) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612319) (lf 9372063014101892137072) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653533) (lf 9445399575458545303564) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 8781388847497343172622) (lf 11208351879)) (node (lf 101166412497032) (lf 1035935129162006586) (lf 101166412497032) (lf 101166412497032)) (node (lf 57729259970569) (lf 9298113868637915480104) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 98416223649812) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 83417800140907063963435012) (lf 3293509) (lf 8781713109969049321492) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 9297933715856727310360) (lf 1532083) (lf 1532083)) (node (lf 16040714383) (lf 9150666019036560490540) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762365821102) (lf 5460866824533992112136) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983952629915) (lf 3424633) (lf 8781713131959281877052) (lf 981886983952629915)) (node (lf 11584834534455804051482) (lf 9297942725255005323292) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869907) (lf 9371981922920320254016) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 8191237149027105013768) (lf 974951) (lf 974951))) (node (node (lf 12886196376) (lf 963877533244899358) (lf 12886196376) (lf 12886196376)) (node (lf 4228341807) (lf 7822257243650597011486) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 1112496869227397128) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711704186634747966) (lf 738667311682322444) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1335429) (lf 70927023808577) (lf 8191246158425383026700) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 1080971124227833896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744829) (lf 7895981175048344272936) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497435301) (lf 1112467182681440268) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7379454317793297612932) (lf 3490077) (lf 8707754993589701623822) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 116561319559252) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695949) (lf 9371981909726180720680) (lf 1695949) (lf 1695949)) (node (lf 62129722662957) (lf 1112510066856788028) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2080579607) (lf 3490135) (lf 9445795899922336022554) (lf 2080579607)) (node (lf 9002857884217955877012) (lf 7822131141761518780444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 1135002771931267118) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007667) (lf 639585920856735752) (lf 1007667) (lf 1007667))) (node (node (lf 86322065875085) (lf 3309953) (lf 9445795923012080205892) (lf 86322065875085)) (node (lf 68723570860077) (lf 8412616103305648078876) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 1135023662652194900) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 1062924286098735112) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 141304359002361) (lf 1152998479011577868) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 878300895061114926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 8412526037910170271784) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1108016365720846534) (lf 98415686778892) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2080497671) (lf 3375413) (lf 9445795893325266255886) (lf 2080497671)) (node (lf 16040452263) (lf 136352529055840) (lf 16040452263) (lf 16040452263)) (node (lf 6241755149) (lf 837764095133827116) (lf 6241755149) (lf 6241755149)) (node (lf 139104127590605) (lf 1062957276212330564) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330428896601853558792) (lf 3391845) (lf 999889284209819684) (lf 10330428896601853558792)) (node (lf 2023615) (lf 756690505747988508) (lf 2023615) (lf 2023615)) (node (lf 1761367) (lf 8412670162993851039802) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 6936669400828223897608) (lf 1859795) (lf 1859795))) (node (node (lf 8117414155484147122316) (lf 1080971123154092056) (lf 9445795937305731367006) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 8486529180390187106332) (lf 106115557187741) (lf 106115557187741)) (node (lf 1826911) (lf 1144046255204073568) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 8781289767206029213708) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 7305604285601620901902) (lf 1006706695)) (node (lf 1384489) (lf 107214464090164) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9150449844055423057960) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 891811142040076302) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812111379) (lf 3277117) (lf 8117450179329202356244) (lf 1812111379)) (node (lf 368681) (lf 1144046259834699888) (lf 368681) (lf 368681)) (node (lf 7449862223) (lf 963864884700430380) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 135804585050206) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1515673) (lf 3244399) (lf 8781541995173441486908) (lf 1515673)) (node (lf 12416622761) (lf 8486276978811053899804) (lf 12416622761) (lf 12416622761)) (node (lf 16711868569) (lf 9150666026733141884986) (lf 16711868569) (lf 16711868569)) (node (lf 16712114405) (lf 8781388844198808289288) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076303) (lf 1080971123422527516) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 7822176178857304195102) (lf 139100905906333) (lf 139100905906333)) (node (lf 1144036915530088606) (lf 1112466082901360648) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139104664527037) (lf 7305604284502109274124) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7305658333200028598407) (lf 3457297) (lf 8117414147233648443406) (lf 7305658333200028598407)) (node (lf 15772115117) (lf 900825483422728203) (lf 15772115117) (lf 15772115117)) (node (lf 13490512009) (lf 9150548923247225389096) (lf 13490512009) (lf 13490512009)) (node (lf 8255283307) (lf 1112492472388780058) (lf 8255283307) (lf 8255283307))) (node (node (lf 99516071190675) (lf 3227975) (lf 8707601877799440515098) (lf 99516071190675)) (node (lf 31339638464533) (lf 7379562404179991855128) (lf 31339638464533) (lf 31339638464533)) (node (lf 13826097352) (lf 9372062976718496792620) (lf 13826097352) (lf 13826097352)) (node (lf 70926084202605) (lf 7231754255613330292744) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 15944730714125) (lf 3539321) (lf 891820485338775620) (lf 15944730714125)) (node (lf 12819341499) (lf 7379508363183486566428) (lf 12819341499) (lf 12819341499)) (node (lf 14967087323) (lf 9298276011418640646208) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 9445615746041636225032) (lf 2023655) (lf 2023655))) (node (node (lf 10699552943005363372067) (lf 1116999920575774750) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341871) (lf 9298059819944828796958) (lf 8523341871) (lf 8523341871)) (node (lf 59930162520133) (lf 990890333439754248) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358887647) (lf 7231970430594467725324) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 286725) (lf 9445881521099734106302) (lf 8707709956493916209164) (lf 286725)) (node (lf 1859747) (lf 878300894658461736) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 1026907583170740254) (lf 17114341567) (lf 17114341567)) (node (lf 59930162274341) (lf 98415418343432) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 4899151881) (lf 3375385) (lf 9445579720543152078862) (lf 4899151881)) (node (lf 128655344107682) (lf 1026927930309902400) (lf 128655344107682) (lf 128655344107682)) (node (lf 1646729) (lf 1116985074618466344) (lf 1646729) (lf 1646729)) (node (lf 16846266603) (lf 882803944261713956) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108525703317) (lf 3195211) (lf 8707709964190497603610) (lf 117108525703317)) (node (lf 103916265447589) (lf 1134990677303361560) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 8486313017503677579310) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186217) (lf 8707493781512778776584) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 51131384569883) (lf 3416479) (lf 8707854102468317904964) (lf 51131384569883)) (node (lf 16845856923) (lf 8412553052910864777244) (lf 16845856923) (lf 16845856923)) (node (lf 16846151899) (lf 1035937872303882312) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 8781541966586139164680) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1335443) (lf 70926889590881) (lf 8191345237617185357836) (lf 1335443)) (node (lf 99517413531813) (lf 878300894926897196) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 9371720700947792756776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099004218327990436) (lf 846775145632071692) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 221195) (lf 3522851) (lf 8707854072781503954958) (lf 221195)) (node (lf 12684992653) (lf 1135023667417153620) (lf 12684992653) (lf 12684992653)) (node (lf 1794255) (lf 9372062974519473537064) (lf 1794255) (lf 1794255)) (node (lf 110016824881924623630434348) (lf 1153024867290284083) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893319) (lf 3277149) (lf 7305793448880598712356) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 9150296715071022415900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916693) (lf 9298194936729743179822) (lf 14295916693) (lf 14295916693)) (node (lf 2056437) (lf 6051198663690790535176) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730843) (lf 878294296514854936) (lf 1062958370959196230) (lf 121508719730843)) (node (lf 35738221912093) (lf 8855392004271011168284) (lf 35738221912093) (lf 35738221912093)) (node (lf 105181121517887267174711324) (lf 9372081013107238862932) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114816747) (lf 9445804897225986129928) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000343173) (lf 141304358904001) (lf 6936642382528994508814) (lf 10000343173)) (node (lf 6912598055) (lf 107214061436974) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172896167502018) (lf 837761896110571560) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243941) (lf 1112518859728715788) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95668115988614) (lf 3522869) (lf 8117261028144852451348) (lf 95668115988614)) (node (lf 131404458745999) (lf 1035953271707844708) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679501) (lf 8412580083304722071596) (lf 1679501) (lf 1679501)) (node (lf 9298226494919463764140) (lf 1153057307447263300) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261038683667202056) (lf 3178857) (lf 1153011673151111204) (lf 1261038683667202056)) (node (lf 1515577) (lf 9297915703657241051164) (lf 1515577) (lf 1515577)) (node (lf 14967038163) (lf 9371900854828492554298) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 693629116385280008) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551816850382935736334) (lf 878294296783290396) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139100906021037) (lf 8855473069064303984668) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001951) (lf 9150621013826612281444) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768189) (lf 7231790286609372577804) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4764917767) (lf 3293449) (lf 6936714440123032567822) (lf 4764917767)) (node (lf 89464347826474012186542088) (lf 1135014320561684532) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7896134315035445444742) (lf 8412616109902717845544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 1153019920428040206) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161240211) (lf 3440961) (lf 8707754996888236507156) (lf 14161240211)) (node (lf 925737) (lf 6346436649659320827928) (lf 925737) (lf 925737)) (node (lf 1958095) (lf 1116987273641721900) (lf 1958095) (lf 1958095)) (node (lf 140203907735727) (lf 129754385449064) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957988797898440714) (lf 3359091) (lf 9445723861019995635772) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 6862972507520915324956) (lf 16711688377) (lf 16711688377)) (node (lf 136353804878024) (lf 8486457142587358347328) (lf 136353804878024) (lf 136353804878024)) (node (lf 16980549813) (lf 8191201120230085984264) (lf 16980549813) (lf 16980549813))) (node (node (lf 12953313437) (lf 878294296917508126) (lf 12953313437) (lf 12953313437)) (node (lf 9298010295745849426076) (lf 7379472335485979164702) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1585337444088922204) (lf 806229004821676040) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445872513900345000124) (lf 8781343810401557757964) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 286731) (lf 2105473) (lf 8117450174931155845132) (lf 286731)) (node (lf 29140078370853) (lf 900827139132686376) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 9150666011339979096094) (lf 12819226783) (lf 12819226783)) (node (lf 107598678058756990325784612) (lf 1071955126732570632) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 92919001325703) (lf 3522841) (lf 882783599270068238) (lf 92919001325703)) (node (lf 3020201997) (lf 1135014321366990912) (lf 3020201997) (lf 3020201997)) (node (lf 876621) (lf 8855464068462118993960) (lf 876621) (lf 876621)) (node (lf 1958123) (lf 135800692736036) (lf 1958123) (lf 1958123))) (node (node (lf 117110136348821) (lf 3342667) (lf 8707745992987516633114) (lf 117110136348821)) (node (lf 134702859460773) (lf 9298239960631389061144) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698602707) (lf 8486340039101441851438) (lf 14698602707) (lf 14698602707)) (node (lf 16175194349) (lf 5682236760618164142088) (lf 16175194349) (lf 16175194349))) (node (node (lf 51131384569869) (lf 3359103) (lf 8707863109667572662340) (lf 51131384569869)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 8855464086054305038408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018101) (lf 8707854069482969071624) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1089541) (lf 70926889394241) (lf 9445723834631716569100) (lf 1089541)) (node (lf 125905424130181) (lf 107213927219244) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 8412499016312405999656) (lf 1614019) (lf 1614019)) (node (lf 57731273482311) (lf 1112496869495832588) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 95118293049477) (lf 3309861) (lf 8707863079980758712334) (lf 95118293049477)) (node (lf 130304812884133) (lf 1035945575126450262) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 8486285994806401679404) (lf 1925339) (lf 1925339)) (node (lf 139104396091627) (lf 891820490371940420) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671546503) (lf 3277151) (lf 8707745998485074772004) (lf 10671546503)) (node (lf 1515671) (lf 6420223628153316507676) (lf 1515671) (lf 1515671)) (node (lf 14832803989) (lf 9298023803242437673012) (lf 14832803989) (lf 14832803989)) (node (lf 2056439) (lf 8117233999950018412552) (lf 2056439) (lf 2056439))) (node (node (lf 12684861581) (lf 878304192119652376) (lf 1071977664976060508) (lf 12684861581)) (node (lf 68723570810925) (lf 963856088607408156) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 9372081014206750490710) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 6936615359831718608908) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074117765) (lf 141303956250817) (lf 8191020979543525720078) (lf 11074117765)) (node (lf 15503532199) (lf 1135002771931029550) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 9297996775047603634216) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1153057303689166860) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927837191354310790) (lf 3522871) (lf 738671709728833556) (lf 927837191354310790)) (node (lf 385069) (lf 1144039662764933220) (lf 385069) (lf 385069)) (node (lf 15906611405) (lf 9298023798844391161900) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324327) (lf 108863664488518) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268876937) (lf 3195245) (lf 8191237177614407335996) (lf 10268876937)) (node (lf 8120639541) (lf 6862963500321660567580) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 1035930175722487866) (lf 14430036119) (lf 14430036119)) (node (lf 8389566565) (lf 6936714436824497684488) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819095707) (lf 878307490923020316) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472885) (lf 9298239962830412316700) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664186958) (lf 9372026979807314968678) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719085) (lf 666609717644263436) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 8191093037137563779086) (lf 11208302727)) (node (lf 101166412513444) (lf 963877535123947578) (lf 101166412513444) (lf 101166412513444)) (node (lf 57729259987013) (lf 9298059825442386935848) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 1112492471986126868) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46731190542357) (lf 3195205) (lf 9445732846229017837588) (lf 46731190542357)) (node (lf 483379) (lf 9371702677753190219800) (lf 483379) (lf 483379)) (node (lf 13893165199) (lf 9150611975841031946284) (lf 13893165199) (lf 13893165199)) (node (lf 140203773255855) (lf 1071986465699643500) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120409073868947) (lf 3252619) (lf 9445732868219250393148) (lf 120409073868947)) (node (lf 9150449853405299277976) (lf 783712103512260636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 136353670561944) (lf 1144019866924875840) (lf 136353670561944) (lf 136353670561944)) (node (lf 9298276040562678857908) (lf 9445579717244617195528) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10604478616) (lf 878304192522305566) (lf 10604478616) (lf 10604478616)) (node (lf 4362592303) (lf 9297933719155262193694) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 846775145363636232) (lf 15504023779) (lf 15504023779)) (node (lf 2089087) (lf 7305649320498383061004) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841345) (lf 8781532961585907662860) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1026913080728420363) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8657575997) (lf 6862963506918730334248) (lf 8657575997) (lf 8657575997)) (node (lf 125909316706469) (lf 639588116323221516) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 756688309476966532) (lf 3277083) (lf 8117459183229922230286) (lf 756688309476966532)) (node (lf 7315234829) (lf 1035937872303685643) (lf 7315234829) (lf 7315234829)) (node (lf 876611) (lf 8855473075661373751336) (lf 876611) (lf 876611)) (node (lf 68726792478821) (lf 882808893070671932) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822230218758660702340) (lf 3359063) (lf 1062934181703385114) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 8412616113201252728878) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 7305550239107557474312) (lf 958563) (lf 958563))) (node (node (lf 10537361549) (lf 3539327) (lf 1071964470836527172) (lf 10537361549)) (node (lf 33539064504349) (lf 9150449837458353291292) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 9150666034429723279432) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 8707863076682223829000) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 70926084087873) (lf 9445732841830971326476) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 1116999921515298860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 7084360464600666636328) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 1112510063635562508) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112161730035853) (lf 3178801) (lf 1071934784022577166) (lf 112161730035853)) (node (lf 1433647) (lf 125357412614240) (lf 1433647) (lf 1433647)) (node (lf 7315497029) (lf 8412526040109193527340) (lf 7315497029) (lf 7315497029)) (node (lf 132507057823917) (lf 1112511166905303108) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 3490145) (lf 8707755005684329529380) (lf 1253401)) (node (lf 1466519) (lf 7379454319987958022172) (lf 1466519) (lf 1466519)) (node (lf 134705007206597) (lf 9298023806540972556346) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056419) (lf 8781316786604770230280) (lf 2056419) (lf 2056419))) (node (node (lf 121506572181645) (lf 107212585041944) (lf 1062971565098729566) (lf 121506572181645)) (node (lf 95509714830349899516968988) (lf 1116978477548699676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1135028616763637916) (lf 1144040757645852768) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 70926889492573) (lf 8190993956846249820172) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13221798021) (lf 1157563659344281792) (lf 9445399576558056931342) (lf 13221798021)) (node (lf 15503581351) (lf 878307492533633076) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 8412580081105698816040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 1112492471583473678) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 106505) (lf 3506491) (lf 8191201126827155750932) (lf 106505)) (node (lf 532527) (lf 1144040762276560998) (lf 532527) (lf 532527)) (node (lf 6375989319) (lf 8412616112101741101100) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 1071977669606621276) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416393365) (lf 3342701) (lf 9445615774628938547260) (lf 12416393365)) (node (lf 8120639529) (lf 7895981168451274506268) (lf 8120639529) (lf 8120639529)) (node (lf 14430150809) (lf 1144016568389992506) (lf 14430150809) (lf 14430150809)) (node (lf 7852564533) (lf 8191093033839028895752) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819095695) (lf 107212853477404) (lf 12819095695) (lf 12819095695)) (node (lf 103915996946589) (lf 9372080982320913285148) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699579551) (lf 9372081032898448162936) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653501) (lf 6051225687487578062860) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 9445471634152094990350) (lf 13355835527)) (node (lf 11745468579) (lf 1116999922454822970) (lf 11745468579) (lf 11745468579)) (node (lf 13490512069) (lf 9371900844932887904296) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 1062947928283119636) (lf 1925227) (lf 1925227))) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 9445795896623801139220) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 9371720692151699734552) (lf 1466531) (lf 1466531)) (node (lf 16174932169) (lf 9298239971626505338924) (lf 16174932169) (lf 16174932169)) (node (lf 9372022478413690945710) (lf 5682227753418909384712) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983818403986) (lf 3449251) (lf 9445795918614033694780) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 9371729701549977747484) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8255152219) (lf 9150666030031676768320) (lf 8255152219) (lf 8255152219)) (node (lf 974935) (lf 882780300735184904) (lf 974935) (lf 974935))) (node (node (lf 12886179992) (lf 107212987695134) (lf 12886179992) (lf 12886179992)) (node (lf 4228341791) (lf 837756398552432670) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 891811141637423112) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711704186634616894) (lf 8707601870102859120652) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597573) (lf 70927023743073) (lf 891789699013197836) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 1116999921246863400) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17248559295) (lf 774711501327269928) (lf 17248559295) (lf 17248559295)) (node (lf 134705543946405) (lf 1112470481216372748) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 900812294652502150) (lf 3522845) (lf 8781541969884674048014) (lf 900812294652502150)) (node (lf 59927477723149) (lf 1026937276360065108) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679555) (lf 9150666016837537234984) (lf 1679555) (lf 1679555)) (node (lf 68726792429613) (lf 999902483382517820) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838675991) (lf 3539287) (lf 7231970443788607258660) (lf 5838675991)) (node (lf 516153) (lf 7895918118056491204636) (lf 516153) (lf 516153)) (node (lf 12544308438262509879364) (lf 8486529190285791756334) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 811091) (lf 8707502788712033533960) (lf 811091) (lf 811091))) (node (node (lf 103914386186389) (lf 107213658325003) (lf 9445804930211334963268) (lf 103914386186389)) (node (lf 68723570860061) (lf 8486403079600620503068) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726983244) (lf 8486529211176512684116) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114833147) (lf 1071931485487693832) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483200005) (lf 141304359002353) (lf 8781713105571002810380) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 878304193596047406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 9297969753449839362088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 135799082123276) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3154370575) (lf 3391797) (lf 9445804900524521013262) (lf 3154370575)) (node (lf 12819226767) (lf 138546787385411) (lf 12819226767) (lf 12819226767)) (node (lf 7315496973) (lf 9150422824656682041388) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590573) (lf 1112518863486812228) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261021641035644936) (lf 3457381) (lf 8707863092075386617892) (lf 1261021641035644936)) (node (lf 1368215) (lf 8412471988117571960860) (lf 1368215) (lf 1368215)) (node (lf 52232641470535) (lf 8486457139288823463994) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 7231817306008113594376) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 1116999920173121560) (lf 9445804944504986124382) (lf 1302559)) (node (lf 139101174472891) (lf 8855464061865049227292) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690034775) (lf 1135043453861691488) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852675792889672658419772) (lf 9445372553860781031436) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 8117261024846317568014) (lf 1543577607)) (node (lf 2751766537) (lf 1026927929504596020) (lf 2751766537) (lf 2751766537)) (node (lf 118210990497927) (lf 9298023796645367906344) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454227497) (lf 98415820996622) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10134659219) (lf 3326269) (lf 8191237155624174780436) (lf 10134659219)) (node (lf 7583670313) (lf 1135043458626453624) (lf 7583670313) (lf 7583670313)) (node (lf 6375989263) (lf 9150548925446248644652) (lf 6375989263) (lf 6375989263)) (node (lf 132507192090799) (lf 1112518865231642718) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 3260783) (lf 9445624781828193304636) (lf 1269787)) (node (lf 12416622745) (lf 8855211860285916020764) (lf 12416622745) (lf 12416622745)) (node (lf 16711852233) (lf 9298276008120105762874) (lf 16711852233) (lf 16711852233)) (node (lf 16712114389) (lf 9445471630853560107016) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218043535) (lf 1116999920441557020) (lf 122606218043535) (lf 122606218043535)) (node (lf 7084401006900703232156) (lf 756691605259616286) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1144036915530023070) (lf 806222407751811080) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 139104664395965) (lf 8117261023746805940236) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1122313) (lf 3178773) (lf 8191201123528620867598) (lf 1122313)) (node (lf 15772115119) (lf 900827140743299136) (lf 15772115119) (lf 15772115119)) (node (lf 13490512009) (lf 9298122875837170237480) (lf 13490512009) (lf 13490512009)) (node (lf 7449960547) (lf 1112496870435356698) (lf 7449960547) (lf 7449960547))) (node (node (lf 99516339626131) (lf 3260743) (lf 8781388854094412939290) (lf 99516339626131)) (node (lf 33538661720085) (lf 864774697781821464) (lf 33538661720085) (lf 33538661720085)) (node (lf 131955221430472) (lf 9372080991117006307372) (lf 131955221430472) (lf 131955221430472)) (node (lf 7584211053) (lf 7305541231908302716936) (lf 7584211053) (lf 7584211053))) (node (node (lf 33537051025429) (lf 3187075) (lf 8707755023276515573828) (lf 33537051025429)) (node (lf 12685107355) (lf 8412526031313100505116) (lf 12685107355) (lf 12685107355)) (node (lf 14832853203) (lf 9372062987713613070400) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 8117459179931387346952) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 1135014319085289502) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 954849988864278558) (lf 8523341855) (lf 8523341855)) (node (lf 59930430971973) (lf 990866692798906376) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358887615) (lf 7305757406889440149516) (lf 141304358887615) (lf 141304358887615)))))))
set_option maxRecDepth 524288 in
private def p37681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c9a3536185860332452c93911494d7e294934f0e854c261619308a6bb17e4352535385864752440c4c30afa4d4c2d8486590ca2604440535b898214029acc46d09f9220e4b78882a6af25d449a4891912225fc476491b92ee246a9aac5530bb54d4e2be81d90bb6154c9a05351840208f29a7c4350d2212c29a6c6930d221d0a9a5c57d0b6d4d26346868b0e854d1e1448023019d4d1611e830b06894be60e892f8a687121c2815341898613f299fc02909614cf62c48174a677081c14453398092056413580a0a66f1ff437a53358eb61faa91bc4c9246d4cce02782a301714cc621a8742a65f1a3c995532d8d1e12c2995c2a324854ca61008236a64f131c0595315832e4c540595325989e0e3461f5323890e026a990c5e50b494c7e01192faa63b0b0c98dc06b23a94c661858116a62f4b7c0fa5315894205ca989c4c30a014c46151922891bb258446e530f852a0a4c810487591c221d2986c52b0b654c2e29785b29247260449153098d1e0a2401584b0a60f4bdc982c01901914c0e16193018d1e490a97fc7650fc94bf603580c8a5f71a3c14452f98b1205ca97bc4d1036202ca2f1c77f0ef6178a97ac77f0ef61762979c20505054bc619a873f0c7d499e3bd879324cd252e4a58440a5df216c47a52ed8a5a1e442b5489792c2225a975c20105694ba610082888f8f1f1c3e98742a5cf1e4c2b652e585424b8e100823aa5c3178449452df883e10941a252dd85f20bdc01651dba3b61a9a96dc7930ad522ee49888baa5b3133c34484b0a5af074c0eb8344a5ab09148e14955897e00e405691db0d49178649889548bbb178425385dc8dcb12a425785da8dbb1b9436e84b0a4bf1dec206925e90131dec40452d3878e1e943f252d186d609ca967c2f3020a0d7c18c52cd8e221402965c15303ed4b26197832b03c5243e487849aa50b0c34138498fa50a263a4a7c981129d4b1e9308302a58b17bc91752c38ebe1e521bcc2ef02c20de2960c2ef06f126464c8898e8f2b1de41b58794a57f15ec0e2816291df260447752bd91f2253295dc7e10b6d4ae60b192b7a3c221aa95ac87511c223da959c155013123064bb88c0a56303c418148d193222342957c18521894ab68c2910d030a404a955c24f0c814aa607890e0a54f0f7436152a581da259e4b38302a5471de43ca52598ef24962950c48709f94a7e2438272a53b148c3a1529b82a6044294cc15b01314a5e3bc836b24b14a5639c87e6a527104437952758ec649d2948c363251f101c213528d821616ca48bd285122d4a2e2ad84fc918f06347ef485f90be231a181c2ed06054a263bd879f100924464c38910a50f0bcc1e7835b0ece0c62942c99112e122ce4b288b2a5071aec3f450cd91ce25d64bb8974a183433486081851f854a063b187e6a4ff051442e897a863b0bcc18e527d81e20214793527b8f3e1f9293cc8b312ca25e293bc2f306b60c6293ac6b50fc949ce45f8972a1ab1d8c35a86210e6e1f8a861d0c3030a4352938c7670fcd23a642f88e8a4df17bc310488b92ee222a4a2c965128949b63bc875d24c60cb43ca526b8ef21d841b0879492cf49a40a0486190c2259c3915269917e2222933c32d0656201c39b863ea4cb03c41098f26a4c717bc320526191ca22fe4c388bea4bf1eac40448c990c2232419349439322250a8f3c32723ce221a92ec0f11e55496e12b86e30c8549663ad8794a4af1cec1a2488d8ed60c6a42ec85d1119495617a877b0f561d0a925c7750bda492a18bc2f3062d0c6e179831aa4a7055404e52518f360dde1778376a49f264448b524d8f3e201a925c4510c6d49263449242a48f054c922c1ad03ed490e1008282a48307fc12d488592c222123f6c58302e50c5617983148fd31fb439387e8a47f2cd461b8397188548f639b8622a4771d943f5462b8efa094c2fa863e8c4b1894394862a98bb318462a881b18b948e66b78dbd1066370291bc1ad0a7216ca91ac0e102e548ce0d8923180a202ca917c7690c4148b6662881d19d548ae1b48272a453013c8ec52278352489602680b2a447152c2335221a41617fc4a5c8f50ce2216e42d894aa43f0ac4269804f016948764a888f192de23c290dc36304e6486619c84268a8b1ddc2a241b789a201340db80b2a39701448e54469886211a290bc051099a02d290ac36306d207d2909c36905f2048c8e74275849e190a138c271065a09d2908c4c7241f138c27e520d8e124822905c42b096e17fc01b8440a41312dc2ff86a4a40f1694902c8712407258449352018856181c22051ff885612dc3038043088147f647a88af926222ba8fdc5850e8547e638786830d8547de2c484b0a3eb139c37951f3803a47c615591d8a3df010c1308603043547b62a187231232261c4b448f992fe23e28f5c6ff0d4947a619388bd23cf264446451dd805600748ee51e5898a1c3c8f1c4e709fd21de4bf88768297052c1a251e192fe22428efc893130221e28eec4c10895476e4aa893110e5476626380b4a3af21bc456c96f1159475627480ca8a0b128c25484fc8a07140c24e8504a3a7165c3a887c0926f24e449b51d18a0e150a8e7c77d049e0d128e6c40d0f560e228e5c4cd08951bb63bd86ed2393095c32251c7a38e373432f8c98a38f191c3268c9ea38b093c31f51c38bda18d23c2c7710f092bee1a4835115f5) (ReplayFast.packedGroup 6 0x50e62c08583270150de0ae81f6a85b133c30d8615285950d60e680cea867162c3a15431899e1b049d1c7db0f924e9c9d18742a85f07349f1542da74e16dc2d987c9253950ae0be93f8a84712d4a11542989de032aa13c46f284912162428098a84b180c22054238a3a10faa10c35d0631507e3cf880ca83b10343d5880ca83717bc31f5419819201cc1a25417808a02d2a0ac207050d504e44b849aa82313cc2ef540f8af65036487889b02c5056629285310e85052e0ac814aa8171154a04843ea80b180c2379404a81323e447654078c0611d42205405888218c447688f908ad500e2049380a8031d943f353f5a7ea4ff29f3c04127cd11e623c807101314ffe3fe85d8a7fb03740c08162a7f71ebc1c4412b825604bc01653f981ba058a9fbc1b109a202da34dc4bb0f6e1c2c35546998a3a010425d869b0d32169c49393d2a7eb22449e953f3804202629f8c6010ce147de27891f6a7df4e0499d53ed8ed2188a0e0c1c102c54fae2a58464a7d311c421f53e5809e4f929f3c6a5243a4f4a9f2c2a3016148c62669230a7c7065491a48e591a623929f0c573121d4f7e0ff802ca7bb1edc2d353db890a027a4cbc8d9132d4f660c5803901594f5e24c85a4a7ab0654910461f8c2e187c3a153d38a3a11129e3c053278d4e1e4b186d6802747842bc81630026229a9b4c57926bf03740b353558c62115a9a3c45725d71b5c96ac96312014afe26480550a72113295cc57b12ed05460a481510689488e27a80cc841b083400b522181c2044a8e8c57f0b02185c3a151c38d1e4bec9758284933b13bc03b80c8930f13d49a3498585ea4d7a4c0c4f326a9252e215894a92ff1cbc9c34955814625524bbc039257125be23a922092db139c966496b89e24b324b4c0a7257d25963ba92d492b313ac91149398eea470a31bc7750c6d18d63ba8634887f10ac21f44438856110a222c42b088910f6215843c888310ac220437b85de0dea1bac2ef06e9150e3bb854291d71ddc8e847898ee21e223c6c7710f191e1e3b887868f171dc43c547f78ee61fda3fcc7730ff11fce3b987f28feb1dcc3fa4459885a11620b4c0a702d1059e053816682cb029c0b24453885a114a22bc42d08ad058e053816286030bb4180430585da0c12061c0a5018511562168454815b028c05648e189ea4da20fec8eb03f9236647588d8916b23ac45a489f91d6227a447c8eb111d0c9e4bb832691bf238446f48b191c222c244dc8e1113523364c088cc91572604455491d92722472489c9391225227649c889c927f259449f487d92ca21f249ec98712d124c64c38984925b261c49e48d3930e234a486c931133923f64b788fc914f25fc453401792fe005a485c97f12b124264bf892c8e4725b4391490792d61c8a24dc90b09352416484849a919b241c24d48cb921a126a453c90509350c9e466832690b3232c19341fd914e07f200bc859002d4f4621584750bfe00dc9d9c4b727654bc6025844aa5571df4955524d8ef6493292dc77d24b5498e3be9262a523211c94842758efa09d2905c475241511ae218846a88cb10c423248058ef6201257dc35315f520363bd880c900f1dec403451588661452224c42f0891202e3bd880a81d30be4074431985e60c62320c77d0c8147263be91c88c8b1df4322463d8efa18f28e2c77d238918fe3be863e8c871df432144678862119a2fbc4350bed111e2178446889b10bc226444b885e112a2a8c77f0aa114de2178536858b13d416247358e6a4bc29e7c4e925f94f364249296a4930a9492451cb885e472a4b0c6d90ba6257e4af892f92c224ba95cc0a302fa037495c80aca79701c40a78047279311fc04c53c7868a054418581108a6f015c26485370c3e11329e2c4ed09614e9e2c093a6a61b132498653c3893a129c2d949639262258a9e0c7f10db14efe02584c9085e14ac2428448a77b014c11d53bb826e06fc0f753b980da01bc1a253b7826e07ba9dac6790db119be318866ea76711049d8d21d0d4948ce02280b290d3238443440a1899248ca04fc09f003202829d7c42f099214ac02b844884831ef42d242398482007411c42c580ea0b1406553ad8ec61faa9d5c35b06ca04429d4c50b0b1d4e9e2bf8742919f0c9c47588cea66b214c99a885491272604449536985864da299dc69126754e9621784c108914d860e6936090db26044364e9b9d363a741a253a3886612c29d0c4c70dba1b9c01291d4a73f10bc02b844aa39b45343db915689270bd48e64491950a2a4440d8a8c891301042498491091214742d3843f124f249c4b088f2a73b15f42d9539b81ae3c8a889c36303ed3f868899027030e3f82889c183031e444a9ccc0d71f2d4e5e3d48808a72b1ef4353539389824e4624084fca71f011497b538d994a322440d8ca8a71743c428e9194a7073e4c06b902ea6f30afc1a2488184ca19d22f1c1d9019a130c2be88810a02177c2f1938308224de29c4c06b008e025a9afc5b70b661e943b2935e87130bd42058388a70f1cdc34686410ded4e162638500a707033437385dea7030bd41c4537f85864df63478282a6f71ee43de90aaa6f320fc92653778d261d0a9bac15b03e94dce0a981eea6e30a8c9b7c201050d4db60f981ef06ca109a9b5c68f25d125a64b48722a6d31a3c37a5367804608ea9b2c17926c7008406453478586)) (q (ReplayFast.packedGroup 6 0x515c9e784e91d1e44f40df90fb0af625dca1591e11242121c9a091390a3a4fd42d3869f2286131427e5135890e44d29fcc58903a2176a89ad1211fea056c04c806b2a6944868909139036254c426880b3003e006405b913511da4784a098f59219e3a3406a907109d24754983827b037e073425890fb0ae24fe2a2ec4d103625172a97d36901f60e642d353bb8f7a169a890d13511e6480ca9890cf1d1a131ca9e914309764eec0cb81af21f644842bc87bd0b4e145c28e912d0902014422453bba26a23cc44288ed23c254c486794131eb200cc7469231225a1474a9780dd0af203dc9dd93fcaa7b131c89a88ed23c2504c7ac9531219e54f4059801901aa41c427480c9037e073487d95418af24ff2a9ed13511da4784a9890cf1d1a065c87d936906e247cc15591458d120a1a89ad135228a44e425d84b5228644b4a94c2ab242d451689a84c70362028405b912d096e0aac8a15135a8263d64263913509fa13a4a945135898e54c486794131eb200cc236953d227206c405080b3016e44b400c828b085610fc28b847b29f616ec89a84a70b0615f498990fb227a1be435d80a709ae450ca648679228a03549a99070aa7b11b4a9890cf284612048965413808a54f4a09907100d6011426393cf01660794a935413a71e44e425d80452a62433c74680a5098e02cc0cb90fb01ba15e4aa0848709fa139427184e7227a44d48a28969085a19e4a095543924e169aaa0c4d509b644d4a9fc47d09f954f68f8914291bf237c4955531aa7254c2a9dc42303ed54e62639226aa6f226c49555319fea54c4a9ac0d320e154ce2078288aa633fd406b8f59008e053c0359527890e0262a91c86b0159548621f89270b413a367468f592a4605ec06b95209d1b548c0bd95212a46034c83884e925fa073487d81831d1a4482a90d5211fe9548ea918ff5219e05eca939139030254be87d84c7246602cc7ac801901aa41c4a96c4e92a5707340645527aa463fd4867817b09a24e3c0598f590036549c890817f21f61fb40e6952981aa41c2a93c4d12a4b0a9c05b5523a19e05f487d80d701a63d648388e8f839a4f3a746c17b1d1e3a3406b80d31eb241c40a7806b271213a406581f70496108496b5521898e4892184c3090221547e25184a106fe54760bb951b804e0a1aa8cc06308a9545e00c80210b060694258817704fa02e2a8ac0e12a270dfc0bb4143860a49a40a15511848a1934133550fa4d608daa86c7490f09542e371950984ae18faa83c11f069a05044438889249e22fc2a187190605541601692dd04a20d12a81c11d02891e863d087a3096154061fe87f4a9ff192449c54fd8032008c11f42c7858e075c06654fb89a206c42d954f98e9a1e2aa7bc79d258153d62009380a85301dca1454f38242171c2a252b18ea20d441d292b0a9e320fc20886e7249953be3b387a527020cac2049249062d53b61f98418a9d71b7440352f189824bc2967c3db259d53a60788140a9cf05ac1c44d919b2231b4634864918cd36466c886630cae36326c8cd950c9a36421f8c3f1219b20a41a98789219a1062a72c6830d89538e3cf8808a9c3131427d53218ae64c82a6fc57d29bb13c425854dba74e1f242d854b5885a52d2a6cc63129a9535e2fc8670a9ab19c442d8900a9a71e9414354d188262032a67c7b30b61533645385a70cee1ecc36254cb809e4bdaa64c5b30b7615c43d994c7914e253435354c58dca17642098806a98722cc46147218e42150aa60c4af0d8552fe0cd94bd8b0616caa5dc58302ed52e60ae814d06894ffe27893fea89f480c2cf5235832a074491a46c98d921b0c3d0944ea96f13cc0ec80c8916322c44ab54b5a6aa19e4a4a54b38faa16c2a58c5791199503e06e940ea8230764a0853b3885617fc38493b2a95f008404e5201896e48028fbc68f23ed08ce3b58232a8871a3ca2154ad81be0d12a55c8ad043552a69c388caa94f1c249e854a58f4a4e02a51c2910cf25264a3e54a1a3fa086aa4fc2650e1225baa4ed4090881077e0ef80c8a937161c34984b0a933178446554978086181c222549591fa24120cec04d033a02ca119c233062d524e038843108fe2562a47c045291d5246268948f834a02caa46c34f0f0d522e0df8162a91312dc21f54878b6e16cc3b287a10e8510363d5840d100d241e49b8906a8470104a1147bf92621efaa42c07b0c7e1192a41c6130c321d0aa40d203093551fe47e8894a8fb181c8f5547b90ea02b28f5c67923d551e626e88a6a8ef0d7c18c5453a8a602b2a3ac16b051151ce10082a504754de615d9378844b089401653198af6058a0abc157263151c60398075068951be02b84a10b1a162c30f844ca6ab13649aa546d804608f2a35c053062d4f1621893c4a4a7011c929522183424882a34c07b0689519e2a38514a8cb081c2fb546385060a1c125946188120b22a2fc5e50b3d517615580b6a78b1a0c9e2420d841a03eaa2dc221005951663d28388a8af076427992fca8ab14bc08a445389b218c42295453a56a1102a28c687289f1a143a1544d8d8a12c43d985710b4d512e3b5831ca89308dc11d861b0631511e9d387430d0e12c2a22c6611689510e1618288a80b1364a0254418a921452a1fc58d070e05da9dec4cb277950f62b181f6a877009c11d53bd8c3a4e7a08dd3bd0631045608d801b0229) (q (ReplayFast.packedGroup 6 0x443c8718047029e549a887c8631ef245fc80a80d321223a3c8879457231e15ec274806b019206fc75e8ebf23364d048c384bd12ee0a2c1478293225e4ce48a9519b90c6121c7bc517fa63a466c4318f7928d2131c0bd9539032e438c88780dd2c0e01ac038909122fe0ae48ef918f2c13139495051df838a25a48ef954eac0f218c7bc8045090e4a6298ec4e7263a42440699015098e218c9508f78a63b218c98e8f789073105c3dd8838abfb06ecafe4867834a02e2431c86310cd58163ef8742abf30d149bc837d050154561bf817080c3067ca8a405f80be0182a8fc0770059153e2a7863b0689218e43195f88347068ca8f80b6abc7578c97d55fd809e57f2b01c04f055a02d2b00c4ad0ded57f615680b8930b26140bb4863898e218cafac04f2be70a8c05a486390c64ff627484c709f92bae263958c912b21340fb486395d644bc431886781ae4052431c4f709f211b412f92272be6438c431813708f645fc8ca806301aa4244433889503ee06c48c34895826e219c0fa81bf039a0764887918f0af617949fe919d112a1c4447e93552335219e20a886723aa033400c81e7264d219e37c82b705d622dc47c93550586466a431c4f92be613dc236803504be1be4afa80d5212211ec8bf919500c602344338863117623e49aa919b0e224674aff91870bca463c0ec80cd2bfa07d2affd2f7036200640fb91d52bfb105415b82eaabeb13dcafa55fb85fe05fc59855f588da00d412f8ebd1d7e11ec8bf919500c6023443188f926aa466cafa95f981aa4242afac2c5058e52e2575c07f04e244bc12f80d701aa405484884c7244e438caf98c1f2bea2bacafc82a722a557e61c582ff187657de1af8314abeb131c91390e3225e04dc23d95f522a60bfc61d831506b60c74197836103ea1cac3b6856b03b21542afac137035e07dc59e83cb01da30eaaf9c28b051a02dc0d79152a7d713ac9f555f180ca4d52af7c4a3050d57b614c80aca6cf00649b355eb804618ac234445789b2115a975c4d925d6115aaf4c4e308fa01c423455e789c64d02af2c5ef0c792196046886501e9578e92f86f6abc304dc0fa55df808a476299cc0490402056c24380990a0a4ce4143837d2771523e268948e839703940e58172abbb0d7418a55db835e02c2aecc30d046d575e1509242abab06ac21183e8aba70abc34495beaba3186c30a874292c3032406581bf056e2582a60c4a12981573e1a78304ab9b1ef433c8f58919f0bbc1fb88cea67f091431bc5ed0c6d0e0e2c68383267d572e26287e103661b1c2db861b0c2a4e9aae4c2a526dd4e7e260939eab8f134c15980b6ab5f138cad755c5854e4762ae1c4b9007a10faae0c4c108ee111aa09c53d282556fe100837f050d56a627195a888af018c22b55bd8c2618649d385b0ab77080414055b9887e249c2cf55b7819207d4039807525bd56d6394853aab6747a495855b1898211dc22455af898e54fa225c73d0e52112c260853a88971cf439485ef089614eaad6c4a109f956ae262871309f556a623d84fcab4f07644ce54b3899e52caad2c57d25b153a61a694e8828f0484475413f828e0c8409f55a38f321fcaad0c34f0f1151a6263923280f301e4a34546b822a03843b0836128d6044aacfc4cd089152f60d294bcab3b138c2728550889b0144226559b890e05542b7559788f6565a030c0611191115626c8454ab33080411f5351a6a20ad2acbc54b0acd5656330878aab27141c2905591a9860c12ac7c07709de119a99fd33f02ed51b600c946cab1b139427e558ba4e60c12867c4db219d56262648446ab0f13a4064558589d24c4aac1c7e10fbe188295bc1b9022941c63a587889a53104c4054cb3996641a483885ff20e532ce65986030c0e42d2659d0910c02423a5a8c1ff09560124037802c8c3f187c1d6c05708990e9e1d383ad073634a25a6ccb31b2a2d341c68b509b2b32cc1c88397196931b66ca8c6d0c9e31a265cc0dd0072059c95b80ac99672d3c65983a31971560624986f4aabb042caae46ab884607ca091c127024600b2351c6a3091e1aaaabfc2bd05820d12abec1b32af71f642da557984c2323aabbc621054a189aabac6070c02404aab9c26105fe087aab8c4412adf47f410f556d915e21cc056556b8efe1de42b5556980ba019477f55679f5603747d45565825a00b2ab1c2f7040e4e9aab0d4e729ea07d2aafc77d0ef61bdaaaec76d0635556e149828f224555661468ff69feb3fd43039038aaaf4e9c3e8852d0b691c76207840b25f50ff64c8877307fa540438e88c8aaab14b49d3555390be1c8aaa8c9911265553e03284db01852dfe5e18b7f07322e1a7f5c29705220a547f5548d8e9a52325e3c657178d553646889829b2b19a43298d948ccf1944333866b1931552e25784a72a931df43bd86f0aa8f05fc59f554580a60442a9ec0df022154d62ff86011d0d52b6029811502260bcca56445d8aa211742b7553189ce1c4427d542b852e1bfc3535413837e176a8edc1850af2058a8a1c045013144f64779422a273019422b45b58b6a12842dd412f825e049404c414b8132026c125814aa26b13a427e512d8fe2174a890c01b01653d6625f91db01593a368908ff51d1a035c7ac4e8da2423fd47469534a1f7066c3f650cf80ca1152746d1211fea44d4025912d097254c486780391d1a) (ReplayFast.packedGroup 6 0x3d12b42d42311225502b41d423256a4f62a23c4cf288d517624e945cad0315ec453567f80c64802b3ec2f905ea05da46ec0ad11ba0ed2b3dc4e926c7121c9a047ed833607349b187ecacf30804b39517783661f842679176acef11b489a56758c62115aab6c4b9007a0a3cab691eea8671634a195673850e500c1415671847e53bc363515f8d12457aaccc053061a56629efc4a1095e1b1a0e7c1cf27be4f1a27fc4e308f613fab37c4f303b20332b36c63125d5599e00f802b046d596624e84a90d8d58ae3b58316ac531c9c39b8626a8334b5ca0c55cd8efe04c41a25595877e0a1a9e0c4dd2781564e23784409b9f18c438087f11b9d55ce3b18626aa2f0a7cae6542b807e55ca0a1c34d02854fd602093f4a7cf12ec9f34013814e004a1f2d28907c9509e3ac9592a80f12fca154d9589a2545a1d3c3a71b2932e60be8cb887e31d1c1f854058086501234cc4990d3149ce1a7927298db1d24aca46678cce31b2753c043284d00d601a940685e312dc75341fd85e207f29e9c04127a54c2627a9308919f0aa4467447989a611e2b09c34f2c5544e626d9138abff0fe4b09533f8c9a4cfaae7c74d2b9d57f627295aaab7f0a84adf55d9898e02daa4bc4b7292d53be1e194eea9f30d3ca7c54f787f253da163c4f5058d519e2c29466a7b312f49ec536983024da24b2c64d12c94ec625b93b10881572626895fca4ef0f3493b559f879e58a2aaec6892b91549e028959e889b133422654658d225192a8dc35f2ab94b3e3b392cea8fb1d743ca545d89521b12978c95b0db14a4e34486c6a4a7133ca93411b823608e2900c46f26a945de2c185b6a2e7160c0cd85b6a2df100c16451678dfe1b5a8afc37f2a3605c28abc5e5225944963b5862092b310c44ac5109a5261bc286dc4e308fa4d02843c5ef2389402e0a883089edf11fc9294ead80a65762755c48325e13aa626191349d4f0a44a3e4e8f83a216240cc8172919f1a241be828488f30acc05a405f80be3dbc037915709061304ac6805f1ede056c02f8f6f00de455c24192f100964e943b484790132027c03687950ada14942a845bb898656a2106c6310dad01be02f8f6f090e017c7b7820d210e01aca5b916f1d1e44242bd93cf037e13a4037900b097200f48b9918f2682436c8b393f50bfe45dc17ec4c52269083603780d32015082e035929883f718c44a5406f80de017c2438f6e80df3aa4756805f1ede0114a34814b210e56bc0ad809f0132008c037915e827725d446a413980da56742b6405f81ae402c02f9109032e596484381cd262a006c00c808182e6129c064405f81ae402cb33915700be12dc25a917728ba459a02fc0d5210e035c805966722ae017c28b808111ea1784263953909d2436c28e916703624fdc97b93130b760a2c02786f922e61ecc35d91250c061a8c8bb40818a2e035c805966722ae00dca9c84e921b614748b381b127ee4bdc9a085b52626013c23686bb224a48048bb405f81aa421c06b900b2cce455c01b805f087e11b49fe405f81ae402c02f93112249017e06b900b2a72436c06e80d5210e13a426388f710d223cc44288ed23c223d445d966722ae00dc7538eab010205ec0c080b701664c148b3828b003206fc0ec9313268247548b786f908da0adc2bd825f02d257fc175813707da03e404682fd00be238c20c408181ae402ca9c90db01ba035484384e9098e23cc44288ed23c223d442d88bb014e599c8ab803708563aac07b80fb026e02040438085027204ec00b820d03f6082c28086f922e619d4aff95a122ce25f4aa088cf26d159ae07e802cacd312c4998c4332661484623d921084fb06942c184c709d24c9c05b801b003e05dc13e84b0accf120406a90872ccb13a426084fcacc710b42b984d7114d598624091caacbf11cca5a52358b1248d2986c58303364c32b2ec5730b4d52f63448282a7f71344a5e416d82da4feab2dc57112095966993804501aa3dbab2bc54b0ad1595602680b8aca7139428054798ae651e28bcc47326a9457e0bd84c722be54e40cb90db22120374ac6916f23be0adc15c91790d1e4c4414484e704de497c195897f2701594615c91de829701ac9e7814b2635593e06e91deac9b13a4066564b87f21e741bb89970fe949ceb15927329194c1699384e9260959260708170a7bf10c403d93deac8f062c0c48f648ddf15342ed43e59016497c20383e48dd71bac37784b0ac8b1e6c3e056438b8e051aac9c0f30b32564aa3bc76d021651dab20c7490cc658fe1ab8786ac7b0d64838563b810a04fab1cc52f0631583e1fc960eac6f25d43c456358e8e1e22b19c13103c558c62b18110ac5f047c0a0562d8ea60c0ab15c74d060158a61ad96278ece0c5ab12c57912ed58560d99614ac4720d4ad0c74d2b4158863cd92c0ac3f1044405561d8f321fdab0dc85d2a0558661f990cc843b475c10e50cd8e8e4332b0bc41129c558563ec85b6ac271e743fb561186ba1dac116831aac1f1e742e587f6ac1b0d8418c560b86c21d8418b48dd91ba21c293bc76d021e49dab03c7d70d89549e3f086c4a57706cc95d5339897e02b298ec367108a4a3a98ac1cd032e4c540598021093a0322959c47b0a05052e207814aa33714bc2b4518f808e4aca8bfc2570591443e40081db0bbd257e36d895f0b9d218e4318f7922fe4054069909100d6)))) (q (q (ReplayFast.packedGroup 6 0x5bb61af96eca98b12a42a394c4af4b5e94437517980c645e2be4c7f116c95f1e47f892f0b9d535623886030c62098ca6a967eaf8b0a2c8ec565f80c61364b2f547ba8f6255a9f1c4bb27c5502690594092cfd5f0eb428ef6af8318c437d847304c61804a6a8456af7f1d9c18e5451a8a25e02bdec85b0ce55eee45886a4af7313ccad257b7885e012c96e55ed807657b2bdac5c50da95ece025848302955ec60069354ac4b404c8709185221a12fcb1257af944e084c51857adaf5a3f1c01f8fecaf5b00ec01c90ca843b062417f821d0159164e2c9843caf57256c4ae88ef11fa11040009354af53180c8d641df89e6077aab9c435093e12b436295730d855e9e30181faaf4b23c4222556fa84a180cab757a382fa440ab9dc4872e755e867778ef106894a563959294a187430c0c1818f218d5e7e4b186d4ae7f14bca5956058fb25cfa3e6c7cd2c09495e3979256af3b2d6458b85c716ad5e6e0bc81bc9b2f199c6cb8d930cae31aab45d68b1e7a05f4794579983561f84b984f6f80e23dba070c1ad01c15e5e1eb8116af2b148c28a52b782a64adaaf0c52f2af511fea1188f3110a1474b4280dd037e578407b409d80e211fc04e97938f2a15babc8d4d32ce55e3e3cf875b0fcd5e362be81ad0b655e2e25c803d2d27063cb499786af13223c0a057878f764c82bc2c205051144fe89f9493226d5e0e26d84df22b15e063f084cf0d8d44b6270857b038a44b2bbfcc851916208462a577d85e60bdc11b577b80b64d529a2c0532d82008c0399344abb70bccaed577985ea0bdc14457778cf217fc37d93b0aeeb11ec23453c783564f1a8a3c6070bfe451a95ac4b927b24ad49e9577383a25d226e5cdb31b9620d46b853e78c0e4f9abb8c4df114d4f8e3db93e2aedf49ac11e576d8c0e3a32bb5c023003a0262bb4c49b2ecf480c2d3576587860a1a703ce091c0e0d120b3c0dd02cd5d8e0d69730aec3130c2db575f8cf21bec350575d8c0e17fc746575b83564b2ab6fc153035a14bcb6f9730aeb31bf433c9754aeaf181cb6491feaeab1ee40c48f58a7c71bf4b6941cf831202b2070c583039606b4029858327c603840e748538ef21dec42a454f89da215c42987930ffe01e4233854f08d15d46ba881f6aea701e44ac5751824a07caba7c6790df64f42ba6d43302f15d2e261896ca48b053c9225517831e545aba4c54b09d6176aba3c6070d515d16252849f0a015d0e2d8929d8a5a4a72ba0c03d0b6216dc28b817b2d115cfe2c181a70b6d5cf679b851d1f215cee023814aae735a3c03b8431008e4b740a5569f861a5a7a765d68f1d954dde144933b26ed5cde0119352ae6b05f4b8b9522aaf706e4abd57338cf21bec9045593897200f42ff9592a77714742b993baae6314bc2da572f835a16d2b96c153035a16d40f8959f02295bf60a9852f2df9055e0298156ae57135cb405729886a080c016572786fe0ad2b92c2570c855c8e3b18628ae431fdcb8fd5510bcd5c760aa852f0add5c6e0d985b4ae333d24b89c1cd2e25576e1ad8344a7eb15e49fa5315809e576a105c049041502060409314ae2f1374b40571589e607640675713ab7e0dfc0cc84af02e95c4637f8679284648749ca54a98cf252a2b87d7092a6e5502970d2e10d455c36022820aae17508c49397088103006400d81cd032e02020f6c0c9004204441ad81ecae1315e428e81810b415c1e1858114abb70ab4aed57058efe1dec2ee5703852a1ef43515701858659bab7fc8cd12b5261e0e6837f130d5bf60d68112adf7054c0d5830d02295be63de81870b495bde2bc8ef6adeb0a2414182b52de70eec1e281f6ade3210492656ef83a64de2b76d47706321d9c2da56eb83565ba621081f6adcf092c13756e58806109ab71d5cd2dc31de42b656dfac4e0452b6ec67928f1059e1b88166adb719e426c88a6adb319e426c88cca3db146c28c91ecadaf0a543de94c68a4f101c40540e38a4e038a95bc52f256d519e02681b5054e02c2071c0e328cd0dbe3c9836eadab0f6408a53ff8a8e4ffab69c6790d4d4b8e02782a325c525164a28978ada313d43bd877d05861a3c37b56cf8cf21bfcb61538789b218c49c356cd87ae08f29c3c5ff0dfe19e425b84412762252c47a82cb270d5b2e33c96c2ad9323d42f086a2a81f029ca0756c787da0e3486656c5874a49ca072c0e500595b0e021860705224ec293cc78724f2099ab60c2f305ee08f2b5fc5610b6150960219424ad7b0bcc17b872d0e7e188411e56bb84d609a41a256b9824a0d12b5ac2012d695ade47c935481bf00b406f9378ad6b0a8475656b3837216cab58c2a126055abe33c93b0ad5b175c42855998542566295bc30d256d5aae208840310a15a3e277968ea72b0a549ca536589e607749b248db9106236aa63c6790dfe531a433c4d110cd528e21594a2ad4b0804b5256a9834a160c2dc56a78086181c17888b104355a961bf82a105015a8e2f086a883470a9c0d156a18fe235eab4fc0e1033e5512b40c0a72d015a7630382910d495a6e1619428ad3355542d987df274d55562db95550b695a5e035804925b95a56253849d0b6d089611a8224a877006ca1d5691897200f40c296912d27481405641df80e6077ab48c579030a1692b47c77d0efe01dc235568d839a05d2b45c18303123c92b44c0ad256a10fab43c5790ae6) (ReplayFast.packedGroup 6 0x4b5a903c18b240e4f62b66d6cd232a1c348ce56cd8e161c248cc5625831e57b2b0cd5f125aa5732a09c4a1093a553ca0990ceab9b1bec318867909b21b5aabac3d12ab70ef414354a1ad9a08ea9bdc6e70822201a89fd5751fd943f61f4827907c543e61a58b4c9feb006c010809a9faf0a5caad4dcb851e0a5c89d4d9fa146034c8134d2d852e218a679c6550cc2367a678c409050d33be20782c8996f103cae649779022206c6b6449586c65b92135c81910423332105c439233101b60ad8487013e140c036832f06d615bc2b685092b3a4d0427e84c10416515c035918f0aa211a429d87292a15082e243815b013e01b41b5856d065e15bc284959d09fa131426084c709664d0428b836303ee05ec90a81bf06ba09ac28186f904960974282976b2f2a0b2438886e70dc657a42a885bd03a232dc14582b50356082c0068001092a33bc4bb886299df33b422294a11fad25de000800d19de02b443985e1115e1a9410d8499219625dc87c4cefa01a01947d8449584160034243815b2ed6140c282809f00da09ac1b1836b06ba48540df81f70ade145c2b6832f0a1256749a084fd098e1304262824b2f2a0b2438886e70dc657a42a885bd03a232dc0bd8cb300ca1254bae96250c02449a24ac863204244dcab691a68417056c243809f00da0d8c0fb826b0a060dac2b6832f0ade1424ace84fd098e131415b976b0a0a09741ae9215037e145c9a084c104965e5416487110dce1b8caf485510b7a074465b82b503560f7414584b302f6082c89f86f919da12544314ced807a43f224ad7ad015a21cc43585e110ee4784352849501864124845954120b5082e31284b30df2082c9bd8ced10c6403c6e5901899db3f5c021844511ea23b42f088af10ee478410d801119da1a94810954f1f7533b624a84990186058c7d54cb78c4a05ec1438cef0fd233ccb0c8cd7196e33b47f5900699db33b46b883a11a6933b61d483af1a59335e6768ff4996f335c65b8cc719e20e9480256198c4a404cb86937b19ad33ce3128cf3303e0e54c114cf3896600f467982972eba43f6bd280ac99e700f4aad80ad10de23c489f844499df18941c581ab0792609487e8e8d303e33bc06990b499df5d7414e8cc719e633bcb0c8cf0a1fb189487e8863052e608e66b913f81a632ca87ed0fd0bfe0a5c66b4dcb8f6e372a87ed8270c0644ec87e913f30464342c13ccd7051e034c83958258c4a12cc105937b19ae5c347eb8291205640847f28fd1304711bcb424fd79fae3f0c9fa8ff0ae1b218c1488feca6f733b44318ff78c023fb2676c5ff0c063fda66bcced19ae1954677420b8966404c81c90291fc63f3cbae93f480db056c243809f0a06092c282976b2f2a4decb73804904160264164806d09ce1c4427e96e509420a84adf82872fb60ef41a281ef25ea078a9bdc15b090e027c125937b01325b8e024826ea6f7056c9ba8487013e140c125979500d601b4164925709ce4794388970d2dce4d0427e84c126f65b8c1a2537b8e5a1cfcbed87e30c421e54150982126f638b471a8e4d1c86608c713537ba6f6034c733537b81a6398472a8e5926f6105c2ff8d70b04717fc3de8dcab043397c0698e3caf2b100c2079374ac4b027c125970d2c4a404ab86d70d098e4c44bf7958d04de4b2490a5625ac4a463c035981eac4b02a404f96252f2a082cc0fc0d3211d5e56125826f056a0cac26291e5226a0b22b12c24b05160a84154826f232a108490a81f7037e06cc0cc96249b2b120429993a48be710c40d285832f2a12c46ca94870be611a2be6c07b2f99607629781a083db0324066801904aa05440f694188343160c0d085b28dd31ba412b97ccb03715442b55731a48e06b4a2a959f2e616066241958cb02f06d491258158cf212ec37f9394ad8b07742ef54c3816a0074b394b818e1e14022fac2530bea190206fc20101bd2dee42792a296f320a4b624b4d8602530c13343a7869a03c4182439585260a3c88f438f969a0e9c1ca8b79071e2dea1cac3a1072a2e02c09d813302a35ac4108dc0b02b207c41b8d7eb02720cc41888191add6046029830d047d049e06980d71e1d0496092812701913f668008fc503023f62c07cfaf05724022616d80f183e0b3c616580f85a60b74656580d8d0a17dac05c0cb081e0322c04c79d06ed0396024823b06ba5aec9dc80e4b00f06a49195805898e594a096c511025a03a2c01c4d1300313a428057ff89421402bfec4a501955fee03b84ef08d151560d6815328a95fe62669226afef0bd417c81cd032a05c299bc4f1266d5fd63f0971aafe70bdc179804f056208da1f3c2af07cd5fc60d795c6aa3f0bdc17c84312a3d59f60cd967cafdf065c91957ed85164512bf5c6892ef10f9e17a82f30fc206cc1f357e985fe3052bf3c2f705ea510abf2c2f705ea4bec7774b9985ea0bcc5cc8b7aafc70aa48a2c2f705ea4512bf0c3a318695f7e15197daafbb0a9c90b57db866a0ccc17b82f505020a1c34782c8afaf1a24beb57d99c1e097c74a57d785ee0bd41558286afab12642d357d3885e014496e57d18d2a1cfc39682f304120bfc14d86070c5232dabe7c1a52cf94d962c49364af6f01acbdb4b9997320e645c0567d8b0659f2be6c5f30c7d5e562a49794ad6f5ddcb9980012d6e2532be5c2752bca18ac11d579faf3e2402bcac0e72f29)) (q (ReplayFast.packedGroup 6 0x43b48d49711237100ce34784a3095207acb7681e909fa156c372937d0a022fa437c8863017a437c7ba91912022460c01995169f8b128c25481e9018e3f14c2b928b0dc93f162de966b0ace11ac236985f11760a5c7ff8faf20124014c07961896a307a40f5835f06321dac20087252bb61c9ca7a93e50ec21cac94396ed28ee0bcc0b984a7094212bc2b88b510b1251bc363924326fa095c9bc82bd04aa59ac2b3846b08da6144c2f88bb052e40047ff8ffd1f5e3f1480484bb2846029486b88ecb0bf0a4c14a985ab0bb1ef40c6851d1755616e7dd985981aa3c1ac2bc0bd30ab0a4c14a9032b0a32fa405e985130a6063c0c68fccb0a72d645b1859716a961467c590a301a2409ab35c55b08d215429bec40106b60bcc3bd941d2bb60814abf937c844b0894b15424d821259aa124c24d0491613e4689152a7b7138c9c953c982b64f6a038c07102b64f22c26c7b72641612e297978c8d330a2c34c817b016d612625c8440b08f1a24152955d04021b0c362861b0c2a5e443d293310e86162c25851c1844e4702c22c09524550926124802cb0870a8c9b884a3016961063888502b07f1e9c402583d8e2613fa14ec607053960ee38794e0b07300f40c79452af4b092c164547b807a12fca3d97328f7f0604bd2421f8f7e25ca10cc6890509001e10f8007043160de3d79672b06b181c3009184a47b1c9c91e58338e7a1cdc2c75767aece254ab17c3592c5d60c639387370c5160be3298c90b04f10c4c13582db05a60bc6478649192d60be33186571b8960b6334864f0cb63232c13c4e30961609633282b384263a320dac1b50565606619c832b04d959a63e486af0fb659a2c04c6f50de2095c3205807898a5f1623d9134af7b008c0628288af671014213404b8906012c75557738b125dcabc1c4812b195db627284faae73056c0f7572d8aa215b2b3cc48715d554de2628b80853b0a7467653d3a6be54dc9e95655890e448a09cc6892cf1012e02593a50a4a056c9c9809f090a51f409c42b389a60accb2a56278bb617742c3937aaa9b553496051c186ba589a8a3d1c1228e466265bc24b196d58e61b09638ae570bcc1ae8344a83f1044a0f525187ee4942b87c83d25114b1e421937a99c70d2496394ec97e30e1c9bb4be997d233745f585cd19d52fa66718be90b8a2fc2671c5c70b96338ab85cfeb1175530e15594c2ae135ef448056b7ad6e5b6e12f82651d195ade7b482611e9d572ebb69150aae712d4b8754fb898260924bbc81d12ed33b625c8cec9703139c5c054b588de5adaa43c42f2ae54fd6216972aa7a712d4b845175896a5c2a8b8c47d2e714596297972ca2bf0aa48af515b896a4fd283fc4e720fd2dee1b38b7a874f1d641d3515387f26022891c4c32b19441ebdb97b2a1b312d49e9496189ba25824afc4dd12bd21960198864a1070abcae5500789b252d27b5c4af290d22ee84188bb01823daa45dd08309d222ec9c99152917745c406b9007098e420c274847504ca54e4040850121b2441c37c912322ca508c0c0968511ea5e940df88bb082a033406482b700325f141755123a10613a406b9007098e140437c921122b64bdc00c804f224653549a99174a86f1e9c25853afa5a248ac2b7520f89024eba841d20f090e3dac06a9082a41f483c263900701a6420a919d2b30dc21762907d083241e034c803520fa106483c8ad943721b203547b5923302f6563405e97ef09fa441c27380dd2ca245d2a1bd08301aa601c7b55391832e4c9a922c7af0e8545b62be94faa2d7171c05e5161844e04428acc4f5058a0b1ca0c514f884a50da882c67909ba459a86bc42d2db541fe21784c12659400e26098189ecf110449385a49d3f5e4436340bdb04e02f48a78e9f1ece035483f8ea189d24e4274fd245017a453cc1384831d423a7cbd9907f01a6400c86b807122b210b4bc191612fde44142bc95df0516029475585f9304a60a4273916b22da4a6625d91698cf252648f550d78906012c94c41f98e7a188a05ed827017a41fc2749359017a41fc274924522c2609c0fc8f6701ae00dc80195390102435c882851d2846060406e847f2d0a23d44798415037e22ec44280c9019a140407b8019056e1be404280b505160baa0fcc0bd20fe0306036931a817b49148b084b50856609c05280d301aa400c7b394692a725fbc0bd90d7220a01042bc80dd22d2508cb4288ed017a03048f08017114e4d7c0fc867706e201b4144516981aa3d9c0ad846d01a6400c06a8f67008a0264038915908de45a2c15c291043560a628186b72395501e33c9406b04f131c80180d71ece01b498d98269b2b1204a93405580aa3652922d2451ece121c9228f67271e400c2619135304f034c83f5245a48a035483f5245a2d2130c89a92450902453a922d38922da130c89a846d248a435c019982927ee0a2c155977722d54e26261816d89d24d4c34782c30046009425880cd02da4bea922cea11d3e54e4801982720fe491406b8f66a48b13a492252fd8a2e5322922c14f25fa4c6c9c4924503a6075c1b196bb2dcd60a606b9002b04f54e40699002b04b120c27e47ed89d21fb2c11d3cd0ad9121602584848b2717fc33c84b70856253c47788cd0b265d7a037c7b70f7a01babd6d0211f92407c81180412eed5e96020847ea7e7006c9f9536f85424dbabcac2f306ba) (q (ReplayFast.packedGroup 6 0x8cc5b5820b163d2c662e58b18963f2e1c5918bc5174a2f045d985cb30e6613a105cb6b03d650d46e48405248200cca3b8b6d04162c7c5948bbf2ffe2eda105d477286a07ac5b5820b16db1d243aa8ba896331e14c278971171e2644b0e43eb9692172c58a420ba8ee00cc9208dc907d61014a1a81eb16aa615c1af823316322dac5b6841f02a657dc118822716ee082c5b74b7785a62cca105c2fb0ab60b4c9d28b3704162ce25b7c2d31692613c5a24b6d86be2db41698b3c96db089c1374b2997ae2ca45dc984f17a52dae1af8b678ec2371a58ccb6b16322d9c5bb8b7516e22dbc3aa85cb102a5874c27899316e6246cb21855d16d9070e0e1837a96ab00ccc2b94351f8207ac9208b5530ea0b3c8e9584f903661aaac3cbcf073a2e2a8e9d87928ee00cca1a8fc103d64904c2b8b552b0e1d546e4840507d62c5cc3e987716b22d8c5b288110b9661c25aad47730f661fc5b18b5516ca2d3c5b0879b1022613c4c191d316b161fe10c95bb2e1561f6b05835f0ec20c644e48b4b05a62cb4110824d011e09cac3cc1eb286a615c0199878b0f756ecb05587986be61e45b882cf16b561e6add962ab0ef2e345e9839d16c161d65b38b75073a2d2ac39c74b0ea22f4ac38cb6316ca2d84b0e898f0f0961be1ab90709f8307ac0a993e52bed2efe413881517a92ca65dc8b290b962f5a5cecb3f173a19ac5df4b9f973e3f02a22d86f0cca5112c37cbc10cda2cfac33cdc9080a00ccc3384af03d605d2c36c2952009619e0f59866b0d71e144c795fe9b1b36345ce5869976e2ecc3318b3cb0cf615c0198dc9080a592497495f6addb134c360564d809e02c26ccc28525d20ad2111c2230b32166c6d042239b3216746d940b982f65bb4afb933d30b603f446380b9044600b425284ab0bbd50d66e4840530ae00cc0a9817b2bee4f940bd96ed2f4605c40ba8021094e50d40ad964cb0cb3ea40c68faeb0c341340c4907cac9b5934c308f0101a63c62c30d861031e062c79458619dea063477d564dac9a035c06a9861031a3ea2b26c0d701aa59347da58639e863c040c18f64b0c33bec06a964d1f5d617e638859d1911616e24e84a10bbd37261af8dc8b0af0d7c2018dc99b92576ac28ce3b01ae381264cc40304aa576a07ec35f01fa3262c17c81b17ad603e5db8bb92fff20445dd57a382f65bb446341ff83fe08ea861c49f095616ca7ecc153118f231c7ec90c303165e8a7ecc8c71fb15eb625397feae23213c935558796aa2e0c1ce8baa828f17340a34dcd99ae404a6cbcbc9239a22ea5e4c7bb0f72461a231c46328812f1e03a91d48ccf37346cb86670caa19b464b4669979219a45a0864f168519a63348bc697932d145e68653179151be2ee82fb01792e7e5cf86550cda2d025cfcb370cae2e7aa20c51528771ec43a152418ef6101caed52238122118403e92230c85471e201877d04ae576a7f0c35f0ed6371a6e6cd970cce373432c8c9e9f832e845a28659179137263928dc782a60c626c9c4ed0dea12bca209348918f364c4638fc1030e3f2a463c17f118d364e0c490c29b23204464543b387662ccc5a3839d16590ece2ee8fe117d20ecc1cd8c4e9b1b2cdc3318ba098d731ac6c84c9986321cac0744c6b98d6192c3328661193131ae63586550cb23242635cc8d0cda371a634cbc90c9a2d1258fcb85171a206c5c8425384a62c7a5d8c4ad00560a225d7d82d238e3724c178dc6965716742cd8a9c806700cc0a995f6963f096412648dd9eee034484748db8cba325c3258c6a8cbb19343328d928ca3197432886530cd63632328c65d18ce1944646465d8c8e197c32e8c688067054c019461f9f6a0ed606a8f0085f70bec1da8baf0b9a2eea1dac5cb0b8e2ec217dcb21163e171459540f980ea561a019c1eb03d20d7c200837106321c9439395db29ea4f94019828b054a09e430f84a102e6130406d81e9251607acb768415026e0beca1d88dd24820104a37851d076a03e445d888511e643642ff9004876b010428e818d01f2236c1da546f9f6a03540ad8f00a4833ea406a815b1de92376259803d248251bc46e818f01a64132a37c0d3208d490601e924101a6035c0ad8f12a87707a4945815b16a24ece7d8900181aa3bf25a8c0d301ae3c5230fc1e908020d7c18c87252bb61c9c019827903d64db4152822727ca53d4394872b2dda51dc179861f16a24002945c075018d49060c488dca00325b48009241004201d403d8173094e15c4280886326fa13f402d846d01224a2c7bb939981ae404a9bec4bb097e403a945d28b1f62405c80680a5200d4a2e05180d71ef646468038f7096a351dc1af83190e4e1c94395840103d600cc13c82a5044e0a2c9f294f52bb61d8439496ed05f6056c20081e903d64db420a8b51200325b4ad4863c96a34904010807500f605cc2c485510ace25b41b8846d16a212e401e900123225a0c909c0d71ec9464606b8f28a00323740c781891f8b035c7974b51af5a616c25b8b511f9e40a481d971120092d46a5a816f9f7a039606a8f08806707ac200835f06321c9c9f287252bb653d43b587610e565bb4100947705e62d4401080292876484c0b780e50496490c92484a909461a3c30f8fc50066140433b84a903d21be494885df0a0a59ac2368be9017a400486fd3992065400680093b327a200f47815001896e) (ReplayFast.packedGroup 6 0x15841e683cf2ec2129c9a041ff84d207fa047c49f0092023ca2d4251838a55ca119c12d01d214342b3423180924d9c04d420b898a4a820c9c033079e0f2c2629292818f031c0c281811fa9031e817817d21d502e624f84ad0d8d024603a80c880fb2f0c5d28597176500ce019807d0122092c0a995f7044e56ea048cb1f06be2d9c1af807d06720244213880f0066031c0c980b91aaa357c6278599073502e6048835f00fa0ce4213880f03d200cc2ce80b91aa62fe462682e71aba211c1058d6081731d44048859d06be01f419c8427101e07a401980b9188e2f6c1058c51108e312c16c82e30bd630ac60b8937238e08cc4bd982d0f09082e3cc85cb07fe5c8205cc59d06be01f419c8427101e07a412180330416094c53882dd05ce0b4c65e8d511a1608cc42391c704aa09446a68d571a9e0934331964107fe57dc18c897104621cac4a18991017218dcb0e844f0b9a15446a4425386be01f419c84270b3a203c1cd420b901e0e6c5fb4193818e0d7c03e833903d651dc2da8091084e203c0f4820b0b3a1d441cf879b038626244c1898d131625d4468889f126e064c18c876b06f2094c2f58bdf2c82301a129c09106be01f419c81eb03d2109c5f082e7181e211c1298c1302be53da1bcc3f706f1064e075814f2426064a105c2ef06be01f419c8427101e07a4121820b1b7e322460483f702a60d5c3b8835f2bee0c64104876b1b66198cb20897112f22324459812104ce36a4044855b1b11082e04880c70b320d7c03e8339084e203c0f4820b18222f8c1cdc0fd30dd082e048820b018d094e12995f68417054c019835f00fa0ce40f481eb28ee16d421395f70416094e9f297a2841716640b88175267a006c01084a7094203240598d9f0b96171c27e85010ab6211c6d740c781220d7c03e8339084e203c0f4803328ee031c6ce8da51a8a300c63a816104160e6c66d82331b4259044b889912c1e369c42382e71b45082e40782e71b46211c6d3960f132e53da063c35f00fa0ce40f594770b6a0244213880f03d200cc0638c711b362ffc69d874707ee05841cf879b2582235446c82dd12ea263466c9641038608cc11140c781220d7c03e8339084e203c0f581e9006651dc2cd80c71802350c1fb8161073e1e6c960910311b259244c683190e8a070a063c0910b360d7c03e8339084e203c0f4803328ee1d1c06383570416198c32b8253038658dc4c44253a8ee0d7c5368d3d1a7e1dac129831884171d1c2cd880f03d258fc4b88973132224c40e18bf50416211c6a3839d8b960ffcb0e420b901e166c3a3963f12e624c40e182e71a81070e1cf9644818f2f7462283f702c20e7c3cd954d2c8902461af807d0672109c40781eb03d200cca3b809116d6031c0e18b83163a2e8c5d48b390e8e58fc4b889912c1e2eb442382e7174d070e1af807d067207ac06387b316d60244213880f03d2090c01998730386211c1ce820b179a0b9c5a2420b8b2e082a1cecbb505ce2cf2112c78504434d5c2f341c38f6661cc40781c316362e445c28b8d07fe2c620e1c7b330e60bbc3cd822116422edc5dd8b3d07ee1dc41ab963f12e223444c888c903861fda110c59704422c9c5ea85cb2e3e583a110c5970f6661cc105c78501fb25ec49b85ea818f2dac048835f00fa0ce40f581e9084e00cca3b80c701fa2e3c5d58bcf30e6211c59440fd908221345d38bcd17162c945da8bd10e96172cc2740c783d62c7c1738b4681230d7c5b38fe106be01f419c81eb03d2109ca3b8091238e4a2c58f94451b1a61a42da839d08be2cbc59f8b47162a2ce432d8597017e2d0c423855b07d617748514093a6ae17a203ec03328ee0d7c179924130ae372419e8405286a619c07e8fc103d6082c03e876124d61574b888319109615940aa946f0b6a09cc049823304420ecc335958716bd024e1398b55173a194432e8b4280fb082cc3381eb01fa50d46e4840530ae4904a3b835f163e024c03e849d093e031c11280cf0b6a61a4c2d839d08be2cbc5a38b1516720fac2cb80bf2145031e1af9477006649046e4833d286a619c07e81eb04162c7c049807d093e128425180c7080a615c231809124463632231c35f28ee00cc9208dc9067a50d4c3380fd03d6082c58f809300fa127c25084a3018e615c3b5962b0466088427c8b2284432cdc5b482cb16a5031e179846d288a2e7c3b5822524c617bc231409386be09bc9158093011e02541168221018e118433089df005911864ec802c818f2744016407d963e082c0f594351b92101419e985728ee0bcc2da807d288a61a46c680912446031c1ce845f165e2d1c58a8b39104e165c05f92df2155117e33182d316e10e765b982d3168902460488c69178102460488b3f0c922d02048c6570cc62ef203ed8671f8207ac58f947716da16d410580fd286a3724202833d30ae4904019835f04662dbc2308b87012213dc066807d08be51bcc3b83b30cae2e245e5839d16b92e1e1af876b2c5608d4a3b82f3044a5ca425584ad0ab651025bbc4a52c011186931843108c208925b7c35f0ed658ac11a8b6d041607aca1a947708922e7c937870f28352db6a1a81eb041619a41af815306321ca427f864096ab4cec31f8d930c812c8e92082f3045a19a493185ef1b2618fa105c20b163f054c943420b83d650d46e48405248200cca3b835f16aa))))) (q (q (q (ReplayFast.packedGroup 6 0x70ebf38e6082771c3c70540b186520cd413981c30276072419983370162381c6f5860118420a9c70986950e761cb43f28def0f72324a058c69502761cec39680d503fe088c3f282312fce394c73387b9016108c6bf38e54844704ec11182a71841088ebee953483ff0354bf38e5e83935b6c19a833306520cdc70382611bd5070e194833504e6070c39f872d2fe61adc90b862683871cb439f862102eb139c9c9413b809e5b02084d7e71bbd02c6199832905ea0bcc2138e55082e34bc69b82ff072e39440d48b988127175c209813110121ce42a8408f8de6201a019c08f00660f2c1e6835f01264c5405881091119024e019841b03d2094c0ad808f07960f341e781532c22024c3bf85572bb605d422f813b073505d6019841b2bb6023cb0881e904a6056c1e583cd079e118c16c82dd0735024e049808f02a658441af80330846106c0f4825302b6088c1e583cd079e05d40e1839b167a2d145a388272705070e0e182dd05b22d645b08b6308c6209c76c95da83870b7416c8b5916c208c45b14175ac22108c20d83cb079a0ee41e7838b02ea04ec20d83cb079a0f3c05582d908c6113caed413b85ba0b6409d4175873615140e180ab027738dc44f4093811e0d7c0a9888d046a58440198423083607a4129815b04460f2c1e683b9079e0e2c2b080930cba04ec0e180ab06ea05840ff81c9142a12840ba82331c420c7c616437597be2f8c20e8be083930e2c0e180ab07ee07fc63c8a15191204843cd837911ae22940e485bd06ea4e5c1f286dd23c507fe1fb81ff18fe107463e4231904e40ba0e1cc1f183a08c45ec413b838614341ab82dd0dca19b409d8bef02c219aa09dc79b104e1d1c5f5878b02760de2372cbe719aa08c4669450d85ba339c66f823117d9070e06382dd0cd6070c6738cdf0a1a2fb20e1c357038519ae6748ce10a1a2fba0e1c79b0e8e1e244b8897311a224c41bc81c30b362faa32ec54505ba32ec6608cbf197a02242cd88271f2515166238c17189a313c055841d904e166c8174093883a024c5a782dd1665107658a82dd162d024e177841d07ee024a20ecb5305ba2cda049c41d01262d8416e8b44883b2d8c16e8b46812710740498b3b05ba2d5a20ecb9f238e1072049c1210e8e151459e88270b8e024c3c245458ee202241ab878b12e2232412192412bb6177417d8e048a1b0fdc0ff441d883a2cb41678b2e883b0b4c16e8b4a87f710cc217849f0b6e14ea193c7b126610c862038808863f100c64c950484572e9c5da8597179d088e04785650ed62dec28141c78f5247ea0c9c4f30121042e7ed900f03023f1a047c2230ac6088ca8d810b04a6064c01983cb079a0ee41e7838b06be5934335808f0ac2155c0f4841b0846071c115831f06420fec5d98bb90d3e0c9c86f43fb85ba0b3c1fd8827177e2d145b9824b24810fee5e98b4716ea206c125924117ad0c8619083278dca4dba191c29701ae3e92190d037052e46f218fc3cd0eda16f417d88090e720c82115d79d16b22d6c5b18b5316c2209c33080932a19071eb26831f0b360c8c121822b17d632f466e8ce702c20fdc177879b0eee04841bc88d511ae0c9c4528357038e307c05f824b195908ae2cd876d01564e7c115853b0e72142c40484e50bb508ae2ee865d0eda0b749cf853b086614341ba822b04910dd65ef8c790b9a322a191c76d2bb61ccc190d39f0a750c7eb26831f19d230246d483212482576c2ee8dc30b9a6142190c2dd059e32241258d1c863f0c7c190818503023bd470f80d52bb603e47d4431f863e0c8c1fb83ff07f634e46af8d4b1ab2358c6888c6d2482471c4b8824b1ab6250c6278451267d0c8e191831f181630445fe8bfb180a31b433083f512e22fcc4a191c724963032190c2f3083a302c6088bfd17f6301419088d506e90c863308975123631b4a86832106ae17945f18545239e1144606441d85e6107469c8d5f1a96356409085c70392228c4ba891b18da53cc1ab8451189e473c6ad441d83fe36b46d58d850cc20dd446a88d712ea2294636950d064217940e441ff8242171c0ff42318b8e05841fb812103ff072445188a11236234c2a1871b06f1023e01983cb0446546c0ff810b0eda094c0c9856104621c7caed841d02161db4a8d8eab0a0614ec38a850d09ce023c27e471f8e663aac29d466b80660f341e582232a36593438f815b0cd6088c12980330796155c0f4841b08c64904aed8be90bba614238fc033079a0f2c111951b2c9a094c71b871f03d2106c44fc45f2bb51c7e1e683cb2c9a38dc0ff841b2bb507fe02481fe8cd7088ca8d825300660f2c1dc835f05e619ac71b95bb08064de4aed8fb50496035497280491e0119ae1298193052e034c06b90a71f1e07a49e7465da0661edc81b465b81fa543231bc4c1088d147e4bc8973127e2444307871f0a3d179e66b8dcd1fee4052111c25300660f2c1e683b9079e0d7c0f4841b02b6054c111844f2bb6118caec845e88c7035c06980f91e31117e78080d501f23ed2227c7251c020c6c06b93151c6d088e0ad82d905ba0e6c138922b049656ea03ec22300f90b66c29844f05b233a2227c59d0b3633621cdc44f0736166c2cb8b38889f31d46448599168d0fae413881519f90ece6e5902b05223fc21cdd85f16790b662cc8cda84d3160c2bf80e884a700cc1e683cf0b6a) (ReplayFast.packedGroup 6 0x9b4263873f0e5a0ccc17980af2462489431481091c163a4445d8e7710c6097c17f8391186e30f4213860306e9042605881ff03860cd4194826d2462131c91281090df219e40d48def1d2e4f4475141a98e7e1cb43148335065209b40e4833306520bd41798391247e109c1ba884d0e6a54d416c8b7f076230f2084c73f0e5a18a419a833306520cdc17997d92f423a547528e791d820bfc3038c3c815f0cd405881ff03860ca4988826d098e13a437c873b06661d0419b80af2a3e08c4012805b0212033415b827b0962094c20a8427010206c4423858f226a17740e4846d0a7a0bac24088b9116e253c47c831f083a5e840d48e94883b11547678ed12e663aba18fcea51d324d547514253889e02c40ff81c304a60c7c7528def08be22ea18fc33503fe070c194826d083a0c7c62f441d83fe070c0e44253889e0cd40ff81c3065209b420e82e504a5113e39d872d0b5a1faa20ec0b103fe1be439d833506660ca43a083371d4a22ec7428679010254e40d8858f1cda3a6c5758481089d042605881ff262208c419a80af2a3e070c194826d05ea0314bde81e70cee1cfc37c872d0c46072420e810918ae5984119410983920b5c17a82f3185e30ac6148109071a3a9422fce991d0a5f04751441d83920cd439f86451c163b9c7778ed108e618c497582d718b108c6057833503860ca413684e90e7e1cb417a82f32fa6032496e862903ce08c40e48a0714162824119838d1175070e263873f0e5a4f3cbdb806b282e0114a3481e725ba0a8c314823103863a44a9a8e8c8387070c773860310c5070ea9a81c284630cd41948a8705ca09bc50c422388f65fea0ffc335066602c416486f90e5a0ca419b88a10906088caf48545095208c40ff97a10e264a8c243865c83ff08c437c80b108c6228424182232bd21514254833506660b2420e81ff0e5a0ca43188c31195e227c38986b72546347c3318d24883b08c437c80b108c6228424182232bd21514254833506660b2419482f505e651a4aef841d0c6230c46878d0705ca34541e884270e26213445d83991a4d107611888a1044657a419a833301620b24bf58ed084631be405884631142120c11195e90a8a12a4052833506660b2434a871508be138411884c728d2107434a873b0e5a4e3cbf781af0fd63b247408e990f7a12ec2bc8a4f298d10763189619186219b41728d25109e3452118c6950df21cfc39688a32e6608c43108eaf083a18c438f42318cf23aac118935c9147228c4a64231897e12ec11848a3921657340ff445f8d2a0cd419982c91146117c02293c92d79228e34a873f0e5a188c74a82610c0230ba254c33506660b2417b82f505725fac1448ed52fca12a433b845f29f65f7c7608e9508de5b0a2a2c8a1044657a42418335066602c416482f705ea399472e97eb0512398425494b529f63962111c335066602c416482230a8a5fac730454581aa088c19a833301620b24bf58e0a8447143445084830162118c19a833305925f7c05882230a8a035408445458162088c34a872d0e7e188c0e48545185d088e34a872d0e7e188c7328ddf1ca619e4be094a71cba088c72c48a181621cd244fc0d31c851c7e05886f908be0ae427086790dae256c4a780d31c460bc471646e5835e5492241c33309060cd419483371cbe03547034545857203547074483890615142318335066602c41648eeb1cbe5fac15c8e8d0e7e1cb43118ee71d563ae43038c2f05ca344a2a2c0b10a8a3bac15c8e5e8a8b120c19a833301620b242a280b10dba5fc4c1046dd88461c522a2ce8d0e7e1cb4199832905ea0bcc2138ea30e2621343118ee71d563ae43038d231a1a0e646824483abd2118c0588049083a5df435b96bd09061512335c2451699197632e866b1956346c35b86491a2d19ae325865519621adc690465d9a3232bc69286b70cc2347a231c329066a09cc24380b108c515167758e5f1d9e0ae4c10946902f654e49c88aeb1cea3a0cb278eda8a1b14346ef80d31bb5143606b80d51c31118e19a833305920bdc17a85050511117e72480d31cc9113e45d93e71d2d107602496c087cb3a1412f8dee83530e2c34a873b0e5a0bcc0d881a90fd63b5c73c87bd05fe30fa1bac2f505e60e4491f884f06ea0f941cc839f16610f9617a82f3186a0ec4599439185ea0bcc1f283912fc10f9617a82f316620e34599439b8b361f021bac80f05ea0bcc423884d1952313c61f8ca519120e5ca468b4712e2079c4c8960f17c50c7e17a82f3186e0e6462142d998be324c64d884f0c923292129c2f505e64c9417a82f307260e9461a422388ee472a0e1c6071d7104262fc833506660ca419b8e070c0217fc6f58df300ae5b02058c2230e1e02c472180d3038502c6387822301620b6408441ff9c62034c72e410982125f9cc1041098e5a1c44273873f2fce094c18f82a1021253ec31041099d5607fc0698e4d1c5a042471341ff9cce07fc72c431f9c46034c72942d986521cb438892a30e1e088c058873f066a0bdc17a820904de188c97d97e70dc660842438c6a84a75f9cbed4233aeba54d475c4231a77e38d2111c0b109ce131c95041ff9caa04262ff873b0e5a0ccc19482f505e60e2c3dc84270fca35c469a838d1ab102c638880b103fe376c069810883ff035406b97e71c3104ee9c98e2c816302c409d80d50e1e)) (q (ReplayFast.packedGroup 6 0x3cfc01e817b0dba3c9429b8f43097a13a45b1859b0b2a1674b3b843f170a3d143f884dd11ea23b44b189090ba606fc066899d056e3d0431886da96c713a45c18f3f007a05ec36e8f250a6e3d0c0c78f3d097a13f42368b8501562d8a5c2c1d926e52d8e7a5880f2d0e3d142f287f12b72145c0a992cb022a149c1e783cb19fd03e65c18f3f02f61b7479285371e86063c79e84bd01460a5c0698f0f085637a46f38b631e964f8c33c894d28f23d140ec80f903e607bc20d815096c713a46f48de716c52d9e5c28f4902f61b7479285371e86063c79e8b831e7e00f45b38502970b1314c00812697071b7402a8f2496ff092c2074537ae622dfc5c18f49256e3cf41498de71bd214dc79f84b90986028c297972f2f1a4f0c86185b31e8a2dcc2b88b851e961c443f2876728a92e1637c842b0cf2137446585e124123d1a5c1d2b71e7a0a4c2618b7f0e261c3c2978f3d1e9a105c7a580531bd2379cb97978d0b661f6c35d86b51e8a4a249d387f10406334490d823a96ff56140934537a57e48dc29b91d096eb0abca284b738b021e842dc4b71861a0a84aea4b6f927a57425b6cdb91b7620a46b44b6b8a565c6a5b4c80d10a11b7606b817d03161b747a180c101a6417a36ec0d702fa00e4075817b0dba2d2cb4584c316ce44d40934b679bd2379c14b846d09023d1c79f9777024e3d2c2748b63858e2d6e1628b569697130c0ad84872e7259ecb0492a1013e07dc28184a7080a5d84b1998228dbb2d2c05d817d031205ec09384c316b622ec0ad8487254207dc28184e70db92d6e86d84c317024d8c25393c32ec21d943f087c91cfa39ec0ad84870a46027c281976b0e8609d435a980c9697130c06b817d007206240bd8b5b16963c3c83192a10fc25a525a5d67b16952d7613097a69697130c89a846d2b0a013437c84e91e8e37a47a48b4b170256a49c98f3b1e963d0479f82610c6212e4301894a84b3190c92d825923a92d6e79e967b20b12d5ea0c94b92dd12d56318979f22f12d4eaaa96990a461f325a7c2a126012d2e3f09083095e5d82232c77f0efa11925a3cdc11b8620a46b74b4581e60c0a5a0c36906d615b259ed7970225244e151820112264b8a59dc58b2ba12cd6200840325f52cce1ad836304792cc6256802b165f10042018288965b1c4c9894b29893e007c05a4b27964a0abc05c4b258f961f749984b2391e6480c47a85e1031a1ef42d384990d412c862b987b728bd2c7e0dd9524963b081415d94bc96371d9c18c4b1981ba15e428e942311da23cc8f08885240654ba58bc7a125fd2c5619c832b04e52b9612386d31271041608295f6825304a4b354a4f87de43324ecc19922bd265e2be96148eb315cc3ac499589761edc970984c931b5e44362498b908a201a1bcc79b06f1262612588b904e5260e1418285040e0e040ac4891a6d2224486c493d8d260e049b7491d89ca1614258491789024ef248ac915172e2e6c40d8b92922b24545ea8823176d245640e88351775244ea10823e92231a24265955d0402187402b967091b3137c15c87f10db5234e26291f891730cac164463b80f618ec23448a5855652f2451c57309761a6c3db85e5289e254a450c7bd2ead227e03194048f8312e4a024759814a5dc23a8c75105ce0b945ca475196860ba459a471f965a021457240df80a6037a20ec3b101e610720a3c74b028e245c3c4466d86ce4a8a32ec74b0a0e24f2207c40f2d7119163a983a50601188e1d3926929d115161a48759284e0e8c48a885f0605148608f814487ff17341ff81472c3a12a648e8994827b022c09e44838ec25832231c76106c20c6a099c1332ac9048e091803288bf1d5c109959104cd113e1e494a4883b1d4418188c510be244c4c685210e361f021f2d83f25121b121c8c1bb2b8d0c7e00d817285b301349a14233866a0ca413996bc815f1204281404d809a0a2c8a280af009a0a2c19a832905ee0bd414b828f07223a42057c04d05160cd419482f705ea02bc16c831f0466388c1c8d7db050e08c4256969704e508ce026829505161cfc396833506521d0426395df04e608c40e48e850c4602dc90b981703763a1c119853b1cd63a2c28e8c7286eb013cc21431f809a0a2c19a83291d22390c11895df04e50b66bf6804c815f01341459145009a0a2c16c8e43051a131c05788ba85b30a4402642318e7e1cb417b82f3046e08e402b862083ff1934159413b902a4e32058ce0701ae38f2026c1ff009a13a41058329066a0134139872d0e264a8c199873b0162201c17a97d72aba4514bf181c90d76109c09d81c31c9904ee62e938d102e20a44178dc0809b07fc026813b1c8603040d4c0d71c1504ee0ff80b10462013409d81ff016203040d481ff009a04ec06084e927260b6419a833306520cdc12942d981ae37dca5a8df284db00f4bbb425381ae381a09dc0b103fe13a47248e3d046238c4a5a813a84631cd411141c381ae384a0d4c0d71c1d042606b8e02809b131c372804c815f06bc05b404d866a07fc0e18329262209b439f872d05ee0bd405791d9242e0a1c02686290cee04240d483e51d0a3a5c3038c2083530cd4194826d02121cfc39686290df206a46f58e8727a23a320d4c1a904be378cbe88df283530bcc6108c150c0e0bfc738410985e6382c74888bb1cee097cbf440af866a07fc0e183292622) (q (ReplayFast.packedGroup 6 0x40320e3c6b50d7a071c5b1c4a70a01071e0638ba108da0e3c11a804f003e00bc35986bd0d6a1ecc2fc84b107be609c27495e5175a12d40e38b62975b409c8168dcf20352d8e25a844111da23cc47c920326422eb20e3d49d046a014c024804f0d661af435a81c71dea13fc5dc8bbb1f91071e0638ba108da0124027802f0f6614740c684891e06071c05e4489896a15cc2f295b8818f2e84236838f00a6013c017861d0d661ecc2fc84891c9a40647278fd5205e147425a8b3b206e15cc5d595b9018e06345b195bf00bd2cee00f86b30d7a2eda244c6bd0d6a594c0518ba108da0e3c0298049005e187435e86bf0d6a1ecc2fc8b3b085612e4c2488ed11e623e49018bc51f263ce47cd818b0a3a15cc24494cc978b11b40688501170213a427190bf2cea428259dcf7d01a2140427490948f471e8c59d4bc38dba4abc86e4bc1896a56e25dec0d71ee52eee8bc8fd29773139c2ebc5d724c61bc25dbc91d09ca1e84ae84bb59e5a3c34af88f369767412c8bc9054975b407481a95f11f6d2eae25a954321b12e9e65185c518f5145600c801b0a9214542538466974b212c3364ba18d6a140a5bec5152ba1159e3bc8566967b0a4c02f47c981a23dc2333d08d212a373c849463f8d6a1af4280438f8d7a1acc00f838f0b0612c427492490cce1af4359801f071e160c1ef86bf228a1f2430a82c9068218fa375c0d32735199e35e838f0d7e45143e48615067a18fe94e94be871f1afc35987e1003a5e4211ac6bf228a08d43cf877b00a608bc027801f0d661af435a95d1123a0e3c1ef84a70b1618fc9cb9109067211ec93141c78e1a071a31fc7d70faa21040de88c70ea10f7e27384b0846b18fc11a838fa83e492211ac2350d7a54c211ac63f0f3e1dec11a822f0c2a1acc35e86bf0ec61ad440483332ba20f7c1c7463f8c7e13c4c1d463f8d661af400f879f0ef657f49268333123a57421c7c79f0ef6014c027801b04124794b87928929a22034a0e880f0fae1f54420974d0c7e06f4463866717420e3c9398b7c87cb0ce4320910887bf104419c801f08da24741f283df0c8247d21efc01909da119c28793c4838f1f2c35986bf0d6a08bc1328c23046a185435e8763228a0f7c1ea8c5b059a2cf46198411038d0f7e00f83df18b619b464f86eb1946101c0e3c1c729c51bae40d8c84838f007c3bd8807038e53721efcc23082a0b341ef8c3308122cf440386eb29c6161492a4b3d882a328c411977e91b7045c59e960a8fff236c6c78c8f0cb2371231fc3390ffe18fa5d1c4bb2a4e472c28b85f925c2169a160c2c10d1e0a24141837d05692e7e34486c0973b1aec42487e8973723044ba87870c020c025ccc4d9268d2dfe1b48b7e907b1e7c3ad883d0fc90e6e3a3879907352e5e3d287ea88bf1d743104325907e4932182c58909e65b1209ec34d0eae084c332830508be2314192885d02792e56202840301992e4e3a388270f11259e1a680ed0ea60ec44b34b91810a54425c7c11f0de92e3635f93ac971716bc91d4b89823e188a5c3c16b0816113a5bdc3d92381235e1b18426913b1d745bd4191ac42064444e88d6970b3f147e54b83a86e53aa5b1c5e521921b747f44b4da18e1b747ef478ba4fe1e2a067d471019d19ae109808b0cd52d061a6962c928b03cc07789ac8e2f1d5c1098b4c844308843c44635928a18d237ac74d254918461ad83cb084d18360a480328beb1df412b83448baf1bc412b86f48b2b132c22445378bea190421a802c890b1204b32425189864c2a124c7130d85082e8c39835225104be30687170c2103062f2825080e3056c2438537013e012c90a8503009a01c45b193b9013201248a185052ed601b4b7a815b090e027c02592150a0607d429b804d00e22d8c9dc8099009209bc19f848503de131410587132b1a15a4213855107a20f54395873d0c4e5962038c48702b6027c02592152bd201c412796e28097121c0ad809f00962d042818569025e1c4c02685052ed614dc0368595018104be19f96e3025d0306bb5809f2d764ee48a196f48097121c281804d0a0a056cbb5809f0a6e01b4098804b0e56567427e820b098e5bd409880492d7601c40ed85508097121c02582490a06175c427813101812d9e26185b08183056c0fb84870a0a5dac0369475090e14140ad976b00da03040f185958b2a0a222ebc15b0096121c2818249109e07dc42188490f261c4c3888131009a1414093976b013e14dc80184e515d6524c89181d1221e151c13a96bb277218948c785f7037a1d0c1c087b08493121c025850302620134282812702b65dac04f93f30a6e01b42b785092b3a4e4c9a084fd16ce14ec24f8551008e463c0e8910f0bae09249dc92df229e21442278288809704c424385030a0a056cbb5809f27e614dc036804b0f2a15bc284959d04162d9c9a084fd0126154429d849f03a2076c02382490e2a5cac4bf811103560e241444b67a1b64f2c29d4b63824e0ce4199833d067607d498b84070ad2262439585092f2526262a8959d0bbd15a62b492c30ad91656200840b26e914de3bf96e0824f129cad640f997063cfc215817b0dba3c9429b8f43097a028c5b380f91e9a1c4c3888f491e8e3d2c14b94b50cf2034cb998f411e1e2534ad394791e8903e65b380f91e9213143878595024d174e4c492488b2b3d2c7a386f91706) (ReplayFast.packedGroup 6 0x4bdc8ec95c5243e1aec02f82710cd25b6c5088a15143628842cb91a3236218c48da461f80e20c8c24f84a50a02013427e846d038612b4255801f08660094218863f2a724c9c9c892f723b2571402f92830cd2035430f91d5019252dc0e993a104f207942a887b10ad61de48ac87912661187e82b90ab08fe4192191c42f00e23df419180d720310c8e24f84a50a0210bc8cc80711efa007c97b91d92b8a462c02f928304ca0c8c5c0919d0f7a28841518270871f19e4bae93b0838701c40e1838f0cce145c01284310c3e1acc8128f0b207a410c23884d90e0618c48bc80d511f624047df88ef12c6475421f82b7091e1b5a359c61f071e01c424f842f003e10cc2529539264e4e4497b91d92b8a13f4280853b2506017c23685610e2a1c9c3b6921f2ac209c433496db140e28841cc8a088cd33ce47a6847f1f25199e01b80411e1654e479c461f838601c400f861f00be571431f461f87160e3c0e18071093e10d421784a509fa14045c0846d0df248bc30f863f003e54e497b90f321d643dc3f485ff00de2b3230fc1c30a2e01c400f863f27224bdc30f84b5284611fc88e91190bfe2c8a31fc0251e1603549a98fbe8c3f00947c980d526a642aa23fc17f0c3d0e3e0e18071093e10d4217801f086612942188f7d203254e499392f723b206bc27e85010a76462c941805f0abe1da48cc826506462e048ce87bd159a2b7c510864925562b52191c01f23e21c520e1c517064619a40e1805f0d6605ec1c741c3895606ccbb08071086a10cc0e187cd01ae38520e1c07103850c8e334863f00e20c8c06b817b095a127c2528f931c2a384c0c581851e723d3429a838326610c8e01e863f00e212b401583230356066406b8f931e723d3433396830516556c23f43238c7e127c2529359007a12e428b8071093e00ac25295c313a223dc2b088750a0207dc0f780ad009a108414583230dd6035c0e98b1d1c2a57e231fc6bd0cd20f7c01e84b900be0e3c28b849f226a11b4ae188f710ea18fa35ec17b0a2e19a4359c4b9007a2cf4056886f11e2199cae1466980e210bc06b8f7c8ccf127c25293588c7f2cf4056461f896a010458c461d8ec6188222dc4b92e810f7e03886ea871f06240c1818f07be034c1c743df831e060c0c4801f004a1294014952b222a5bf4864438f8956127c25280292156415c734898520c9033e9bc80ce846b0624af641c786fe0aa4a8e416faa1250a2073c4c50e266002068d47d2a1d031e17c80e72ba1030e06186b50d7e2e848a280c70f8608d400d88550c7e214c2af855916f9030e06881c7174211b41c780530092013c00f802f0c3a1acc35e86b50f6617e431f84b107be13a4061817b08f6187cb29816f276612d422088ed11e623e4901845b0ae6169c28e8ef522f23f2222dcf0322f24072061c61517421acc00f86bd018e18fc258861d00920f7c22d84e909aa212c35a86bf071e11b406881c70fae014c117804f003619a44638173037e490c15b847b0c3e6194061887910f623bc47e86672be2405ca118fd28ccf3f24a11900c8187553c061805d1dfd116e22d863c8c7f1ad435e8b6281a3071c06387c30fae0e3c029822f009e007c00c861d0d661af435a80d10c7e13a425880cb0192602ca5b81cd03a6163c5e181bd0e821d4442584250bea19a231fc0d701a2012430e80d31e29034631f80c70fae2e8423686bd0d6a1ecc2fc80d103165a0c28e8bab0ae6594c14980bc81a317e40178ba108da612447b88750c7e12f406387d700a6012406880ad01ae0a4c79440d18d7e1acc1c791450c7e031c3eb80530092013c00f86bd031e231c7948e6f0f4612c427480d1208d18fe1c7805300921af435a863f1e5e0344c00904c8c7f031c3eb838f0c3a1af435a863f1d663ad433384e9308d199e1c7861d0c7e01247b980d1211518fe06387d7174211b41c78049005e17e425c984911ee21d431f80ad0526484a31fc6bf0d660e3c8a280c70fae014c024801f0d7a1b740c496471d3a1e8c25884e901a261820e3c38f00921af435a86670c7e071c7c6463f8cce014c024863f01ae3cca31fc6670092187435e86b50f6617e431f87c9300223723e4c18b0a3a2eac06b85731f29199e06387c30fae0e3c029804f003e187435986bd0f6617e471e90291c7e3f3c80990052ba214740c68bab0ae6247481840c7974211b41c78053009e00bc30e87b3018e199c71e90291c7e3f3c809903d0a3a122459d90308ccf035c0638ba108da0e3c0298049003e00bc30e86b30d7a1afc35a87b30bf23e347bb8f331f4212f4c24818b0a3a23cc24492031f2a1394a2641c781a2600485240c7974211b41c78053009200bc35e86b50f6617e406381c70c7e199cc2488ed11e623e49018501170213a427187c9176a2edc0c580d117652ede5db917901a242a25dbc0d1212d2ed625c80d1176a4c8484b967f21512ed684c967f21611f2625c8bb50f92062c9908f1b1f023e645d6c06524011f267c88f192be23dfa333c0c7038e18fc11a80490c3a1af435a850109d2139c27195e5175a1f2406886668f931f248444bad9eea3dec6e78f708c7f1af435a9652838f0e3c029804f003e187435986bd0d7e17e48a281c709ca2cec25897051c6e387c7178589037e456c71041c78d6a18740638235009e071c808863f09ce138caf290171b9e)))) (q (q (ReplayFast.packedGroup 6 0x23c54a849524912a562178eb91d7610cc3c8cb6f164d1b260e1833995222a3c40a8a84859b1b24047842f232e070c3c8833914a22a3c20b82cd22a20aa451c4791811e10bc00f80252522149cae29715303e404a364d37b2dce1eacaae4339885e009425286c905720ce2364c1c3148220bc5234655811e10bc75c8ebb0386288432a8bc514164a8c20b875d17b2454232ac70f1662070c32a8a23100e1c9c9518bd08cab070c40a8a148597100414442b1886a10c49558641065a0b2c51082b10386287458c8653904a287a158c2b108620b2c047842f1d723aec0e186c924da2f6219cc0cb211d0ac621a84310c820ce4196862d011e10bc0e19151084e0ac2165c62d011e10bc75c8ebb03862c9459d91510563105c4c5408f811e0ac432986550d761e4421a843115a628dc31e92ab0dc6287c1658a4c8f230ac432a86b50d76013404784ad093e10d4015801f094a10c43c88663152a1dec3cf93a3164a49c411f8bbb179b1b8431e4bbb893e10bc00f8bcd14652a5602681c3152a207440d898b16762ae25bec23f2dcd2cee21a84310efa19045928a99865a486254ac43508622b5c9558a22931710d42188a892556282a3c8c6b5009a070c21a8431158e1df431e86410dc22c941968339159e109c40e8a868cab194c158808f086a10c432a81c315a62b544138ab88d9310d4218863d086a10c495586e1143e28844088a228ca70ac421a84310ca61956387863c8ca749ac3bc82b1009a023c217802b003e298432986bb0d6a4a5c3ad8b25047628cc50d8ba5041e2f5c5444653811e070c56a865315ae205455c4653811e2b541588653151219b420387270e1e262a329c1c3105e2ae2158c1c30e1a0ac21f2c4ad086a129421883e48563070c59d808f086a10c45688641066a0cb419c8b19152a2a2c2138b250f61023e15886c90ca62eec0e1870d03860ac459d86c90ca618fc3168ac915b22a2c32a83631532023c3c88335253d023e0e184ad093e10bc25286c515b608a4408962904de2b7419c824b011d2cee25684a52a922df23c8c6bf290e127c2528b25308d18fe31f8b3b15b1194e58c8bcb06ce2a2c3298a0a8d930ac40e18bdd0ef249ac4e88b1917961e443648bdf17c6194c4168a190d7e28825f1cbdf15921afc56d882f15752f7e323864d14392f761588a94977719243238ad8952b070c54a8bba97970dac58c4bbb8e1a2b6254ac1c3106611e641a8aba85b71dec3cf9330856311e416d82b101724a5c54a8b7705c22f6a5bbca8d0c922a1a54ac47905620b6c05c929717b62a54015801f047e18b41e7898517962ee2158c47903861aec5ee82b08c8b0d243224985892a4a445bb42b1952a0abc15886bb05b611e40e1870f17762ee420b8bdf130a2f86038921a97bf2f7c547848724352f7e0e187bb17c22f7c55e4be18956127c217855f090e16c45de4bdf951a20549488ae097bb192455b882715992f6e51b864914612f66256849f164a0aa43634a9585b6283e0388270930b2a1c3258a7e85b711e4015801f05b61aec4c2864d0cae19645658a9524d6157c11e864d153e2b34255849f085e2adc2d882610b2e44a24c2c02b003e28643258649141e287c2af926b047a281c5088a210956127c217801f005215942d88a1511b6269c2cb80f121b90b6e23c804d085e00ac00f80b90476261416d8a190c92287c3bc926b24b22c945038367042a282c5ebc3a1223d0b6e3268657159649641b382db150d2616518864d140511e631681c30d6e1ad423c8bb7130a0b745e88a2097ab03c48654bd1943e2f3e4138a1488f31c3c23c4bcd816a0e561ca8ffd051a3fb223cd47d0d6a1adc02681c3095a10bc015843308620ebc5e58bb908f22eec147828707022f34ae891270c6244c25e6c42f08623ac43188ec29797007c14991d917750ebe51c8a37104e28ba1d4c43508660ea453c8a8f074220745338bcb15c50ea621a8433075e0ea44088a5714d62a445e5c76b24a92f1646e8a20977710bc218900d0c62405a5dcc42f0862452c3189154976f10d4217802b003e543c3ae8626976b159404b4b7d886210d431e842f1d623aec76186310e022b42068c02b003e03425b1d47d046d2cee32b8a1c8d93127c21a842f0866599c31386c8963312b424f925925461d7436049d186521cb4951487b90f62b524c2ca371466195c50148dd941620a450f487b95a620a4544445188a245f2425c1c324e2582c3cf86bc8cd319a456d8ad910522a2a3d8c7b1157a2b044128aba8f9312ac01481e52f351ec63d88adb10622b7a3d8c82b104e2b623d1c153022d1d4652e882314d11af635e882110662b8235eca9110322a32359c08b138119a63348a8f104a2a32334c833105a2b7a327c185220118fe3278653143d187e37c97448ba71d9c11e4479803e11e2191c49f003e02d41e880b2842f004410b41c3886a10cc01284a5086201c40e183231f123e842e9863d1f4e18c455c86eb23aa0324a5b81d31f36587c2a88ad70b8a2aba2e9c02526a61baa191c0d7038710c424f84a5086a187c31e85010df20c8c0e180710e2a18fc72790251e1640f4821826529aa18c47fd8a1b0ba6199e24f84a50a02013421980250862475406494b703a60aec5bf92d1303518fe24f84a50a0213f438a8431086a18f42368323038601c400f95392722) (q (ReplayFast.packedGroup 6 0x262618789cf1312070a4b2c30f139e070c4b289df131320d44eb4965861e273c43d808f038610d4219877913ae20dc41189dd13ca24ee02687cd107921ee255849f0b6d0fee255875f07f51bde0428f608ba700ac00f87630ba51af6256802b059918fe24f84a509f90ebe2498288861f070c2558029061e0c8c31f889d075e0f2c1dd83d302ee12acbb0842f003e00a435e929b02151af64f089df104e275a1d7c6f7011e0c3c38a842f0c7e0c8c0e184ad00560ebc35e828326de1b9c1df8608875f070c18783230c7e023c21786f7113a01342558435086600a44e483af077e05dc43d8ebb202644343e68185230921ee51b8435086224ec955812f10f524ee21a842f14662f6cac190d4913b12b4015957490f7280c3318a308def0c3c256802b0dee56540e1863f0f61212e256802b050d1bde31f830f03860f4c3d8463fae8a0d9c92c830f0c7e0f44217866d0ebe127c25585b9064600a41dd8177003e49ac08c810b13c2023c0e188630f6e403c0388bbc8c7f19b43ae926b061e0c8c047842f0056007c11f863f2e8a1af6696970c8c7f49ac336875d0056007c11f836724b228e451897450cda1d7c1b39259061e023c0e1842f10c61edcb8d820a87cb10d42188bcc861f023c18787150c7e1b9cb7283670d7a0f941b2835b06620cbc02681c30c121fa437684ab086610c42b590c303ce2622376c4ad086a10bc015801f245e4a749a894d28d7b070c00f92f70fd2182231fc43508622a64320830f011e1c541f2842f10c612b400f8025094a032c37b8407263a109c1b280970c7e1af404781c3085e007c13280d7143e28549d9882725ee1fa451046bd804a1294065808f0386127c217801f1ec23c543dc80d3276602cc97b81e70fd227fc05f8a508c7f023c18783e5003e009425684a50e2a10d42188a990c821bdc203842706ca025c065842f211e03547bb43e5886a10c495589850e290c3e047842f2d9a070c252830f07ca2b6c98987e887cb10bc252931317910c3e047842f2d9a10d42188a990c822b448a8830f17720f9446b430f97be18fc564875d0cd90ac65108a9b159a6094533412f886a10bc015801f0c4a1884187823682172f0c085408f811e127c5c0408f825e0ac412e808f085e007c01286bd211e034c06a90131eee51a40f580968d7b0094bfe812f05620974047842f003e009437686bd2aba5b94b6d8365012e3dda376c84b011e10bc75c8ebb095a00ac01284a504f21bb4592952b2f211bb613c884b025e070c256849f004a129436280b9113a1bb4a9584930c111bb6256849f04f21b1409780b9113a070c1c086ec909704bc201808f085e3ae475d81c3095a127c1648a99164a0aa435e8bd90d8a0e0444e86eda6f6182235ec4ad00560aa414346098c121af4562881115811af640d882715c5182656f8ae1102a2af21d4c3b9050d0b7e3b2853a825f04bc154887b05620ace16e8a28825f21ec158812f14520b7c545825d011e070c256842f0056007c8a8828d1d1a543c11d8287151a1ad41b883a8825f0acc09782a52c1621ec0e18a95151d0b5621a84310dc64722097c2b310f60ac40478695038610d421886bf0d762a1c54582d50e0a1af45208209025e24ec4a1896515121bb430442b3855621ec158825d038612ac24f842f0056007c52b82b30d7e1aec543823d1516084c16a87051fda290489882792612034c83442b390f6295c158825d038600ac00f8a8f0566212c11e42b390f60ac40478bc505662a1a5e2c87b151e070c425c6b716dd1af60e184ad086a1294179960b0cd21af435f884b0ef650c25ddd7af041e084452f4bb7951e070c5b7ca8b10562a12359c6b315352cc65988b3b95c6208c5604b31905e205c5624b27941e2c6656f8835158121ee17282b087b30f64bb2479195ba208c55d46f1942a20dc4118a1d29e2288a329ca9110362a12304ca91103e2a1224acae1102e2b7a23cc49508f22b6224ac833106e2af21aec41324990b361df83d3050d0ac60e182cd06ba0ac4304841506ce0d8c24a8653144118260e1866917962874505882d14410ac61ae82cd0562023c2178eb91d76070c256849f086a007c252802927462c948a88417092a1c148cb86f10f3e49c4a0087911416295c54083690c1226c23c8c42f003e00a41b18365140e28444d38609822e4aa224aca1d06c62a2a1aec08f085e3ae475d81c3092a0d7459286bb0d6a45443c8841714510d7624a835d01721824364d47d176d18260e18609152a20a41708a368c132a3c1708a3886bb125416682b1011e1a540e186b70d920dac1ae887b16322b7c5668a670e9a17b43044b19859a1254364836b0386283c54aca8d144b209c5424a0f905220bc55e492d937e20a44d846098c1224b44b994f88d93070c5058a21105e285224ac2cd03860d9c1b18a1f092a2f3c51044958d761ad43c88a02859b0ac4047842f1d723aec0e182cd164a454420b86c90d761ad43c88a03145228cc4c284952522465c51286d314751e46047842f1d723aec5929151094a127c21a84ad274600ac00f828d1d1a08fcaae87a524e11b260e1808f085e3ae475d8b2522a2105c92c82cb0cab2a2c546883115090b2e256802b2dca0b2c21342cd83860b3458c87b0859b1954387808f085e3ae475d81c308660b345078a950d92105c3c89150952b) (ReplayFast.packedGroup 6 0x12ac24f93cd0c950f5e1eb8965020a023c21a842f0056007c22f94a087af1d441eb42d18a3e1a720dcc02b003e2d8c11f410581a2259416881052c1606e4231410585a208444b2808f038604144148b19025f070c1ed8494820b0b441088965011e070c0978105092b1d9c93d865e825f12b4015812e820b070c047842f061e19a44318adf0f720b440688965020a24b424a88dd085e007c01280970ded12560d695dc85a308440e18495164e125410881c305a211e2192c837106a2b62168c1c3042212544b280d10cbe1dec2d78325011e10d4219804d0f9a0b4441a8a650eba085451b81b105691d7632f849f085e447c1c68a77297e124a168c1c30cbe53c455e8a470eba0b4450a475d811e10bc43181c3086a10c49558ab90c92105cae5465f8cbe2b1440e8abc8cbf20d44118ae0892b084404781c3092a1d6c32f8751107a1e5450a882314451d5610881c3252e287441b8a148ea31de4068843508661ace4e887cc8cbf12543ad896501a20c942fc8211011e070c217865f0e763a1c3f283dd1775197e3ad8779086a10bc21987cd266220f43d287510426447c1c68a71104629ea24ac3250bf2125432f82b107af0f5c068465f81a212ac24f855f0b611256192821101a2259404781c3085e20bc24a851f10c61ee452e842f042606cc88f451f905e20b455d44958422070c41780d1142a0f5e255849f0c950c9610880d1011e070c1eb84950eba0c9224ac42f0c4a2b344148aca87af10d421783d72e46114655b883515950f5e21a84330ef21d7455b883710462b2449d8ace864b2b344178ab6855b10bc3124211811e10bc1568625055a03442c88965061e023c0e18435086610c45438211009a114454785af150a2a043aa83d714164aac9e68a89151a2ddc40d8a910ef653c43e68a410cbe091c52b94f912e2147c4a18215127228a4365832525120ad4b3c981887af0c3c5438451151e023c217821110c6013415680d112ca10d4219849507ba0f5c3e68bbb1d111256187896501a2114454785af15021d5454282ad0b22197c52b82130d662a3433184948d670ab41878451151e2a1432f8a570426084404784ad00561d6c3f287a505120b54544864d1d19197e187808f03861d9cb0587e5151a1e7c40d8a9088a30c3c0e184511529191e20886e72f491146187808f085e084443181c30f720ab40688965093e12942288a0b254209c2228c1b3085e447cb05821314ad08464b2830f011e070c545845104222a3a228c4ad086a00ac2198a85103e20c45488a8d0eb620f492a8988855b2594015801f08a2191c32f82ad07b60f7411f465f92ca00ac228801f0c8e52841c5830f150e034404784ab093e10bc43183d714ae08fc3ab83dd0cbe2a34325c7950ebe16c21ebc3db07ae2a3c34f8a288c8f0c3c0e18647151e192c54a465f950e082421a802b003e10c452b823d2c264aac4618a89127e19242f6860e8c97191c22880d10956127c015801f0b621d7cb1c87950479191e22880d10b222594187808f038616bc5428a810c8e2a2c40f8831152220f45464647861e2a1c104802b003e191c54692972edd191e3aa830f011e070c40d8a910f3e0f943f28a890ece192452b84958a3e53e2228c0d1011e10d4217861d011e10bc255849f086a48bc2d842ad861e2eda068c96501a212b418782ad0d662a3a156c30f011e070c21782ad0c4a2a1c10587b710c6465454586470cbe262a156c1c3061e2a54217808f086a117c0e1808f085e084443187b71b2e4614935830f0056007c54394a1047e0974156898b201e192c06b8a7f090e3dca108c1c3061e2dba097c3d7164903464b2842f0386023c0688d97025e0f5c1e2845105420842228ca0f038508460e1882f105a2aec047875d038620bc21788630f6e44a41088ab714ba084c50a4211895a0dac13796e72f0904be0e1882f105a12b4015812f08a208441b596e705050846047875d085e125450e8a3515921a7c108912e892b023c3ae81c3085e218c3db9129145e2cec34f8bbb143104be21781c3011e365c015801f092a04bca504495885e070c0478d97095a00ac00f845128fa2c9411f4451838620a43d9830f095a00ac33484510929034625680d112ca1ace04787e907ba00ac0a1c3c9050d0346068814288a3114414145558ed618a2228c4ad00564dec3d5828682872c640e140d192ca2b44068869d02860f5cb0541438d3a299c0a18795011e1d74566842f003e00a43af8aa708a227045dc88db01e2438c30090e088a310d421784310aca15749558a9b15662b5432584508287299c047875d159a1d5c2178a21042644a40a181c3095610bc2528ac10aba179489581e50bb5050e217843313822ee42aa875f0a762acc075811f0abe1acc0a14bb9938210bc00f8029154e236c5ea475d886a10bc3ae469d811e10d4217845f0056007c935823d1582070c41b882315b62b8c3ca8727258e0b5c52840d18056007c34e80d124d608fa5c0cadb106e2b0234ec965011e10d42178b3b0d3a1d763ae8628967712b4015960b164b0f04143469d95a22b3451c830f011e070c256842f0056299c1d08215225e447c34e83e115b60a0c1c092c716752b464b2808f095a00ac3f4875b0fc61e944c4c3dd050d2596187808f0386273c4b2898913be275c417882313c227943ad879f0fc5))) (q (ReplayFast.packedGroup 6 0xd6c1dc842685a3070c076882714e205ec24f81c301da209c256802b094a0e7c42582890806184430487b114ba1b9c0c8852703de589c2ad958c83230d3c21881e9012626dc5c78aaa81db04bc0ff84ad00562a34570840701da0d6c30883a9084d03b653281ff151a04bc57081c30f6203b41c58399252229dc50f87ab26f60b4c52640ed838607fc546812f15c229943d88753003e00941688191137e0d345a0830101da277c44e9291143e025c12f82611ed106460e187b1157a07fc546812f15c2101c255849f003e00a41b281e903d6109c4fe817313be16dc059859b05da29dc1fb8161169a03ac0c842ed895a00ac17642d1838607fc546812f15c21ec420384ad005622f446882d1137e0d940f481eb084e27f44ef837914ee0bb63d583bb26f60a0a168c12f15c210c4168811d023e27f40498ab085a3231442e88bf038607fc546812f15c229943d882d1069a0512168c34d05da10d4218807f010a287c1b1929125562b4c13987750486092c42c8a4d12ce0fd44ef83bd14ed04be0e187ef025e1822158c4ad09560cf42008326825f070c09782b11026205455d42b195b6207c560412f825e0ac42b2855f13821564560926b154e2acc53385c5023e03c41a688eb2f12247a158c30f025e0ac454d412f861e070c40a8ab70f32070c40a812f0fde1dcc04784ab093e007c25280290e9e0ce42b2855f136e15649358a9d0b622aac2ec8a5d022e141c07882d121da43a42e68b2b13ee079c4eb4339838620540978339153a1d7c336433983862054047843915250b4617686030bf6554c1d3412f8fde04bc0e141ff838610540ff87ef025d07fe0e18b27038607fc18782d083ff070c168833915c60f9456a877524d6299c176834905622a6c2af8aa703fe1e542ac85650e4e2acc4e092c7023e2944a7483ef048e479a0ffca67159a00ac00f8a21047a07fa158d26b159a023c015801f08da10e4553875f0f2a08f41584339838620bc24a833916620b449bd87270f2a0eba19cc4950672070c417808f086a10c45988a4701260fbc555877707c651f4935879525562adc52e875f15720bb41a48a9d048e10e45498565136e047cad943e383860b441d78b30867312540e1882f16620b4452389f706720ebe1d78ab7061f0c3c36443af8bf22854015801f24d60f9411e8a5d03fe2ae219cc3ef038620bc0478435086251f4935879525562adc52e875f15720bb41a48a9d0eea091c21c8a930aca26dc958811d23d10c3e35b83da85bf10bc219876d0a75084652e80f3153904164a28a5901da26ca047c1c3061e0414047812f96620ce2068c3d71522207c545408f842204bc3bc843508661acc097875b05be03440bd808f0956127c217801f00521f943d2817701660e0e1c186dd1ffa05fc7ed4383a1a643140c18fc6842304bc3ad82df01a205ec04784ad093e10bc00f84a50fd21f8c1c1821085bf0b7c09780d102f6007c01483aa820b04bc935812f01a205ec00f8029020a0eaeb188118820b0c3c1d783ab14ae2a3c09780d102f6023c0e18435085e10cc43d8d9707c649543af8a810b3a04121d7c12f0eb6274416d43ab825e03440bd808f038612ac24f842f003e00a416f83af0ac616e408c8451105a0eac43191870b3a2a8a228c0d102f6007c16f8029025e0ebc2b18119093e12ac2dc842f14ce2a9c07990dd0b322b021d7c3af01a205ec16f801f0052044443d808f038610bc41683ab10c6438c53180ed13790eae06883ab085e192c8e643af81a205ec16f801f00520444187849f085e270453380ed0746434c1f1925f1d1e4d2c1d742dfa4d604ba168c51f170104be0e182df164e0b7c06882d1025e070a168c2df0ca611441684653892a0b7e18781c3151a1bdc1878a8d0cbe023c0e1866905b61d8c3b38a8705be198c324898a88a303440bd801f0052194c228465f83860c3c248c65f09211bde5128a8e8ca70c3c0e182f30ece0b6c32982f30ece0b6c32f42df81a205ec00f802905be114608c852f08a11a763bd879f009a4cc2228c0d102f6007c01481190eca0c3c04781c30fc61e7c32f865285bf0344187808f085e10cc1688a57069e1d3422887e9071653e44b988bf168a0b7c54044518386023c18780d10cd211443294669885e013475e870b151511463cf877b02f612ac24f93310eca16ca168c1c3086a10bc219883510660b443b2853b0cbe2aec3bd879f009a4a72168c2d108a1192e068817b095600a41d781771d1e497a228c0d102f6127c217801f0422023c3f480d102f612ac0149512875f10bc0bd849f003e0842168c0d102f6430a108c0b3021504be0bd84ab093e10bc00f80290cbe2af43bd879f064a013499887650ece16cc08c8aa514ca1664082c0f321b903461688211011e070c21a842f01a218843b18b2681a304bc1688105042225940e1802b003e08f411f80d1164e20d421a8431255610bc1ee84511572192420b915081a304bc082802b003e08fc168821101a225940e184ad093e192c2d783dd0cbe2af43cf832526f652fc1d7464b85a2084424acb270385117e21a842f224904be04781c305a22594108812f164d0f6e21a842f08bd0f5e3c8883710422b12168c2d1020a023c21a842f0056007c1eb845f04790f5e1eb80d112ca06b424142d183860f6c108825d0eaa0b4408243db81a2) (q (ReplayFast.packedGroup 6 0x276c4ef89d308c2165c32482248e9f012c0a0841f08461c441b1822d026a211c427849f094a13f4389843508624aac219874f0ea6154419f929e8ea72abc55a8aab1562291455689f50da619242e591b88e9f12b40158283094a009406584ab093e007c01481e72c6602cc2db89d52dea4584463422d895a00ac01284a52f4a09e4064952d296e08b209ac04b0e260504427816b0846107c42383630e2212b4255802b004a129429e85d9026a5e9413c80c92a5a08b60e987852ce505ae21a842f0e8a1d1c3a78621159504d625280250196012c0a088470846213c1b1843508624aac0268753026a53d43cb804b101e08b40b58ad315c22af452685e92aa21e6a09ac04b0e261c4425584a50282211c29e85d9086a10c4955884f08461d4c05e801f272261543af84ad005604d4b7a475f885e10c476f8ee11dba3adca5a8ecc8ea71d4c4e185c5136d1d4e0cd804b101e1c6c4b8897b132224dc3a98ab9158a291c3cc879a8ea7012c40785c50b8e17ac500859b03ce27920cdcae10b8a2af209ac01f2722129401280cb0956012c0a088470a7a1764211841f0e26013401480bd0ea6079c0cd81352d76437c3de8d9e845b26ec4e189b7045a26fa3a9c4a5004a032c255804b0282211c29e85d9109e0d8c407843508624aac026849f0b6e1d4c0b589bb138608b44db416b823e05ac38d4753957a277c2cd8d9e8e370d643c4416b92e225ec4c8924f126e150c2f4871b15722b143cd8a468283012c3888435009a12b40158433004a07dc0fa816b10a21dec20981410b7a52dc3fd97a50e861d143a994e72de60a0a3a9c04b101e1d4c3b0875f0f1225ec49b85e9150a1d5616b8a468283012c388816b10a207d43908755283a05045d8476186b20d44546475f951a1d7616b8a4c8ea726c44df89af13560e4c527414180961c4c21a842f0e2207d4a6887270c4250743bd843125560134125864725ae5e541a38667028226c44df89ad2d8e26ba333c7530e8e29920a0c11f0ebe0504075842f0866148403f86670a761644025880f0eba1d842f58a848ec3047c025880f085e10cc3af8521028201fc07582710cce082429d85910eba17ac55c8abd156e29743248b788ebb012c4078935126625d446887890eb91d56025880f136a2aac5588a8306a21d1c3c4897112f6234449b85e90b7a50743aa8a6e82d7012c389804d095a12ac21a84330ef2210c1ed877306d61de40fa81f7009a12b421a802b003e10cc205816b0f561d0ca7387612de62df414147ab86d6127c25284fd0956121c2ac82730bb20cfc3c2c025094a495c0f1824b01951dae204955c8ea3127c00f81eb016508b63a3804b101e10d42178751132625d43c295a10c9226b44dc822d0ed6189a3a8c7990096203c1ce89a50f3626ac3a88cb70d9626d42e287f28f371b4ca804791895a12ac21a843310a209e43bc87738f1e50ea3afc04b101e221c44788d112fa58d43aeca8d14ee1d563cd83ed07260dda3a8c24b19dd1c860ff8433086204c4b56855083ff07fc0258a8e8def012c0978ae28ddf007c0128bb501351b264f7839913d91ace04289b88cd7281c1d28a0a87ef15fc1fb421d807e08721f1c29f07c50ee60c683b8838f1a240e3466989762c8232fc4331239151607985448ca712ecc26464b898a60f21cfc57d073d0de601c83788c7700f4c24439d902a0e722fdc4d1163d17ce27197748b9b0a9448845b9896e4df22b1c24b3089153e261939c8a3f1304bc145078eb62e92276c4ed0c75125620396f080971ecc025445188f617ca201c8530a9d0fee01c973487ef1ce4a62421d853208721f7c0432add0f9625a952087c700e4baa43bd80ea4d121dcc4bb27750ece25b94a2875f128c7b543abb052485a1d4c4bd240d0e7e26196b281c359f40704379853e5d6219dc4b72d390ce625d9394856310b4b6c421585225a9a076c1532dd502e6146942a81172eec50c8a07042a280a025c1ff038612ac24f80ed00962a144158a8b027a02e42db926b011502e6076926b03fe03b402581c3150a20ac545813d14ae02e4045413d861e2a1c0478563150210e42b28a7e8117295c0e1882b15160c3c543808f003e00a44d8808b1502045c2cb843901e229fc2ac90e91506180c5c4408b861e2a1c21784330ebe157c29d879514fe03ac505808b027902e60ff804b01da070c542882b15160c3c543874f025e2a441f28a890956127c2d881b30336158c3af855f092626c43ca8a7f14d60d345058659073219aa025c0ed025e12ac21984a50862012c19d8333080e101420082b108362b1453d8a010bbe1d842a88a69156a0e648b5404b81da0d9c213801f00525d1405c83d10c220eac19183d101da0fec1dd81d5025e12b4015828905520ce431f8b2b0aca04140f7804b17090ce64f282d18dce1c520eac4ab093e06cc2db40b981da2ca418780b9025e12b4255849f00560a1c19383bd05da06e42db89e5158a28ec2cd83b2832312ac25281d50ddd03b60e180ed104e07fc0c88a84828b1dc41ac8145110e493c39088c88323070c0768827095a00ac01284a503220b4430487b113ae101c0f380c917621b9c164828707a22a62168c1c30c121ec44eb87ab081a0ef49bd86e1130a291c1698a148323070c076882702f60b4420083270c121ec452e83b103220bb49b643278802) (ReplayFast.packedGroup 6 0x108c8024033823e5d14427824505a60b7440781ff009a0254255849f085e00ac00f84a5042604bc16f823b0796089406b80d5010a03bc4db8a4728ee00ccb5587510b620cfc1a1812503d64ecc0a88faf1f763ed4c2e8fa881df0b74112808501aa035cba2884f101e07fc24f801f004a129418183170f7a401407790808633079c0644317893e007c01284a5216a40e4077c0ef01910c0e32d89bf029a00ca112c1ff0956127c00f8225016649dc2d882ad9f3a3da43de8f8c844b07fc255849f085e12947bb84fd1f3a3da4782846d0f7a116c7c6421383fe117a097c80f159e2adc56583570e8e58fc4b88979132222cc1ce826713f207a4097411fae8a213c16e880f03fe082410982ad023e089451842ad901e5d144278213041207fc21782ad0c4a2eea156c42304125d14427880f03fe127c00f82b501660ab45678a5f156e2b2ca46897113220e7418142ad84120ab2181c1e713f1084e10482dd03fe025424f801f0bf2084c16f808b14d22974532964112e225cc4c88931073a27b418180ef05690c0e1c583d10736273216fc225145e28dc51d964112e225cc4c88931073a27a416f838b079a0e6c4e4422586b6127c1e582b5244e0c520ffd7450e261a54ba28095009607fc37b8a21080e0b741698a3914a2184435b82d514ce2b3456a834b04261d5c32685ed048a182c4a0885f116a0c04133838b010a08941b289c085df10d42178ad315aa2ae41ab87470cc62e4c563897308be48bc45f8a6115420e9c18083b10c8a26ec4ed81eb15110bb6116856a85bf007c014835b062e0c540f3876d044f18340894225a51e1bda0eac03d28a506463a68134828b19ac510413f886a10bc313921f0c4104be3598a188243048450e82e51515048617382e91415047e21a842f0aa9047645d8fd72ab103be0f380b2812b5d14255849f004a1294090863f01de2acc04a811d1382158c2b096bf019629445608aa7023e07fc0f481eb13fe176c4f085c7017e1664851411f908e0b5c547411d824218fc0778ab3012a047456f846d086a10c49558ad5004a04bc0ff8a8f101e2b0416b8a510dce191ca5b811f05ae29442088359095a10d4217802b101a50743938797050e29e41f69577159a1d242f686490e361e2c4b8897912f601fc468893f10ba09c432d837706f658bc104847f0c1d04be04a92910716101c4238363024218fc0778ab3023a2b7c1ac811f026e1dec21a843125562b5402684ab004a12942b581d5025e16f42ed8191296e079c17683450c8e278453c824314a21bd41fa814514ce01fc94282de825f211c1ac811f0eea10bc21983210a4e497c39386e714f214ec52882ef07ea03ac12391e72c5d04762af856510862a9c4e081ff24d619b49488a670e4e0e2c07883210b7a541a04ac12101de2acc31f804d086a10cc571812f101e025454783f3023a2b7c3bc855f0aca1e3c5608aa713821d0c2e2811f0f2e23ac25487f6823b2b8c097878110a102560908ae3025e03bc559863f086a10c49558ad5095612941b1884f1582176456f85c5023a27042b180950e2229443698751206a035c7cc411d8b8a04bc407811f06b20474290807f04e6090c12585e914a224cc36983fc823b047c443888f249e25f42a187190e3503be31f81210ab615642a989c115be2a9c1ac811d00fe089430481c32c7a21444bd885d2a0604fc4ff80ef03ce2782112c11d00fe048431f855b1382156456f83590aa62a9c112880f108e58f4390897b2c3627fa112c1210c7e15642ad89c10aa62a9c08e807f044a299c21881ff01264a441e681ee844b2b7c3a58359158203c409f8889111e22fc4be830320e2588c1c5860925222a3a08ec1210c7e156456f8553154e1d2c2ad89c1086209c4104822514ce03c43118135023a203c304809313fd08960a08271162a1dfc256802b044e5cac125828282830cbc19f8272826b0d3cac595a08243127c25284fd00961c4438984ab026a0da42b28563012a05ac58a827104125afc2ad856102a60504428812107160c643ae822507e2293c0f289ea86330824025880f151a2a145208a810b2e17ac49a82cf118228a4b09822714ad0486255849f003e1294014812103ca02cc18c89cf118e05dc9fc941c86331d74112c04b101e0d4c3c4897b126e0b5c025880f148e290c4e5859d0bd5048625584a50bb650744068727063208940908a8315620e9452d422593e227ac4fe86c9149d0486025880f02420ffc2e385e9044a24d45528a8112ea0d4c3c443ff950a2af452e83a5874a0fc2112c04b101e23ac48c891b117e24d42f48a850c8a29720a0c04b101e12ac0148847084607a40f5875102e6231c4f289d3138a0ffc4ea4135828204d424f84a509fa0d8c112422d886610c40988550844b12b4015828904964a7a09ac04b0e260504427816b0846107c4238363093e129427e8711101e10d421892ab009a12b4015801f026a08b4112938127220a0cb7a8229044e1d3c5578ab5136a2ac452287990e36263c3cd474f886a10cc3bf87430aa61dba112c04b0e2205041b1841f084608b43898435009a10bc01584330e5e1c9c3108bf10449118625584a503a2177a112c04b0e260504427816b0846211c24f84a509fa203c21a8431255612ac015801f004a00a43a785bd0bb2177c0f38553016616dc08988c713ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56840e1883f12f6279449b85c50bd1020e7ec808281df2a0c2e28a90811f03bc51140838066012c0f994592ea2273c04182e505ae0b8417489c7139627244ee836904961aec0269257068a1c943f54083895a00aca99404b895a00ac5978125009600cc09a8a9d011e2aa4041842506ce070c40d8aa4811f023c09a90c30066210424a95370fd104d609a8033011e0584041c083084d058600f8029275504d6047842f086600cc3b2853b250e127c00f80b3095a10d42529745009a21345f0842706624e8c376411f8eb60b6a083cb87050d04160838094811f00cc1ea804b093e007c04780b5244e4bdc04a810515525d144209282820b2a742528105109a4e12082c1c32506207c55140958eca02aa047d745006621340e183d50096023c3b2875b153a2a9440d8aa929e24a4452182d31421023e019884d038601340f381eb07aa012c00f82db012a4a1c0558a9d1552206c55293cd061e1bbc04786bb26a1023e54e81c31552206c552808b0372023a055c42f086616bc29d408f895612942ef8a9d136627cc5548a110b96023a04ac033109a0f54256802b032a06b40ff408f810a3d5a025c0330056025412e804b0ece0f3c943959f06b6023c0d69745109a4a0c3f486b50235023e019804b250e145c00f8029044d012e0199745109a007c28b802900960464861849f0166187c04a808f026a041408f928306ca02aa08fc08f00665d14426801f0a2e00a402581192186127c059861f012a12ac08288c702ee0e14213410584ba12ac015801f00520efc1e98177046e047c860408f80665d14426808f003e145c014804b0232430c24f80b30956147409a810501e607a44f68173118e2d341df816114a904d60199745109a145c02590c3012a05ac941813483ff4a0cbc8416b87a604d616e89c8825f08444eb404b8066020c0f5974500660f5424f801f03ce012c05a92f72505012e047812f2e8a04d428e84a5004a032404a825d003e025c0268033093e13f40b5808f07aa05ec256849f086a10bc00f8025094a00a42188a9903fe3c046ee93a31e0e141c78285370bfe187402541ff81a612e423684ad093e10d42528de11e320b749d181d51e3a17fc78f416b81ae03541328fb8826b129401280c9012a097400f8097026a051606b80d51f5104d678680d31de904be28b801f005207ac08b40ab823e0974015801f046e145c0148119093e02cc01280970156273493e89a281570974015801f046e04147938fc3010a02ac4d4411f84ba00ac00f8237086a10bc04587630c521ad4531820f1469025604a811f101e00cc256802b059a0d8c16541258d7a00ca08fc033086a10cc08f8a230ef61e7c24a9745009a1b8409287431436250c3b1875b0ece25c450c8a1f140e1924a7c41258d961e7c3bd843508660134a7886e10e86281450d87630eb6091c50c94ff143d047e0198095142a206c2838a1e81df03bc2e589e6812b00cc0e18083909a5d12025cacb0cae2b1a019c095003e009499180332e8a07fc37b804b012a288416982d114a100ce01981ff2e8a10d421887110c7a020c172826504c2047c544884f05dd047e255849f086a10bc218864d0cae047c56f8abd159648bc2d88aa50b2e3dfc3188f90823f213c1ed8a8681070254019808314160b8450182d7140a10c421a97450e2218f450d880f03fe013408f88430f21047e5058a21085e287c0b583530c921e2450c89730c4a117c45f8209140e05141804083812a10c421a97450e2218f450d8a21101e07fc217884f142a287c0b58649143248bc312845f142208245038597069e107409a89c701e207ac4d3403381060254ba281ff0066288437c849f085e007c252871109fa11b408f8f9d1f3e3ddc78e867901a65b0c78295f31d19047e06b80d5216a3ee4ae292f721021ef48524083812a5d140ff8033144228544cf86f9003e009425280cb01920adc388811f045a284c09280d7010640c4ae292f7017a46a43de91b6810717140418a23108e282a092c42f08523e747ca8f9f1eee12dc2e285bf0b8619e4b7f93b4823f0094a5b40ef8b7a17141168a12810716f41168a130b8a288c421941d143e28241f68393219900ceba282d30066020c52382d51571020eba282d30066020c16e82e5101e03bc5258a41108e213c5298a4d0e8e58fc4b88991073a27ac08f85bd0b8a08b4522411f901e10d421895a30d9618f2077c80f2e8a0b545448a33108e213c56b8ad30e8e58fc4b88991073a27ec07795ff04f229d2077c5bd0b8a08b4557408394a20b5456a403380665d141728a8f109e2b7c1ab880f0f1a25ec49b897911662b044238ae3024a091437c849f085e129438884fd08da020c04285e9138217142ad8ab281073e7c7bb96cb04cd00ce172880f2e8a127c2528033108e210c5428a8d06ae1d1cb1f897b10ba24dc27e85eb0b2e2a042a98561150626c40428520806700ccba282e505ba28a41698a41009a1e42019c24503fe5d1404a84ab086a10bc015801f109e047c019866701de0e2c09287bd01063a34156823d245e2d9a041c2dd03fe5d1404a808901061be4255849f086a10bc015801f0e223a3411e85f9245e16c48c296af235d04960ff8f9d01ae035418b40efae8a213c40780ef21f229941ab927881df127c00f8025094a035c06a80ef01660c8c18c908081df) (ReplayFast.packedGroup 6 0x23e0e1811f009600cc00f849f010602d405983dd266a02543f587450eb61c441728afb015209e4082878912f225ec43e89370bd2023c15182712dce01fc19580d901765e92082ca65020a29da04ac11f020e025208fc033003e127c041815b0169041eba28033003e127c04180b501660f745ce811f020e041453241078f4a02ac39d872f06a6050c4b8897d132223a416b841905ca041a08fc033003e127c04180b501660f745ce87a501561e5c21a8433004a12942188a7714aa29ecad089710476264495587f70b7a17140948a6e812b00cc00f849f010602d405983dd0fd61d6c04a8a65020a29dc13c875c820b0d24570838d29da238c4c895ff2c1e16f40cd81b913f902563a283530f1225c44be899111d20b5c04a80ab08320b94082872d0e4a041e1c68a0714d228f4b078b7f13d9041624f84a5147e28242b184fc812b00cc24f801f010602cc08282d7016a10d42188b8704f2089495582e51409022e025803301a2047c1084083ae8a04840e18083006610d42188849107e04bc04a808b2556041a0a1c1052b421e243a58a58820f012c01984ab08660094252884b170e07d42ef810502520b840bc40ab87e60fb453d408b812a00cc041804b095a00ac04592cf020e07d2045c083024204bc04a808b015600ac00f8237038600cc41f8849009612b42198025094a050c0de817708c21c9c3e7814529ce07d414182d5025204740bcca37147628ac4f48a2d06a6051a0a1c02b095a050a0bbc083024204bc04a808b0156070c019883f109206f42308177028b020c0de84ab00521f2417681788157007c01487a2811700ac00f8237038600cc41f88490eca02ac07581450426022c0c88acb146e2b843ab83a119c5084e21a842f0d6a18a20a2c2e1144d02560198435085e084c019808307ba1aec15a8209025e04840e1883f109212b4015801f012a174c11e8b970fd64b3c144879705aa043c0a282e5143d05161a98227048a05144bc823b11662b5c5118b91138509165678a19153e08ecc37410f821e02aa0a2d641028a286a11dc3f312e226443fb82e5011d089e1728a14812b00cc04183dd0d760ad4104812f0242070c41f8849086a10c49558b7b012a2af45628ab714ba2ae41a98649028a49cc4b8838d128629c45728279148d02560198b7b086a10c4955808307ba1aec15a8209051604bc09081c3107e212402580950f4a539c5cb8279247607d43a2875d044b009425284330956177c09483530f1225c44c88227044a0b5c529422586a60fcc2e282250ff22a843698a42844f0b5c52242258b8a051c3fc89fb0da627aa04ac22506a6025452f8a73159e0e34a7692612c2508965328ae114ee0d241c694ed11ca454a04ac3530e92025456b8a6114ea0e34a7688bb1736239a04ac74906a61ecc21786490bda05144b8897912e625f44c8893f117e23a430585b9044a2954ae780eb012a1f2453683a7135d089621483ed08320e344d08a690f3a57fc3fa85c90b82531a097c121038600cc41f88490106012c21a8431151a2a4409783dd0d760ad41048225150e089c9558b7b1512295c5bb948d12e225cc4a188d1117e2b94ae78a4101d609e40de8a6b02be0fe43ce837a844f012c5438209038600cc4248a8d095a00ac00f85d3047a282c5cb92cf06ae590414489b112f20b5404288b32a222a22112c033086a10bc109c7632aed04be0418033095a00ac0a1812103861c4c09081c3025e00cc256802b172e0a1a097c04b145200cc015801f0ec61d9c3e987cf047e047608e82952e150486041804b006612b4015880f02421244108820f025d084623c86548243203c041804b006612b424f875b02424f34a3e80d10f3e1f8c95387e6824300cc4078083009604840ff820f00960acc505420f87ba4a0a0ffc2d705ca1bc450240d181a20f5c54241b9845a2ac20bbc713172d05ce1168a6e82d716f411680ee82c31e040258033092205dc16d8831106a05aa0adc6bb2e8904bea7882828107012c0fb804b0066007c0148083025e1d943e9875b0ece070c248811902c205cc4e78a8114ae1664079815b170905ce192883529e21d720b0c04b092200cc5428abd10662aeca788754825f020c24f84a5025e05cc0e1816102ef012c542803309222af416d8833009a2aea0b9c04b150a0e2c0198435085e10cc40787d7024a1f1c16d877d0ef22b1455c8abd07e60d4c20c88e712ea05143108ab6828b1d243248786825f020c0258033095610d421984a5086204bc0a281250f8e0b6c3bf877d10a64bd40778a890e223b3476e86311dc105160258033038605142488a8d05b620c40b5c04d1515051624f84a502c104be24f84a5025e070c0a281618aca13f20a2c04b00660c9434e8490826b1de43bd8490825f020c02580330956127c21a8433094a1f5c09287c705b60d0442992f509fa1c44c2282e505c2023c3af4125809a5d12041c4ab0052020c0b98177009600cc24f84a502b607440e6815302ba08b458d974509fa15842b28125026a2a1452e812f074605147944135809600cc09a8a8114ae166407981451e5d04d60b08135106a070a09ac80f107e1c4c5cb8745026a2aa45348545156905865528a650a8a2ac209ac3530f1225ec4be893711d217a42f594ed0b8a16641d18d30824b012c01989cf13ae277c4e689d5106a)) (q (ReplayFast.packedGroup 6 0x163c395862682ef5b6c1308ef8820719443ff40ff8406014c1de9729047a05dc07f810304590d2e01680e98a2603a21a4c02102e10d0e28e846f096a550ca11433f9e52063c797433d830a03e2192c1532d3d0c8e18681ab2a890c662bf95d0862f0abcbc0430f8af25be2181c21f0d8e10243ed82c92f4a0cb408d4301a27a23ea113c687044d0bbe2c18160849b133c29781a104990bb62fc863a85bf00742ca42db81ba05fc07d42d583662d4a169c1bf002505363dd8ce8819f05740a680ce85a307344ec42cd831e5e1a109c21303ed0b2e3458b5285671a3c0a240fd8d12494c07e42ad89e20584347810e85133d443008f78850b13d416282c7297256da133c32b06290936c25916525925b7a123c2ab0d1247cc74f424585561a248f9898c8483065c97c423b85220a3445d422dae0e52b2077c4f101dd089e2c3813c844b1a3cadf422186fe4d9210fc68905525e0210dc3dd10ad084e1ad83148423068c833420f89e2552c97a41ff803652ba0f2c28d05fe1eec1db41c3814e52c20dcc381050d066e0a3858e803f007c5b94191803e2e0a0bcc01f162d04ae00f812a8247007c0914133803e04ca0bbc01f0499037e00f80de82e7007ca23416b803e56920b0c01f2659056e00f91f6828f007c3d04145803e537a0a1c01f293504fe00f92d8827b007c258402d803e00b209ac37d057e0a12097d543087904a6aaa95570f8a4a742d94125802a125cbdd821a824314742d0411f8f7a2e8a087d837050d041e13093f0820b010c5ae40fd8d122632078c01f2f7103be3fe85d681d7063c12040d9832a5922068c037088902fe00f9397286e202205ac0390dba02b2059c4c1090254c2055c01f09861394258934f25ea0eba04ac47b2b1d023e1488295223d022e3bf85668107092c379404b8dfe1c248d7403386961c5a015c4b72da500a63a38353043e1e1a012d497243a0cea00fc04b0066022c00f81c32e8a2124546804b0116007c0e1808f14ae1d341a7803301061f143e88a850b2210d4219804d107e1d0c3bf80ef0441007e04a804b0116020c01984350866203c09a9745009a1f3400f84910f3e0b6ca7892750ece290452b8a87151a10d421882d314164aac544871516ee17b412386cb0c6a53e200fd745101e00cc3ad801f0096022c0b08a8d010612ac24f943d0b65007e025808b00664f34505813d1362021400f8025012e02541ed8a87010600ac01485af24d62a0452b823d022e499204ac083009600cc256849f086a12943ea81c3026a04949d1408b812a04940458095009600cc0ff82d7279a1244a788a47106a293204ac0830066127c21a801f0866070c3ec87d10f8a023c09282db0e8602542d780b3015638ac06980d71cae37c43f68b4a815712ac25292f50ef21dfc2c880ab017e0e8c05a8e3b0a5e062473940bf93be27344f289d506a61d342e28220816b29a42e28a5a815729741d189d6812b020c86181c3012a023c3bf87790ef602ac52e8a9d158a2aac55e8349028e07944fb40ab8386025404780830b2200cc055835301fa050a055c77b0ef20cf40148105170e43ec227409581560254ab540ab8066020c3e287d1086a10cc0928742812b012c04180330b5e07da047c03301061f143e887d9086a10cc179874306622c6c047852f2ad5023e255849f259e4a32041c033093e007c04180b5011e0bcc3b38b7b05b6025405582e5144502ae04a808f0066007c24f8083016a2dec1138033003e127c04180b50166023c3b38095259e2dec08780bf01560b9450840bf85ca269a055c033003e127c04180b501660f740478767017e025408f87eb0f2e0bcc16d8b7b06a208ec83882e50066023c24f801f010602cc05a8b7b07ba03c450f4095817e00cc04782f30ece0b6c24f801f010602cc967804b016a2dec08783dd150a02ac4d88a8114162a4404a8a6a817f023c179801f093e020c05a80b30066203c107808a812b0d5405f899312ea222c838963b151a03ac241408f803e020c8f8804b011e00cc00f849f010602d405983dd01a22a4404a87e881a3012c00f849f010602d401987ef01b21aec06881c3020e215206cc04b011e02ac5358a57150a00cc00f849f010602d405983dd0fd2203c05f899312ea00cc00f849f010602d405983dd2b4203c454640bf8f3a0fe43f7960f0fee05ac4f840ab80962a14019801f093e020c05a80b307ba12b4255842f004a12943d28b8704f22e3406489f114822a1c05f819709262a442ef932b23e2172c84690af0c0e41ba047c033003e127c04180b501660f740478a5d069202ac0e19745173a20fc55e8ac50e9a1e244b888d101b229c413c875481b30e348a940ab8066007c24f8083016a02cc407820f05d22aea047c033003e127c04180b501660f74047880f104620d441b820f15ba5e3c56c408f8066070c0478095907e5d12047c0830066025404787270f2e1e94055810715f6041406c897112fa2644474841902420e3453487f72c1e16f42e289ed045a296a090ca7b0fee16f42e585c502e627ba083c033003e127c04180b501660f74078cb9d2e8903663c495a10e9204fc52f408f812a070c08f8033003e127c04180b501660f740258435085e00a42188b8b171a1fac99a81170eb60b5c388863d011e293451e8a49148626ac52580f10c920644878860721c1) (q (ReplayFast.packedGroup 6 0x4a246c4478d81aa3bfa275c4eb0afa04f2221c2610c0619d497784428f1706bcaec4263896e098a1aec35d0bb105ae272816a8f1313942ec4787894e4c4a3c2d38f25ee013c7ad477781aa3be23bac6311b051dce2ff84b72f551dc6b478e328b3b1674b5a43c18782166411b476189a2160c3b0476f853614740c6871c856713441594763852a3eba3b0c1a50b6d0ab610082a305590f860dc83810a8a08148b783e08ea760448438eac8c470a241308c808b133da43008f4e880b1a3caf143858b1204f208dc201054a1a24267821f0d8e1f6c08d431f8c4651220f6d3331eb906563a98f62825706942c1831f2921044e0d692470a5e054cb988053022607bc9108027080a04aa06cc1cd01b250bc0ca8385094e07b23afc2a90ebb1a24011807b050e5184a5e424789a6091a3abd55d249204fc20494388eab0a94aae924928e6050458e84092e550c6610f813f127a0c623a9c1a31e8103e60c180f88ea35a2c77b817f1de91b86c318185030e3bea324c2910c0e1922185c1bf2631037e029924902820c2c06f465daeba1a8a0bcc4d103624d2c8b687650afa13c40a292f50cba05e2131c26305360bfc370438d871a068c45d474f8bf605b23a6c28b2605073e14f81ce8c131824409881919f518662be81608c2706cc5ab408b8c26186429584cb0116536ca41474b81ba05fc17f88648e93057498b47478fe2257a390c7ad0e411d1639b93ee8e4f081c1414723a0b6060482447218f5e04f238ec7bd096a181ca4b871d11ea1264b51471d896a550ca4b471ba42e1c661458ba28173180405c43398f7a21cc43885e124065f5419c471785164d9a37bc293052e22ea37ac31d2c160c541ad872716d11bce15c810500ca18c42478b988de34874b8146efa61e22ec14b8ffe8ddb4b7c4284007852a0bfc1308601000d1b863038512895b1c9c39b8621095910e621c97028a771c94399853b2ad5041623781048d931a2415494628d8b180434d46bd8f6e1ee483e46b3aafe2d3a2dfc5bf2e610e6e2ff839a869b49243b5917e81f715e406e954126d2169c07b80fb24a20d3446a888b2a05106e210841b06891a76bae913e825b119caf5812c8cdb4b5436d4199833207ca335c5ff03a9199e2bc90d68cbb4ffc9a443f98d1e56048e1431186220fe232dc03b051e02b2327c64f229a060c885464f831e193a32bc59d28e514fe29f8722839f00e40e7465588e654620f1c71d03c5194614882971fd9009633c80248c935b24a4b46458ade19142b646478772249ca1146458a1204ca306c7090c1918fe0ca81ee8c6b0f540b84629a0da180485246279d1a43a417f9162899b3c743008f10869701dc2778051099a0204bfc92172852267413d81d304ee0d2c09e4623865a0b2230fc2610c0260aa30ec8cd12b61b520bbd6db02ed183e95e981483f31cac0fc460d8c0255e227ac4f502c1120e01384828c170a444504007ae0622c400345cb897a172a304ccf7102233d22f6c80f1b7a149c94485ec87871d9c1e145ed8ace10c22efd83f100a1ea409e45d79246266a090c18b27b24814090423585fe08d48eb800684335074b0f82188ba706347e345cb80760a64b4945c399ea207466543f5b0260fd42e18835104637522e1c3f5302635ec40d8d768b7f06b4a2a8153061610ba230c75b08c10f0e3d283c30fcd0d3e0a9834e8b731a2415286c48b3b49242ccc76b2f49159e405880506561c9c95145478a8e125a090c4b502410cfeb23833e81fb133c07e42ad82b60ab2075c4bb01d502ae2be80aa8ac713645aa4029905200a224bc4f3092d124617a84908907006c241441989721062166c4bd05990c3e25d830e821f12bc0874249898a09220dcc6930371155626793a28a8b5de44c14543809a59a2228c4e308a114de3bb91ec8a27010cab8451189762c8a258c80f1b2d12b6027891289571dc432e44a98e0a2362252c4bd307104ae09581e2825f12d4097449f86620d04139449783b2176a200c40111ad12566758cc5102e33a2248c7af0a261d0a241c511026704cc2a84433905610ca23cc037008200f477a446ba71a20544138ca688c349ac3ca823881072c541b1808288bf2d945b0881b16b110d6287850b0ad504b6096802c886720c441b8d7c88632db42188dbf106635b2218c82d105620946b5442f83de5ecc0fb442999d2339c4148cc4883f4e346c88c86883b104c05f4419807a5a22203d80f07ff2efcc178bd287fb035c81343f98a6a045211fcb4712ee36fc40b8d6a82830804152823e8107050413991cf01050fd6c0992391b7220746b443f386e222421a8c60306a10fc62a9846a87df134ca6143ed83b6200c2ee43bd877a31521c6c18d07190f6e8a89185031a43821ebc41329c50ef6644881719150ede0d5900a874f054ca9d43a5803a11221d1c18d2f0d0d461a890d8874312d486c892702410e76149978a873714745d5421785fe062410b414980a60c340d581492a790e4e2f28573071b147402083e486f71f845b5417782ee3c121bbc60303ab12e40ea41b9855206e21acc18712d10d5e130828d05fe0fba1aac2c311c24d4c249931e842f085c07d424589a609120f2c18d082e1eec99088df03c90d4e25e965c86a347f405c434f855e0c8c0139810847b073406c41c78332071a116c7390e4e14ea101d6293066) (ReplayFast.packedGroup 6 0x11bc59f8c810b365d5a098c1ab02a65154297825122ca5784935857f0ad615bc098847b0aa1009e0ad81ab00e2054c05d969f02920c8c01382f9169e5ad40f182bd093e106c0f8439f8a5e0e7a159c4f1056506d690f8683098a139c09e81b50e1e080cb76819b12da4a52201c42b096a4f821f9c70f11a64a043e6429f8eb20a7a1dbcf4108de3d1a0add53702b50e3628b9656855b580c1564195898e139c0ca42cb88ea11c48d342b388f6152c42742a38f6e1c1c40986990d4505e630285fd091a169c2f485770aea241a0adc0d500e2056c7bc8f2b05463dd40bc8f7305663ddc41b93111ec2001c7a84179856637cc6fa8178854701c40ad8f2b1ef20a8c7b982b30976131c4b68f7d106e4c447b081e51ea10a8e038815b05460ace0698efc854701c40ad84c309ce37cc6fa819503624f947a88289106e3d8214fc94d1025056e038840302b63e14151829f1e6a01042738f9d08de0acc7c7851d096a508c47688f323c223e44429203219e14f49fc8f490fb203ea159ce0d1c1605e2151c07102b60a7c0ad80711f2e139c79a84c705463e3c2b9896d1f4a0fcc2f2838d10810a8e26384e71c1a382c7ce81951e921e140d8933304c2180c3128271167e07160bf88371175065640593fb0d1a1a2c94e415b81a612dc0388403059607140ad8f2d00823e0c38485ff05463dfc28e90d911da23cc28891e1110a480c07d8194854737dc6fc817882b70714165807102b63ccc384846f0d1e20cc1518f2e82b7071416580710566010426384e7096e0fcc4b5815b02c220642b8851d284623b447991e1110a480c1db85a70f6e1ef407d8f4c876f06340c088371e790ace16582b3038b0b2c26384e700e2100c0e28f2d1f0201043058f7f0a3a25b427e8f8908da0eda305c4e7096e3e0c0d8934127ca11b47a98357106e3d8a0e2c2cb098e139c03886191e620714797850107e61be4151c83726223ca43058f26838b01c416584c7096e3ccc38485ff05de3c940e282a311ea23b42f088772a9e0b3c4b693110bf6197479c87b91e510a8e799846f1d4e1104793802f0545186616580710c32131c4b6885d1f363e2c38587b70a3a4c443248f5690bb139c1f984b710321474323942311e6480c42cc669106e017a40ccf8d08de20dc9888f6506ae3d5230cc2cb0082131c27384b707e6140427e896d0df201340b093110bf61604312975d03624fdc220828b11ea23b42f088f90cba44e43d9862d0b6a51942b0929d066210ba1f9c4c726b10b2e038840308f23bfc77a82cb07e6139c261861885973c0c16583f39e021474782846f284623d41f985e11df2189413886c510590b2e6ed8ddd096e130c782846f0bfe110417788ed1dee478447c80dd103244e44b486250c5a05ec0bf946516a63bea0bcc4d1036205e41658832895b1e4c2b742a3ab921a3c151932f26e2219c256940290973d447bc86251eee09c4362860d0e223df2201c0d300e22164038840324223c1a201d211109601c477c8ddb1dea181c23d82910b763c0486c876f11ea3bec2f0869b1e161c4421184030f661a8c429c7091e09212e06980711096214c42cd2111df9214e9088ef51e0e3c1428e85ff07e64362427d3eb024e48ca425c071242216ec780484981aa3e42423c0d31087035478548419f4a3d2479a8f9703020e4a41ec0d51f1d0a2613886251eee0a2479f8f2b04c2551a41bc4c70dc9176e2638197016e4e4400d85da906713440a243b78f6e122214fc0d31e0d01e600c8021076e01e2075c7bd053e1e647ac88710932480c07546c585221b12418c707132920b630687111e150fce34785ff0e12144477d822526de0fcc77b48198d1e139c26182ef02c2051477b85711e0603740e2896902d205fc1b8936f1df50c260d5830890271edc38386a09017160c09e419b833604f23ffc583027d1ff626196048ff70a5c14a8efa85df130c27382ee8ff3131c0ce43c1aaba492410083c1063d1fce45387f28fef33c48bf438589ca0e123fac4bb23d51ba614386e905011db62c5858d2ba25302226d44b063a1db4226414389ca050a3f9c8ed2b851f9ebf884c50d120aac8f99217016e52f4143819719e24e04123d629048d1f6e964842e863f1a24152955d24920804a318409063d0fbe34483ee8fb33cd423f8f488fa712ecc0a87bd2ecd1f463448143070a04e23e7c67922cd110e2bc8065200d03ee0c080fa8087010c221433989760ce210bc299042d1dce237938681b35fdc06c46e182be1b8238ec29b0e39001e3848006891715e49e9412589160492228d7cf08a11616237877282730a9409c45478b0a151a3e6c4c529c91cc62fc8bae842f00e410b46b989765b5a07fc73101fd150e35c854288a3134422841058e060412294c1ad0a511f2638a965280bb019402e8f2c8f8b4a2440287a90b611ec631897088e8f1c143a347af898a1c4cb2947ad8e26140a3d5c0d51e051e9614888a28f471c0c13084e1014a12ec14886010f4345a4092c00902491e7e42a941f10ad1e7643c88fb282516a625a94048b4712f4b12448d8b5212342d145298a9e14a4055479b83662cda0e7c4bf039d0b6e44182da8f330a7c99c476789a20c743b3876d2d511e5e3818679052a4f423cacf050df63c1a3c8c0d51e5d009637f80248bb752ec1e3876086bb0d742ed478f9b16)))) (q (q (ReplayFast.packedGroup 6 0x17cc26d903d20263f3c0608fe289b7034cab480d51dfa136c77f45678372144403885bd09da034c42387f10bca158e13881771916159c9448527190e32244148c548a6f14440dcc53709da034c03881b9096a158c421807101a602ec06a8ddd018d158e03880d3108e192c06a85459df23bfc0828f04837301c429b80d3108601c406980bb03724eca29bc4ed0e0a0ae42f287f109c201c42a288390a6e2664247890b0db1151606980d51df514de38285e50fe215cc27080d30f7620e44cd8999124624242d283a30b3e035489685cf02f63bd428b8ef70a7a054ca35856a8a231314389824889e31c14b5042498d120aa4b0340c78e261a2426292492aba0a942dc876b04921f5c3e193810186031c1f444ed81a601c407244eb885a138405284b5292a2eb226dc2331de90c0633c8300891b15cc25a842b0cf21232098c42b293204c224fc5ff2ebd1236a4083b888cf181c86c429ba69a1c9c3a141798cf212ec47a88f30bc2480c9f181790d51074625a8471088104c614d974680bb04c400f807103a22bac90884c708da090406a84b500ba1474020942311da23cc8f08885240612342338f4a891b508c47688f909063d045d68f468907508c4799203110a23b48f080410a3a12d4233c47f01f50176a9c805d1e6e3ccc79682b9280a5864793921f1e69110e28e847f031a446c38e90fe83a303540e841db8b2623ea0e8c07101a6007c7848131096a10ac782870303a23be422197732dee076a221c0d31e120ae427280bb2ad23bfc119846f1dea586478384c507d9076e069801f1e120ae427080a5017611ec9f589590c5a008400c94a907d23c1a0e8c0d3003e01c47848f050e060ae427084e5026212d421580a501760824082860304c209c477f847b0a965dcc9f583591dee18b42f78579295230bc6478f0722fe56ac0ed96268263147c09884c701a6131480a80711dfa110c00f90171c5a128424e859120260744806854b2e920d642ec81db0e6e02741c041d18df619e425980d3014a597c2b185790fde3f6c0e8985a8887034c00f901708da11ec809900d05725862098c44301a604c2221c071003e48441208aeb08da6014225886301aa12ec0528f7b1e7e3dc42218f768897487c3f34241832e4484120431188f64faa04ec47b12b201ec27284650a965d242ec8413100e5d4c0a892e681070554023852f0622020c04e8f6f2bd21ca48e240838a5e05ac1888082863f01241f48201063e1b247fa43f9aba24d9a1f6c59d0fa10fa692482010ed600b412a82c887c315cc8ab43a5898a56a21cfc4c330390e0623d895900324fac2a584e308ca1cd41ac97530896499cacb4359a90a119a14fc679053d0c8e26084812ed90c6e24091228627130c9c9852b0902129c31b8ba10b610c46389878729650c0637e93c085f34fac4ac97cd09d5081e00f8f6c837312043d64159afc60aa4344852505f206e40ac948328ca081c3fb41b985521a2429887cb03720f8410288b906350be61548689099652f42a283a485671b6c36b881b10224f5a11ac01f1f4508ce900846f0601085e25c8603053208d2107c7132626129cb9f41f98c5a44120f8c25f0e95078e05385790d71070628b821681bf014c06f80730ea9007683f801d0382056a00fc175003d056e347815a8383477410393ec82b70a0c97d82b507020dfc9d4412f8d1e557c92292e8803b41fc34793a50c6e007491e81f905064becb93858e823b1c3c43140e388e211bc7ce4083890e0554023852f2e3a466c9358483022d01e6a2a9731061a16fa00fc0d3003e0acca9b808300f201c40ad9539056a09c40bb8625023a179c610408380f2056c00f80ef00e254e40d580d50c4a3bf478381e31e0101e600f815b02a601e43878711010611ec2a5965727d625642b685690a6a49bc935946c810701e4388870f0df2056c00f80ef246a16f40389539010603540528efd1e0e376478287fb1df63bfc77b8f01085612dc03785ff0d46061c26d846f0af225344a8812f23c223e445388f1219e19ec33e84410a6e00140e0408380f21c44387804d02b6007c07780712a72054c0d5831101aa056c0a4830d0356377449e86b305421f8c21083e880f3056c029801f00e254e40a9820f010611ec2a5965709da4fac8f2895907da15b429a926f046601e4ba9836106d64d449b34083aa6e056c029801f00e254e405d82332766020c06a80e281df06b4297854e81c748d4038953909ce3c1c7828efb1dfe17fc384846f0a520fe41da82b72e06253c3ce85008107083c071807109ce054c0d5839f06224d2418696b52b322d3c49e808301de009e3f190fc803f056c00f953700e254e4c2c401f82b654e409880270d2a01c40ad9539003e0ad47f5862504e2335c0bb8c20803f009c0ad80d52a7201c434a801f076a014c25b81531e063c143fd8efb0bfe1c243de9703129a25444a991e111e2480c10081f108de3bfc95987110fd23c2c20b85e50ca6228c6b68ce902f6145c59a8611022907c6220843d000a145c1ac93d51ded007e27381ad28aa14bc26197630626007c96687e4804f056ca9c8027026301c4800402782b606ac34a80712a72054c013862504e2335c09883b503e211ec0bb8aed1902319c04382711e063be478285e5105907c606a81e38d2a335c1388ef91e0a3bfc14882610e12) (q (ReplayFast.packedGroup 6 0x354268801b271e06c4a6583431ead006e00d85bd017602940898302814b54e400dc0fd0d2a04ac072824d00360294a4793fb0ec21ff43b281a5014203547b094cb063a18941388f511eee0bfc30082611879069612680e5014a104c095804127f6145c0d280fd03da00941038773098e0d669998e8c840f093407280a527f6145c07e8025291e069426380d526663d4a0f6c0e5049a02943b087b327f6145ca4781a5098e007c0f680d51f3d07b607e801f01aa1c2432481ec814b01c4072824d0142029497b93f729964844017828b01aa03f400f8f3f1e960edc37f838e814b0394126801b0256137c2bd80d50142131c07e801f0d2a4fdca6581b12422072c1458359096e02947cf8f5d040e3e1c237835686b33d441448f60814b03f4052842b096e5d748b441cbac2a54ecabe8561024d006e07e801f0d2a1c5412680e527ee4bdc00d81b1098e03f434a85010a06129c9e197610eca4b4ca5d856101ca09340d893f70b7a02ec0fb83d303950d0e07e8607096e10ac05294c90a2e1a9490e9496805700ac90e9488849b093402e80d500e23e32126c0e5025609341a1835901aa484407e803f00ba01c47bf82b90ee657347b9895b2fba22ac05c8f6486b3007c02e807110910d0e02e8342862722c4351424da6220392106c0410ee5039600f80d300e20394126812b01a601c418180fd0d2a0ae418980d5041a14ac986939327863bdc0bd964e8627034c3c6424d8b760c0a123c6790c62161436a412b81a604ac189812b01a6091c126412b81aa09349c794cb27ee3c9c145812a849b0174126431386263f1a1a0d20f0a56120423195890ade0d7c4464247a41e091c7e1431381a603f400f8fd300ba3f2c0388ef50b763f3ca048fc8849b01c43c8412b803e0934038812a849b091c26884df01fa029433c86ff01aa02841268f2b036210ac25b92fd004909369c7824781fa007c02e80d31f9601c47e98ef51f9e16ecbe08fc8846b12bc34286870d5e5d0a0e5c7db03dd04b61c882ab0d1247cc05b88a5050e069412394028257035479b40fd825604b407e82090fcd04ae02e812b00e220f2095c5bb01aa04b400f84c701fa082412680712a720d7497b81b127ee08d479a8f9700360ae41898f490b06176ca5f812b039652eca1f88bb0ece148ca68855104f20bfc6808d090b8a340a189c12d01ba477c0bf82a71175093606a80711f0904b6069834100e2007c06980e5049a0c0c0d984c50fc216dc25380fd041201c4bcc837b00b245dc00f80d3017603547828efd0e060d6477f847b0ebe04b2126c07100ba034c1da8071003e034c07282b901aa01c407e820901a60c4c05d824d1df61d4477b8ef501ba05ac78191df073d0c4e07e82090176093403884c501a60c4c8b997bf02ee09c406a8efb1e0a3bf477a828d0c060bfc60a86bf187911468098471203d0d6623786f281fb03f41ac43f787ee197a209c4510783138c23d846481fb4c4406980fd068301c4c2c40fd81fa0c0e02e80d301aa01c478040fd81fa007c05d8083890e020c18f40fd8606035448b80d301fa1c4c7858341073f16ec77f43818e7a1ca430a8b748683034c7828efd0c622eb4480896302d612a478140fd803e02ec07e4303803e13b208dc4c50d120a94921955d04020c0a07ec2a5228a1a24921955d08120b241a08599065a046ca168201098a03f42dc839f01860f021aec57d098e1394ac69805036245b49a585530ac222541ae435986b20e021d5c56103dd0e0606980710eed0d6602e87e7227603543c2434381aa01c47aa43019f2a18c47c0429f8e2a60120edc5870f4e04f204ec0512b61019623781db24010176038829f01aa0274225805d0ae602749089539003e019479b8f871f4620dc7b6818d0f7a0d0c7bd8481015e485c37c871880cb01742b9809d242254e4180835900ca0e0479a88bb04665f747bc43818c6210b42b984df014a12ec37d82b929510d6604e8f851ec64c543d18f52860301742b984df013a4844a9c80a506023e1479686fb0f7a06342468f7109021c6a180c57309be0274a9c80a500ca0d6479a8679060213ac0bd92311e550d6603284df013a0294119818d06023de402893911e920374b2843018c6215cc25d86790df61ef486b82b1124223ec4ad85a52f6a116202ec09d242254e402e801f1f023cc47cc806504663dd402897dd090202bc90b9231272202f41d586f9051605ecb43811f1f2d0a7e02e807101aa3e5404e844b1f3a15cc26f809d2422007c05284bb1f3e3e0c15c842d05621ae443c895b1ed2553c18081af037e1aac7d042558bae20e204ec0710139030624f921d2415027629b84bb04aa007c06980a5013a03547848f051dfa3c0c27086790bfe10ac2b9890511960a7c8b483b311e2178478587fb1df2436424f8ef50f662dc204ec0c108f6138c00f85910a964fac1ac8735024e1cdcba485d9013a104c1c040c18182095429b857581aa08322b3d0170c62404a106c01f01a63c2477f8f051dfa1e5427086790b0a0ae410645378182034cc2c425581a60304c2c801f01a6039428f93db01a61e3412a857309760294158895b01aa034c15c95cd1e09136e5619289157d095606987aa8183007c060805d0373034c06a80711e05030629b8567122e01c40dc84ed01a602ec924834d0b3a574c3b582c904aa) (ReplayFast.packedGroup 6 0x4643878201054a55740b085b911a61db4a7780c3046d046607985fd01061a2c38784e7098a005c3bb8035034a19240a282a52aba0584c23814711a61db41b894ef07921f742fc822f0c2a57443a184910a16224408c87a2828b1a0c38787cd04521b0208dc73d2b6903ce48b803481071a1401a86cb023600d448b85fd010619ec01b80170eee018c8bc823311f61e8c477805303a217e436586570069020e01a86cb0092121c924831f07d216640aa81fe802f00d400b814501060514079867a828b00d400b868b241e17f421586850bb619e425b86fb0b761bcc26c863108de5024a5a82470cf60a2c3f78049090e5f2c54b8d87028a23e445384530ae2170429e87890bad051601a80170d16483c2fe86850bb616ec37994090cf611bc37d85ff096e23b44a38441087a19bc02085170f02566c3d140f3806a005c079811b8de6138c23d834d054a1d7423440f38d0a005c345870304ca00d490785fd08ea45e4318890110b6535c08d401789ce4c4c038867b0d0a0994388865f0e1e176c37c85bb0de6018c239842d098600d410481b90f56483c2fe8037096e17fc905896f11ea23b4319862f10b623e434782ef00f219d40a287430fb21e0c2eb80a7002e135c9fa81fd0caa19f429f4035907217f43d687770a5601541a083b500e219ec12f87a3090200d4379868504e211cc61c8c6305fe03cc3cd871a8f5b20e42fe939309ce1a2c26084812b1a175c1da80710cf6097c01a86f30d0a09c423997c118ca176c2f287ad0cbd20e641c9537076a01c433d825f006a1bcc2388839086e176c303829123fe23d442d868504e21894384860d190219d4bab8711104e197a41cc0350de61a2c1da80710cf61a14419c70329a900d69ed85fd00e219ec1da868508ea00d434583a52d9e176a01ac035098a1c3c27f4035a7b618942ed80710cf60ed42fe85bb0eee12d4342803511ea178413886c50c1a1c4432f48298df61804148861f024a003c94c4819b082197a3fec4750d091bc637880d08fef17fc90587090de11f9e2b987d28ec711bc241401b80361d8a391c01b0e451af600d86bc899b006c2664629803618a2108c01b04211f9600d8bb28fb7006c65947d98036559a3e8c01b1cc11f0e00d8e628f83006c72d47ab8036386a3d1c01b1f511e7600d90648f2b006c78f479180363c823c6c01b214d1e1e00d909c8f0b006c848477780363ed23b5c01b1cb11d9e00d90568ecb006c8294761803641323afc01b209d1d6600d90468eab006c84f4751803642123a5c01b20b11d1e00d905a8e87006c7d5472980363c3a393c01b20b91c7600d90608e37006c7d74719803641f2379c01b1f651b6e00d904a8db3006c78b46d78036425a36ac01b1e311b2600d8f128d67006c6f046ab803641a2354c01b20cd1a6600d8f108d1b006c822468b80363ef2342c01b1f7119ee00d8ef28cbf006c7df46498036387230cc01b20c5182e00d90a48c0b006c85545fd80363ec22f7c01b209117a600d90508bcf006c82a45db80363eea2ebc01b1f6d173e00d90b08b4f006c85f459f803642a22c9c01b20f5161e00d90808aef006c83c4575803642522a5c01b212514de00d8f148a43006c84c451b803642b228cc01b1e3513b600d908c89d7006c85744e1803642ca26fc01b2111132600d909a8953006c850448d803642ea232c01b1e19116600d90b68827006c78e43ef803642e21dbc01b211d0ed600d8fac8723006c83a4373803641ca1a3c01b20ed0d0e00d906a8607006c83642ed803642f215cc01b2169093600d8f22840f006c84541ed803641ba0ddc01b1bbd06e600d8e16834b006c70c41698036397a095c01b1cc9048626487d52b79044611383ee81fb05740fa81ef084206f2072c0210032044206ac5190a362182069c5730bca1d1c167812081772c3c4088b0c80d3006c33c90d7114e10ac844401f803601c478c84851ee6007c7c6406782f64ce200fc01b00e2019c7c7801f0cf23c64a5a920d1efe253403b94290be6569c48582b70c5a44147c54067803601c405d8f7f1e3213142748dfd1c02019c7c581d9296e59bc0ef851f0122006402d82bf1ee63e348f894b91e0207d43e0841b0fa23d52033c01b00e23c6427480bb1efe3804033801900b601cc8f88f0100d211b49c98f8d1ee648043e088fb1eaa23bc176875480d3006c03884c5226a3c62033c01b0b7a01c478c84e9098a1a2409e857101761b2c8ea980b019254b415b82bb1e8660cc8e49135003601c46fe8e011e324b5c1a381bf08da006c36580711e3213a426280e70b7a177c7c987f101763dfc26c87051bfa38046fd8dff272652e47c68f730c621b6c585895b12ba224c47e920108a6002c03480670a4205a498c888702f623245ab83731ec902ee00d8071300e3c62052c4c5300101762749384803f0a2c14b82911e0248a47aa401b81aa006c02e801f014a01c405d8f911f1a034c9088f7e81a70ae407e846f2c31006e03880a50036017406a8f730a3e3e2a05dc303014b16ec06980bb014a03f434a857481a75954052801b037102ee052801b01a64efc18d87aa814b007c1ae801b003e035405280711f31029606a84d1003603f427086790dfe028405280bd03765724a348f571eea0a441a140a58142035400d80a500e23dd2052c0fd052a03f437f867909c2))) (q (ReplayFast.packedGroup 6 0x139c0269385002d04260268169268601740848e0f01ae3922084c335065201340b4934304e61d0419b87350446154402e84e906661cec40682f502120d641be8ba703925574118828b076a0d34132846d0902376c6f9826d1c150ed619a833306520cdc058437d8dfe1c143818eed01ce3b9a1acc333066a0ca4026934304e61cd439d880d05ea0df41ac86ff0e060724aae8ee686fb013439a8db505e634cc17a8d5106661cec406835902d213a439f872d039255741188485262655dc1508db10fd619346dd83991d450d666428c830d9a322a084c1091c710d36026873f0e5a13eca708103098218820b4c333066a0b24095873b101a01341948071037605a439a82730e060994186cca3192e1b4c6194211842225b418681c100e24e4c5a84211842212840388347852e5a0c19d85ff0cd6035c252833d08ca0184364433b81ae104a186c071052e035c17c826d0825084626081ff80e22d420e0c211009e01a6274806909d2112c00b84e300e2070406b86d8838313a4225801709ce0c3403884e90896005c25e84e309ce091c35984130382119402a8537020a031c34c41c18d66112c00b84bd0316031c20987030c621c4c225801704e21a6413081050cb6325c29b887310de1444af28481115e220c36481c10c6d01a622583df002d013e27484e709c607fc2b9804f002e028c25e811f00d2035c17c82bd21ae21ac18fc0710a6e015414b8311a7b2119215ec0710db101a625e80a309ce13a401e82bd00d20c3606b82f880d317fc21b81ff0ae6138c27484d500d22534476849f0b2e111217cc0710f210af6274828381ae09d60388412823f01c4057c0d70f29013e27184e709d21274a9c811f091a1e1c3b280710f2a0ae4031917904ca1c0c239863104662404057885b262213dc0278670823f009c038879108b21c24112854b09025f7491892170ea205ec145811e844b1fdc3728750815f02bc3c241ff89d2139427385cf044a07fc00b4247889608de06b8016845f0cbc19687488453108c1be941d10a2113c1e38895229e5d44a5c937925e508462f284e509ce13a42e78211002e0896225802709d5084627285e509d207fe03880d70a3107f624a8ccf104633fa0f6c4e90bc5072e0d984c303961c520f1c5f91d5613320e8c411017d06e6a68880d036b104406640bb836a021405d8b10836b328c64f88111941069600f8f90833b51fc8bc41458902479208cc4d3033a06d205bcc61102a317a04ec719051a0c0a028c5e928460eda027c5f923961f6a013c09d004e01449c84027898e02740cb80b705164e4402782412a72006c25d80710232119401385ef0ebe097c10a8607085613742b9800f22d104669c8804f0036046435588370aee001c1db4119a722013c26382410036046400d851d2722013c0128210823314740c6876f0fce07b204ec01b00e20274394871d02321d1cbee874b302a253447c917924221c9a08cc0710e521e5c41b874a813b046400d8181098e01c434a809d08260514364800702934c4434c41458826580c0aa82610d31027600d81810af2029c26380710d2a051404e85872c065b6c0aa409d803612ecc0a87d3129a145c28e90d7076e02742644145803606042bc80a70976131c038869504ca597c0a28155034a1f4c28b8d9502910696908859282ab580c0d797dd0fb609c43128b3e828b006c25d87972e9e11d4060828b05221efc3db92290d52108c1a34119aa72006c2bc80a7097601c423285e92cbe484436d401b803604649888302823306c4050801b098e046499986aa8233006c08c93f70516131cba78358823301c400d94cb0d31006e00d86fb0cf2046405081452f8205249e8828b27ed052690884de828b01c429b84b7020a484436c41198036007cbe081188037006c30580a1076d006e25b84370856082426380710cf21b2c0a284130dfe009400d833b0a2e11b4238894d27f6132438e82f92e2e146a0a2c01f2d9e11c408cd2110dad020e98887da80f710b426c81e2806b1a64b678536804f54e4346401b876e5b3c74640178d0a01c433d8035002e006c34580270de6020c2ed94090a3e17f201ac0270de6006c34580830bb612042fe94090d09005e00b87770bae15cc01386f300e219ec031801b0d16020c2ed84bb0d0a18c4239900704ca2a5c13a8a0c804f009c9ed85fc804f006c34580830bb61a1437d842b023219e400b8777097611ec01a85d700e219ec0a2920b27a2009c47696dd05c229f201ac47b00361a2c04185db0d0a1bec33c80350622524c4ac862d0cf601ec4b793d12836097438b41458bae006c34580830bb6005c3bb865f0f6e1fc42f2878e82334f6c038867b0ffa17f2061c4e709f9006e34280710cf605d42fe801b101e206423d86f3004e030c3d980630106176c90588f710d223d42f08475006e17fc00b8777097600d438482650fee1a84046871b0cee04dc9b783c903ed030e34280710cf605d42fe801b004e11d438880830bb6482c47a885b0bfe215c3c087091101009e04185db002e1ddc21187f70e35006e038867b0d0a020c2ed81750bfa482c47a85e10bfe005c3bb84bb006a0694324865f0f6e1c1c40986a30cee0a2c1008283050e006c15e8371127a08943a188910f465664b7d830d035605243b4841b004d020e041868b09ce131401a81a50c92) (q (ReplayFast.packedGroup 6 0x121401f408b89d2150c5b3403f81e21b540d4803f0d920a4c35981bb0b7a132c209848100aa245c295834101164794232869904e256242ca87390e7a15fc3c8826105fe048428a88050c7a2d9c60a824d0db21aec6e740f181e205143c840f18b2206a401f86c901f254a42e686990b960934389841304e21c0c1308b4300aa06f201fc48502ea1ca42bd952901e61acc2408055122e0dec23286990daa0a3c25e8cb906e21a24154828702b20b7a00ac537002a0294002c537000a005402e4005807e3cfc7bc8067002a004c7ba80051ef614dc6fa8df31dfa12fc14b958522b203b479592b9037e03f2054c0152b0a14da033c015000a3dec29b8355007f00147bd853709d24d8200ac0051ef614dc00a84f902da004c7ba80051ef61c447be80671ee6179401f811d0f6e15cc29b801509f237d46f996031dfa1d348ac83a901da3caa033c0051ef614dc16284e91bea37cc16386130a6e005427c800502da3dea01fc0051ef63ddc3878f5104e2189431140158a6e3aa40028f7b0e223df400a8f61082e04743dc8f770e1e1be40098f750a6e3dcc3f485e5007e24a42f0890d2e06212c41d86610cc60b0c9b58d65080231ba01fc0131eea00147bd87111efa179408e84bb059a0c3c1d18efd1e7e1fe47954015800a3dec3888f7d023a004c7ba85371bea37cc00a8f7309761edc8ac80ed1e5600fc4a992032642062c0c08efd01023cfa01fc0051ef61c3c29b96b1109500567548536802700147bd97010a6d001629b84e9000a0e2c00a8efd098e004c0b4803f02223de201fc067003e001429b80151dfa004c0b48f3f0af2029c25d9815129a435cad38f708027005477e84c70a6e0014033801f1eea137401f8f790cf212ecc0a894d010244d479f8013030e0b4a01fc0151dfa00141c5803f048a14dc00a8efd243e3d447ba84c700ce007c36584e90e263ddc1388f7d0bbe09842f287f1191500fe29b801501023bf200ac537002a3de401f870501ce3df201fc0151ef202a4002838b00ce007c36585371bea37cc073803f1efa03c47ba82cd0bca1fc412a40f181ce131427481df044e0764b3794b72ca64de40c982bf0042006401181dd0d12589ca5c80fd27020a1c2a981f50c22045a00ac067003e12f405180050a6e1bfcc0a9517129a002401c96dd1e563dd491a95a71e7e199c7b840059ec2019c00f86cb0a6e13a46fa8df3000a13142258efd014612f40788f75024e1be43898f771efa177c2f287f1002a19dc1548b1d026a33aca0c82e1084235ba093c0f10a6e039c262853709d23dd43658df51be63df42ef87050fe21a241548b1d026a33e4a0c82e1084235ea078c5370442077c0338df51be60764b37937901da03f201fc4c5226a14da00ac067003e15cc26e853709d2258403b8f71085a18c430e40059ec2019c00f8f79000a00547ba803f1dfa028c14b80f1129a21ac9f193d91efa3cac083c4232eb503c6033801f097619e429b890b2cc63dc4a1497fb056e07e201fc00527fa14da00ac01515d63bf200ac067003e3de425d86ff0cf214dc051812704423cfc2bc966f2b4e504415b8f710fde136415892f0800b3de47b0853701e23dd40028f3f039a004e23686ff0cf214dc27480cd133a032415b8f7100b62e643188f76800b019c00f857308da12ec29b84e9014e00140df80c9036a3dda002c15f014e019c00f857309ba12ec33c80151dfa0a5c19e801310d64ce400280092819005626e8067003e12ec33c931528ce3d44795803f0302503c00980151152187c7bb40f188da3de437f8067003e14dc1108f3f0af203c477e931528ce3d44795818101ba04fc0df81631132569c42d8f711eee18c4083413f8a6e13a406480192b8903c614b80a30a6e077c033801f097637d46f9857903b2569c0c98f710836435c0f9886b03564f64795406780ce3bf49888f5101e206dc09f815f27ee06c41558288827f019c77e85fb1ec103c629b80671dfa09f479f406781e23de4261853709d24d0409f81e101960adcad48066827f130c29b980101e21b2c38a40f1846214dc274813f01e2160c1298f610eae03e40738f7509861b2c29b84e91efa177c3f88f611efa105c7a8853709d23ddc138826118c22d240f58b95084e0d6c2d581ad15de310492e8c7684a714dc0788f7509d204fc2bf85810d9637d46f982a90a22087c7bb82191efa57443f88f5104e2098461342318a6e13a46fa8df3052e0a3c1498f791ea20c647b0406788da0a5c25f86790146130c7bb87030a6e13a46fa8df31ee210b426c863117325734a54800112b615c49a7886d00ce04a20f0c46d097e028c2618f770a6e13a46fa8df300b601dc0da8f710ae24d5409e88fb0d221a4c4a7929d299e501a0eed365081a0c120e4c6311b6d06d629b805b00ee46420d4c44b0cf5022e295808b088d05a626384e903ba4d941c2827f0199042640381e10369040e2fc80de8163013408484e50a02131c16c850d066a0ca416c82730e5a131439f804d02120c8c31084c709420ccc19b95a70c8202c40268baf0206156424b41098212139c026935b00e205a4054850d066a0ca4038827302d20424273804d0e7e1cec3968333066e600425184c50a064acc310864130122024129846d009a2ebc2b2884503ee05ec0d4829701ae19ac6f9416982120bdc17a94430212) (ReplayFast.packedGroup 6 0x131c225879501e2146423284bb12da079412640138abe101a003c0130a3e001c225801703fe001ca9b84e5000e131427e846d00e201b403380130896005c25e95a900de01ec2098465284a0fb434c407b800e004c123406f800e01c4009844b002e0cec47688f911ee01c4036801300de1f94232406f90ea019c00980070896005c26284e5246a0fb406b84bd067a196c34c406d8026001c22580170506004c003844b002e131406b806d2b520af2036c06709ca001c26284fd08da508c479920311ea216c4b180130896005cb4182dd059e594c37c95370f5e062c06b84bd00e20be437584d90c6201b2003c013000e01bc00b92350a3e019c0389773023e014614b81ff00a223dc43a80d70621014603d8051082611c4264407b8bfe482c86c846480df131c12040078026001c30c806f00e21ca2037c0130a3e1d1c033871d0fee02743a540078026001ca9c801701ae004c0039539002e01bc14b8067030a147c03d803d267221bc478807102a6104c2ff866b2b2633b4236838d057901ee038853680df004c0039539023e005a003c51f00ce004c00387850eca1474020818101ba01bc00b8aeb08da508c23f968511e622ec0df8885035e4edc07b406f8026047c003c01300f602ac003823700ce06042bc851f00262bacc02802708da12ec1db845900a2147438888f307de480c9ee400780ce060403f85790a3e004c13280d7002e131cc02802702aa001c1cd82250e2201ba003c577000e4c4435540ab80f6147c03380130bde17a43fb8759013b20dc11b407b802601ec038846480f7019c25d85790a3e004c0c08071000a14740208413073617fc3de844511da23cc8f08885240603ea036c2b30ce5019e04e806d0026019c00b84d10afa06c42db84e5270a04f4026883f0d2202ac2ec4067802601ec06b80af04ea01c406b807b00da027426189970dee004c36480ef0636119403381890cd651ec236953105f101ee3d7809c80db045cb29809d0026050c2cf84e50256005c08b84a3266e01b403d414380260274272812b002e035c00f411780260274272812b002e1c4c388860b0f1a167c14b801f2e9e045c103412b88964e143c68711004e167a08bc013200601ea018c03d00620012055c57d09ca4bd405540af80e21e52055c54f0a120eba04ec4e5013a15f426181610256045c26184e50afa058409e867702864bd49a7816b00260fdc058984b00e20b5494e831b015616c40bd87b3015e057c2ba86ff02b1057e37e81590bde0de42bb4159807a0a5c7ac412b8026056208bc4e5098615f409e867702c24d3c0b580130b4e12340958529022e05661ae8016822f004c2f3812b09ca15f497a84c30e160f8c16a8750813b004c04e84c701a3034400b409d82b2004c30281170f1a1f2400982370026182c38382ad2a7220dc1818629013a1d8435e8719062602e20acc01300e21b5208bc013048e007ca9b859e81a301c403dc0d70da9004e0ec94572e02056405895a703da1214a5b81dd03be59bcb8280210032008c02d815f0a8e4de4009921502ba03f40d281ef03ea0c240bd8c99022e145c29a8169269a12cc25084c530b6125c206853d050e0a2c9a885f900f6403c816901b09b2064a03dcced1779004e0af94b70046006401081d92e0a59bc0ef970102b207740f680b109e64de40ae80fd00260c240879411081a04243d3828680270a2c0ec81df2cde02c4b829379242a0afc0af94b700b60064010970102b2077424281ed2b4e515c2de815d01fa07bc0fa830902f6184408b851702d212cc25084c5092e26049a8853d0a0617e437c807b19da004c4318031267221cc2f086a50d4619e43db919e80f71be403d80d1036a3bfc378902081a3017c45d8e2920123bec71287b702f203420dac1b51e121bc481f41b589b2064c7838ef70af21f4a0c9c03708e2502a03dd00d1fb63ff4431807b202d05a6b37815903b213ccc0091350aa6589a0afd4b700320564b8091d905560a7a0acc0b102d20764b8284f302be05a40ec970509e605640b481930ade05742a681d92e0a4de4b37419382d20764b8284f30aba56da0b4c1d92e0a13ccadb81d90bba20042799705019d057e2ab95b682b3156cadb414ba9724b6a0a2c75b0fc504fe12685190fe21e42093c6010c064672090c6b70c490476372816c81e74c44079903682230b0c34788e124be4ba2079c11d090e03cc8d284e1022246f48dd8ee5220e464c771814b23ca012402291bf228240dc08cc4b9020903ce08891bd098a03ca088c4e11dca441c8c9811121de3b8c08c91a508fa56bc0a5903700920a5c8a08607256a436c8d54119a37613847729107232601ac08890ef041a4d4c8df411189c23b9408891a5023246f40908f9b2636441c15b919323760b0c8df84d90c6216143e74121aa72048208cc111234a13847728ee300aa464cb9d8f9b00c6049c0db921f023246ac8a091bf0b5246ea093cee31dca1384b9d8f9b0243035c81b411d81ae3e6a088c4e1300e13848b88f9b2a7240dc018899d03a613a403b980b28523b8c8de85bb04464acc8d585f50dc61be407691bf2a2e017a079c4e32a7d02de05b882f104632a2078c069004e1e42034c44b0f2900fe242803f0a3e146201fc03f090a01a498686d480d312149c984a7035200fc48b869900d2172c0e386c8807f))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac0558f4d11223ce2055c33d0ae600fc00a85e507423cdc3f8809d99d60b846b7408b835209342f295d32aba1674394833d06e2122c232407b855e010c26287cd034a6004003824d027e104c3c885e50e0217b2021c4c5001a1c4c3eb80e70d320abca2e850080770e0416a400d8076039c01d8713098a003412486c88077001c002803b1e16010c7808f030bca54dc78487f10412158a01dc00d041200ec365807b08261b24003813f04e20a3c13082a90432309a03dc4e9098a140426297c5009a00ec3448043003e12f4057828f09d21314006803f002a02acb3b82a906ee5a0c09a8b1d1c123ccc0d58b56807700ec021828f2a6e1e440d28f9f097a02bc056886f11e21e44262803f002a180cb3b863a80870824003808b2a6e09c402181a908260a3c13085110552086409f8c2680870824262808b2576129c13895372fea145c2c087e1007e0054003800501ce3aa40dc809d0abe11b403d8f051e123c0c0bb8f0b00861fc46548827083d01ee754846d041209c4a9b807a8117003410480050d923beca9b8ea908da09c403dc07b011503be3f691770d9102e613386f4801b1314006896d001a02e420984c501de0a641c5803f002a04140d287d5041e45ccb4580f106ed04163018299094a03c6237864b0db1003605c841301de0a6412680f1094e139c27184e50f221b6428c85cb034a00fc00a84b90c065014237800d06ee08740bd825108c903c6a9b80b9049a104c26280ef041209c41308007007e146409f80150b96085c0d28465035a1ffc2ef80f9169103be0028017017302e401f80148173082400280b91e0a54dc0bb828d1e12030cc038efe81871c0c301863108de19c44a48947115623e4bd891ee8173131425c80c3000e54dc7cc97c50171030e25c82092a6e09c4061846d05f902e610480050a8a09c4a9b84c5000e02e4b3b80c380f6030c04588f7034a21d42d140c381ce0824138953700f650940458fa10b96069205ccf95020a3e02057c03f002a12e4a9b817b067a063c0e6899d22be3db4055cf69020a3d8a045c0e7013a131400384e90bbe0a3c01f80152b0a3aa43f6846d011603e436e80ab1eda5e6479b40ab851e12e401e80a3085602ac1308603284a3084613894b11e21ab436786d12cb604f2055cf692f323cca045cea908da561407384c5000e13a42ef803f002a07541bb84190bf23e7c7048f951f42145c04587f127be16b45b2407b81ce0a3c01f80150972001ca9b807b015e013435886bb0d6e02e405581bf01de0694061817b035a0ddc7ca8f4725723cca077c4b9007a0cf4056837710d63e547d0890909ba0f82061d53701ce01ec35d803f002a0a3c05785b50a2e106403c82a92d1502e605584c509d204f4066899d01920244b92802300b601cc2fb80b902f60cf40d28ea9075616d205cc28f007e005425c803d000e02b41bb886b1c123e547d08f8311f20aa415f937908aa3da429e978b2972069497693a6815f13a43f681cd2a5a069406680212d0609e40b8823d02f60ddc79940a980f613dca9b86b1015600fc00a86bb051603e41bb80a9051600fc00a80f906ee02bc1528698815f0a2c01f8015007a12e407c80ad10d623e420c851706ee001ca9b80b92f1602bcb9781a481730a947ab40af854a00fc00a84b90516131479d8f27257206fcbe280c92ef63d4a055c03f002a001c14584c5000a1e447848f991f4e3e7c274913508da0aa47b6978b034a202c07c803f002a0014784828b06ee0a947ae40a9854a3d7a03dc4c52ca601ea04ec09d1f421c0c7d3409d8e0a1c347cf407baa6e131404e80ab015e13fc05498010db260fc3c884130c621b04382807b2bca35ca057c4c5015d02ae26280ab015f600412640abaa6e149c04e80a9898a13fcc0086d90f22104c28c8dcf2bca2e7a04ed537098a4a2435f80a50f22104c126851900f613c41e9921b0a0e2a645d784ff0c8501ee0d484c5082e1b2401f84ff055e005436c81190d3101be274813c80d31fc40e440678fc213a459684c5000e3aa40d985df00265fd2002c06709a257d403381b7000a1a6479380a10b7600547a98e8d00d23d6c106806d1eb901a603380a109a204b2033c005029248442639227000a3a84040801526223d547938f531e761d8c7464005800a0284037844b00ce3e8c00a800500d20824c0185bb04e218947c282591f3a18c41308603191901be002806700da01a2033c00509a2019c03780c301e101be0338ea90009019e00284d108da01bc03d801523fe5b3c47a88af013a02a47cf85fb0172019a054c06f00da001204ec1b700da3cda03dc0a1000901be2368005082601bc05080a880df00140db8465096e0d5c2fd86c880db13443a74067ad9e05b47b64005898e0014033806d0dca1b22036d539098e112c274808100da3cd47a488bb2fba06bc00a9305037e4d64b42406d800e0204b4384e92a72082414884bb106e3ca479e80bd014e0604036805f0e1616244ca406d800e02f41488209270a1c4437c8f6d0b125adc26e87a080cf001426386e51ec90016263838b000a1b540b681a4800b112c03380052a723cd42638f9d06a23a847bc4005800e019c0409687051a0e2ca9c84c7089612ec3de806d1e623c940b680a71e6e19e426e94c7026210b4002834b1e5901b6263876f1d420012033d539000e) (ReplayFast.packedGroup 6 0x46c79a818b011610640718f8502de088a045c00d00f601940d28f35011619dc0028f070316001c7cb879509d23834705828b0dee0a3c09a8f5b26de490cadf837105763d2424584830bca11b42818fa528321e4c114408b800a0034783818b000e3e5c26e8573007a028c3ca84b50856145ca3c849b10d621fc490889727b2196c37b82931eb603ecb8c407b80ca069428b8007011601ec00280c708f2022c33c8517004a01940d280071e063be477a857309ba1f4c77d8005002e13a40588065034a145c07797131ded03be00380051e0615cc6ee8017096a10ac053968101ba503cbb4887f01ee06fc3db81372b6e3c2a063c08b0cf2145c03281a5000e00140638f030ae613743e98efb002e06ac03281a5000e001478185731bba12d4215851701b23bdc05397690f6e0e9c78540c78116145c03281a50157001c03dc29700f651ec7ca408b8a2e009403281a5000e0014055808b1e06146470280af81b20cf2055c065034a001405480ab1df23bd40c0818d1dee5c4c77d40ab834a02a40c5833d067e5c4c79340a9800a005c0c584648117137403281a50ae612d421580050152005c0518297011645a2054c4dd0cf202a40028ddd00ca069425a842b0a2e036477b86e12d02248433481071e1502a603281a5096a10ac28b80a3007a0cf4a3c88ed285e10fc250967680f715cc26e8679097e028c215803d08065b74bb4887511da02b434f844480cb01ec28b80650e2202cc00a974b015602a436a85032f5a11b41a340a98a2e01ec03280b3002a02a438880b109ce600425182c50a060b1caa4846d283210640bd914e815702cc00a974b0e2202a400687951f1e25b428184a108da5a0c20c833d285e3cd2054c00d05160a5c3ca9303051e3d6a032c07b0a2e003427380b100ca1e54359824d052e02a436a84c30a5614bc2968523002a104c23293490bfe202c36e8cec815300343ca8297000e146433488a3125621d418f808b8bfe104a032c0b109ce001cb6882c300ca130c29684f50b564e9cab184050c720b1c5ab816c80cb003400280652e6e5b4405884e705824dfca2182b5078a2d6a032c005001a001c04582c309ce080420292c500ca139c1618201080a04449b596d1016213e4162969b26a60334320801908161cf408d813301fe05442b4408b858602c427384810a4a14c483f808b273e185c097408b8586007203dc517000e003400280171bba376c0548015098201ec7808481016614942988f0b2692022c03785f9273e4774161815a815300140068f0710a6001403d8f01001a3c1c28b8f050bfe022c78580a91df600143888f011bb6377400b9159050a140c07681bf039a11b4be18ef4815300140458f0b001a3c1c25b970312a223c421e846d3081022e00280071e06003478388a30ff600140038f03001a3c1c00b87a52d623be203dc005002e13a46ed8ddd098614b42919349101601bc2c093a705864cec75482c705361d142b096f280cb5ac40b6400189b21dcc000800300c9019e5c587c707920f74a0a404389023aa201fc0d91e6d00ee242801480271a1c037400daa6e00ec00686990d66004c063824c802700ec3c880130d92001c28c800d0d3206a440787f1054a4924aae821908120b2414984171532334201dc4c50026001c00684e92a6e039c2ef80b130025f1412c803b007e3d5c70280bd1f323e6c1808293082e1a2410082a52aba01bc0878cc9070e162ca96921b07f100fe00984e92a6e039c26280070bbe5f14c00913508da096401d803f002a02c402181a500ce13a4a9b80e7098a001c2ef97c5300244d42368259007600fc00a80130fda16fcb45829303aa17e4058800d0d121d5ca328ded1d1a155405486c680cf00343ab8f4e8087010c2f2839d1ed23d8c0348f6c808700347af8e1500be2cf40c7968303aa040c79c403b8026001c00680051e123c2c7818ef91dfe3c143f886311b6e17943ab81a48027001c033807b1e6206ac0068f571c06381428c84e900763e2c02184c52a6e177c07980051e06600489a834f064a5bec35a833d002501ee0338007001a3d5c7018e05007e146401d8f8b2a6e3e6400a84c52f8a3e047ca82330ec6016ca968f448077131401d406787160014262804300f603bc95d84af0afe1604a9b808b07ce0c5cae88ddd0d6638546f4806702fa5e646f2408b80f6131495d84a72a6e12bc1c580ef0366010c00680050d323be46f68deb1ebe3cec033817d1e4e0aa458e813528320544b74407b80861314003800d00f61a647af8f5509d254dc2f285df1eba1fc47ae86991d1a6004be28f5304b2072203dd53700f61ecc021803f002a13140038005034a4a2405585e50116029435a91352f8a0d3c236825908f21224b9e851d0fe23cb40e48f328157010c12681a500f6131405586b5300102ae0218fa1049a385470980051e1601ec3e582af007e0054262800708c21a24ae980df24925574361806f30664ea47a6833d1e72542c1e483bf0a3a1efc6798ba880f70abc2629293055e010c01f8015098a00142fc86150c3601ec026870f0d5a069404584e900de02ac6ee94331dee557458e813506e21244a0c8891065e4f1c77a40ab808601ec38784c5000e00fc00a81a5011613a42ef86ad00de01342fc82af2ba64924aae893d163a04d41b8858f0e665064210830721fa)) (q (ReplayFast.packedGroup 6 0x1894418882c80570044005800d000a00ac6fe8e0100720692015c01100560cf44c3803e805700ac0218297090a0054215800d006212fc0518011000e0014056886b00ca3d5c6f68deb2dba00e47ae4065805612fc006848500620a5c056886f11e221cc2f080150016181c178829d08ce47fc34d806508da3ce4c20973c80cb004400380651c06381403d8f9880cb004403297e72da201ee076915880cb00ac25f800d090a00c414b80ad10e2480c3298011020e3e9a021c011004a5bec00896b1007e002c0d28485002a10ac0068031005612fc0518007008602ac28e8f31052e5b74a91404380225ac401f800b090a0054015973d052e022a01fc00b00f6069200ec2c309020072015c011001a00147058e0d00563e8c01cd6b126a60b14011807326fe510c160834502ba5bca015c00d00163e3c0088039005500ee02a80148073003470680d9067a06ac3658007001a3e5c01296fb02a65d6c7ad953b022a149c1478fa507965f22015c00d00163e3c0088f35090a0054015846d2d06120c1478f492e263d6a015c00d00163e3c79a8485002a00ac28e800d1f0a1b2c012850304b23e740718774805700340058f8f000e3e5c36580c71e6a121400a851d007212f4008838b00ee11ec2f980950c5a14f40698fa5005621ac437887123c2220c90180fb2a5a3d22015c025015a0b741708423007e314a008c03b001600ac00f8007001a001421580111e0e37747818efb0ae61374c0a86b912a6029c9018ef70772036477a4011801600ac00f86cb0146019401e801100864ce403dc33d031e03bc0634043896a10ac003887310d61784b6e981501790046032800b0056007c012800d000a22ec0c78f9d00223cd428e9683256a11b407186651f0a01dc2f9952d007e06f459c4011801a002c015801f000e3e5c45d818f096a019401e80ad073a3e947ce80a3085621aca3c867723c215cc7068e0b09d2009400280d902a63d24adb81bf03a605940b1837101b600446cc956d26f2055c7ad402b801a001401580351f4500ae01d800b005600140068034807f009412793ae806b0b0c8e184e92d360b1406681cd092625fc1c4402b896e10dc0068005034a3db478482950f7a063c01880ad10e617847cf85ff0e121a8a005c00d0086005401580351d521fb4236803f00ca002c7b68fa301f219ac7cf4065801a1bda005c043002a00ac01a87ed007e12e40068031098613a400380651f2e22ec7a480f90af602b443591e111f23e74be28f852402016c005948b019101963f6803f1d5211b41368679097210ac0038f951e8e03fcb8b818310d61e6201fc42b000e00340028f071e063c2477b84b70ff61374053857b22d217fc7824035a71200ae2618025001a00ac0d985b50b661f7cab180350396561201ad37f078e510a015c02b0086005421584c3004a001c00680051bba3834b688e111c0a379405184bf0cf21bfc26e829729920fec0d38de880570094abd8078804b00d403d803f00ca145c00684c301ee005401880e1052e009420c80f12b0a1fb437c80f90056072c7b6402bab8623b425c80a30056435c3d9857108b503c601f800d00f603dc00a851701c20a5c01295c311da12e401884c3006a019400385190f2219e437f802b27ea1ecc078402580f6038414b80f7002a12e40068031007e130c01a842d00ca145c003846d020614643c886790dfe0094297869908ca0fec39491730f663d640c485052b7e1b22081c46d1d5200fa070c07b01ee005425c800d006200fc26185170f2a0384b3b843e81c3003401f852f1e6a148c296879509d23834705807b01ee005425c84c311da23dc8f0887501c21bdc147934d1eb601bc405936f0ae23d2436e816681ef14ac01f40f38c865c945e340e180f600fc3f680b4806b003401a8f8500ca3e1c33c80071f02137403d84bf0db2028c01f85170fda3aa47a0846d0af6038400a842b0fe5038600380351f021b6401f87ed1e8215ecac2800d1f0a01947c3867900f60a5c37f84bf0a2e14e479681cb00721b7405a8cb91ec63d64437839905b500d603d803f00ca145c00684e301e611b423b801500624c4c0e586f7083203dc07f818901f21fb43598791006a038423240ff9eda5ddc7b440f780f600fc006879511761fb407c40f3abce00fa078d1730e5101ee01f8005073e001401f852f0a56005423c80651e12003478387731e0900fe002807b002e00fc01d40ef847a03641bf8df0818f069419e817b01520cfc057d52d039a0084a8a407b80ca069403d803f002a13047508533015101ee01f80150982003403d8ea10f2901ee03d803f002a130433c86ff052e3a84299848108ca25542fc939f099901ee032803f002a13047508790807f019428b800d000a01ec7d18f09052e00fc045cced0bfe3e7a01fc7911c22001478481a5031600fc19e407b80ca0694006800500f63c1c3ca8e0d011602bc0458005001a01ec783803d0f2a01940d284b5018e0a2c37b828f1eb60804acc87532d6a17e4111825d1f0a0b8c7ce80e303f5031e0458065034a001c006807b1f2e15cc3ca84e9000a3c1c01e8e0d1c1612d428b841919da02b4435887123c2480c06c81530b423d242f28fa52b6e3e7407181bf0c063e148ed8f5b00ee088ca1480db00a65ca4a84408b80ca0694006807b0f2a001478384370a2e) (q (ReplayFast.packedGroup 6 0x1d94263896d0ece1edc2f4844b0eca1c1c225876526221a3414897568023131c225851d00221e1c00d846d284623cc901896d0cd212a200dc44b0f0e14742639531095219a449288f108ce4c441a140118ae6131c2258011090e51a400d817b01060e82008c51d008212d4000847127d223cc9018001098e112c4b6801105720bb42f2839302f64f9413886250fb6099464040118a3a191c42c4005a42201c400240098022002490880d08023009400482070ec21b5c0138071000200443c680d7002e131c23793110dca0c0c1318718804f0024305402582ea003200dc1c109f9003600e80170012006c038800c8037112c2cf801b0f19002600493bf01420012004c0090bde00940ff8016804b1f043b5844b271e06c4a65878500021aac013825f0a961f6c3128271167e06543a3817f106e15da004c009003b035c00ac0710001002600a801d002e00243b2938f299600041b9825f004a1234908878701860ae2012d4cb271e06c43e187d10fb618941388b3f032a071430c4009802a007426184b7004e4bdc9c781b1299600bc000800909ce25b498984fd0fb6189413896db0df211b46408b3f2762110433b88f51016178432e87b30b6a157c64888270ece1e740bf86e500bd0076145801d27ee005a00ec297023d0056038801188960012006c00d000b001400b400d801a48c42258009004e1e14000800d096a009c22593e524220dcc3c3889f0571003eb4285c722e900360048027089600040d788bb2a72065c3b28619001a1e1423f847124221e1a006c44b0012009ca9c8765000206bc45d931106e6113417f825f272609c40278c3a801300240028017000200340bd859f001e06bc3a8400f889612343de84590e120a543fb854b09022e8c2b980070b9d00360028017001e001400b80090b3e112c24684c72666489491883910bce1dbc2a540098002001400b80090bce0034a658390801b0034007c8370ea10036225848d0142152c303829104be12dc17f851308e248443aa4009800a54e400b400581ae0006000800908ca004400784c300020094a5f800512da1e42002c0050002005c0068795097e0a5c05a88730bc221ac00385190e5215ec05180250cf247ac86b83fb0bf21b6421595c100290026008800f098600040028017001a1e5414b80a3097e001c28c80252af6068436480f9035a5cbc9e187b3259a1e4433c86ff09ba3d6400494c8801f00040068795001e1c24209400f80021b5400780070a3200440028017001a1e5414b80a3097e009400e833d00760054018842b005602b4364886b2dba06ac3c8871104562d7c0a996d480770154007401d80021b54007801d0d9200ec015c0050002005c0c78011001a1e5401e80eb0f3221cc19c85e108720842007c0050002005c0068795052e001c28c846501524f6443892030056005428e92b506a61a5c007402b800a000400b800d0f2a0a5c9ec88730bc200440128481016618dc3c885f90fe900761928061033e129c250803b00021a640068795004a10dc303801d0f66189403e401d801a00043ca8005002e0a5c01f40118002001400b800d0f2a0a5c0038519049a1c2c00886c9003a005401586d50ae61edc2f2969107521ca4232832500c21a6425384a1007f4d64bab402b8002004436486b3004a130c01584e70d1e0584b8d87df2ac60f6401f945508c900fe00080110d9200940068005002e007400a824d00560bbc394971b0f66139c26181610ae21a3c3ca870b052e12fc05a8cb910e60dc42f0936f0d46181c34c402b8986007400a842b00020044364800d0f2a09343858005002e0a5c05184bf000e146401287910cf21374015401d800e000428c81750f22137409f824d000a005c0068795052e028c25f801d007e1b542b987b709b6531a01fc01d000e000428c81750f22137400687950cf204fc26080110d9209343858005002e0a5c05184bf004a1f14561802b8366532200ec007000214640ba879109ba00343ca8679027e130400886c9049a1c2c0028017052e028c25f80250bca1b5402a94bf0f8a06cc23286dd13c65322008c001082600040068795049a004433c87910f721c2c0028017052e001c28c801d002a00c4bc585ff0daa1a8c177895701f221d43cc401d8002093400687950f721c2c0028017052e0094260805508ca073c43985e10d4617e41d681e2802300040038519000a005c0068795097e1ee414b870b0d4e254c90182cd0daa0f8c0898464801f00040028017001a1e5414b93d910e617849068412801707340cc400389d24b2c8ea80c908425bba000c0050056000477a800b1e02376c6ee8011004a5bec03d80031e110006000817b000a002c0158f01002206040578ef6800700140068f071df20a440038f0309ba1bfc2b98f0502ee180409287f525322544007800329550006003800500563c0c00e8f0909ba0034783800b1e0215cc0128001002a13042408637089217e401780571df20a443fa8951115a3c140bb882880030014015801d1e12002c780803f00220a84100800500563c240058f01001a3c1c78280010bfe3bfc03b85f30ea61ba477a837106fe224477b403f800e001478184dd001a3c1c2b98ef90766003c0bb8214803b0014005802b1e02001c00680112d620074002800d1e0e3be400a86070522001c7818f0504e2) (ReplayFast.packedGroup 6 0x54dc723816a81b300dc81a903b207e039c82185e50ae6392c058810f0a3a3f4c06c8fe702fe40243dd818702da17e430180df1ff105fe07080b1016605fc0768104821f038407390430bca15cc72580b1016612241f287bb02f640240bf813e807f060c03184710b2200dc058806d0166043c81a8e4b2076135c13287090bfe482c3fb88f511da23cc47b900901c2216c47c920310d219d4a8c808d0f0214f409b856b0a2e19a401f80f5009a5d6c1168164821f043c34a816a8307056c80f90232a6e40843fb80391ffd038603a80e101a50606059818101ea21543c9817181d605c408240f5826a1094082404d8d2a02cc21b87090306482c23a82650c5a23d40c0885b0cea1e040268855084604d4212819f0209013623a8265241623dc434803701ea01320d9c15b0ee6392a026c709030618b40c0804d08ea099490588f510b619d43c080b3025e031c0d986ec8303038403e8205030106ce90588f50bc21c2425b87b3112a2e1c06086a10d4619dc1458291050e08047fc40f5809a02cc09b808d00b6018c069811702b60384a5c40a7806e1a5438a804d0df219e426180b3096e10acbae85ff262238fc0038127039640c47f1900509ba029c2bd9681052a243ca63887f11da226c3d994890a2e5324b97817b1f9e4d7ca0780dd073206fc07a8137025d06b67e790290f7e3f8a0cbc07d032d06a6096804d002a072c07781a781ae38ba03fc0b300d6032c0ca804900fe03220d2c19501ed03be05980f301de05820d1c06f02321b7c38a40698fe218c403488351ba1068602786e302c5067e7168e271c8639243cb8e3c83331c541fa901900be410c82087972079032e059806b019501fe04d8b7f0001016603f8058832f01fc139409980fe09c2000c0990001026e04d8000812f025c000409f813e00020cac4870001053e0a78000808b01140004047808e0002024c049000101ae0358000807302c401c414b8662052a001c0b10005019626c806481f3566407c401f87fa007a0c7c4a3046902e6bdf80b8831b1c0c050418b89765b720c4c331045d030e13080c2821304242ef408b8ef2022a0c1c26512dd060603a825a813301ac04c409b80d6026a04bc06b012d05fe06d88ce82fb0f04769417980da0f04758417780da3b0a060c4b7018105d62f8862082e3036c066416f8166059434987a900dd04260ed810882db12d47b3416b816200e401a400b80c617942b9807f0fe22c2405b80850a7a002c645416981a218fa018c80f0bca00c43f887e902ce370a03cc12d00f25d8c426924680cb019490041679a52587c0664141828e48ea08cc4c50d1201ba05ac077016a18ac01640b580ee02d41f8811882731c0c05640f980a60504aae82a505e60f0c06f93df0e5e03e409c40b789ae5f1c22a40a184ca0282008c5650022021401ec0b70779002e03e803d04e50016005800482cb06e400241098212001201cc0390009058e111800480df01bc00240038006001201ac03500090296052800480bb017400240df81be00120b0c6130009057eb4d800482b71dc400241598e9a001206cc0d9000905561688004819f033c0024151ad6200120a4d37f0009025604a8004823b047400240e781ce00120a1d801000904fe5ab8004826b2e54002409181220012098d52d000904beadb8004825b5614002412baf2a0012093c7ed000904960b68004823f45640024119aff6001208bd80b0009044eb89800482233b2c002410fada20012083d35300090416a0c800482075a3400240ff9d52001207dd305000903e6a1780048103020400240f7a26a0012079c2c7000903c69bc800481df0b1400240eba5ae0012071d3070009032e065800480eb01d4002407380e60012070c2bb00090316062800481b70afc002406b80d60012066c0cd00090326064800481a7475400240d1839a0012063c1d3000902ee0eb8004816b13bc00240b389d2001203bc077000902be574808915f902b613294d922f1004600880ad162620bc58140ad902a208c58040ab81ae3f52054c0f30009028e3f88c9c81431ec48bc408b86da103a041c72129cd01f600280750496475203dc005083a07440664071847e01c4413881b106a3602038c071104620bc6eb40719afa20546bf406d890a0012032c6310cd900fe01f903c80c319e437d803a80af4fd4b8b902280ab1e4c3cf4051933a0012027d4290009010e2188433008620bc4138d76808710cc6bc88351ba500be20f8085160a00bc583403f807e4062020c567201900fe8129409208500f61b4836b0ad500ee239966c80631eec3db88ba805f209405d4013800a13142c6801280571c0405d4027877e18d2012d031204e407480890350b523fca00dc20b2eba5ea489d4017a28e005c0939148802f5d74300913280232c24583881715fd0026004800500da003600296d12fce00e401a4009800a1c3cac24005802a0014a9c8236800b001c012801109da001400485730bde003400d80170896131c3c2896d097615d42f287b7004e16941d18723034615da013c025001a002400880050036005c263896d0aea112c3c289290bc24c4435586c5076d006e038953700a21e12008c015046e0014004800d004a00443af85210a3611bca1188f50bc2112c27585ff098e12d44b682a309c1004600886db003611bc2f4401b8896)))) (q (q (ReplayFast.packedGroup 6 0x171c5f2402d8b7600dc016806d003a403201bc06d003a404a016c01d08e600b438784cf016601b438980a90212405c80c8007031a40443c0804c805b133c0a1401d803a005200fc047029e025a00ec02d001e130c00e811d0019007600e8037001e03fc236812d0df2007c9fb931105160e3c007801f27ee4bdc00c80d304f206dc0d884c30dca4c44025806d025a048400380b3006200fc00e8055101e5d74b6d803b187a312459f8c95072e592a02ac00f0e2a04b200ec01d003d00fe26180b302de5d2c05f401d801e04b426181b703624fdc98882a7023a007401f871480970c541af8212807f22ec0938007017200ecb6d911721e257ec746401d801e130c9fb80e1023a4c44096828b0166038c05d81b101621c5400e914f020900760be8e9301863bc2007c01d002a003c23a803f01ae002c263922701024c4490886e5023a22ec025806300ae015489d88332365015e868883321e9015611984428097468489b835121cd00fe01680148077065c1b49112801f0054016800f003a46b2007c015001e484400f4035aa161c5408d84ac801f12d400a801d000e01b401a9537236e469c165806309ae00fc878938b0326003c01d9116807f54dca9c800c806b005401a803b8102007a01ac015003a00b488b82cb003e007477480b10166131c913805d21e21c5407080f50f7d00b6225801e805702042639227016601ac065804501924764063827704f600b4074806e80531ccc2c74025a622054401a401d803a0054988801e803b009400e975d096e1a54003842b00da005401b800b098e0474908805d02de03dc37286f90c4a5b6c04c846d142e3254640844111ea23b42f088f92e0602f42e485c5031654648ae40258d2a005400e800b106e4c44263811d244e00dc25b800700da03dc02e804b00361894b6d809908da1c546408441101e02e447a85eb187a216c49a862712ea568433a4001808e053c000401f81ae002e003802b001600fc381826508ea1b2c262816f01ce019c054806d005200ec03180a1015a1e042fc8055009a007c012823301f23f3202ac83300c640bc7fd823301f202aa026c63104ca1fc40348c9d1aea0d8c0cb403b8d9613140b780e7016600c407080b102b64074812901b020a1fc42f28c8b01320d8c152809c8053099436584c502de046407380b30062038405480b100f215fc01d815b203a40947e48105297205843f8832f0eae3ffc2a88fef013200a201dc26508ea02b441986310bf2087c3ab80991ff6028c7f9400b805604642b88007007e1b2c262816f01ce1a54059803101c2019c058806d1c7e40c480f8451207a04143f8832f297203dc005902902c201e42bf8757200a3f3c2a896db01323a34014d2ed05fe0c74620400b8fe2018c01b85e500162c2405b85170abe02142a08bc107ca370464589670f761ed4014921502560d8c695402b800e00ec01f806700da114481c96cf1d1a02c4059803101c200dc3658055020a0cbc0158161022603b420d81ac8077001c02682b7006e00fc365805500ce02c4059847504ca1c0c02b902120663914720803b00c6135c050806522f2123c24c867f0d021fc447d88ff12064104477892f10d210fc046963d026e25c44b9897b025e03542558937037e17ac2e8405788ea00dcb6787732e9e015c7f781130ddd013601b803f0d96015402640578d9600dc21584b70cf21dcc905901d1fba015c47640559c8e06cc71f404d81a601cc01180b3019a00c40708067007e1b2c0588105005652e420d813f009a015438a81430946575cb7a4055804600643c988570c8a0164428404d970e0f74140403181b602ec066402b81c200fc3658067015210ac05880b329720d1402a80d3019a008400c8023037e034401586f90e2a029c07a8793229e19140bd846d09f205bc04186ed1b320a040a3867705160ad45c58157037a013481090331fca40e47e884d7015a18c4a07843b05ae359a015c0b3019a034436580a9016201b409681430a06128c2368d9928b250740c0803104ca1c0c015836b0619015607080b1068a52e401f86cb00ce02a403680b3056e029c096850308da01540b387e900620994381802b0f020d9c1b580a1007a4092015c6cb03320d8c398802b02724092018c6cb205240c4018903c80ab02c405980f500a9029e07080b1068a52e4033803f0d9602cc38a80f50f26029c428816f02ca13e439c972c814f00fc3658715229e1e4c03380b10166029c0a5856d0b5e13e40a040a78f661be42a8872b0e72143c28487eb0ade130c236806f0cee00ec060986d009900ee810803b2071019e01f86cb016202cc03b83c100a2013c08b80c7074a11ec0b180950a924acc28295090bea095c38a87370f26453c0ae80f502ca15bc033885080b313e40b7404d8df21b2c01b80a7276100fe026803f00b254dc71b816a80b304b4387800c809b00fc8168e4b2076130c09680d900b240fc38a85ff02de013202cc06d00f202a409684c31c9602c4059818f00de15fc07080df0176031c0758161297209a42a8875728724bb402c956326ee031401640df81c2130c09680b1031e01bc2bf8581024e01b405980c9019a0064011807301b603c4099816129721d5cb3992ed024251940b940d9807e16ec816403f807e057c81d847502c60364316949e807f060c238803f01b2) (q (ReplayFast.packedGroup 6 0x50c0a386b50d5e49c40cd844b026253f41ca4001901e004c019802f00020f4c01440018066004c40780b3026a1844008815302d254e400080390356039401b8779000500de004800f00da101c01d803704ca4ab201cc0090066203c0598135002254e4007800100da109c46b8367006e09949cc403788d6107a019c009002254e400780010026203cbad802f005200b60168070804702cc02a4001832a0002008c0090026203c0078015004600cc014802f00e200b426380f700ca0042019c0090046003c003801300da02cc40782a7000a042c019801f07ba07dc0ae9259122900ce0048023000a004c1538007016202cc407803700e2010c03d8167006613e40d0815d01fa024c2b640378012003c0118013054e005400380b3101e1de4016807b02ce131401c402d80da035c032803d04ca404a011c009001e004c058806d0166203c09a8023006e10841e983bb054e00b40858033080e1de4022c0e1027d00ce003877b006500de00480230026203c05981350c22003c00a806d084e235c014936d06ce0d94068802f006e101c20f80850216097c5838af9098e4ccc1d8911e806f002400a800f00da0ffc235826507b500be00380b300f6059c26284c70019008e00480b3026a10540078015000e004c036880f07a2079c21388d7005201440668367056e008c8c1917b230a135c132870d05d6035c45b900f11f2131c32a807b006e04ec20f40238012001c05981e7101e04d400983d1084e0d9c066802911ae003c00a806d0046179405e918d0f760994386938d19421b9c0b340238012001c05981e70192008c0f5880f026a004c1e8842706ce014400c8645065e00a446b800f002a01b4017856b045a0c8420f8265010a45443dd8b06805f203c05981350c2201b42a8850f0e561ce4190802f083e13e4b6d806f28da1ac40ba4033823e059a014c009250602943f4402780121c9439787e2803f585c1eb80cc8027007c0138012803f007c009c007002602cc407803301e6059c6758cd1105e00a2019c007002602c4059880f00660274662877b02ce538c172811f08520dac60f4033800e004c05880b3101e00cc413882f105633346688ccb0ef2059c03d806509f2047c1b680588067001c009880f0052538c667883505ca33ec0328c24805333fc66882e9106a0b9467c8cfd279a309a00fc007002602cc4078135003e10841b3836306ca00a4019804729c62bdc0228c26808f309457a8045810a0052019c009001e001c03680b3101e0fac25884c500f500a6004800f000e004c03680b3101e307c675802905ce059c258870f19c900a667494e319d5007e00480b3001e001c00980b100da203c00f8e2f201e404408f85e502ce33aa00fc009016604d40078007002602c4036880f01ae01ac064813103d2079c00f8105023e01f40b3804516c9007e00487790ef639fc0348eb480270024058806d0166203c3f78033026a011c0098609000e003c013806700e6034c0648131018e101c0858075084201e406b801f000201f427c841b24ae00a40d140798012003c00380b100da38bc808811f0fe2405a03ac0090c9e403c7ed81871ff901ce004813500e601d403580d71c5e403c082841b2bb60d8c1b28ffd01ca174c38f4067801200cc013800f000e004c058806d0166079c064809100e601ac06b8e2f201e404420d85e5029a3ff2013c0b323b2576400c81e7019100860648021004d004e004803300da203c003800f00ce020409880d1004201ac01380d70fd2404400987f107e6405a033c0070066203c03c83d500cd01e6004800f000e011c0598033026a1fbc058806d101e03840338421106e041473f8eb51c5e01a60c2845e80cf002405987e9252a1314344819a80c7002400780b100da02cc064809101f601cc03581a706890116004801f012e01140854047806602cc1b3813501621de40708104806700cc023806318460b946654063903e208466240478066011c3bc80b1016601f41b5806300d603ac06440638066011c1b58196808f09ac2e140338066011c01980650fde018a032c07d01621de41b5819700fe09ba023c8171046207467493cd19cd00ce019804700ce208c60f806515e5019e0238af1183201960428194808f011c662881b0aca3332023c823103a159467340338066208c40b8059101e011c1b6925919d1011e40e882319cd00ce02c87ef1832330c044809b008e01240198063999a206c9164033801202cc661808900d6032406587ef016201b4407808b08c6090c12b8cb51992196466280f7102a13140fe81450fd260c41c58033198d016604f8059010a0b94057405995ce021c60d405580f602cc08488030286064437385d50199012e0a48023020d00b606883490206034425380c88013130c004804b101e00b438a8142809701b400e8127009600b402c80d7098602ccba595a9025a03fc02a80a90df211b403181a920263f6c80b8041201a001c03c83830cf245e497590111f8e23ec15b80dd11260c2c06640638162012c01693110c4a519402e81b1025101760bc81771d765f047444059805a3b1476384c3025a1c54077812480af194480a828f225d0156016804d80da4054431805c8097130c0d2403f8ef61de43be870f003a3aec0bc81771d8e013475b402d899e069422580d7099e00b40d240379916) (ReplayFast.packedGroup 5 0x405a00fc06d202500660368ffc802701b40009018802301b4717400f81ae0074026400d8cf24baa001c01501ae002400780b100da02cc20a80032a72131c040921101ee11b4015811d001a07d40f980cd019204dc0d7801900b6476413c83750022039c026805d0062033a008c00121ca444402f81f1226500360048001098e54e4040811d0056003c03681bf000e44440048001001a462a003c009098e02ec08e802b2a72003c058806d000e039c026931100ba038441b809901d652e405c836e801b000487291812332467c0ce954080070004004800f00da40647178003000b002402880c7016601dc08b804f01ce02c4036800708f6058c04a92b33082095c2fa854929721e4c8a7803508ba043408080b480070004004800f00da403480c80e7009a0054006901720260b5c03040018002000c0028009051601b4003800f0022015c1ca84c50d1204640aa82030d8d0046004806d001e112c41b808f047644ba002c00500020a2c05880b301c200c40088779004204141b582388023203c000828b0402004c0018071016600c4100800500020a2c4078011003253f45998327084e56ec06283cd00c500464078001051608040098005245202cc064801103d2079c0299599166610ba002c001051648a440782010026001400f80490012003c001802c803f001440780010516080400980e1000602c4059801f265200c403880218ef20d84082401f800a203c000828b0402004c001947d00e1001600480e100020a2c91480b100da02cc4078135000a007c1b18007001e04142138e2f0e5e1ccc08982970b1e046475f401f816604d4407800105160804994835b0246109c75683cd0041001640780010516080400280138096008c20695ee800b0004145922901c20064029800506ce004600480b30192000c036800f0262079c0858406800b002405980c9026a02c403681e90a760412001c0010516203c008878b001202cc407800100220014003801f001e0a2c058806d0006004c013832d0656057409f844f0052015c025936f0e2a128c0a14029801202cc0088005002a003c003828b00da1314a9b80f7028656a423686b50d5e04f40cd84350f021184014828f202640340c6901680533a34893818d2261009e40780b3000e007c0008003002602c4070817080270054003806d101e1de4013803f07e9000e00480b300220014003801f001e02c4036813507aa0f3c210801303d2008408a80e500061cbc01393a90231008600480b300da02c429d804480270024003809103de04140a9877f1d6e042c17d400581a2008400240118012003c003828b00da02cc94a87e9098a))) (q (ReplayFast.packedGroup 4 0x11cc00980030e2201040108457001a19e426c813911f60adc0e180110035000e009800501ae0074011801f08e6003c384842d001212ec00c80030082008422b800d0cf2136447d82b703860046b52802c80070064009800f01ae007400f870904ca00440048159004a009c001801700761e4c10d40278846004a012cc85184600f41e983d11942166c5a1401981ae007400f800f0d2a009a009c0d7003a007c0078695003200943888013004f009c01c80990c19009600280d7003a008c00f84730012003c02080210c1e115a009c00f0d2a0092002c0d707824844002800b8016004a014c01d0055002600e8033008a003c34a802f006a4c44070802904be00e40048099009200fa019c01d006500d606b8036806700cc007869501ae11cc00e8037098e4c4408e8009027200d2007c00f01ce013400e80d700250136225800e809701b402e4031816600c2024c0b3016203d2020c06d0081011e0588188803701b434e40178162047a004c06d0012006a000c06d0002005a022c0090221010e05880b30209000e0018cca807f000c62b403d8006316a01cc06d0c4900de004806d201d00d6004806d231100ce004806d230900be03680090002462a016c06d1fb500ae0368001233100a603680092251009e0368fec804701b4806402180da) (q (ReplayFast.packedGroup 1 0x47401c809900021c546474003801e007406b8003098e4c4408e804b01c200c40218049000e011a001c0d7003a001400780090976008c00f842d0e12) (ReplayFast.packedGroup 0 0x540018029001e1c2406b826500061a5400584c72622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37681 : (runProg 6 (evenMask 217) (s37681,get4 s37681 0) p37681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h80 h85 h88 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3247,Z6986,(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4252,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),Z5282,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2554,Z6008,Z2554,Z2554⟩⟩,⟨⟨(R u8 Z146 8),Z3413,(R Z7124 u116 116),(R u8 Z146 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4520,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5397 u112 112),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u37 Z2714 37),Z6258,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z492,Z3649,Z7343,Z492⟩,⟨Z1329,Z5010,Z1329,Z1329⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u112 112),Z5513,(R (R u104 (R Z2061 u72 72) 104) u112 112),(R (R u104 (R Z2061 u72 72) 104) u112 112)⟩,⟨Z2864,Z6725,Z2864,Z2864⟩⟩,⟨⟨Z678,Z3868,Z7740,Z678⟩,⟨(R u85 Z1482 85),Z5127,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2310 101),Z5752,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,Z6851,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3273,Z7006,(R u65 Z25 65)⟩,⟨Z911,Z4308,Z911,Z911⟩,⟨(R u80 Z1644 80),Z5321,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2588 u116 116),Z6040,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z193 u72 72),Z3462,Z7144,(R Z193 u72 72)⟩,⟨(R u85 Z1126 85),Z4604,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1891 101),Z5413,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2774,Z6516,Z2774,Z2774⟩⟩,⟨⟨(R u27 Z531 27),Z3742,(R Z7518 u116 116),(R u27 Z531 27)⟩,⟨(R u27 Z1365 27),(R Z5066 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2140 u44 44),Z5574,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2928 57),Z6746,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z704,Z3922,Z7784,Z704⟩,⟨Z1511,Z5154,Z1511,Z1511⟩,⟨Z2351,Z5805,Z2351,Z2351⟩,⟨(R u121 Z3136 121),(R Z6880 u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3294,Z7035,(R u1 Z44 1)⟩,⟨Z935,Z4380,Z935,Z935⟩,⟨Z1735,Z5351,Z1735,Z1735⟩,⟨(R Z2644 u116 116),Z6089,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u8 Z309 8),Z3566,Z7174,(R u8 Z309 8)⟩,⟨(R u85 Z1189 85),(R Z4668 u112 112),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5452,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2800,Z6562,Z2800,Z2800⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3783,Z7560,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1391 91),Z5083,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2188,Z5676,Z2188,Z2188⟩,⟨(R u121 Z2944 121),Z6770,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z735,Z4116,(R Z7850 u116 116),Z735⟩,⟨Z1532,Z5180,Z1532,Z1532⟩,⟨Z2385,(R Z5851 u112 112),Z2385,Z2385⟩,⟨Z3181,Z6901,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3341,(R Z7064 u116 116),(R u1 Z91 1)⟩,⟨(R u24 Z1002 24),Z4452,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1801,Z5372,Z1801,Z1801⟩,⟨Z2661,Z6158,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z437 65),Z3613,(R Z7253 u116 116),(R u65 Z437 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4728,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u37 Z1974 37),Z5486,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2837,Z6684,Z2837,Z2837⟩⟩,⟨⟨Z621,Z3823,Z7718,Z621⟩,⟨(R u91 Z1424 91),Z5099,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2264 108),Z5706,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2976 121),Z6829,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z770,Z4184,Z770,Z770⟩,⟨Z1548,Z5205,Z1548,Z1548⟩,⟨(R Z2433 u112 112),Z5960,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3204,Z6927,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3260,Z6990,(R u1 Z7 1)⟩,⟨Z883,Z4268,Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z5296 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2562,(R Z6016 u116 116),Z2562,Z2562⟩⟩,⟨⟨(R u8 Z160 8),Z3433,Z7128,(R u8 Z160 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4536,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1873 37),(R Z5401 u112 112),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6364,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z499,Z3665,Z7352,Z499⟩,⟨Z1345,(R Z5041 u112 112),Z1345,Z1345⟩,⟨(R u121 Z2093 121),Z5520,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u24 Z2872 24),Z6729,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z688,Z3876,Z7757,Z688⟩,⟨Z1496,Z5133,Z1496,Z1496⟩,⟨(R u101 Z2317 101),(R Z5772 u112 112),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3075 u44 44),Z6855,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3277,(R Z7023 u116 116),(R u65 Z32 65)⟩,⟨Z922,Z4328,Z922,Z922⟩,⟨Z1659,Z5327,Z1659,Z1659⟩,⟨Z2592,Z6059,Z2592,Z2592⟩⟩,⟨⟨Z247,Z3488,Z7161,Z247⟩,⟨(R u85 Z1130 85),Z4620,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1896 101),Z5417,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2778,Z6530,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z548 91),Z3747,Z7525,(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),Z5071,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2150,Z5587,Z2150,Z2150⟩,⟨(R u121 Z2932 121),Z6753,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4064,(R Z7833 u116 116),(R u80 Z708 80)⟩,⟨Z1515,Z5162,Z1515,Z1515⟩,⟨Z2355,(R Z5821 u112 112),Z2355,Z2355⟩,⟨(R u121 Z3143 121),Z6884,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3301,Z7043,(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z4400,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1760,Z5357,Z1760,Z1760⟩,⟨Z2649,Z6094,Z2649,Z2649⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3572,Z7187,(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1199 u88 88),Z4680,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1936 101),Z5459,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2805,Z6578,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z592 80),Z3794,Z7565,(R u80 Z592 80)⟩,⟨(R u27 Z1395 27),Z5087,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2198 108),(R Z5680 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2948 57),Z6776,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4132,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1536,Z5184,Z1536,Z1536⟩,⟨Z2390,Z5857,Z2390,Z2390⟩,⟨Z3192,Z6908,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,Z7085,(R u1 Z104 1)⟩,⟨Z1018,Z4468,Z1018,Z1018⟩,⟨Z1814,Z5377,Z1814,Z1814⟩,⟨Z2665,Z6168,Z2665,Z2665⟩⟩,⟨⟨Z455,Z3619,(R Z7279 u116 116),Z455⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4941,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5492 u112 112),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2845,(R Z6692 u116 116),Z2845,Z2845⟩⟩,⟨⟨Z644,Z3835,(R Z7723 u116 116),Z644⟩,⟨(R u91 Z1428 91),Z5105,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5734 u112 112),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 Z2980 121),(R Z6835 u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4196,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1552,Z5214,Z1552,Z1552⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z5968,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3208,Z6931,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3265,Z6996,(R u1 Z15 1)⟩,⟨Z896,Z4280,Z896,Z896⟩,⟨(R u91 Z1597 91),Z5310,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2567,Z6024,Z2567,Z2567⟩⟩,⟨⟨Z176,Z3441,Z7134,Z176⟩,⟨(R u24 Z1108 24),Z4552,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1878 37),Z5405,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6390,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z506,Z3708,Z7361,Z506⟩,⟨Z1352,Z5053,Z1352,Z1352⟩,⟨(R u121 Z2106 121),Z5530,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u104 Z2893 104),Z6734,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z694 u16 16),Z3881,Z7761,(R Z694 u16 16)⟩,⟨Z1503,Z5137,Z1503,Z1503⟩,⟨Z2329,Z5776,Z2329,Z2329⟩,⟨(R u108 Z3094 108),Z6872,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3281,(R Z7027 u116 116),(R u1 Z36 1)⟩,⟨Z926,Z4348,Z926,Z926⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5335,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2600,Z6066,Z2600,Z2600⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3496,Z7165,(R (R Z294 u69 69) u72 72)⟩,⟨Z1140,Z4640,Z1140,Z1140⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5428,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2783,Z6536,Z2783,Z2783⟩⟩,⟨⟨(R u91 Z557 91),Z3756,Z7529,(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),Z5075,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2157 108),Z5617,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2936 121),Z6759,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4080,(R Z7839 u116 116),(R u80 Z712 80)⟩,⟨Z1519,Z5171,Z1519,Z1519⟩,⟨(R Z2376 u112 112),(R Z5839 u112 112),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3155,Z6891,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3313 u112 112),(R Z7049 u116 116),(R u65 Z68 65)⟩,⟨(R u91 Z973 91),Z4416,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1773,Z5362,Z1773,Z1773⟩,⟨Z2653,Z6102,Z2653,Z2653⟩⟩,⟨⟨(R u8 Z354 8),Z3589,Z7212,(R u8 Z354 8)⟩,⟨(R u24 Z1206 24),Z4696,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z1940 101),Z5463,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2823,Z6590,Z2823,Z2823⟩⟩,⟨⟨(R u80 Z603 80),Z3813,(R Z7693 u116 116),(R u80 Z603 80)⟩,⟨(R u27 Z1400 27),Z5091,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2222,(R Z5689 u112 112),Z2222,Z2222⟩,⟨(R u57 Z2952 57),Z6796,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4152,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1540,Z5189,Z1540,Z1540⟩,⟨Z2404,Z5867,Z2404,Z2404⟩,⟨Z3196,Z6914,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3376,(R Z7091 u116 116),(R u65 Z118 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4488 u112 112),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1822,(R Z5383 u112 112),Z1822,Z1822⟩,⟨Z2670,Z6194,Z2670,Z2670⟩⟩,⟨⟨Z475,Z3635,(R Z7287 u116 116),Z475⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4955,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1998 101),Z5497,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2853,Z6704,Z2853,Z2853⟩⟩,⟨⟨(R Z665 u69 69),Z3858,(R Z7727 u116 116),(R Z665 u69 69)⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨Z2276,Z5741,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6839,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4212,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u27 Z1559 27),Z5221,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),Z5988,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3219,Z6953,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3269,Z7000,(R u65 Z19 65)⟩,⟨Z905,Z4292,Z905,Z905⟩,⟨(R Z1629 u16 16),Z5316,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2584,Z6030,Z2584,Z2584⟩⟩,⟨⟨(R Z189 u72 72),Z3447,Z7140,(R Z189 u72 72)⟩,⟨Z1112,Z4576,Z1112,Z1112⟩,⟨(R u37 Z1885 37),Z5409,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2760,Z6498,Z2760,Z2760⟩⟩,⟨⟨Z510,Z3718,(R Z7394 u116 116),Z510⟩,⟨Z1356,Z5059,Z1356,Z1356⟩,⟨Z2122,Z5546,Z2122,Z2122⟩,⟨(R u57 Z2917 57),Z6742,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u80 Z700 80),Z3887,(R Z7765 u116 116),(R u80 Z700 80)⟩,⟨Z1507,Z5146,Z1507,Z1507⟩,⟨Z2342,(R Z5796 u112 112),Z2342,Z2342⟩,⟨(R u57 Z3106 57),Z6876,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3288,(R Z7031 u116 116),(R u1 Z40 1)⟩,⟨Z931,Z4364,Z931,Z931⟩,⟨Z1726,Z5342,Z1726,Z1726⟩,⟨Z2633,Z6082,Z2633,Z2633⟩⟩,⟨⟨(R Z298 u69 69),Z3546,(R Z7169 u116 116),(R Z298 u69 69)⟩,⟨(R u24 Z1158 24),(R Z4656 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1912 37),Z5443,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2793,(R Z6554 u116 116),Z2793,Z2793⟩⟩,⟨⟨Z567,Z3763,(R Z7553 u116 116),Z567⟩,⟨(R u91 Z1387 91),Z5079,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2161,Z5670,Z2161,Z2161⟩,⟨(R u121 Z2940 121),Z6763,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z716,Z4100,(R Z7844 u116 116),Z716⟩,⟨Z1527,(R Z5176 u112 112),Z1527,Z1527⟩,⟨Z2380,(R Z5847 u112 112),Z2380,Z2380⟩,⟨Z3173,(R Z6897 u116 116),Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z87,Z3317,Z7057,Z87⟩,⟨(R u91 Z982 91),Z4436,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1791,Z5368,Z1791,Z1791⟩,⟨Z2657,Z6130,Z2657,Z2657⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3596,Z7245,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4712,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u37 Z1970 37),(R Z5474 u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2830,Z6672,Z2830,Z2830⟩⟩,⟨⟨(R u80 Z608 80),Z3818,Z7700,(R u80 Z608 80)⟩,⟨(R u27 Z1404 27),(R Z5095 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2257 108),Z5696,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2956 57),(R Z6802 u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4168,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1544,Z5193,Z1544,Z1544⟩,⟨(R Z2429 u112 112),Z5953,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3200,Z6921,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3384,Z7118,(R u65 Z129 65)⟩,⟨(R u85 Z1070 85),Z4508,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1848,(R Z5390 u112 112),Z1848,Z1848⟩,⟨(R u37 Z2703 37),Z6226,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z483,Z3642,Z7310,Z483⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4984 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u104 Z2049 104),Z5505,(R u104 Z2049 104),(R u104 Z2049 104)⟩,⟨Z2859,Z6717,Z2859,Z2859⟩⟩,⟨⟨(R Z670 u69 69),Z3862,Z7732,(R Z670 u69 69)⟩,⟨Z1470,Z5115,Z1470,Z1470⟩,⟨(R u37 Z2285 37),Z5748,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6845,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z830,Z4232,Z830,Z830⟩,⟨(R u27 Z1566 27),Z5255,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,Z5996,Z2541,Z2541⟩,⟨Z3236,Z6957,Z3236,Z3236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3257,Z6987,(R u1 Z4 1)⟩,⟨(R u65 Z866 65),Z4256,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5283,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2557,Z6010,Z2557,Z2557⟩⟩,⟨⟨(R u8 Z153 8),Z3415,Z7125,(R u8 Z153 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4524,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z1857 104),(R Z5398 u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u101 Z2729 101),(R Z6278 u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z495,Z3651,Z7347,Z495⟩,⟨Z1330,Z5011,Z1330,Z1330⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u112 112),(R Z5514 u112 112),(R (R u104 (R Z2062 u72 72) 104) u112 112),(R (R u104 (R Z2062 u72 72) 104) u112 112)⟩,⟨(R u24 Z2866 24),Z6726,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z679,Z3873,Z7754,Z679⟩,⟨Z1483,Z5129,Z1483,Z1483⟩,⟨(R u101 Z2311 101),Z5756,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3063,(R Z6852 u116 116),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3274,Z7007,(R u65 Z26 65)⟩,⟨Z914,Z4312,Z914,Z914⟩,⟨(R u80 Z1648 80),Z5323,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2589 u116 116),Z6046,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3463,Z7158,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1127 85),Z4608,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1892 101),Z5414,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2775,(R Z6518 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R u91 Z541 91),Z3743,Z7519,(R u91 Z541 91)⟩,⟨(R u27 Z1371 27),Z5067,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2144 108),Z5575,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2929 57),Z6747,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,Z4052,Z7786,Z705⟩,⟨Z1512,(R Z5158 u112 112),Z1512,Z1512⟩,⟨Z2352,Z5812,Z2352,Z2352⟩,⟨(R u121 Z3137 121),Z6881,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3295,Z7036,(R u1 Z45 1)⟩,⟨Z936,Z4388,Z936,Z936⟩,⟨Z1736,Z5352,Z1736,Z1736⟩,⟨(R Z2645 u116 116),Z6090,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z326,Z3568,Z7177,Z326⟩,⟨(R u85 Z1190 85),(R Z4671 u112 112),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5454,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2802,Z6564,Z2802,Z2802⟩⟩,⟨⟨(R Z589 u44 44),Z3784,(R Z7561 u116 116),(R Z589 u44 44)⟩,⟨(R u91 Z1392 91),Z5084,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2193 u44 44),Z5677,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2945 121),Z6773,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z737,Z4120,Z737,Z737⟩,⟨Z1533,Z5181,Z1533,Z1533⟩,⟨Z2387,(R Z5852 u112 112),Z2387,Z2387⟩,⟨Z3186,Z6903,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,Z7065,(R u1 Z92 1)⟩,⟨Z1005,Z4456,Z1005,Z1005⟩,⟨Z1811,Z5373,Z1811,Z1811⟩,⟨Z2662,Z6160,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z441 65),Z3614,Z7254,(R u65 Z441 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4732,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5487,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2839,Z6686,Z2839,Z2839⟩⟩,⟨⟨Z640,Z3824,(R Z7719 u116 116),Z640⟩,⟨(R u91 Z1425 91),Z5100,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2265 108),Z5707,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2977 121),Z6830,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z776,Z4187,Z776,Z776⟩,⟨Z1549,Z5206,Z1549,Z1549⟩,⟨Z2434,Z5962,Z2434,Z2434⟩,⟨Z3205,(R Z6928 u116 116),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3262,Z6991,(R u1 Z9 1)⟩,⟨Z888,Z4272,Z888,Z888⟩,⟨(R u91 Z1591 91),Z5301,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2563,Z6018,Z2563,Z2563⟩⟩,⟨⟨Z161,Z3434,Z7131,Z161⟩,⟨Z1095,Z4540,Z1095,Z1095⟩,⟨(R u37 Z1874 37),(R Z5402 u112 112),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u101 Z2738 101),Z6378,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z3666,Z7356,Z501⟩,⟨Z1347,Z5050,Z1347,Z1347⟩,⟨(R u121 Z2096 121),(R Z5525 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u24 Z2874 24),Z6730,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z689,Z3878,Z7758,Z689⟩,⟨Z1500,Z5134,Z1500,Z1500⟩,⟨(R u101 Z2320 101),(R Z5773 u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3076 u44 44),Z6869,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3278,Z7024,(R u65 Z33 65)⟩,⟨Z923,Z4336,Z923,Z923⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5328,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2593 u116 116),Z6060,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u8 Z261 8),Z3489,Z7162,(R u8 Z261 8)⟩,⟨(R u85 Z1131 85),(R Z4624 u112 112),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1898 101),Z5421,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2779,Z6531,Z2779,Z2779⟩⟩,⟨⟨(R u91 Z550 91),Z3749,Z7526,(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z5072,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2154 108),(R Z5601 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2933 121),Z6754,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4068,Z7836,(R u80 Z709 80)⟩,⟨Z1516,Z5163,Z1516,Z1516⟩,⟨Z2362,Z5826,Z2362,Z2362⟩,⟨(R u121 Z3144 121),Z6885,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3303,Z7044,(R u65 Z65 65)⟩,⟨(R u91 Z967 91),Z4404,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1761,Z5359,Z1761,Z1761⟩,⟨Z2650,Z6096,Z2650,Z2650⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3574,Z7205,(R (R Z349 u69 69) u72 72)⟩,⟨(R u24 Z1202 24),Z4684,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z1937 101),Z5460,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2806,Z6580,Z2806,Z2806⟩⟩,⟨⟨(R u80 Z596 80),Z3799,Z7688,(R u80 Z596 80)⟩,⟨(R u27 Z1396 27),Z5088,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2201 108),Z5685,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2949 57),Z6777,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4136,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1537,Z5185,Z1537,Z1537⟩,⟨Z2392,Z5860,Z2392,Z2392⟩,⟨Z3193,Z6911,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,Z7086,(R u65 Z115 65)⟩,⟨Z1029,Z4472,Z1029,Z1029⟩,⟨Z1817,Z5378,Z1817,Z1817⟩,⟨Z2666,Z6178,Z2666,Z2666⟩⟩,⟨⟨Z459,Z3620,Z7282,Z459⟩,⟨(R u24 Z1223 24),(R Z4945 u112 112),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u101 Z1995 101),(R Z5493 u112 112),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2847,(R Z6694 u116 116),Z2847,Z2847⟩⟩,⟨⟨Z647,Z3840,Z7724,Z647⟩,⟨(R u91 Z1429 91),Z5106,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5735 u112 112),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u121 Z2981 121),Z6836,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4200,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1553,(R Z5215 u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z5974,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3209,Z6948,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3266,(R Z6997 u116 116),(R u1 Z16 1)⟩,⟨Z898,Z4284,Z898,Z898⟩,⟨(R u91 Z1598 91),Z5311,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2573,Z6026,Z2573,Z2573⟩⟩,⟨⟨Z181,Z3443,Z7135,Z181⟩,⟨(R u24 Z1109 24),(R Z4564 u112 112),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u37 Z1879 37),Z5406,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6392,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z507,Z3713,Z7383,Z507⟩,⟨Z1353,Z5056,Z1353,Z1353⟩,⟨(R u121 Z2109 121),Z5536,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u104 Z2899 104),Z6737,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z697 u16 16),Z3883,Z7762,(R Z697 u16 16)⟩,⟨Z1504,(R Z5141 u112 112),Z1504,Z1504⟩,⟨Z2335,Z5779,Z2335,Z2335⟩,⟨(R u108 Z3097 108),Z6873,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3282,Z7028,(R u1 Z37 1)⟩,⟨Z927,Z4352,Z927,Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5336,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2604,Z6068,Z2604,Z2604⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3512,Z7166,(R (R Z295 u69 69) u72 72)⟩,⟨Z1141,Z4644,Z1141,Z1141⟩,⟨Z1905,Z5431,Z1905,Z1905⟩,⟨Z2784,Z6546,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z558 91),Z3758,Z7530,(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),Z5076,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2158 108),(R Z5634 u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2937 121),(R Z6760 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4088,Z7840,(R u80 Z713 80)⟩,⟨Z1520,(R Z5172 u112 112),Z1520,Z1520⟩,⟨(R Z2377 u112 112),(R Z5841 u112 112),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3158,Z6892,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3314 u112 112),Z7050,(R u65 Z69 65)⟩,⟨(R u91 Z977 91),Z4420,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1786,Z5364,Z1786,Z1786⟩,⟨Z2654,Z6114,Z2654,Z2654⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3591,Z7238,(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4700,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u101 Z1941 101),Z5465,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,Z6592,Z2824,Z2824⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3814,Z7694,(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1401 27),Z5092,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2251 108),(R Z5690 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2953 57),Z6797,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z755 80),Z4156,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1541,Z5190,Z1541,Z1541⟩,⟨Z2406,Z5869,Z2406,Z2406⟩,⟨Z3197,Z6915,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3378,Z7092,(R u65 Z125 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4492,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1828,Z5384,Z1828,Z1828⟩,⟨Z2672,Z6216,Z2672,Z2672⟩⟩,⟨⟨Z478,Z3637,(R Z7289 u116 116),Z478⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4959 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1999 101),Z5498,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2855,Z6713,Z2855,Z2855⟩⟩,⟨⟨(R Z666 u69 69),Z3859,(R Z7729 u116 116),(R Z666 u69 69)⟩,⟨Z1450,Z5112,Z1450,Z1450⟩,⟨(R u37 Z2278 37),Z5743,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6842,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4220,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u27 Z1560 27),Z5233,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z5990,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3232,Z6954,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3270,Z7003,(R u65 Z21 65)⟩,⟨Z906,Z4296,Z906,Z906⟩,⟨(R u80 Z1635 80),Z5317,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2585,Z6031,Z2585,Z2585⟩⟩,⟨⟨(R Z190 u72 72),Z3449,(R Z7141 u116 116),(R Z190 u72 72)⟩,⟨Z1113,Z4584,Z1113,Z1113⟩,⟨(R u37 Z1888 37),Z5410,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2762,Z6510,Z2762,Z2762⟩⟩,⟨⟨Z511,Z3719,Z7395,Z511⟩,⟨Z1357,Z5061,Z1357,Z1357⟩,⟨Z2134,Z5548,Z2134,Z2134⟩,⟨(R u57 Z2924 57),Z6743,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u80 Z701 80),Z3888,Z7766,(R u80 Z701 80)⟩,⟨Z1508,Z5147,Z1508,Z1508⟩,⟨Z2345,(R Z5799 u112 112),Z2345,Z2345⟩,⟨(R u57 Z3112 57),Z6877,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3290,(R Z7032 u116 116),(R u1 Z41 1)⟩,⟨Z932,Z4368,Z932,Z932⟩,⟨Z1729,(R Z5345 u112 112),Z1729,Z1729⟩,⟨Z2639,Z6084,Z2639,Z2639⟩⟩,⟨⟨Z300,Z3550,Z7170,Z300⟩,⟨(R u85 Z1186 85),(R Z4660 u112 112),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1913 37),Z5444,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2794,(R Z6556 u116 116),Z2794,Z2794⟩⟩,⟨⟨Z579,Z3775,Z7554,Z579⟩,⟨(R u91 Z1388 91),Z5080,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2168,(R Z5673 u112 112),Z2168,Z2168⟩,⟨(R u121 Z2941 121),Z6765,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z717,Z4104,(R Z7845 u116 116),Z717⟩,⟨Z1528,(R Z5177 u112 112),Z1528,Z1528⟩,⟨(R Z2381 u112 112),(R Z5848 u112 112),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3174,Z6898,Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z88,Z3326,Z7058,Z88⟩,⟨Z985,Z4440,Z985,Z985⟩,⟨Z1797,Z5369,Z1797,Z1797⟩,⟨Z2658,Z6132,Z2658,Z2658⟩⟩,⟨⟨Z406,Z3601,Z7247,Z406⟩,⟨(R u24 Z1212 24),Z4716,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u37 Z1971 37),Z5479,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2831,(R Z6674 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3820,Z7702,(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1421 91),Z5096,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),Z5700,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2973 121),Z6803,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4172,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1545,Z5196,Z1545,Z1545⟩,⟨(R Z2430 u112 112),Z5954,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3201,Z6922,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3385,Z7119,(R u65 Z130 65)⟩,⟨(R u85 Z1072 85),Z4512,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5393,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u37 Z2706 37),Z6250,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z484,Z3644,(R Z7316 u116 116),Z484⟩,⟨Z1307,Z4988,Z1307,Z1307⟩,⟨(R (R u104 Z2058 104) u112 112),Z5506,(R (R u104 Z2058 104) u112 112),(R (R u104 Z2058 104) u112 112)⟩,⟨Z2860,Z6720,Z2860,Z2860⟩⟩,⟨⟨Z671,Z3863,Z7735,Z671⟩,⟨(R Z1473 u21 21),Z5116,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2291 37),Z5749,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6846,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4236,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1570 27),Z5256,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2544,Z6005,Z2544,Z2544⟩,⟨Z3240,Z6958,Z3240,Z3240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3258,(R Z6988 u116 116),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4260,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),Z5290,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2558,Z6012,Z2558,Z2558⟩⟩,⟨⟨(R u8 Z158 8),Z3417,Z7126,(R u8 Z158 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4528 u112 112),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z1859 108),(R Z5399 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2732 101),Z6358,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z497,Z3661,Z7348,Z497⟩,⟨Z1331,(R Z5039 u112 112),Z1331,Z1331⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u112 112),Z5515,(R (R u104 (R Z2063 u72 72) 104) u112 112),(R (R u104 (R Z2063 u72 72) 104) u112 112)⟩,⟨(R u24 Z2868 24),(R Z6727 u116 116),(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨Z680,Z3874,(R Z7755 u116 116),Z680⟩,⟨(R u85 Z1487 85),(R Z5131 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2313 101),Z5766,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3073 u44 44),Z6853,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3275,Z7008,(R u65 Z27 65)⟩,⟨Z918,Z4316,Z918,Z918⟩,⟨(R u80 Z1651 80),Z5325,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2590 u116 116),Z6057,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3465,(R Z7159 u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1128 85),Z4612,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1894 101),Z5415,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2776,Z6526,Z2776,Z2776⟩⟩,⟨⟨(R u91 Z544 91),Z3745,Z7521,(R u91 Z544 91)⟩,⟨(R u27 Z1374 27),Z5069,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2145 108),Z5578,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2930 121),Z6748,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z706,Z4056,Z7790,Z706⟩,⟨Z1513,Z5159,Z1513,Z1513⟩,⟨Z2353,Z5814,Z2353,Z2353⟩,⟨(R u121 Z3138 121),Z6882,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3297,Z7039,(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z4392,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1737,Z5354,Z1737,Z1737⟩,⟨Z2646,Z6091,Z2646,Z2646⟩⟩,⟨⟨Z343,Z3569,Z7178,Z343⟩,⟨Z1193,(R Z4672 u112 112),Z1193,Z1193⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5457 u112 112),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2803,Z6566,Z2803,Z2803⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3789,(R Z7562 u116 116),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1393 91),Z5085,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2195 u44 44),Z5678,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2946,Z6774,Z2946,Z2946⟩⟩,⟨⟨Z739,Z4124,Z739,Z739⟩,⟨Z1534,Z5182,Z1534,Z1534⟩,⟨Z2388,Z5853,Z2388,Z2388⟩,⟨Z3187,Z6906,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,Z7067,(R u1 Z101 1)⟩,⟨(R u24 Z1008 24),Z4460,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1812,(R Z5375 u112 112),Z1812,Z1812⟩,⟨Z2663,Z6162,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z443 65),Z3615,Z7256,(R u65 Z443 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4906,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5490 u112 112),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2840,Z6688,Z2840,Z2840⟩⟩,⟨⟨Z642,Z3830,Z7720,Z642⟩,⟨(R u91 Z1426 91),Z5101,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2269 108),Z5715,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2978 121),Z6833,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4188,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1550,Z5207,Z1550,Z1550⟩,⟨Z2438,Z5964,Z2438,Z2438⟩,⟨Z3206,Z6929,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3263,Z6992,(R u1 Z10 1)⟩,⟨Z892,Z4273,Z892,Z892⟩,⟨(R u91 Z1592 91),Z5305,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2564,Z6020,Z2564,Z2564⟩⟩,⟨⟨Z165,Z3437,Z7132,Z165⟩,⟨(R u24 Z1106 24),Z4544,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1875 37),Z5403,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2740 101),(R Z6386 u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z503,Z3668,(R Z7358 u116 116),Z503⟩,⟨Z1350,Z5051,Z1350,Z1350⟩,⟨(R u121 Z2100 121),Z5526,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u24 Z2877 24),Z6731,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z690,Z3879,(R Z7759 u116 116),Z690⟩,⟨Z1501,Z5135,Z1501,Z1501⟩,⟨(R u101 Z2322 101),Z5774,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3077 u44 44),(R Z6870 u116 116),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3279,Z7025,(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4340,Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5333 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z6062,Z2594,Z2594⟩⟩,⟨⟨Z272,Z3491,(R Z7163 u116 116),Z272⟩,⟨Z1138,Z4628,Z1138,Z1138⟩,⟨(R u101 Z1899 101),(R Z5424 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2780,Z6532,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z554 91),Z3750,(R Z7527 u116 116),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z5073,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2155 108),Z5602,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2934 121),Z6755,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4072,(R Z7837 u116 116),(R u80 Z710 80)⟩,⟨Z1517,Z5164,Z1517,Z1517⟩,⟨Z2365,Z5835,Z2365,Z2365⟩,⟨(R u121 Z3149 121),Z6887,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3305,Z7047,(R u65 Z66 65)⟩,⟨(R u91 Z970 91),Z4412,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1763,Z5360,Z1763,Z1763⟩,⟨Z2651,Z6098,Z2651,Z2651⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3575,Z7209,(R (R Z350 u69 69) u72 72)⟩,⟨(R u24 Z1203 24),Z4688,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z1938 101),Z5461,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2811,Z6584,Z2811,Z2811⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3810,Z7691,(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1397 27),Z5089,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2203 108),(R Z5687 u112 112),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),Z6778,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4140,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1538,Z5187,Z1538,Z1538⟩,⟨Z2401,Z5863,Z2401,Z2401⟩,⟨Z3194,Z6912,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,Z7089,(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z4480,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1818,Z5379,Z1818,Z1818⟩,⟨Z2667,Z6190,Z2667,Z2667⟩⟩,⟨⟨Z471,Z3632,(R Z7283 u116 116),Z471⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4946,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1996 101),Z5494,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2850,(R Z6698 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z660,Z3841,Z7725,Z660⟩,⟨(R u91 Z1430 91),Z5107,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z5736 u112 112),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 Z2982 121),Z6837,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4204,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u27 Z1554 27),Z5219,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z5976,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3210,Z6949,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3267,Z6998,(R u1 Z17 1)⟩,⟨Z901,(R Z4288 u112 112),Z901,Z901⟩,⟨Z1606,Z5314,Z1606,Z1606⟩,⟨Z2574,Z6028,Z2574,Z2574⟩⟩,⟨⟨Z187,Z3445,Z7136,Z187⟩,⟨(R u24 Z1110 24),Z4568,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u37 Z1880 37),Z5407,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,Z6394,Z2753,Z2753⟩⟩,⟨⟨Z508,Z3715,Z7387,Z508⟩,⟨Z1354,Z5057,Z1354,Z1354⟩,⟨Z2112,Z5537,Z2112,Z2112⟩,⟨(R (R Z2907 u88 88) u116 116),Z6738,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u80 Z698 80),Z3885,(R Z7763 u116 116),(R u80 Z698 80)⟩,⟨Z1505,Z5144,Z1505,Z1505⟩,⟨Z2339,Z5780,Z2339,Z2339⟩,⟨(R Z3100 u116 116),(R Z6874 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3283,Z7029,(R u1 Z38 1)⟩,⟨Z929,Z4356,Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5340,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2616,Z6078,Z2616,Z2616⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3515,(R Z7167 u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1147 u88 88),Z4648,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1910 37),Z5432,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2790,Z6548,Z2790,Z2790⟩⟩,⟨⟨Z560,Z3760,(R Z7535 u116 116),Z560⟩,⟨(R u91 Z1384 91),Z5077,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2159 108),Z5641,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2938 121),Z6761,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z714,Z4092,Z7842,Z714⟩,⟨Z1521,(R Z5174 u112 112),Z1521,Z1521⟩,⟨(R Z2378 u112 112),(R Z5843 u112 112),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3161,Z6895,Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3315 u112 112),Z7051,(R u65 Z70 65)⟩,⟨(R u91 Z979 91),Z4424,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1787,(R Z5366 u112 112),Z1787,Z1787⟩,⟨Z2655,Z6126,Z2655,Z2655⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3593,Z7242,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 Z1208 24),Z4704,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1958,(R Z5466 u112 112),Z1958,Z1958⟩,⟨Z2827,Z6594,Z2827,Z2827⟩⟩,⟨⟨(R u108 Z606 108),Z3816,Z7695,(R u108 Z606 108)⟩,⟨(R u27 Z1402 27),Z5093,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2252 108),(R Z5691 u112 112),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2954 57),Z6800,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4160,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1542,Z5191,Z1542,Z1542⟩,⟨Z2424,Z5870,Z2424,Z2424⟩,⟨Z3198,Z6916,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,Z7093,(R u65 Z126 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4496,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1834,Z5388,Z1834,Z1834⟩,⟨Z2673,(R Z6218 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z480,Z3639,Z7290,Z480⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4964,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2000 101),Z5503,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2856,Z6714,Z2856,Z2856⟩⟩,⟨⟨(R Z668 u69 69),Z3860,Z7730,(R Z668 u69 69)⟩,⟨(R Z1468 u21 21),Z5113,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u37 Z2281 37),Z5746,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6843,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z4224,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u27 Z1564 27),Z5249,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z5992,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3233,(R Z6955 u116 116),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3271,Z7004,(R u65 Z22 65)⟩,⟨Z908,Z4300,Z908,Z908⟩,⟨Z1636,Z5319,Z1636,Z1636⟩,⟨Z2586,Z6032,Z2586,Z2586⟩⟩,⟨⟨Z191,Z3456,Z7142,Z191⟩,⟨Z1114,(R Z4596 u112 112),Z1114,Z1114⟩,⟨(R u101 Z1889 101),Z5411,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2766,Z6512,Z2766,Z2766⟩⟩,⟨⟨(R u27 Z518 27),Z3722,Z7396,(R u27 Z518 27)⟩,⟨Z1358,Z5064,Z1358,Z1358⟩,⟨Z2135,(R Z5570 u112 112),Z2135,Z2135⟩,⟨(R u57 Z2925 57),(R Z6744 u116 116),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z702,Z3891,Z7767,Z702⟩,⟨Z1509,Z5151,Z1509,Z1509⟩,⟨Z2348,(R Z5800 u112 112),Z2348,Z2348⟩,⟨(R u57 Z3118 57),(R Z6878 u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3291,(R Z7033 u116 116),(R u1 Z42 1)⟩,⟨Z933,Z4372,Z933,Z933⟩,⟨Z1733,Z5346,Z1733,Z1733⟩,⟨(R Z2641 u116 116),(R Z6086 u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u8 Z305 8),Z3563,Z7171,(R u8 Z305 8)⟩,⟨(R u85 Z1187 85),(R Z4664 u112 112),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1914 37),(R Z5447 u112 112),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2796,Z6558,Z2796,Z2796⟩⟩,⟨⟨(R Z586 u16 16),Z3776,(R Z7557 u116 116),(R Z586 u16 16)⟩,⟨(R u91 Z1389 91),(R Z5081 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2170,Z5674,Z2170,Z2170⟩,⟨(R u121 Z2942 121),Z6768,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z722,Z4108,Z7847,Z722⟩,⟨Z1529,Z5178,Z1529,Z1529⟩,⟨Z2382,(R Z5849 u112 112),Z2382,Z2382⟩,⟨Z3178,Z6899,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,Z7059,(R u1 Z89 1)⟩,⟨Z989,(R Z4444 u112 112),Z989,Z989⟩,⟨Z1799,Z5370,Z1799,Z1799⟩,⟨Z2659,Z6134,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z411 1),Z3602,Z7251,(R u1 Z411 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4720,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u37 Z1972 37),(R Z5481 u112 112),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2834,(R Z6676 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3821,Z7703,(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1422 91),Z5097,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2259 108),Z5702,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2974 121),Z6804,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z765,Z4176,Z765,Z765⟩,⟨Z1546,Z5199,Z1546,Z1546⟩,⟨(R Z2431 u112 112),Z5956,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3202,Z6923,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z139,Z3395,Z7122,Z139⟩,⟨(R u85 Z1077 85),Z4513,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 Z1851 104),Z5394,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u37 Z2708 37),Z6252,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z488,Z3645,Z7317,Z488⟩,⟨Z1321,Z5002,Z1321,Z1321⟩,⟨(R (R u104 (R Z2059 u72 72) 104) u112 112),Z5507,(R (R u104 (R Z2059 u72 72) 104) u112 112),(R (R u104 (R Z2059 u72 72) 104) u112 112)⟩,⟨Z2861,Z6721,Z2861,Z2861⟩⟩,⟨⟨Z676,Z3864,(R Z7737 u116 116),Z676⟩,⟨(R u85 Z1475 85),Z5117,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2304 101),Z5750,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6847,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z852 u21 21),Z4244,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1571 27),Z5275,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2547,Z6006,Z2547,Z2547⟩,⟨Z3245,Z6982,Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3259,Z6989,(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4264,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),(R Z5292 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2560,(R Z6014 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u8 Z159 8),Z3432,Z7127,(R u8 Z159 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4532,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5400 u112 112),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u101 Z2734 101),Z6362,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z498,Z3663,Z7350,Z498⟩,⟨Z1344,(R Z5040 u112 112),Z1344,Z1344⟩,⟨(R u57 Z2067 57),Z5516,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2870,Z6728,Z2870,Z2870⟩⟩,⟨⟨Z681,Z3875,Z7756,Z681⟩,⟨(R u85 Z1493 85),Z5132,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2316 101),(R Z5769 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,Z6854,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3276,Z7022,(R u65 Z31 65)⟩,⟨Z920,Z4320,Z920,Z920⟩,⟨(R Z1654 u88 88),Z5326,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2591 u116 116),Z6058,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3486,Z7160,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1129 85),Z4616,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1895 101),Z5416,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2777,Z6529,Z2777,Z2777⟩⟩,⟨⟨(R u91 Z546 91),Z3746,Z7522,(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z5070,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2147 108),Z5579,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2931 121),Z6750,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z707,Z4060,(R Z7791 u116 116),Z707⟩,⟨Z1514,Z5161,Z1514,Z1514⟩,⟨Z2354,Z5816,Z2354,Z2354⟩,⟨(R u121 Z3142 121),Z6883,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3299,Z7042,(R u65 Z63 65)⟩,⟨(R u27 Z954 27),(R Z4396 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1759,(R Z5356 u112 112),Z1759,Z1759⟩,⟨Z2648,Z6092,Z2648,Z2648⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3570,Z7182,(R (R Z347 u69 69) u72 72)⟩,⟨Z1194,Z4676,Z1194,Z1194⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5458,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2804,Z6568,Z2804,Z2804⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3793,(R Z7563 u116 116),(R (R Z591 u16 16) u44 44)⟩,⟨Z1394,Z5086,Z1394,Z1394⟩,⟨(R u108 Z2197 108),Z5679,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2947 57),(R Z6775 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z745 u16 16),Z4128,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1535,Z5183,Z1535,Z1535⟩,⟨Z2389,Z5854,Z2389,Z2389⟩,⟨Z3188,Z6907,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,Z7084,(R u1 Z103 1)⟩,⟨Z1013,Z4464,Z1013,Z1013⟩,⟨Z1813,Z5376,Z1813,Z1813⟩,⟨Z2664,Z6166,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z450 65),Z3616,Z7262,(R u65 Z450 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4937,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5491 u112 112),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2841,(R Z6690 u116 116),Z2841,Z2841⟩⟩,⟨⟨Z643,Z3833,Z7722,Z643⟩,⟨(R u91 Z1427 91),Z5103,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R u108 Z2270 108) u112 112),Z5720,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u121 Z2979 121),Z6834,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4192,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1551,Z5212,Z1551,Z1551⟩,⟨(R (R Z2458 u16 16) u44 44),Z5966,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3207,Z6930,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3264,Z6995,(R u1 Z13 1)⟩,⟨Z894,Z4276,Z894,Z894⟩,⟨(R u91 Z1596 91),Z5307,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2565,Z6022,Z2565,Z2565⟩⟩,⟨⟨Z175,Z3439,(R Z7133 u116 116),Z175⟩,⟨(R u24 Z1107 24),Z4548,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1876 37),Z5404,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6388 u116 116),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z504,Z3670,Z7359,Z504⟩,⟨Z1351,Z5052,Z1351,Z1351⟩,⟨(R u121 Z2102 121),Z5527,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u104 Z2888 104),Z6732,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z691,Z3880,Z7760,Z691⟩,⟨Z1502,Z5136,Z1502,Z1502⟩,⟨Z2325,Z5775,Z2325,Z2325⟩,⟨(R u108 Z3090 108),Z6871,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨Z35,Z3280,Z7026,Z35⟩,⟨Z925,(R Z4344 u112 112),Z925,Z925⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5334,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2597,Z6064,Z2597,Z2597⟩⟩,⟨⟨Z290,Z3495,Z7164,Z290⟩,⟨Z1139,Z4632,Z1139,Z1139⟩,⟨(R u101 Z1901 101),Z5426,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2781,Z6534,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z555 91),Z3754,Z7528,(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),Z5074,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2156 108),Z5606,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2935 121),Z6758,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4076,(R Z7838 u116 116),(R u80 Z711 80)⟩,⟨Z1518,(R Z5165 u112 112),Z1518,Z1518⟩,⟨Z2374,Z5837,Z2374,Z2374⟩,⟨(R u121 Z3150 121),Z6890,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3308,Z7048,(R u65 Z67 65)⟩,⟨(R u91 Z971 91),Z4415,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z5361,Z1765,Z1765⟩,⟨Z2652,Z6100,Z2652,Z2652⟩⟩,⟨⟨(R Z352 u69 69),Z3579,(R Z7211 u116 116),(R Z352 u69 69)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4692,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u101 Z1939 101),Z5462,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2817,(R Z6586 u116 116),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z602 80),Z3811,Z7692,(R u80 Z602 80)⟩,⟨(R u27 Z1398 27),Z5090,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),(R Z5688 u112 112),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2951 57),Z6795,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4148,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1539,Z5188,Z1539,Z1539⟩,⟨Z2403,Z5865,Z2403,Z2403⟩,⟨Z3195,(R Z6913 u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,Z7090,(R u65 Z117 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4484,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1821,Z5380,Z1821,Z1821⟩,⟨Z2668,Z6192,Z2668,Z2668⟩⟩,⟨⟨Z472,Z3633,Z7286,Z472⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4951,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1997 101),Z5496,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2852,Z6702,Z2852,Z2852⟩⟩,⟨⟨Z663,Z3854,Z7726,Z663⟩,⟨Z1446,(R Z5108 u112 112),Z1446,Z1446⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z5737 u112 112),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z2998,Z6838,Z2998,Z2998⟩⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z4208,(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u27 Z1558 27),Z5220,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z5986,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3211,Z6950,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3268,Z6999,(R u1 Z18 1)⟩,⟨Z904,Z4289,Z904,Z904⟩,⟨(R u24 Z1621 24),Z5315,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2577,Z6029,Z2577,Z2577⟩⟩,⟨⟨(R Z188 u72 72),Z3446,Z7139,(R Z188 u72 72)⟩,⟨(R u24 Z1111 24),Z4569,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u37 Z1883 37),Z5408,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2758,Z6494,Z2758,Z2758⟩⟩,⟨⟨Z509,Z3716,(R Z7392 u116 116),Z509⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨Z2117,Z5545,Z2117,Z2117⟩,⟨(R u57 Z2916 57),Z6739,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 Z699 80),Z3886,(R Z7764 u116 116),(R u80 Z699 80)⟩,⟨Z1506,Z5145,Z1506,Z1506⟩,⟨Z2341,Z5783,Z2341,Z2341⟩,⟨Z3105,Z6875,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3284,Z7030,(R u1 Z39 1)⟩,⟨Z930,Z4360,Z930,Z930⟩,⟨Z1712,Z5341,Z1712,Z1712⟩,⟨Z2618,Z6080,Z2618,Z2618⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3545,(R Z7168 u116 116),(R (R Z297 u69 69) u72 72)⟩,⟨Z1148,(R Z4652 u112 112),Z1148,Z1148⟩,⟨(R u37 Z1911 37),Z5437,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2792,Z6552,Z2792,Z2792⟩⟩,⟨⟨Z565,Z3762,Z7536,Z565⟩,⟨(R u91 Z1385 91),Z5078,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2160,Z5661,Z2160,Z2160⟩,⟨(R u121 Z2939 121),Z6762,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z715,(R Z4096 u112 112),(R Z7843 u116 116),Z715⟩,⟨Z1526,(R Z5175 u112 112),Z1526,Z1526⟩,⟨(R Z2379 u112 112),(R Z5846 u112 112),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3172,Z6896,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3316 u112 112),Z7052,(R u65 Z71 65)⟩,⟨(R u91 Z980 91),Z4428,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,Z5367,Z1788,Z1788⟩,⟨Z2656,Z6128,Z2656,Z2656⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3595,Z7243,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4708,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u37 Z1969 37),Z5467,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2829,Z6666,Z2829,Z2829⟩⟩,⟨⟨(R u108 Z607 108),Z3817,Z7696,(R u108 Z607 108)⟩,⟨(R u27 Z1403 27),Z5094,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2253 108),(R Z5692 u112 112),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2955 57),Z6801,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4164 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1543,Z5192,Z1543,Z1543⟩,⟨Z2427,Z5872,Z2427,Z2427⟩,⟨Z3199,Z6918,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,Z7094,(R u65 Z127 65)⟩,⟨(R u85 Z1069 85),Z4504,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 Z1845 104),Z5389,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2700,Z6222,Z2700,Z2700⟩⟩,⟨⟨Z481,Z3641,Z7291,Z481⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4965,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u104 Z2043 104),Z5504,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨Z2858,Z6715,Z2858,Z2858⟩⟩,⟨⟨(R Z669 u69 69),Z3861,Z7731,(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),Z5114,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2284 37),Z5747,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6844 u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R Z4228 u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u27 Z1565 27),(R Z5251 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,Z5994,Z2537,Z2537⟩,⟨Z3234,Z6956,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3272,(R Z7005 u116 116),(R u65 Z23 65)⟩,⟨Z909,Z4304,Z909,Z909⟩,⟨(R u80 Z1642 80),(R Z5320 u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2587,Z6036,Z2587,Z2587⟩⟩,⟨⟨(R Z192 u72 72),Z3458,Z7143,(R Z192 u72 72)⟩,⟨Z1115,Z4600,Z1115,Z1115⟩,⟨(R u101 Z1890 101),Z5412,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2771,Z6514,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z522 27),Z3724,Z7512,(R u27 Z522 27)⟩,⟨(R u27 Z1363 27),Z5065,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2138 u44 44),Z5572,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2926 57),Z6745,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z703,Z3910,Z7768,Z703⟩,⟨Z1510,Z5152,Z1510,Z1510⟩,⟨Z2350,Z5802,Z2350,Z2350⟩,⟨(R u121 Z3132 121),(R Z6879 u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3292,Z7034,(R u1 Z43 1)⟩,⟨Z934,Z4376,Z934,Z934⟩,⟨Z1734,Z5350,Z1734,Z1734⟩,⟨(R Z2642 u116 116),(R Z6088 u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u8 Z308 8),Z3564,Z7172,(R u8 Z308 8)⟩,⟨(R u85 Z1188 85),(R Z4667 u112 112),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1915 37),Z5451,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2797,Z6560,Z2797,Z2797⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3780,Z7558,(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1390 91),Z5082,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2181,Z5675,Z2181,Z2181⟩,⟨(R u121 Z2943 121),Z6769,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z724,Z4112,Z7848,Z724⟩,⟨Z1530,Z5179,Z1530,Z1530⟩,⟨Z2383,(R Z5850 u112 112),Z2383,Z2383⟩,⟨Z3180,Z6900,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3339,Z7062,(R u1 Z90 1)⟩,⟨(R u24 Z1001 24),Z4448,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1800,Z5371,Z1800,Z1800⟩,⟨Z2660,(R Z6154 u116 116),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3604,Z7252,(R u65 Z434 65)⟩,⟨(R u24 Z1214 24),Z4724,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u37 Z1973 37),Z5485,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2836,Z6680,Z2836,Z2836⟩⟩,⟨⟨Z618,Z3822,Z7704,Z618⟩,⟨(R u91 Z1423 91),Z5098,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2263 108),Z5705,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2975 121),Z6805,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z768,Z4180,Z768,Z768⟩,⟨Z1547,(R Z5201 u112 112),Z1547,Z1547⟩,⟨(R Z2432 u112 112),Z5958,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3203,Z6926,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z7123,Z141⟩,⟨(R u85 Z1083 85),Z4516,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u108 Z1853 108),Z5395,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 Z2712 37),Z6256,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z491,Z3647,Z7318,Z491⟩,⟨Z1324,(R Z5005 u112 112),Z1324,Z1324⟩,⟨(R u104 (R Z2060 u72 72) 104),Z5508,(R u104 (R Z2060 u72 72) 104),(R u104 (R Z2060 u72 72) 104)⟩,⟨(R u24 Z2863 24),Z6722,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z677,Z3866,Z7738,Z677⟩,⟨(R u85 Z1481 85),Z5121,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2307 101),Z5751,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6850,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4248,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),(R Z5278 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2553,Z6007,Z2553,Z2553⟩,⟨Z3246,Z6983,Z3246,Z3246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37681 ok37681)
