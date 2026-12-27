import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s42994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129454063665) (lf 6936615359831718608908) (lf 57349)) (node (lf 1008911880453062808) (lf 3391829) (lf 1062946276331094064) (lf 1008911880453062808)) (node (lf 4228243487) (lf 8855247886883911794712) (lf 4228243487) (lf 4228243487)) (node (lf 68725987057693) (lf 16577052686) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 3288457229) (lf 2089207) (lf 8191345237617185357836) (lf 3288457229)) (node (lf 1925295) (lf 3473785) (lf 1071978764487606352) (lf 1925295)) (node (lf 1630279) (lf 8265042150715703230492) (lf 1630279) (lf 1630279)) (node (lf 12986944728738332016672) (lf 135800424169504) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10330573015638421454868) (lf 141304358985967) (lf 8560280120191559106574) (lf 10330573015638421454868)) (node (lf 106114751783081) (lf 954870333990141982) (lf 106114751783081) (lf 106114751783081)) (node (lf 7315496973) (lf 8264952085320225423400) (lf 7315496973) (lf 7315496973)) (node (lf 9076870068535266394310) (lf 9530114062) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 121506572181645) (lf 3490079) (lf 8781442900588476366880) (lf 121506572181645)) (node (lf 8120639513) (lf 1026927930309902400) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 8412724206189379584058) (lf 1761367) (lf 1761367)) (node (lf 16846282987) (lf 108863462883376) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 1335429) (lf 1153054011731804336) (lf 1153002877862707212) (lf 1335429)) (node (lf 10773348927599102173188) (lf 3211615) (lf 8781541995173441486908) (lf 10773348927599102173188)) (node (lf 11806208975238779568176) (lf 8855446045267516456984) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139103053717661) (lf 13289021510) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 14161191059) (lf 1153058410315186360) (lf 693632413309550606) (lf 14161191059)) (node (lf 11879620749) (lf 3539327) (lf 11879620749) (lf 11879620749)) (node (lf 48933166964805) (lf 8412724189696705167388) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772475619) (lf 108863664291910) (lf 15772475619) (lf 15772475619))) (node (node (lf 85232590957988797898440714) (lf 141304358904033) (lf 8707583860102396117012) (lf 85232590957988797898440714)) (node (lf 33538930286613) (lf 1008913530189774888) (lf 33538930286613) (lf 33538930286613)) (node (lf 7449862223) (lf 8486403086197690269736) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642341) (lf 9932832788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 88521357615255) (lf 3424565) (lf 87966836457504) (lf 88521357615255)) (node (lf 11585104751532957909018) (lf 1144024264971190283) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48934106603593) (lf 9371900862525073948744) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507057873125) (lf 129754989428796) (lf 132507057873125) (lf 132507057873125)))) (node (node (node (lf 10000375941) (lf 2056403) (lf 8707601870102859120652) (lf 10000375941)) (node (lf 6912598055) (lf 3408231) (lf 8707854102468317904964) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 6641584557038233780252) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 105785658228184424664186958) (lf 15973376110) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 117110136283283) (lf 2072701) (lf 7305703364793423233038) (lf 117110136283283)) (node (lf 11142328850567662002214) (lf 1026927927625547800) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15570903236) (lf 9372026939125384740892) (lf 15570903236) (lf 15570903236)) (node (lf 130307497681093) (lf 135804584968280) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 33537051025429) (lf 9482770506746634698944) (lf 140747421122580) (lf 33537051025429)) (node (lf 466983) (lf 1035935128356700206) (lf 466983) (lf 466983)) (node (lf 1728595) (lf 8264979110216524578862) (lf 1728595) (lf 1728595)) (node (lf 132506789404873) (lf 122056126218266) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 8191210140627843072142) (lf 3326269) (lf 7305703376888051138596) (lf 8191210140627843072142)) (node (lf 68723839311925) (lf 1135024766928781398) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332287234073) (lf 8855473093253559795784) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826438324327) (lf 127556637229126) (lf 69826438324327) (lf 69826438324327)))) (node (node (node (lf 891803995751956615) (lf 7852433461) (lf 8707745985290935238668) (lf 891803995751956615)) (node (lf 10920940896786378440740) (lf 3309935) (lf 8781650087062056714310) (lf 10920940896786378440740)) (node (lf 97926681115943860034904130) (lf 9297942725255005323292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9371954918370892693662) (lf 792711603165724686) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 2080579607) (lf 141304224719069) (lf 8707745986390446866446) (lf 2080579607)) (node (lf 131404458745999) (lf 1008892084880957468) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695939) (lf 9371846796239801221150) (lf 1695939) (lf 1695939)) (node (lf 9003074083391570215076) (lf 9395896332) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 88521223397517) (lf 3522835) (lf 891797393983979546) (lf 88521223397517)) (node (lf 1564823) (lf 1144021519816441908) (lf 1564823) (lf 1564823)) (node (lf 102762974726248130400632852) (lf 9298167918430513791028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150666052579048063144) (lf 130852622024736) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6510092321) (lf 3227975) (lf 882802289893998640) (lf 6510092321)) (node (lf 12953559197) (lf 1117019164512288870) (lf 12953559197) (lf 12953559197)) (node (lf 14832853203) (lf 8855446079352376918102) (lf 14832853203) (lf 14832853203)) (node (lf 9372026984762366017742) (lf 122060555403356) (lf 9372026984762366017742) (lf 9372026984762366017742))))) (node (node (node (node (lf 548869) (lf 13577312604388730732592) (lf 639588118806249484) (lf 548869)) (node (lf 15235063971) (lf 3424599) (lf 8191345257408394657840) (lf 15235063971)) (node (lf 12953575599) (lf 7822320290746845429784) (lf 12953575599) (lf 12953575599)) (node (lf 105181121531399715726917660) (lf 10737836064) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 5436219407) (lf 66528306077785) (lf 1153043559793541132) (lf 5436219407)) (node (lf 128655344124066) (lf 3219847) (lf 140753326932048) (lf 128655344124066)) (node (lf 98530627489893313900199942) (lf 9298059818845317169180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490593) (lf 1112496871911751728) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 88520954929301) (lf 141304358756543) (lf 8707908115977032499214) (lf 88520954929301)) (node (lf 16174686377) (lf 1035935127282958366) (lf 16174686377) (lf 16174686377)) (node (lf 15906611405) (lf 9297969753449839362088) (lf 15906611405) (lf 15906611405)) (node (lf 9076870067985174806694) (lf 127552879132686) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 8117288054694580748428) (lf 3309861) (lf 8560136014899087638560) (lf 8117288054694580748428)) (node (lf 16711622837) (lf 1135014321366990912) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151174) (lf 9298167921729048674362) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941613) (lf 122057602613296) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1597575) (lf 1007715) (lf 693631313797922828) (lf 1597575)) (node (lf 12148088997) (lf 3318163) (lf 891820484265033796) (lf 12148088997)) (node (lf 11806208974138999439392) (lf 6862900449926877265948) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 9298167940976811278492) (lf 974928) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 1220629) (lf 8389615675) (lf 6936696425724523053070) (lf 1220629)) (node (lf 15906250893) (lf 878287699444989976) (lf 15906250893) (lf 15906250893)) (node (lf 57730333745223) (lf 9298167905236374257692) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930162520133) (lf 1112518863621029958) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 120409073901723) (lf 141304224751841) (lf 792714904183635988) (lf 120409073901723)) (node (lf 93091568025198314593337364) (lf 1080971124227833896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040714439) (lf 8265096200508301541416) (lf 16040714439) (lf 16040714439)) (node (lf 66527500738601) (lf 129752305074196) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 88521357582479) (lf 3359031) (lf 1062937480238071840) (lf 88521357582479)) (node (lf 138001394393243) (lf 1008922877850550356) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526963769431) (lf 9150548940839411433544) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104396091597) (lf 13153992772) (lf 139104396091597) (lf 139104396091597)))) (node (node (node (lf 13221666949) (lf 1728691) (lf 792710506137124876) (lf 13221666949)) (node (lf 15503532199) (lf 3309929) (lf 990900775847329862) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 8412471988117571960860) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025195735) (lf 1112473779751305228) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 99516071190661) (lf 68727329366077) (lf 8191147080333092323342) (lf 99516071190661)) (node (lf 11879702671) (lf 1116999920173121560) (lf 11879702671) (lf 11879702671)) (node (lf 647235) (lf 6862945487022662680606) (lf 647235) (lf 647235)) (node (lf 130307766132933) (lf 140753059078248) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 51131384569883) (lf 3227907) (lf 1153043560330412052) (lf 51131384569883)) (node (lf 516119) (lf 1144021519413788718) (lf 516119) (lf 516119)) (node (lf 14430134419) (lf 8486403089496225153070) (lf 14430134419) (lf 14430134419)) (node (lf 128108608430249) (lf 17181130778) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2214846489) (lf 3440961) (lf 882795692287361060) (lf 2214846489)) (node (lf 11658900736126696767516) (lf 1080987063388209163) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 103972048137830297449857048) (lf 9372026963314640552008) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 110621361578709332567638062) (lf 14764703824) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 1155085) (lf 16712114357) (lf 8707754992490189996044) (lf 1155085)) (node (lf 128104984289447) (lf 3482023) (lf 1153051260267364422) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 8855247889082935050268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332690051153) (lf 98416223518740) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 10268893331) (lf 141304224522429) (lf 8707754993589701623822) (lf 10268893331)) (node (lf 3288719401) (lf 1080949679992627228) (lf 3288719401) (lf 3288719401)) (node (lf 1925315) (lf 9298122870339612098590) (lf 1925315) (lf 1925315)) (node (lf 61029808365639) (lf 127552744914956) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 103914386186389) (lf 3277077) (lf 140747823775770) (lf 103914386186389)) (node (lf 2023575) (lf 963877535123947578) (lf 2023575) (lf 2023575)) (node (lf 121510330785941) (lf 9371846811632964010042) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150666052578913616040) (lf 107763145932836) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 106113677910169) (lf 3162443) (lf 8707746005082144538672) (lf 106113677910169)) (node (lf 16980091061) (lf 1117024662070427760) (lf 16980091061) (lf 16980091061)) (node (lf 16846151899) (lf 9298194964217533874272) (lf 16846151899) (lf 16846151899)) (node (lf 9372026984762097385646) (lf 17181671516) (lf 9372026984762097385646) (lf 9372026984762097385646))))) (node (node (node (node (lf 548871) (lf 141303419363561) (lf 8707502790911056789516) (lf 548871)) (node (lf 55528088969251) (lf 3490139) (lf 8781650074967428808752) (lf 55528088969251)) (node (lf 12819325087) (lf 8855337958876459368472) (lf 12819325087) (lf 12819325087)) (node (lf 139103053766869) (lf 12013830180) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 5436219425) (lf 13872496543863466033208) (lf 5903624714399380570126) (lf 5436219425)) (node (lf 1941681) (lf 3441021) (lf 140752253059160) (lf 1941681)) (node (lf 127008023109831) (lf 8855392004271011168284) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564941984) (lf 1112496872717058108) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 828750302635278484) (lf 9408965512754617893054) (lf 6936669407425293664276) (lf 828750302635278484)) (node (lf 434227) (lf 1144021518340046878) (lf 434227) (lf 434227)) (node (lf 1695823) (lf 9150422822457658785832) (lf 1695823) (lf 1695823)) (node (lf 57731273498697) (lf 84672327663636) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 8117414157133615890572) (lf 3424553) (lf 8560172043696106668064) (lf 8117414157133615890572)) (node (lf 12416524441) (lf 1008916274136809539) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 9372062984415078187066) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727060930661) (lf 17181311024) (lf 68727060930661) (lf 68727060930661)))) (node (node (node (lf 873787397950718084) (lf 2056437) (lf 6493974566855176880140) (lf 873787397950718084)) (node (lf 12148056197) (lf 3490145) (lf 999906875724660804) (lf 12148056197)) (node (lf 141300197744801) (lf 8264852999531353325596) (lf 141300197744801) (lf 141300197744801)) (node (lf 69825498701915) (lf 16577691740) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 46732801187861) (lf 17114833147) (lf 7231862345302922264590) (lf 46732801187861)) (node (lf 15906349197) (lf 878300893584719896) (lf 15906349197) (lf 15906349197)) (node (lf 57730333810761) (lf 9298185919634883772444) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731139018789) (lf 16576610384) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 981886983818403986) (lf 141304224555201) (lf 8117450179329202356244) (lf 981886983818403986)) (node (lf 103915996881045) (lf 878300895061114926) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040714383) (lf 8486529186987256873000) (lf 16040714383) (lf 16040714383)) (node (lf 62129453998121) (lf 90170288537626) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 122608365609119) (lf 3359035) (lf 999887084515426336) (lf 122608365609119)) (node (lf 1548349) (lf 1117009268907638868) (lf 1548349) (lf 1548349)) (node (lf 66526426882073) (lf 8855446071655795523656) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980484301) (lf 127556503011396) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 4764852231) (lf 8121131109) (lf 8707655913298387664908) (lf 4764852231)) (node (lf 15503581351) (lf 3260781) (lf 1071965570347958342) (lf 15503581351)) (node (lf 680003) (lf 9297915703657241051164) (lf 680003) (lf 680003)) (node (lf 123710025097375) (lf 1112492471449255948) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 117110136283269) (lf 14020088513050675216444) (lf 7231970431693979353102) (lf 117110136283269)) (node (lf 131404458762415) (lf 878294296783290396) (lf 131404458762415) (lf 131404458762415)) (node (lf 745539) (lf 7822257243650597011486) (lf 745539) (lf 745539)) (node (lf 134706081079493) (lf 81373255860236) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 33537319477261) (lf 3383707) (lf 7231916395095520575514) (lf 33537319477261)) (node (lf 1564857) (lf 954870335466537012) (lf 1564857) (lf 1564857)) (node (lf 51133264076883) (lf 7822284277342989189172) (lf 51133264076883) (lf 51133264076883)) (node (lf 136904835899593) (lf 107762877497376) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 53330676293663) (lf 3178821) (lf 1044925280483409956) (lf 53330676293663)) (node (lf 12685107381) (lf 1135030264486920288) (lf 12685107381) (lf 12685107381)) (node (lf 8255152219) (lf 9150548947436481200212) (lf 8255152219) (lf 8255152219)) (node (lf 140203907735783) (lf 15972810832) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 3154370575) (lf 16443547861) (lf 990868890010124300) (lf 3154370575)) (node (lf 828759099802173604) (lf 3424627) (lf 129749620555856) (lf 828759099802173604)) (node (lf 117111478853765) (lf 8486340029205837201436) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332689952801) (lf 1112492472388780058) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10671546515) (lf 9445872513900345000124) (lf 1044913185855504398) (lf 10671546515)) (node (lf 7583703087) (lf 1135014318951071772) (lf 7583703087) (lf 7583703087)) (node (lf 6241787981) (lf 9298239963929923944478) (lf 6241787981) (lf 6241787981)) (node (lf 108203214755541699262988326) (lf 81373390077966) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 121508719730843) (lf 3490073) (lf 7231916398394055458848) (lf 121508719730843)) (node (lf 3825639465) (lf 1080971125435793466) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206549) (lf 8855392020763685584954) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255283307) (lf 120957285662756) (lf 8255283307) (lf 8255283307))) (node (node (lf 123705863938201) (lf 3293515) (lf 8117459201921619902512) (lf 123705863938201)) (node (lf 1564735) (lf 1144050657881211000) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 9150621013826612281444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 62129856946257) (lf 17181687902) (lf 62129856946257) (lf 62129856946257))))) (node (node (node (node (lf 548899) (lf 141303419347121) (lf 6493920523659648335884) (lf 548899)) (node (lf 10773132748219717271556) (lf 3277149) (lf 8117450201319434911804) (lf 10773132748219717271556)) (node (lf 17114325151) (lf 8265096191712208519192) (lf 17114325151) (lf 17114325151)) (node (lf 139103322218709) (lf 12617932860) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 1812127763) (lf 141303956185273) (lf 8117234003248553295886) (lf 1812127763)) (node (lf 1548429) (lf 3408255) (lf 1548429) (lf 1548429)) (node (lf 8486430125394151096454) (lf 8265105201110486532124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181492323) (lf 135802840088644) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269787) (lf 141304359002305) (lf 6936696429023057936404) (lf 1269787)) (node (lf 1532083) (lf 878307491728326696) (lf 1532083) (lf 1532083)) (node (lf 5436465167) (lf 7822320299542938452008) (lf 5436465167) (lf 5436465167)) (node (lf 62129454243881) (lf 103364025614356) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 52228882915343) (lf 3457327) (lf 891800693055733792) (lf 52228882915343)) (node (lf 34638710399003) (lf 1080973869248479299) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108003719927611542) (lf 9371846814931498893376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13429734148749317144652) (lf 12617187388) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 4630618117) (lf 2056439) (lf 8560009903114404757516) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 3391845) (lf 140750642348100) (lf 8412526037914533249156)) (node (lf 106115288670369) (lf 9150296715071022415900) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701903) (lf 16577790056) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 83418980840616371656237060) (lf 17114816731) (lf 8560027918612425900046) (lf 83418980840616371656237060)) (node (lf 61026184060943) (lf 954870333587488792) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490503876) (lf 9298194926834138529820) (lf 13490503876) (lf 13490503876)) (node (lf 107598678058756990325784612) (lf 129754385449040) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 18143888236557) (lf 141303419248833) (lf 990873288056635412) (lf 18143888236557)) (node (lf 9002857885867424759956) (lf 954870335063883822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 9150620980841263448104) (lf 6510223433) (lf 6510223433)) (node (lf 132506789404901) (lf 108861986488346) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 122606218043535) (lf 3522875) (lf 1153042461624074272) (lf 122606218043535)) (node (lf 33539064504349) (lf 1026938375871692886) (lf 33539064504349) (lf 33539064504349)) (node (lf 66526426865737) (lf 8855464086054305038408) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826572574827) (lf 13288210502) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 11208351879) (lf 8389566549) (lf 8560136003903971360780) (lf 11208351879)) (node (lf 57727649128485) (lf 3211631) (lf 8191345269503022563398) (lf 57727649128485)) (node (lf 1728707) (lf 8264925057125391384604) (lf 1728707) (lf 1728707)) (node (lf 9371954918371161194702) (lf 1112510063635562508) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7822230218758660702340) (lf 141304224768221) (lf 8781496933888400261134) (lf 7822230218758660702340)) (node (lf 12819226767) (lf 878307490923020316) (lf 12819226767) (lf 12819226767)) (node (lf 1695949) (lf 9150422816960100646942) (lf 1695949) (lf 1695949)) (node (lf 9003074085041039229124) (lf 96766418878476) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 51129237020685) (lf 3260685) (lf 8117414153830718210074) (lf 51129237020685)) (node (lf 1564851) (lf 1035935128759353396) (lf 1564851) (lf 1564851)) (node (lf 51133264076821) (lf 8486403092794760036404) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905372803241) (lf 120957017227296) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 53330676293661) (lf 3293509) (lf 1153049058962374692) (lf 53330676293661)) (node (lf 139100906021021) (lf 1117018065000661092) (lf 139100906021021) (lf 139100906021021)) (node (lf 6376087579) (lf 9298185950421209350228) (lf 6376087579) (lf 6376087579)) (node (lf 131407411994799) (lf 15570108504) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 113261375774854) (lf 1040503) (lf 1071933684510752780) (lf 113261375774854)) (node (lf 1044936280432255142) (lf 3375481) (lf 1044956066809086032) (lf 1044936280432255142)) (node (lf 7822338331541218279556) (lf 9371783744745506291740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332287299617) (lf 1112485875721568288) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 14429642887) (lf 2089087) (lf 990869989521817614) (lf 14429642887)) (node (lf 7583834161) (lf 878300893987373086) (lf 7583834161) (lf 7583834161)) (node (lf 7315497029) (lf 6862999535715749363752) (lf 7315497029) (lf 7315497029)) (node (lf 131407277777063) (lf 96766553096206) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 103914654638221) (lf 3244315) (lf 8117360113933724549152) (lf 103914654638221)) (node (lf 4362543129) (lf 900827140743299136) (lf 4362543129) (lf 4362543129)) (node (lf 1098999269653364884) (lf 8265105217603160948794) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 15906726115) (lf 130852890460196) (lf 15906726115) (lf 15906726115))) (node (node (lf 1008894837821505688) (lf 3244369) (lf 96762929479728) (lf 1008894837821505688)) (node (lf 8523358271) (lf 7379454317788934766616) (lf 8523358271) (lf 8523358271)) (node (lf 68725718605853) (lf 12013633548) (lf 68725718605853) (lf 68725718605853)) (node (lf 62129856716849) (lf 17181802604) (lf 62129856716849) (lf 62129856716849)))))) (node (node (node (node (node (lf 90117) (lf 13577312605488510992464) (lf 7231763265011608305676) (lf 90117)) (node (lf 1335331) (lf 3490133) (lf 1071953475720052784) (lf 1335331)) (node (lf 8523341871) (lf 9150395792063801491480) (lf 8523341871) (lf 8523341871)) (node (lf 68725718556701) (lf 12013699092) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 5435940877) (lf 2023655) (lf 8560280119092047478796) (lf 5435940877)) (node (lf 1532067) (lf 3506553) (lf 1062977062656868432) (lf 1532067)) (node (lf 56630151028807) (lf 8486403079600620503068) (lf 56630151028807) (lf 56630151028807)) (node (lf 12986944727638820388896) (lf 1112510064977739808) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 84628054252200188107210772) (lf 141304358985951) (lf 8781641049076476379150) (lf 84628054252200188107210772)) (node (lf 132503030849705) (lf 963877533244899358) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832738501) (lf 8486313014205142695976) (lf 14832738501) (lf 14832738501)) (node (lf 9076870068535266394278) (lf 9530179598) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 121508719730837) (lf 3178789) (lf 7305757417884556427296) (lf 121508719730837)) (node (lf 12953526453) (lf 1035935129564659776) (lf 12953526453) (lf 12953526453)) (node (lf 52232775721031) (lf 8486511182484352008250) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958123) (lf 11811815472) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1597573) (lf 1153054011597586608) (lf 5903651734897633214476) (lf 1597573)) (node (lf 12148056227) (lf 3244383) (lf 1153030368875036732) (lf 12148056227)) (node (lf 11806208975238779568160) (lf 9150593950447406153752) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9298167940976811344076) (lf 16577511494) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 10403111059) (lf 2056315) (lf 8117261024846317568014) (lf 10403111059)) (node (lf 15906250917) (lf 107214463729675) (lf 15906250917) (lf 15906250917)) (node (lf 57729259987013) (lf 8486511165991677591580) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007331) (lf 990900781685899334) (lf 15504007331) (lf 15504007331))) (node (node (lf 85232590957989897410068490) (lf 141304358904001) (lf 738671708118220820) (lf 85232590957989897410068490)) (node (lf 31339638464533) (lf 1026927928699289640) (lf 31339638464533) (lf 31339638464533)) (node (lf 6375989263) (lf 8855337967672552390696) (lf 6375989263) (lf 6375989263)) (node (lf 62129454227529) (lf 120956211920916) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 88521357615247) (lf 3473717) (lf 990879885126402080) (lf 88521357615247)) (node (lf 105016045559963) (lf 1144024264971190339) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882133) (lf 8265105225299742343240) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104127639781) (lf 130854501072956) (lf 139104127639781) (lf 139104127639781)))) (node (node (node (lf 11074117765) (lf 2056371) (lf 7231916387398939181068) (lf 11074117765)) (node (lf 11342766243) (lf 3424615) (lf 8560289157077627813956) (lf 11342766243)) (node (lf 9445602264933595545776) (lf 7379454319987958022172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 105784551419033653416149022) (lf 2097331) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 86321931657349) (lf 68727732019293) (lf 792711605111881742) (lf 86321931657349)) (node (lf 91277957943850287122137102) (lf 1035935126880305176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 647245) (lf 9298275991627431346204) (lf 647245) (lf 647245)) (node (lf 130307497681061) (lf 135805524607064) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 51129237069845) (lf 9482770504547611443392) (lf 990873288056700948) (lf 51129237069845)) (node (lf 466967) (lf 1080971124630487086) (lf 466967) (lf 466967)) (node (lf 5839167571) (lf 9150422825756193669166) (lf 5839167571) (lf 5839167571)) (node (lf 132506789404841) (lf 127553684439066) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 8191210140077751713934) (lf 3350935) (lf 792723699739787300) (lf 8191210140077751713934)) (node (lf 68723839311901) (lf 1144031966183538774) (lf 68723839311901) (lf 68723839311901)) (node (lf 66526963769369) (lf 9150620998433449492552) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438291503) (lf 129755660517446) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 106507) (lf 16980582645) (lf 891789697402585100) (lf 106507)) (node (lf 10920940896786848227366) (lf 3342703) (lf 8707908146763358076998) (lf 10920940896786848227366)) (node (lf 97926090784102505085681668) (lf 9371729701549977747484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371950412022486253726) (lf 1112485874513608718) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 5838675991) (lf 141304224719037) (lf 8781532962685419290638) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 1008913529384468508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794255) (lf 8265096195010743402526) (lf 1794255) (lf 1794255)) (node (lf 9003074085041038983332) (lf 9395961868) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 103914654638235) (lf 3178773) (lf 8191246166121964421146) (lf 103914654638235)) (node (lf 2023615) (lf 878307492936286266) (lf 2023615) (lf 2023615)) (node (lf 102762974708232082422267924) (lf 9150666023434607001652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8855486620552901755048) (lf 17181179936) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88521357631641) (lf 3260743) (lf 8117450194722365145136) (lf 88521357631641)) (node (lf 16980123837) (lf 1135033563021803622) (lf 16980123837) (lf 16980123837)) (node (lf 16846135515) (lf 9150593984532266614870) (lf 16846135515) (lf 16846135515)) (node (lf 9372026984762366017710) (lf 127558113624156) (lf 9372026984762366017710) (lf 9372026984762366017710))))) (node (node (node (node (lf 90119) (lf 132507192107241) (lf 8117206980551277395980) (lf 90119)) (node (lf 1368227) (lf 3490135) (lf 8560280138883256778800) (lf 1368227)) (node (lf 12953575583) (lf 7896107267041817853976) (lf 12953575583) (lf 12953575583)) (node (lf 105181121517887267174711324) (lf 12013797408) (lf 105181121517887267174711324) (lf 105181121517887267174711324))) (node (node (lf 3288604685) (lf 66527500640313) (lf 8781695091172493295628) (lf 3288604685)) (node (lf 1450149) (lf 3375485) (lf 140753461166160) (lf 1450149)) (node (lf 98531217785703672605851654) (lf 9371846795140289593372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474209) (lf 135801497845808) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 101715631349909) (lf 140204578824415) (lf 8781713106670514438158) (lf 101715631349909)) (node (lf 16174817457) (lf 1080971123556745246) (lf 16174817457) (lf 16174817457)) (node (lf 14832738445) (lf 7822257249148155150376) (lf 14832738445) (lf 14832738445)) (node (lf 1908841) (lf 129751902421006) (lf 1908841) (lf 1908841))) (node (node (lf 8117414157133615939732) (lf 3326245) (lf 882793493264105504) (lf 8117414157133615939732)) (node (lf 12953526441) (lf 1144021520621748288) (lf 12953526441) (lf 12953526441)) (node (lf 103367511432038939215151126) (lf 9371954898024021098554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722712165) (lf 127555160834096) (lf 62129722712165) (lf 62129722712165)))) (node (node (node (lf 1335443) (lf 1007699) (lf 8117261023746805940236) (lf 1335443)) (node (lf 11342749829) (lf 3342687) (lf 1153030369411907652) (lf 11342749829)) (node (lf 106115691421857) (lf 7379409283991684235292) (lf 106115691421857) (lf 106115691421857)) (node (lf 9298154428528259072156) (lf 2023504) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 29139004497941) (lf 8523833451) (lf 720654011073822734) (lf 29139004497941)) (node (lf 12684927117) (lf 878288798956634136) (lf 12684927117) (lf 12684927117)) (node (lf 48933703852101) (lf 9371954881531346681884) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930162520101) (lf 1071965574978715718) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 837756402579759250) (lf 141304224751809) (lf 8117360107336654782484) (lf 837756402579759250)) (node (lf 93091568007182266614972436) (lf 1116999921246863400) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 13893165199) (lf 9298113868637915480104) (lf 13893165199) (lf 13893165199)) (node (lf 57731139051561) (lf 130851816718356) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 122606352326807) (lf 3408183) (lf 1071944679627030560) (lf 122606352326807)) (node (lf 12819325083) (lf 1026937276360065108) (lf 12819325083) (lf 12819325083)) (node (lf 53332287348761) (lf 9298122893429356281928) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980517101) (lf 13154058308) (lf 16980517101) (lf 16980517101)))) (node (node (node (lf 13221798021) (lf 9224480056518695862450) (lf 8117360102938608271372) (lf 13221798021)) (node (lf 11745419427) (lf 3178861) (lf 999907975236288582) (lf 11745419427)) (node (lf 1597507) (lf 8486258964412544385052) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 1112477078286237708) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 117108257235077) (lf 68726792364093) (lf 8560081961807954444302) (lf 117108257235077)) (node (lf 16040468655) (lf 1135014318682636312) (lf 16040468655) (lf 16040468655)) (node (lf 745551) (lf 7822176178857304195102) (lf 745551) (lf 745551)) (node (lf 130307766132901) (lf 140754066145384) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 18143888187405) (lf 3318163) (lf 6936696432321592819738) (lf 18143888187405)) (node (lf 319511) (lf 878304193998700596) (lf 319511) (lf 319511)) (node (lf 14698569875) (lf 9371846805035894243374) (lf 14698569875) (lf 14698569875)) (node (lf 136905372803301) (lf 90170691190816) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 35736342749209) (lf 3473729) (lf 90165859713060) (lf 35736342749209)) (node (lf 11658900734477227950108) (lf 1080987063388209219) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1794139) (lf 9372062992111659581512) (lf 1794139) (lf 1794139)) (node (lf 110621361574202983892762670) (lf 14898937936) (lf 110621361574202983892762670) (lf 110621361574202983892762670)))) (node (node (node (lf 9887797112474035109892) (lf 16980549861) (lf 8781541968785162420236) (lf 9887797112474035109892)) (node (lf 128104984289445) (lf 3539313) (lf 120952453791824) (lf 128104984289445)) (node (lf 125907840344261) (lf 7822257242551085383708) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051105) (lf 135799618863124) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 10671562903) (lf 139104664527069) (lf 78071231807502) (lf 10671562903)) (node (lf 62125695688745) (lf 1080971123422527516) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925339) (lf 8855446048566051340318) (lf 1925339) (lf 1925339)) (node (lf 61029808136231) (lf 129751768203276) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 121506572230805) (lf 3326229) (lf 990876586591584282) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 1008913531397734458) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 117112149942421) (lf 8265096210403906191418) (lf 117112149942421) (lf 117112149942421)) (node (lf 1925227) (lf 108862657576996) (lf 1925227) (lf 1925227))) (node (node (lf 123705863954585) (lf 3195211) (lf 8781532981377116962864) (lf 123705863954585)) (node (lf 139100905971869) (lf 1135039060579942512) (lf 139100905971869) (lf 139100905971869)) (node (lf 14967070875) (lf 9150666047623862812768) (lf 14967070875) (lf 14967070875)) (node (lf 9372022478413690945710) (lf 127558247841886) (lf 9372022478413690945710) (lf 9372022478413690945710))))) (node (node (node (node (lf 155659) (lf 132507192074417) (lf 8781289767206029213708) (lf 155659)) (node (lf 55528894275619) (lf 3178845) (lf 8707908134668730171440) (lf 55528894275619)) (node (lf 17114325179) (lf 9150485864056349065240) (lf 17114325179) (lf 17114325179)) (node (lf 121510733455517) (lf 16577232932) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 1204243) (lf 113643491687329514818043960) (lf 6493920524759159963662) (lf 1204243)) (node (lf 1548453) (lf 3539325) (lf 140752387293272) (lf 1548453)) (node (lf 127008023044231) (lf 9150539909450900865052) (lf 127008023044231) (lf 127008023044231)) (node (lf 140752589668512) (lf 1112497972228702268) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 101165338640532) (lf 141304359002361) (lf 693635711844433940) (lf 101165338640532)) (node (lf 483379) (lf 878297596123529256) (lf 483379) (lf 483379)) (node (lf 5436465223) (lf 9297996775047603634216) (lf 5436465223) (lf 5436465223)) (node (lf 57731273498665) (lf 87970862596116) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302559) (lf 3457321) (lf 8707745996286051516448) (lf 1302559)) (node (lf 16711622825) (lf 1008916280780783688) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 7896107289032050409536) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129722662989) (lf 107764756545596) (lf 62129722662989) (lf 62129722662989)))) (node (node (node (lf 1089541) (lf 2007267) (lf 6936696424625011425292) (lf 1089541)) (node (lf 15369412773) (lf 3514795) (lf 1044942872669454404) (lf 15369412773)) (node (lf 106115557105825) (lf 8412426952121298173980) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690034719) (lf 14899634270) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 83417800140907063963435012) (lf 16980599019) (lf 738668410120208398) (lf 83417800140907063963435012)) (node (lf 1062952877964951692) (lf 878304192119652376) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12101532535098123534404) (lf 9371972895929856196636) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 64328745918501) (lf 120958292295760) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 981886983952621714) (lf 141303956250849) (lf 891794095449096212) (lf 981886983952621714)) (node (lf 134702322458773) (lf 878304193596047406) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223439) (lf 8855464068462118993960) (lf 6510223439) (lf 6510223439)) (node (lf 66527500509225) (lf 96767358402586) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87421577519247) (lf 3391803) (lf 1062937480238137376) (lf 87421577519247)) (node (lf 35738222026805) (lf 1135023667417153620) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332287332425) (lf 9150593976835685220424) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298240007368016167116) (lf 129755526299716) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 4764917767) (lf 8121131093) (lf 8781442889593360089100) (lf 4764917767)) (node (lf 15503515783) (lf 3309933) (lf 140750776565830) (lf 15503515783)) (node (lf 811075) (lf 9371702679952213475356) (lf 811075) (lf 811075)) (node (lf 140202833862815) (lf 98415686582284) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 6641530511650192507012) (lf 14020088513050138345532) (lf 7305757407988951777294) (lf 6641530511650192507012)) (node (lf 131403519221903) (lf 878297595318222876) (lf 131403519221903) (lf 131403519221903)) (node (lf 876611) (lf 7896044219945569435678) (lf 876611) (lf 876611)) (node (lf 134706081079461) (lf 84671790792716) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 51129505521677) (lf 3178765) (lf 792718202181648410) (lf 51129505521677)) (node (lf 1515687) (lf 963877534721294388) (lf 1515687) (lf 1515687)) (node (lf 51132995625029) (lf 8265006135112823734324) (lf 51132995625029) (lf 51132995625029)) (node (lf 136904835899561) (lf 108862389141536) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 35736342732825) (lf 3195205) (lf 1062939679261327396) (lf 35736342732825)) (node (lf 139100906021045) (lf 1144037463741677664) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241869851) (lf 8412724220483030745172) (lf 6241869851) (lf 6241869851)) (node (lf 132507192058031) (lf 2097232) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 81605370723245044522893318) (lf 16443547829) (lf 999876089399083020) (lf 81605370723245044522893318)) (node (lf 8560118009301034123428) (lf 3506547) (lf 130849266401360) (lf 8560118009301034123428)) (node (lf 125908377247941) (lf 8855274910680699322396) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332555800657) (lf 135800021516314) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 14429642899) (lf 9445872513899808129212) (lf 1062927584633421838) (lf 14429642899)) (node (lf 4362477609) (lf 1144021518205829148) (lf 4362477609) (lf 4362477609)) (node (lf 7315529805) (lf 9298275992726942973982) (lf 7315529805) (lf 7315529805)) (node (lf 131407277777123) (lf 84671925010446) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 88521223348365) (lf 3522841) (lf 7305703374689027883040) (lf 88521223348365)) (node (lf 3825639449) (lf 1116999922454822970) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 9150539925943575281722) (lf 134704470204565) (lf 134704470204565)) (node (lf 7449960547) (lf 122056797306916) (lf 7449960547) (lf 7449960547))) (node (node (lf 123708011454621) (lf 3342667) (lf 8191246178216592326704) (lf 123708011454621)) (node (lf 4362592315) (lf 1144052856904466556) (lf 4362592315) (lf 4362592315)) (node (lf 1810525) (lf 9150666049822886068324) (lf 1810525) (lf 1810525)) (node (lf 62129856946225) (lf 129757942218856) (lf 62129856946225) (lf 62129856946225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303419314353) (lf 6936642381429482881036) (lf 77978150488493595035746308)) (node (lf 10773348927599102173218) (lf 3293533) (lf 8560172059089269456956) (lf 10773348927599102173218)) (node (lf 1581121) (lf 9150539907251877609496) (lf 1581121) (lf 1581121)) (node (lf 123709890928797) (lf 16577429564) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 82814444134824463330082835) (lf 9445854497302812360888) (lf 8559955861018387841038) (lf 82814444134824463330082835)) (node (lf 1941693) (lf 3441023) (lf 1941693) (lf 1941693)) (node (lf 8486466157489704943750) (lf 8855401011470265925660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 106993846205060452603936802) (lf 1112516664463523908) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 32437673631771) (lf 141304358969585) (lf 7231844334202947633172) (lf 32437673631771)) (node (lf 1466531) (lf 900827139132686376) (lf 1466531) (lf 1466531)) (node (lf 6375989319) (lf 7896107275837910876200) (lf 6375989319) (lf 6375989319)) (node (lf 66527500755017) (lf 107762072190996) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 52231030431759) (lf 3522863) (lf 8117459193125526880288) (lf 52231030431759)) (node (lf 11584834534455804051482) (lf 1080973874818842696) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1108007568553853078) (lf 9298167925027583557696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13429788193594314408012) (lf 120958896275516) (lf 13429788193594314408012) (lf 13429788193594314408012)))) (node (node (node (lf 2483200005) (lf 2023651) (lf 8707583855704349605900) (lf 2483200005)) (node (lf 1368103) (lf 3424613) (lf 1062957271447437380) (lf 1368103)) (node (lf 141300197695665) (lf 9297870667660967264284) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689936415) (lf 15839158380) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 86321931657363) (lf 17114816699) (lf 8707601871202370748430) (lf 86321931657363)) (node (lf 61026049777679) (lf 963877532842246168) (lf 61026049777679) (lf 61026049777679)) (node (lf 127556839325892) (lf 9371981903129110954012) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307766132963) (lf 130853897093200) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 33537319477275) (lf 9482770506747171700960) (lf 999880487445594132) (lf 33537319477275)) (node (lf 9002839869819446395028) (lf 963877534318641198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965257) (lf 9150666016837537234984) (lf 7583965257) (lf 7583965257)) (node (lf 136904835916005) (lf 10335420442) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 122608365592719) (lf 3178813) (lf 1153043561135718432) (lf 122608365592719)) (node (lf 68723570860085) (lf 1035945575126450262) (lf 68723570860085) (lf 68723570860085)) (node (lf 48933972287513) (lf 9150611991234194735176) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826572574823) (lf 13288276038) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 13355835527) (lf 8389566517) (lf 882782498147827724) (lf 13355835527)) (node (lf 10920724719606218145828) (lf 3244399) (lf 8781641079862801956934) (lf 10920724719606218145828)) (node (lf 1859779) (lf 8412499009715336232988) (lf 1859779) (lf 1859779)) (node (lf 8265145767599913156766) (lf 1112511163147206668) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7822230220957683957892) (lf 141304224768189) (lf 882783597659455502) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 900827138327379996) (lf 16040583343) (lf 16040583343)) (node (lf 1679555) (lf 9297996769550045495326) (lf 1679555) (lf 1679555)) (node (lf 9003074085041039229092) (lf 103363488743436) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 51131384569877) (lf 3293453) (lf 882790194729222170) (lf 51131384569877)) (node (lf 1466535) (lf 1080971125033140276) (lf 1466535) (lf 1466535)) (node (lf 48933972254741) (lf 8855337974269622157364) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506789159081) (lf 122056528871456) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 4362346521) (lf 3342661) (lf 7231970450385677025328) (lf 4362346521)) (node (lf 12953559221) (lf 1135032463510175844) (lf 12953559221) (lf 12953559221)) (node (lf 6107586587) (lf 9298239993616737894484) (lf 6107586587) (lf 6107586587)) (node (lf 140203773485231) (lf 15838576728) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 113261375897743) (lf 974951) (lf 140746884251660) (lf 113261375897743)) (node (lf 1044936280432255140) (lf 3408249) (lf 1071977664975962192) (lf 1044936280432255140)) (node (lf 8412634141899923931268) (lf 7822284264148849655836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 1112492472791433248) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1253401) (lf 14093884496544902529086) (lf 1044913185855569934) (lf 1253401)) (node (lf 11879702697) (lf 878304192522305566) (lf 11879702697) (lf 11879702697)) (node (lf 5167947789) (lf 7084360464600666636328) (lf 5167947789) (lf 5167947789)) (node (lf 128108608413863) (lf 103363622961166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 121506840682637) (lf 3277083) (lf 8191147090228696973344) (lf 121506840682637)) (node (lf 8120705081) (lf 954870336271843392) (lf 8120705081) (lf 8120705081)) (node (lf 1098995421161226388) (lf 8855401027962940342330) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846266603) (lf 17181212708) (lf 16846266603) (lf 16846266603))) (node (node (lf 8265006124671624773784) (lf 3260753) (lf 990888681219424304) (lf 8265006124671624773784)) (node (lf 4228341807) (lf 7084360455804573614104) (lf 4228341807) (lf 4228341807)) (node (lf 53332555767885) (lf 9396215820) (lf 53332555767885) (lf 53332555767885)) (node (lf 62129722695761) (lf 17181818990) (lf 62129722695761) (lf 62129722695761)))))) (node (node (node (node (node (lf 155653) (lf 13577312605488510992432) (lf 7305550241306580729868) (lf 155653)) (node (lf 11208532131) (lf 3359063) (lf 990888681219489840) (lf 11208532131)) (node (lf 8523341855) (lf 7822284261949826400280) (lf 8523341855) (lf 8523341855)) (node (lf 105181121531399715726983244) (lf 12013748250) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 3288604687) (lf 2023639) (lf 1153042460281896972) (lf 3288604687)) (node (lf 1925307) (lf 3539321) (lf 1071984262045827152) (lf 1925307)) (node (lf 56630687899719) (lf 8855337961075482624028) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490653) (lf 1112511164489383968) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 10330573028833030774806) (lf 141304358887647) (lf 1153042460416114702) (lf 10330573028833030774806)) (node (lf 132504104607919) (lf 1008913529518686238) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906480325) (lf 8855247895680004816936) (lf 15906480325) (lf 15906480325)) (node (lf 9076843046387410583718) (lf 120955809267726) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 121508719730829) (lf 3195173) (lf 846764696781946912) (lf 121508719730829)) (node (lf 12416622761) (lf 1080971125838446656) (lf 12416622761) (lf 12416622761)) (node (lf 52232775720983) (lf 8855446063959214129210) (lf 52232775720983) (lf 52232775720983)) (node (lf 1925347) (lf 11811881008) (lf 1925347) (lf 1925347)))) (node (node (node (lf 1204359) (lf 1007733) (lf 6493947545257412608012) (lf 1204359)) (node (lf 15369281699) (lf 3277151) (lf 990895278289256508) (lf 15369281699)) (node (lf 11806208975238779502624) (lf 6198817663272125448220) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8265136760400524181660) (lf 655411) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 14161240211) (lf 8523849851) (lf 8781343811501069385742) (lf 14161240211)) (node (lf 12685025421) (lf 107215269134347) (lf 12685025421) (lf 12685025421)) (node (lf 48933703852103) (lf 8855446047466539712540) (lf 48933703852103) (lf 48933703852103)) (node (lf 8634112179769926238370) (lf 1112510067527876678) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 102815008792731) (lf 141304358772929) (lf 7231916391796985692180) (lf 102815008792731)) (node (lf 33538661720085) (lf 1035935127954047016) (lf 33538661720085) (lf 33538661720085)) (node (lf 7449731087) (lf 9150485872852442087464) (lf 7449731087) (lf 7449731087)) (node (lf 62129454227497) (lf 122055723565076) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 105014166282395) (lf 3506485) (lf 999887084515360800) (lf 105014166282395)) (node (lf 12685107355) (lf 1144024269602144328) (lf 12685107355) (lf 12685107355)) (node (lf 48934106603545) (lf 8486466154184659615816) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104396091621) (lf 17181409340) (lf 139104396091621) (lf 139104396091621)))) (node (node (node (lf 13221601413) (lf 1859795) (lf 7305703363693911605260) (lf 13221601413)) (node (lf 11745435815) (lf 3539303) (lf 1153043563551637572) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 7822176177757792567324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 105785658228184424664121374) (lf 1112467182681440268) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 99516339658901) (lf 68727731888189) (lf 792711605648752654) (lf 99516339658901)) (node (lf 11879702695) (lf 1080947480969371672) (lf 11879702695) (lf 11879702695)) (node (lf 630851) (lf 9372062967922403770396) (lf 630851) (lf 630851)) (node (lf 125909316706469) (lf 135805658841176) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 33537051025421) (lf 9482761497348356702400) (lf 140747421188116) (lf 33537051025421)) (node (lf 516147) (lf 1116999921649516590) (lf 516147) (lf 516147)) (node (lf 14430150867) (lf 7896107279136445759534) (lf 14430150867) (lf 14430150867)) (node (lf 136904835915977) (lf 129752707727386) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1318945) (lf 3375425) (lf 8707655926492527198244) (lf 1318945)) (node (lf 68723570810909) (lf 1026943873429831776) (lf 68723570810909) (lf 68723570810909)) (node (lf 66526426767385) (lf 9371981927318366765128) (lf 66526426767385) (lf 66526426767385)) (node (lf 110621361578709332567834702) (lf 130855172161606) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 122891) (lf 16712114405) (lf 8117459182130410602508) (lf 122891)) (node (lf 10920940896786848227364) (lf 3441009) (lf 8781695123058330501190) (lf 10920940896786848227364)) (node (lf 97926681079912863791333380) (lf 7084360458003596869660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 98415820800014) (lf 1843297) (lf 1843297))) (node (node (lf 5838659603) (lf 141304224653533) (lf 8117459183229922230286) (lf 5838659603)) (node (lf 1450033) (lf 1026927927893983260) (lf 1450033) (lf 1450033)) (node (lf 1925327) (lf 9150539910550412492830) (lf 1925327) (lf 1925327)) (node (lf 1892455) (lf 120955675049996) (lf 1892455) (lf 1892455))) (node (node (lf 121506840682651) (lf 3195157) (lf 990876586591518746) (lf 121506840682651)) (node (lf 1368215) (lf 900827140340645946) (lf 1368215) (lf 1368215)) (node (lf 102762974726246480931749908) (lf 8265006138411358617658) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9150634525732254580904) (lf 96768029491236) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 106113677910173) (lf 3293511) (lf 8191237171017337569328) (lf 106113677910173)) (node (lf 139101174472861) (lf 1144040762276560998) (lf 139101174472861) (lf 139101174472861)) (node (lf 14832853147) (lf 9298167937122211463254) (lf 14832853147) (lf 14832853147)) (node (lf 8855513644349823500462) (lf 129757136912476) (lf 8855513644349823500462) (lf 8855513644349823500462))))) (node (node (node (node (lf 155655) (lf 141303419363565) (lf 8190993956846249820172) (lf 155655)) (node (lf 1859747) (lf 3211609) (lf 8707854091473201627184) (lf 1859747)) (node (lf 17114341567) (lf 8265042148516679974936) (lf 17114341567) (lf 17114341567)) (node (lf 105181121531399715324264476) (lf 10738393120) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 5436088333) (lf 13872496543863466164312) (lf 8781713105571002810380) (lf 5436088333)) (node (lf 1548465) (lf 3391869) (lf 999920069864292440) (lf 1548465)) (node (lf 98531217821735768159698950) (lf 8265096193911231774748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140752589668572) (lf 1112516663121346608) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 828750302635278484) (lf 9445881521099734106302) (lf 5903651739295679725588) (lf 828750302635278484)) (node (lf 1080969475564880040) (lf 1116999920575774750) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15906480269) (lf 8264979106917989695528) (lf 15906480269) (lf 15906480269)) (node (lf 62129454243941) (lf 130851414065166) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 8117414157133615939724) (lf 3375401) (lf 882793493800976416) (lf 8117414157133615939724)) (node (lf 12953526425) (lf 954873085252239432) (lf 12953526425) (lf 12953526425)) (node (lf 103367511405016791359471638) (lf 9150666026733141884986) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727060930667) (lf 129754184122416) (lf 68727060930667) (lf 68727060930667)))) (node (node (node (lf 1597587) (lf 111830139851395718072385586) (lf 8191048000041778364428) (lf 1597587)) (node (lf 15369314469) (lf 3375457) (lf 107758045757508) (lf 15369314469)) (node (lf 106115691323553) (lf 7822131141761518780444) (lf 106115691323553) (lf 106115691323553)) (node (lf 9298167940976408625308) (lf 1466456) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 46731190542357) (lf 8523833435) (lf 8560009904213916385294) (lf 46731190542357)) (node (lf 15906349221) (lf 878294296514854936) (lf 15906349221) (lf 15906349221)) (node (lf 57729796874309) (lf 8486529180390187106332) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930430971973) (lf 1112519963132674118) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 981871590655615122) (lf 141304224686305) (lf 7231970434992514236436) (lf 981871590655615122)) (node (lf 103916265447573) (lf 1135014319756378152) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040845519) (lf 8855446054063609479208) (lf 16040845519) (lf 16040845519)) (node (lf 66528037642313) (lf 17181081620) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 105014166282383) (lf 3424567) (lf 140748226428960) (lf 105014166282383)) (node (lf 16845856923) (lf 1035944475614822484) (lf 16845856923) (lf 16845856923)) (node (lf 66526426882121) (lf 9371909869724328706120) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175177933) (lf 120959433146436) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 882795696851353733) (lf 2007157) (lf 8191147079233580695564) (lf 882795696851353733)) (node (lf 15503515811) (lf 3195245) (lf 1044943972181082182) (lf 15503515811)) (node (lf 565315) (lf 8855193845887406506012) (lf 565315) (lf 565315)) (node (lf 140202833862871) (lf 1112485874379390988) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 117110136316053) (lf 14020088513050675347548) (lf 8707655914397899292686) (lf 117110136316053)) (node (lf 97318524477583) (lf 1144021517937393688) (lf 97318524477583) (lf 97318524477583)) (node (lf 876623) (lf 9297915704756752678942) (lf 876623) (lf 876623)) (node (lf 134705812644037) (lf 1071986465699643500) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 33537319477269) (lf 3514795) (lf 720660608143589402) (lf 33537319477269)) (node (lf 93696104730989123072213014) (lf 878307492533633076) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8043744303020015894674) (lf 8264979113515059462196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506789388489) (lf 96767761055776) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 4362346527) (lf 3522881) (lf 990882084149657636) (lf 4362346527)) (node (lf 11658900736126696718364) (lf 1080987068958376032) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6376104027) (lf 9372081006510169096264) (lf 6376104027) (lf 6376104027)) (node (lf 132507192090855) (lf 15570108496) (lf 132507192090855) (lf 132507192090855)))) (node (node (node (lf 112160656171140) (lf 16980549845) (lf 1153030365653811212) (lf 112160656171140)) (node (lf 128105521160357) (lf 3359091) (lf 122052099637328) (lf 128105521160357)) (node (lf 112713432342661) (lf 8264979100320919928860) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690018385) (lf 990890334245060628) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10268893319) (lf 9445872513900345131228) (lf 990869989521752078) (lf 10268893319)) (node (lf 4362477615) (lf 1116999920441557020) (lf 4362477615) (lf 4362477615)) (node (lf 1053962173398220994) (lf 9298167906335885885470) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 108203214782563847118798918) (lf 130851279847436) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 103914386186381) (lf 3375385) (lf 8191345245313766752282) (lf 103914386186381)) (node (lf 1515577) (lf 1026927929907249210) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 8412670162993851039802) (lf 134705007206597) (lf 134705007206597)) (node (lf 7449976939) (lf 11006509092) (lf 7449976939) (lf 7449976939))) (node (node (lf 123708011454623) (lf 3244363) (lf 891809488611885104) (lf 123708011454623)) (node (lf 16980091037) (lf 1144046259834699888) (lf 16980091037) (lf 16980091037)) (node (lf 14698569883) (lf 9298276029010826690656) (lf 14698569883) (lf 14698569883)) (node (lf 1974385) (lf 129757271130206) (lf 1974385) (lf 1974385))))) (node (node (node (node (lf 286739) (lf 141303419363505) (lf 5682263784414951669772) (lf 286739)) (node (lf 29139809902597) (lf 3195229) (lf 8781695110963702595632) (lf 29139809902597)) (node (lf 12819226783) (lf 9371846792941266337816) (lf 12819226783) (lf 12819226783)) (node (lf 139103053766813) (lf 12013928496) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 1812111379) (lf 13872496543862660726840) (lf 6936642382528994508814) (lf 1812111379)) (node (lf 1351821) (lf 3359103) (lf 1153043565162250332) (lf 1351821)) (node (lf 8486466157489772093634) (lf 9298113862040845713436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140752589652128) (lf 1112510066856788028) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 101165808427158) (lf 141304359002353) (lf 8117261028144852451348) (lf 101165808427158)) (node (lf 417811) (lf 878300894658461736) (lf 417811) (lf 417811)) (node (lf 6376005711) (lf 9371783751342576058408) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642343) (lf 90169885884436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 52229017165851) (lf 3522857) (lf 1153029267484344352) (lf 52229017165851)) (node (lf 16711622809) (lf 1026930679290298440) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553951430) (lf 8412616123096857378880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 110016824881924623630630988) (lf 108864268189756) (lf 110016824881924623630630988) (lf 110016824881924623630630988)))) (node (node (node (lf 1409392645) (lf 2007251) (lf 720652911562194956) (lf 1409392645)) (node (lf 15369281669) (lf 3539297) (lf 1062957271447371844) (lf 15369281669)) (node (lf 141300197728433) (lf 8486213928416270598172) (lf 141300197728433) (lf 141300197728433)) (node (lf 69825498701911) (lf 16577708126) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 83418980732527781374738436) (lf 16980599003) (lf 8117306060842591354894) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 878307490654584856) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 8855473069064303984668) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930162274341) (lf 127555362160720) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1286173) (lf 141303956250817) (lf 8191246162823429537812) (lf 1286173)) (node (lf 6936804533563976614036) (lf 878307492130979886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965263) (lf 9150611973642008690728) (lf 7583965263) (lf 7583965263)) (node (lf 108807751488355205487820872) (lf 103364428267546) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 122606218076311) (lf 3440955) (lf 140748226494496) (lf 122606218076311)) (node (lf 35738222026781) (lf 1144030866671910996) (lf 35738222026781) (lf 35738222026781)) (node (lf 66526963769429) (lf 9371954905720602493000) (lf 66526963769429) (lf 66526963769429)) (node (lf 1957999) (lf 130855037943876) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4765048839) (lf 8121131061) (lf 7231970430594467725324) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 3342701) (lf 1044943972181147718) (lf 8486285992611741450374)) (node (lf 1614019) (lf 6862972507520915324956) (lf 1614019) (lf 1614019)) (node (lf 122610245099679) (lf 135799081926668) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7822122132367603810436) (lf 14020088509751603462204) (lf 8117414147233648443406) (lf 7822122132367603810436)) (node (lf 11745419407) (lf 878300893853155356) (lf 11745419407) (lf 11745419407)) (node (lf 876635) (lf 8264979101420431556638) (lf 876635) (lf 876635)) (node (lf 130307497435301) (lf 87970325725196) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 51131384602653) (lf 3195149) (lf 8117360110635189665818) (lf 51131384602653)) (node (lf 1515671) (lf 1008913530995081268) (lf 1515671) (lf 1515671)) (node (lf 51133264076869) (lf 8855301945472603127860) (lf 51133264076869) (lf 51133264076869)) (node (lf 128108474212521) (lf 10738073632) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 4362346525) (lf 3227973) (lf 1071946878650286116) (lf 4362346525)) (node (lf 12685107357) (lf 1035953271707844708) (lf 12685107357) (lf 12685107357)) (node (lf 6376087635) (lf 9150593983432754987092) (lf 6376087635) (lf 6376087635)) (node (lf 140203907735759) (lf 14764703832) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 95668115988614) (lf 16443416757) (lf 1044912086343876620) (lf 95668115988614)) (node (lf 1044931881915957412) (lf 3539315) (lf 17180590160) (lf 1044931881915957412)) (node (lf 125908377182341) (lf 9150422815860589019164) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332555800609) (lf 1112510064575086618) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 10671546503) (lf 9335178535360133824700) (lf 1071934784022380558) (lf 10671546503)) (node (lf 62126769446953) (lf 878294296917508126) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436448781) (lf 9372080983420424912926) (lf 5436448781) (lf 5436448781)) (node (lf 128108608643271) (lf 87970459942926) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 103914654638229) (lf 3162395) (lf 792721500716531744) (lf 103914654638229)) (node (lf 8120639541) (lf 1135014320964337722) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269653364932) (lf 9298113878533520130106) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8255299691) (lf 127554355527716) (lf 8255299691) (lf 8255299691))) (node (node (lf 123708011454617) (lf 3178833) (lf 8560181059691454447664) (lf 123708011454617)) (node (lf 4362592303) (lf 7084252369413516525592) (lf 4362592303) (lf 4362592303)) (node (lf 53332555817045) (lf 9150666050922397696102) (lf 53332555817045) (lf 53332555817045)) (node (lf 62129856913489) (lf 130857453863016) (lf 62129856913489) (lf 62129856913489))))) (node (node (node (node (lf 1106053) (lf 1085498367919587504) (lf 666609716033650700) (lf 1106053)) (node (lf 10773348921001831055364) (lf 3342685) (lf 891816085681651772) (lf 10773348921001831055364)) (node (lf 35738221944865) (lf 8265105198911463276568) (lf 35738221944865) (lf 35738221944865)) (node (lf 139103322218701) (lf 13154803780) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 10134659219) (lf 1153058410315284664) (lf 8781316789903305113614) (lf 10134659219)) (node (lf 1941645) (lf 3473791) (lf 1941645) (lf 1941645)) (node (lf 1646665) (lf 9150548916650155622428) (lf 1646665) (lf 1646665)) (node (lf 15504023779) (lf 1112518863486812228) (lf 15504023779) (lf 15504023779))) (node (node (lf 85232590831888008332066826) (lf 141304358969569) (lf 720657309608706068) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 954870334661230632) (lf 1466515) (lf 1466515)) (node (lf 7449731143) (lf 8265042157312772997160) (lf 7449731143) (lf 7449731143)) (node (lf 66527500754985) (lf 108861583835156) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86441664369572614550798358) (lf 3375413) (lf 8707755003485306273824) (lf 86441664369572614550798358)) (node (lf 11585104751533025091634) (lf 1117002671837872200) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798001593970114710) (lf 8855464081656258527296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13429788191944845590604) (lf 122058407919676) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 4630683653) (lf 2023603) (lf 6493992581253686394892) (lf 4630683653)) (node (lf 3154452519) (lf 3457381) (lf 140750642413636) (lf 3154452519)) (node (lf 141300197695649) (lf 9371657643955939688476) (lf 141300197695649) (lf 141300197695649)) (node (lf 69825498701855) (lf 16577822828) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 99516071190675) (lf 16846119099) (lf 6936768483318561112078) (lf 99516071190675)) (node (lf 61027123585039) (lf 1008889885857349643) (lf 61027123585039) (lf 61027123585039)) (node (lf 127556839325892) (lf 9150666010240467468316) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108474425541) (lf 135805658841168) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 51129505521691) (lf 9482770506747171700928) (lf 1062930883168305172) (lf 51129505521691)) (node (lf 9002857884217955877012) (lf 1008913530592428078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7584096337) (lf 9298239969427482083368) (lf 7584096337) (lf 7584096337)) (node (lf 128108608659657) (lf 10335485978) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7010483411371519295630) (lf 3277117) (lf 8781713116566119088160) (lf 7010483411371519295630)) (node (lf 68723570860061) (lf 1080981571400237142) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526426865689) (lf 9298185943824139583560) (lf 66526426865689) (lf 66526426865689)) (node (lf 62129856897071) (lf 120959567364166) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 13355901063) (lf 7852564565) (lf 8117450174931155845132) (lf 13355901063)) (node (lf 89464347826477860678582308) (lf 3260783) (lf 1153042464174211142) (lf 89464347826477860678582308)) (node (lf 1613893) (lf 8855220867485170778140) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161194654) (lf 1112516660705427468) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7822230220957885309060) (lf 139105067180253) (lf 8191237152325639897102) (lf 7822230220957885309060)) (node (lf 16040452239) (lf 954870333855924252) (lf 16040452239) (lf 16040452239)) (node (lf 1794253) (lf 9371783745845017919518) (lf 1794253) (lf 1794253)) (node (lf 8707908163813707907236) (lf 107761535320076) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 51131384569869) (lf 3326221) (lf 8117450182627737239578) (lf 51131384569869)) (node (lf 1466519) (lf 1116999922052169780) (lf 1466519) (lf 1466519)) (node (lf 64327672045637) (lf 9371846808334429126708) (lf 64327672045637) (lf 64327672045637)) (node (lf 136904835670185) (lf 127554087092256) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6509830169) (lf 3162439) (lf 7305793455477668479024) (lf 6509830169)) (node (lf 106115557138589) (lf 1144039662764933220) (lf 106115557138589) (lf 106115557138589)) (node (lf 104576584825608357357961242) (lf 9298276022413756923988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140203773452463) (lf 15972810840) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 927837191354310790) (lf 974935) (lf 990868890010189836) (lf 927837191354310790)) (node (lf 1433763) (lf 3424633) (lf 140752253059152) (lf 1433763)) (node (lf 8412670170696942895236) (lf 7822320292945868685340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517664) (lf 98417028759584) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 48930482233365) (lf 14093884496544902398014) (lf 140747018534926) (lf 48930482233365)) (node (lf 12953460911) (lf 878307491057238046) (lf 12953460911) (lf 12953460911)) (node (lf 7315628109) (lf 7379508369780556333096) (lf 7315628109) (lf 7315628109)) (node (lf 131407143526599) (lf 107761669537806) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 121508719763613) (lf 3326235) (lf 8560081971703559094304) (lf 121508719763613)) (node (lf 3825541145) (lf 963877535526600768) (lf 3825541145) (lf 3825541145)) (node (lf 9003002017000365523092) (lf 9150548933142830039098) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941739) (lf 103365904662576) (lf 1941739) (lf 1941739))) (node (node (lf 1008911880453079196) (lf 3293521) (lf 999895880608383024) (lf 1008911880453079196)) (node (lf 4228341791) (lf 7822230218754297856024) (lf 4228341791) (lf 4228341791)) (node (lf 68725987057749) (lf 16577036300) (lf 68725987057749) (lf 68725987057749)) (node (lf 62129722695729) (lf 5460875833932270125068) (lf 62129722695729) (lf 62129722695729)))))) (node (node (node (node (node (lf 286725) (lf 13577312605488242360368) (lf 639588118269378572) (lf 286725)) (node (lf 1351843) (lf 3408215) (lf 1044931877553242160) (lf 1351843)) (node (lf 12953575611) (lf 8855301930079440338968) (lf 12953575611) (lf 12953575611)) (node (lf 105180088500219139439820828) (lf 16577151002) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 5436088335) (lf 2039929) (lf 8707863078881247084556) (lf 5436088335)) (node (lf 12550791331) (lf 3187075) (lf 1071986461069115472) (lf 12550791331)) (node (lf 98531217821735768226848834) (lf 9150485866255372320796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 123710025212065) (lf 882803945067020336) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10330573028833030774804) (lf 141304358887615) (lf 8707863079980758712334) (lf 10330573028833030774804)) (node (lf 12953460905) (lf 1026927928028200990) (lf 12953460905) (lf 12953460905)) (node (lf 13758931085) (lf 9150395800859894513704) (lf 13758931085) (lf 13758931085)) (node (lf 9076870068535266164902) (lf 122055320911886) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6936696433977169445004) (lf 3227941) (lf 8117414157129253093408) (lf 6936696433977169445004)) (node (lf 12416622745) (lf 1116999922857476160) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 9150593969139103825978) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056427) (lf 120958090969136) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335431) (lf 958563) (lf 6936669403027247153164) (lf 1335431)) (node (lf 125906229436579) (lf 3293535) (lf 891820483728162884) (lf 125906229436579)) (node (lf 11806208975238511067168) (lf 6420178592157042720796) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9298167940976811344028) (lf 1466448) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 7748434236364146507923) (lf 8389615707) (lf 6493974567954688507918) (lf 7748434236364146507923)) (node (lf 15906349233) (lf 138551552344075) (lf 15906349233) (lf 15906349233)) (node (lf 57729796874311) (lf 9150593952646429409308) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 1062958375723958342) (lf 1876069) (lf 1876069))) (node (node (lf 102815008776339) (lf 141304224751857) (lf 792714903646765076) (lf 102815008776339)) (node (lf 93091568025198314593337380) (lf 1080956277062393896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966972615) (lf 9371846801737359360040) (lf 14966972615) (lf 14966972615)) (node (lf 66527500738633) (lf 127553281785876) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 122606352326811) (lf 3522869) (lf 1044923081460154400) (lf 122606352326811)) (node (lf 16845873339) (lf 963886881576763476) (lf 16845873339) (lf 16845873339)) (node (lf 53332287348809) (lf 8855401035659521736776) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175177957) (lf 108864805060676) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 11074183301) (lf 1859763) (lf 792710505600253964) (lf 11074183301)) (node (lf 11342766215) (lf 3228009) (lf 8781695121958818873412) (lf 11342766215)) (node (lf 9445602264933595480224) (lf 8264898035527627112476) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 105785658228184424395685918) (lf 806229005090111500) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 117108525703317) (lf 68727329366109) (lf 8117360104038119899150) (lf 117108525703317)) (node (lf 12819243183) (lf 1080971123154092056) (lf 12819243183) (lf 12819243183)) (node (lf 876621) (lf 9372080982320913285148) (lf 876621) (lf 876621)) (node (lf 134706081112293) (lf 1112519964609069148) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 51129237069837) (lf 3162371) (lf 1153042460818767892) (lf 51129237069837)) (node (lf 516135) (lf 1135014320159031342) (lf 516135) (lf 516135)) (node (lf 14698602707) (lf 8412616113201252728878) (lf 14698602707) (lf 14698602707)) (node (lf 136904835915945) (lf 130852219371546) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 35736342749213) (lf 3408193) (lf 8781442902787499622436) (lf 35736342749213)) (node (lf 11658630518499585720348) (lf 1035951072684589152) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 103971162662587912732344344) (lf 9150666034429723279432) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 110620845065368920025317422) (lf 720976) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 221195) (lf 16712114389) (lf 8191246158425383026700) (lf 221195)) (node (lf 128104447402149) (lf 3457393) (lf 8781713137456840015942) (lf 128104447402149)) (node (lf 97926681115941660810297348) (lf 7896017197248293535772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051161) (lf 135799216144398) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 5838725143) (lf 141304224653501) (lf 8191246159524894654478) (lf 5838725143)) (node (lf 35737416622121) (lf 1035935127148740636) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794243) (lf 9298113863140357341214) (lf 1794243) (lf 1794243)) (node (lf 61029942616135) (lf 122055186694156) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 86322065875085) (lf 3227925) (lf 999883785980477466) (lf 86322065875085)) (node (lf 2023591) (lf 954870335869190202) (lf 2023591) (lf 2023591)) (node (lf 121510330785989) (lf 8486403096093294919738) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150666052579047833768) (lf 103365099356196) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 123705863954589) (lf 3490121) (lf 8560172052492199690288) (lf 123705863954589)) (node (lf 12685058205) (lf 1117024657037197379) (lf 12685058205) (lf 12685058205)) (node (lf 14967070931) (lf 9298185957018279116896) (lf 14967070931) (lf 14967070931)) (node (lf 9372026984762365821102) (lf 130856648556636) (lf 9372026984762365821102) (lf 9372026984762365821102))))) (node (node (node (node (lf 286727) (lf 132507192107185) (lf 8559928838321111941132) (lf 286727)) (node (lf 1351717) (lf 3227993) (lf 8781641067768174051376) (lf 1351717)) (node (lf 12819325103) (lf 8412616101106624823320) (lf 12819325103) (lf 12819325103)) (node (lf 123709890978005) (lf 16577200160) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 5436219405) (lf 13872496543863466164280) (lf 5682263785514463297550) (lf 5436219405)) (node (lf 1450125) (lf 3416479) (lf 1062970465587003480) (lf 1450125)) (node (lf 127008023060679) (lf 8412670146501176623132) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709958095008) (lf 1112519961656279088) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 87971199107220) (lf 9445881521099733975230) (lf 6493947549655459119124) (lf 87971199107220)) (node (lf 1466419) (lf 1135014319085289502) (lf 1466419) (lf 1466419)) (node (lf 1062970472097415308) (lf 8855274917277769089064) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66527500755045) (lf 17181032462) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 8117414155484147122316) (lf 3408169) (lf 8191237162221244547104) (lf 8117414155484147122316)) (node (lf 16711688377) (lf 963880284506996808) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038939215052822) (lf 9298276008120105762874) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68726792478821) (lf 130853695766576) (lf 68726792478821) (lf 68726792478821)))) (node (node (node (lf 1597603) (lf 2023669) (lf 8559982881516640485388) (lf 1597603)) (node (lf 125906229469349) (lf 3440993) (lf 990899676335702084) (lf 125906229469349)) (node (lf 141300197744817) (lf 7895918118056491204636) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826911) (lf 14765416540) (lf 1826911) (lf 1826911))) (node (node (lf 46732801155093) (lf 8523833403) (lf 6493992582353198022670) (lf 46732801155093)) (node (lf 15906152589) (lf 878297595049787416) (lf 15906152589) (lf 15906152589)) (node (lf 57730333745221) (lf 9150611967044938924060) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930430971941) (lf 12013207632) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 981886983952629915) (lf 141304224686273) (lf 8117414150532183326740) (lf 981886983952629915)) (node (lf 101716973625493) (lf 1144021519011135528) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966972559) (lf 9298167911833444024360) (lf 14966972559) (lf 14966972559)) (node (lf 66528037642281) (lf 87971265249306) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 122606352326799) (lf 3522871) (lf 990879885126467616) (lf 122606352326799)) (node (lf 9224227824150620029082) (lf 1080980471888609364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48934106505241) (lf 8412724213885960978504) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980484325) (lf 122058944790596) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1105927) (lf 8389599349) (lf 8560081960708442816524) (lf 1105927)) (node (lf 11745419399) (lf 3244397) (lf 1062958370958999622) (lf 11745419399)) (node (lf 581699) (lf 9150341751067296202780) (lf 581699) (lf 581699)) (node (lf 123710025162911) (lf 846775145632071692) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 117110136348821) (lf 14020088513050675347516) (lf 8781442890692871716878) (lf 117110136348821)) (node (lf 105015240155279) (lf 878288799225069596) (lf 105015240155279) (lf 105015240155279)) (node (lf 647179) (lf 8855247890182446678046) (lf 647179) (lf 647179)) (node (lf 128108474179749) (lf 78074720927756) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 51129505521685) (lf 3547567) (lf 8117288053041151606810) (lf 51129505521685)) (node (lf 1515699) (lf 900827139937992756) (lf 1515699) (lf 1515699)) (node (lf 1744981) (lf 8855274923874838855732) (lf 1744981) (lf 1744981)) (node (lf 132506789388457) (lf 103364830920736) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 6509830175) (lf 3547567) (lf 999889283538616356) (lf 6509830175)) (node (lf 12953559227) (lf 1117015865977405536) (lf 12953559227) (lf 12953559227)) (node (lf 6241869907) (lf 8265105231896812109908) (lf 6241869907) (lf 6241869907)) (node (lf 140203907735787) (lf 15838576720) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 1171471) (lf 16980549813) (lf 76971720179724) (lf 1171471)) (node (lf 128105521225897) (lf 3391859) (lf 127550328864848) (lf 128105521225897)) (node (lf 125908377215173) (lf 8412553052910864777244) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018337) (lf 1112519959777230868) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14429659287) (lf 9445872513900345131196) (lf 999877188910710798) (lf 14429659287)) (node (lf 62126769446959) (lf 1134992876326379548) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448837) (lf 9298185920734395400222) (lf 5436448837) (lf 5436448837)) (node (lf 108203214782563847118798886) (lf 17181016076) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 121506572230797) (lf 3424537) (lf 6493992592248802672672) (lf 121506572230797)) (node (lf 4362543157) (lf 1035935129162006586) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 8486457139288823463994) (lf 121510330671253) (lf 121510330671253)) (node (lf 7315742819) (lf 11006574628) (lf 7315742819) (lf 7315742819))) (node (node (lf 106113677893785) (lf 3260747) (lf 891809489148756016) (lf 106113677893785)) (node (lf 9298023808194401697948) (lf 1135043458626453624) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846119067) (lf 8855473108646722584676) (lf 16846119067) (lf 16846119067)) (node (lf 62129856946281) (lf 130856782774366) (lf 62129856946281) (lf 62129856946281))))) (node (node (node (node (lf 548883) (lf 141303419347177) (lf 5903624713299868942348) (lf 548883)) (node (lf 55528894308389) (lf 3244381) (lf 8781713125362212110384) (lf 55528894308389)) (node (lf 17114325167) (lf 7896161310237346398232) (lf 17114325167) (lf 17114325167)) (node (lf 123709890928845) (lf 16577331248) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 5570207763) (lf 141303956283625) (lf 666610815545278478) (lf 5570207763)) (node (lf 1941669) (lf 3383707) (lf 8781713156148537688168) (lf 1941669)) (node (lf 7896134315035445444742) (lf 9371900838335818137628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913040483) (lf 107764152664132) (lf 6913040483) (lf 6913040483))) (node (node (lf 101165808427156) (lf 141304359002337) (lf 6493974571253223391252) (lf 101165808427156)) (node (lf 1482931) (lf 878304193193394216) (lf 1482931) (lf 1482931)) (node (lf 7449747535) (lf 8855301938875533361192) (lf 7449747535) (lf 7449747535)) (node (lf 62129454243913) (lf 96766955749396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 52228882915351) (lf 3359023) (lf 891800692518862880) (lf 52228882915351)) (node (lf 1531963) (lf 1035937878545055816) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951382) (lf 8486403099391829803072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13429788193594314408036) (lf 12617121852) (lf 13429788193594314408036) (lf 13429788193594314408036)))) (node (node (node (lf 2483134469) (lf 2007219) (lf 8117288045344570212364) (lf 2483134469)) (node (lf 125906229436549) (lf 3195235) (lf 1071964470836330564) (lf 125906229436549)) (node (lf 141300197728417) (lf 8855148809891132719132) (lf 141300197728417) (lf 141300197728417)) (node (lf 53332690001951) (lf 15570722920) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 83418980840616371454885892) (lf 16980598971) (lf 8191093037137563779086) (lf 83418980840616371454885892)) (node (lf 61026184060967) (lf 900827138058944536) (lf 61026184060967) (lf 61026184060967)) (node (lf 127556839325892) (lf 9150620974244193681436) (lf 127556839325892) (lf 127556839325892)) (node (lf 107598678076773038304280612) (lf 135805256138832) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 18143888236565) (lf 141303956119745) (lf 81369766690836) (lf 18143888236565)) (node (lf 9002857885867424759972) (lf 900827139535339566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965261) (lf 8855473075661373751336) (lf 7583965261) (lf 7583965261)) (node (lf 108807456308923179341512744) (lf 107762474844186) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 122606218076303) (lf 3506491) (lf 8191345248612301635616) (lf 122606218076303)) (node (lf 68723839311931) (lf 1008923977362178134) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332287332377) (lf 8486529204579442917448) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129856929895) (lf 17181474884) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 10134610055) (lf 8389566565) (lf 8117414146134136815628) (lf 10134610055)) (node (lf 1384489) (lf 3162479) (lf 140750776631366) (lf 1384489)) (node (lf 1630403) (lf 7822203199355556839452) (lf 1630403) (lf 1630403)) (node (lf 140202699579551) (lf 135799081992204) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7822230220957885309074) (lf 141304224768237) (lf 8560136005003482988558) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 878304192388087836) (lf 16040452263) (lf 16040452263)) (node (lf 99740291233317385855844362) (lf 8855274911780210950174) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 134705543946405) (lf 90169349013516) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 33537050976269) (lf 3244301) (lf 8707655920994969059354) (lf 33537050976269)) (node (lf 2023609) (lf 1026927929504596020) (lf 2023609) (lf 2023609)) (node (lf 64327672078421) (lf 8412616116499787612212) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905372803273) (lf 10738139168) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 6509830173) (lf 3260741) (lf 8781695104366632828964) (lf 6509830173)) (node (lf 16980091067) (lf 1080989267981631588) (lf 16980091067) (lf 16980091067)) (node (lf 8255168603) (lf 9298167936022699835476) (lf 8255168603) (lf 8255168603)) (node (lf 140203907735727) (lf 14898937944) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 113260302033030) (lf 991351) (lf 1062926485121794060) (lf 113260302033030)) (node (lf 1044936279962468516) (lf 3252619) (lf 999920069864292432) (lf 1044936279962468516)) (node (lf 8412670172896167502018) (lf 9297996768450533867548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332555735073) (lf 1112519960179884058) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 14429708439) (lf 9445872510601273245884) (lf 140747018469390) (lf 14429708439)) (node (lf 7583703081) (lf 878297595452440606) (lf 7583703081) (lf 7583703081)) (node (lf 6241755205) (lf 6862972514117985091624) (lf 6241755205) (lf 6241755205)) (node (lf 131407277777095) (lf 90169483231246) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 121506840682645) (lf 3195163) (lf 792721501253402656) (lf 121506840682645)) (node (lf 4362543145) (lf 1144021520219095098) (lf 4362543145) (lf 4362543145)) (node (lf 990909030104334484) (lf 9371900854828492554298) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16040960235) (lf 129753378816036) (lf 16040960235) (lf 16040960235))) (node (node (lf 864779649745649816) (lf 3211601) (lf 8707755012281399296048) (lf 864779649745649816)) (node (lf 4362592287) (lf 7895909108658213191704) (lf 4362592287) (lf 4362592287)) (node (lf 68725987057755) (lf 9395658764) (lf 68725987057755) (lf 68725987057755)) (node (lf 62129856913457) (lf 130857722298476) (lf 62129856913457) (lf 62129856913457))))) (node (node (node (node (lf 1204357) (lf 1153054011731837104) (lf 8117234002149041668108) (lf 1204357)) (node (lf 10773348927598900822020) (lf 3162463) (lf 8191246184813662093372) (lf 10773348927598900822020)) (node (lf 96716463925156082222497824) (lf 9150548914451132366872) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139103322218653) (lf 16577495108) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 10403094675) (lf 1121531563521933496) (lf 6936669404126758780942) (lf 10403094675)) (node (lf 12685025445) (lf 3506559) (lf 12685025445) (lf 12685025445)) (node (lf 44535120453701) (lf 9371909845535072895004) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 1112519962998456388) (lf 15369789603) (lf 15369789603))) (node (node (lf 85232590957989897477251082) (lf 141304358969537) (lf 8117288049742616723476) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 963877533915988008) (lf 1482805) (lf 1482805)) (node (lf 5302181903) (lf 8412616109902717845544) (lf 5302181903) (lf 5302181903)) (node (lf 57731273269289) (lf 9932767252) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 86441664369572614550765582) (lf 3391797) (lf 8781541979780278698016) (lf 86441664369572614550765582)) (node (lf 94905178124558541550665754) (lf 1135017070347386952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 8265096218100487585864) (lf 53332287348821) (lf 53332287348821)) (node (lf 13429788193594314358860) (lf 127555966140476) (lf 13429788193594314358860) (lf 13429788193594314358860)))) (node (node (node (lf 4630814725) (lf 2056419) (lf 738667310071709708) (lf 4630814725)) (node (lf 6912548903) (lf 3359079) (lf 8560280149878373056580) (lf 6912548903)) (node (lf 141300197630113) (lf 6420223628153316507676) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825364418591) (lf 15972810803) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 117108257235091) (lf 9372081034554964132026) (lf 7231916388498450808846) (lf 117108257235091)) (node (lf 11142112670088899641358) (lf 1008913529116033048) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15570903238) (lf 9298239962830412316700) (lf 15570903238) (lf 15570903238)) (node (lf 128108474425509) (lf 120958292295768) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 15944730714125) (lf 9482770506747171569856) (lf 1071938082557263892) (lf 15944730714125)) (node (lf 516153) (lf 1026927929101942830) (lf 516153) (lf 516153)) (node (lf 101553901350691461298487368) (lf 8855247898978539700270) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 128108608659625) (lf 120956614574106) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 8191210140627843104918) (lf 3309885) (lf 7231916400593078714404) (lf 8191210140627843104918)) (node (lf 35738221977629) (lf 1117010368419266646) (lf 35738221977629) (lf 35738221977629)) (node (lf 66526963769417) (lf 9371972920119112007752) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826572574767) (lf 122059079008326) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 13356032135) (lf 7852564533) (lf 8560172032700990390284) (lf 13356032135)) (node (lf 10920940892388331929636) (lf 3285391) (lf 8707863110767084290118) (lf 10920940892388331929636)) (node (lf 55531042054213) (lf 9150368772665060474908) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918371161129118) (lf 1112519959240359948) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1237015) (lf 141304224719085) (lf 8560172033800502018062) (lf 1237015)) (node (lf 131403384938639) (lf 963877533110681628) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925325) (lf 8855337962174994251806) (lf 1925325) (lf 1925325)) (node (lf 9003056068993060733092) (lf 108861046964236) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 88521223397525) (lf 3162383) (lf 8560172040397571784730) (lf 88521223397525)) (node (lf 1564839) (lf 1135014320561684532) (lf 1564839) (lf 1564839)) (node (lf 51132995510293) (lf 8855446060660679245876) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150666052579048063176) (lf 129753110380576) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 53330676293657) (lf 3211591) (lf 882802289357127728) (lf 53330676293657)) (node (lf 139101174472885) (lf 1080990367493259366) (lf 139101174472885) (lf 139101174472885)) (node (lf 14967087323) (lf 9372081013107238862932) (lf 14967087323) (lf 14967087323)) (node (lf 140203773255855) (lf 2097240) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 2214715405) (lf 2040055) (lf 999876089399148556) (lf 2214715405)) (node (lf 1532079) (lf 3449251) (lf 1062971565098647632) (lf 1532079)) (node (lf 8412670172895966150788) (lf 7896107269240841109532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600452128) (lf 135800424103968) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 48932092846101) (lf 14093884494345342271550) (lf 8191345238716696985614) (lf 48932092846101)) (node (lf 16174686383) (lf 900827138461597726) (lf 16174686383) (lf 16174686383)) (node (lf 6241755149) (lf 7822230227550390878248) (lf 6241755149) (lf 6241755149)) (node (lf 131407143526567) (lf 108861181181966) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 103914386137229) (lf 3359007) (lf 8707655924293503942688) (lf 103914386137229)) (node (lf 8120639529) (lf 1008913531800387648) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269653250196) (lf 9371909862027747311674) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16040943843) (lf 107763951239216) (lf 16040943843) (lf 16040943843))) (node (node (lf 1008911880453079192) (lf 3342673) (lf 1044931877553176624) (lf 1008911880453079192)) (node (lf 8523341883) (lf 8264952076524132401176) (lf 8523341883) (lf 8523341883)) (node (lf 53332555767837) (lf 12013649934) (lf 53332555767837) (lf 53332555767837)) (node (lf 62129722499121) (lf 6493893502061884063756) (lf 62129722499121) (lf 62129722499121)))))))
set_option maxRecDepth 524288 in
private def p42994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c28a8517281a06bc0d19261243e4fb48b18a4b150e25d489a9067811e419a89ac511099e132ca07811f0292050492c92ff2269503e1cb82dd0f060a240138078a81b02447a9540b85ba01e2a04c9050bbe142c0c086850c4a502432c4a1595122852a04c5690b31501e3c18289005e13b2a02c0570b31500e9f5801d00ed500652893ffa5d618229fec5df0cbd4fee2ef89050d0a197a299c5170a3213342618fc30f36294452f8a190a66023c0488f531dfe144426584c300ee01ec012801d00b2015c76f8fc51c423e5471193eb05c23ef41b586050c12056c2a781351e3a042c06a53f990da23ba9fbc1550c114fd604f88f6a7e71e0c14453f1813e17ac09653efa446241491053ed899a130c3cd925ea7d7142c0bd806ca7d322144408662a7cf137426c93e5910a220432c53e386b6211c38153e185a601e24bdca5f12f54f7e10382b2a7bb20543f353db840e0a229ecc9050cbd236e46d88e310954f5e3cd93d58faa286a9e9c431087a0daa9e8c31d063600c2946d2c90f3546c68d886730cf246da8d8d28d0cee46c29e7c6731fad4f3637b84b509314f2e4a287d7127d4f260d7865aa78f0124281856f08f14b9628492e4a78b06a40d6836aa78708fc94d53c18a0200d403592c90f311f565148a528cc3012c23e465d8cc2138c32e47cf8faa1f3c27653bf81e6165a9a8c88108264d42487c881121d4ef61eb88b711dd4eee1c98278a7730c5c062838706714ede1aa835103854ed6343862893e727cc26b53b393a627da9d8c95d138627fa9d7c40d0885227643f889c914321fc3ab88a0a6ef153c3114a95a6ee2a529d6ca8914994b6643f92d8a7574d4c19453a9872a4b621cfc31302360e7a9d3c313073d4e964e293a3952e2a529d0c5d9033204729cfc0950239274e54489d2a73b2774525539b823a4e669658952a72f03dc9cac5450b314e4e4ae89c313b54e4650f8a8713e927364e689cf1525268653f89a0a71f02bc19449b1952e26c29c6cedd2717020c77e53898e864e1a8fad1ff23ea127c8f3538784921c129c2c6bb10954e0e9b18328a69321fc1c99348913721fc3a9889aa70321fc1c988630eb2226a536c75914d94dfe20b87e4a6fb0334312537b90ee214c9608893140b4ddc50249a782b640aa4a7c94f134d0ca6188832894032a3c5005379862e0f7c1c1886f06714dde54b8a78a6d70dfc43b936aa6eb4da4131499394d2264a9b9c7ab11e54dc64e48a7d94fe29f29b7c10526db2534541433d862e0cf29b5c26311264da64c98a6915014d9e18b838306714d963d588eea6c7267c53d5345811a4d129b0c143204544468888147225d4d7e43788f0a6bb253c4e6535b81063c7a9acc69d0db125be53f896ea6af02a40814a6d90fe21a41c4889a92a32544536882ca6ab1a743825353938e267e547899ea6a322ec48749a992a226a41a6534f9392264653f8990947f2a5c51f534d84a21f4c383534b92de29fc4e4534990c6226a533ca6914cd44360a9910ca68f210c1b5534581063bd29a1cf8326833e0424f8f7e92e3051c09c911e929b25344b8533f9eda127c7b4533d8632220445d884a866f0c5c19b433b862e0cea99dc8a9073b0c4c1ce533981063b6299bcee101023e0a99aca9714094cce458890ca663020c77f532f9dc23b7424f8edea65b03a4089532b93ae25a652f8968a65315142bd48f78bca04b219ac317066923ce47b883111e54c9e44280ef0a8a165a992c87f10ca306a991c86b11ea4c8641f86daa63f21fc98f52f790da23d2966c3f5084e0d3496689c48dc721fc97b46dd910609343518702889320c44208578822f1b7441986e2821f045c1aa810e888f11241a88446a63f0e4c433889ea63b0e4408a836504ed4c6e0bb856f0c494c6604f812ca62f05ec98ac04500d94c4e43886d8a6230e4413c530f822a044c986c173261701040365309822a06c41b55307871a4c160f48114949310ec217836a9297252c5245303949e4c0653b89d48b1f21f42c752ff8a16010495bc18100d922861c788a0941b274c5448a0c8aff011495b449988ae12622bbc577106a15fa97ec831108215d24ccca69133109ee124870684eb09d41a9827a98370e4c44f4c199832306c60f859f18454bee066857aa5f30e5445052f7872a227a60ccc17183a168c60c4c178b5216d460b52f584a21a7438152f385961f92978c4f90d5a1e62977c60925db2564975ca5f14314ba622684f90d6a00fc23252e790d6212a972c77d09d94b8e3bb84eca5c327644c4ca2913114b7e1d181a502554b7620a836aa5b717ac27652d990c6227296bc03f04b21ac410e52d5859201e2969c39104e54b465478a6e93bb2a1c4ee52cf8fe61e62966ca971351257e543895ea5972a1c4ba52c994a628a44ad52c792ae261e53b8986a58b1abc3cc52c386860d242114a31946628c2960c5430b15030e2ff81d70cf902ee05d80c300614afe29687e8a57b220c124836aa577104c45d83aea57314c403e52b78a0e11ea95ac39101de044a959c38d03de0442958c3f703a2109a957c8810fba4ab61288708a5571ef412082c0a5534aa46fa87251a714aa638687131a754a9e38687111b8d4a9638686970d6d4a8e0778596a54309bc134836aa53f017424d529d86de0ecc210529b8d2e1bba446c87711194a661b783791805) (q (ReplayFast.packedGroup 6 0x45b2964c1a327e94ae61cb93f2917322e4487527f91961e6a92cc2d906d5488e06c818ea1d7241c17087e6875f0c6420883ae8997132c0a8813b02aa40aa811c2dd2571132e265815d0292408a265d037028a453a261c4cd0996130c46590eaa43f21fc97c50a1907e1e0438287ea8a670c641d744c98a66147c28984c91e0116664428598948729fc52144c9899214cc28d8513214206bc7e5521d83fa07e41c68442a3531a1c0fe50a18a66428428e85131fa1458e2a2884aa29b22641b544c98a66144c2648f96a1d750043cd50e585660b74537c78327b5133e537882c899314cc28d8513099a132c26184c9099e49dc93f91a5119605543cd8a5114be2864304867524d9133e2998513099e3f3a4bac7830fcd133e26485330a3e144c26684cb0986133c4ba90ed1196055487549bd8082059c04f80da92eb439428981b712ea04ec0aa916492eb10742898511099a130c8a689750f36294452f89bd07920e5c7e98e2b120a0b743c19162a29b147428984cd0996130c93d88cb0f36294452f8a190c1219d493950e58a3e144c26684cb0986453487290ed119643ae3cd8a5114be2864304867521d5458e3f587e705122044106820b0e09453609a813b029a05548b293f122714396288841d0a3a144c26684c31fa243943cd8a5114be26f48b150e58a2625d64658fc8899f1324299851d0a3e144c28884cf099a132c26191a3215646ac465879b14962a1c4ba90e5032606dc8a6814927d9458e1e48397226545860128076a2670b743c19132a1cb14cc28985110a3e42ac28e8a53235542862888a5385ba01ea4c0ca331301132629989d50a6613243429162899314cc26489d58a263f4a264c5330a3a147c28d85130a22132475c927f21e64a1c8d485df27f606ec0db808b20ee142c87288d9075e4582264c5330a3a147c28d85130a22133426184c90f36292c5288a8714be25d44de89d50a16294c7338e6521de43d485585df120a4fec20e8659032603dca049097029a4e7c1e490a1072e05bc0988629005a029447090e894a7294c8b151839d4a212a8b1c513200f146c7e54a538a16130c266879b14a2297c4de8a4b150e25d428e85130a22177c529841d1fa224149fd8659036e06e44429409200e0f241cb916185ba501a803c13b029a444a529c51d0a26144473f91ab27f6064c0db81b9229a502488e8141273d2756299851f0a262754529900693ab146c28989d494a714cc26184cd09921e6c8b085130a224fec0c981b714a6022c7704a53a06a45340a28a52a2c314742899162899314cc28e851f0a36144c28888c10992142c8b084c9118214cc28d85131f96142c28e85130a2243947e844c9918214cc28e851f0a36144c28884c92306458673390ef21ea177c8b051838a661324460851d0a36144c4ea851121ca458e90e90788993147c28984c9200f401c04590aa8993230428d851309922756839808b23491326281851d0a260b9428884cf099a132c26484c322c640d483c905b27f6460c0c981b7102240a483a813b09461ab49788a4b149e2a1c53b897513aa04740028464a2c7140c28e851305ca144490e93fb230606dc408808b231645348d3814522c5487604591aaa307241492c4e938cea181a299c533243a145490f92231d261a248c1525d8c0e41b650a89f69d2714cc90e85170a2a487c9f792230a32434c9108e930a22460c0d7906d00ee19742f39404a4b706dc9f84a4d949a2a244fb5259928224ec1c7844103760b8432f84eb0fcd460e0489182a1cb4fec0dc90e4a1cf140c873496595122592925c3610881439e22a90e70c4546762b6856720c9466e0759306a2c7133c26684c300724bc4964806aa1cf15b42b390e8a0cf22149cb5005910a03dc2cc496794ee259a517ca7d145d3aa64ba8a8713a1282653f8a089d4f081c11c4ea588b61e142764ea38f0e1e1442545339f7214cc28885190a2e1454802906722c63a8c04890e69d4723040d7807b00ee016402b8ea311963aa47539267233649a2751c1af1d463a9492d925d23374f4c1708689120a24fc0ff839506d5458e92c88cb24bd439e8ce88cb2335401628a8519200a14cc46085110a1650340bd93952496439c8b193eaa72b177c9da5161a7f6241431193970cb143a683284eca1cb177c34289050c461964834c885272941963c0877f10954016299900520ca023c834506d835e4f62834d24f11964922833d0e911964392832d06911964192802c533282240148369066a2670a24013807ca0db230426784cb0986177c34386290c4604d40bb81650a9e508c831913322c200d404a906d00d5508e0478edea0db254c4ab8a8714ee25d44b38121077602da802d00520cf419c7dc506ba7a60dac44c8944a0cf14548335005a8223ee428c906b011e4012835c51709ba14440d7808f20da4f64835526184720cbc1b5524ba4c24944290924aa4c3145c28a9260a84317ac097541f841a0a229ecc68927b15076419883f11e9506e43188f4a637140c98d541988b6212aa0bc78309d9503e0b0940f00d950561c68440a827009c9f94a53899e132c2618a4b14a62a1c514897512b60474002806a8a6714cc7dc54119ea6022c76f540f89ba04b29cfc4cf09964e7a9f6d40f023d458e00e940aa26b153c3054eff94be26f24aec9c312b914ce28c8eff0a66) (ReplayFast.packedGroup 6 0x4a8421c830c9483290450f86b6a94f068ca2e54a583465154a2e54a3827e51c2a4bc4f7292d52862958078a93f156c231549989465262a4ec5312815526e28488e50f6552663588464a92f157c2315495928a250ca49c8b11221524620988bb12214e163639384a91f1a7438148f1922623c2a46c07700ae0daaa45c8c10c1552262a28596a90f25ec26b54858ba60482a34c5cd28d1520e4ee89d0a9032774245547f8c8628944f1547d90da23c2a3dc5df0a4e4b92543c811150e2414a305479920a1962a3bc09502860472a3ac8bd075d51ce07880f5006151c604a811ca8df21c4370546d8dee1252a35c53114a551a63338606a5b714b496d54678a664fc2a32c8710db5518e01d8221016e1a9c2a7847ea62b141c98a546189d61f82a2fc2cb06191afe10486bea8bb057c98c545b90821662a2cc42328af26cc4e3545589c60b2403d5453840a00c2a28c56b1095513e21f8815061951364dc8aa0a897056401a806aa893012423f544782be4b02a22c6c50dae212aa21c5eb150d5106432873b287f1a7436d543d8dca1232a1cc047287150de53087c6a80b4b2c2e9811d002e25229fdc5d3012a04829efc6e709154f6624587c714c227929e6c1eb01a94f0e28180490ade11fa9e0d37b04014e8625a93c6a7371764547537b8212042c1b546bf8d7e1bcc352530985a614c403d52fb8a56016c03e52c9804e0a22960c09f01a94a9e2f085e30d8a212a3e4d3df27e50ae63b682b90f914a7637b8498a537016c519516d8a56016c03b50eb872e14c489950a181d64c2260bc83921412a5e03193c0951f00d49cd4a8d8b464dea544c53121d52a1e29693d894ff019c9d04a7790f64f0a4b8c13f12e129d643a92fa94e7170c60b4a7190f64a6a378c87b0de11bb643d86ec8ddf21ec3774463889a118a233c44d08cd11a6226846888c311342304465889a11921d0c31307410e6e189839a8b1321f42c4458b90fa162a534c87d2581224643b8890912b21dc44a488f90ee223a449c8771125163643e858c91fb21e447e48ff90f223fa47dc87911f51236227848c8247019c091412180ce048208fc067023d121e22784868917113c2454a578e1e4a9a08ec06702390c9e188832686570c44195407380ca01ca244c44f0911291e1f9929c80d7018c0354a3d82be4b2251dc531280928e6297916c946714a49e649cf8a5a4fea04dc9cf013526e64e789b89337273c4cd4995939e26524b9c9cf12e527ae53f89ea869b29fc1a649c394fe28ea4e0c9c31381262e4e1898a92fb270c4be496b938625aa34dca890d3526b654489ac930b2a244c245dd94661772505ca331415280e5198a0293cf28cc4f34a3794d228f2267ca8f099d28a65478a8c943f2a3c51c49b3951e26ca4cbca97132d25fe54b897e937f28a44df401b94ee006a508ca77148d283e53b8a0e93c329dc4f04949950e25224a3ca87128d27c65438a5693df2a1c50f482d94ea20b24f6ca73105927ae538882c8d3728dc34d45dd9422177226bc9ef09ad27a64f684d6935b27ac26b496193e2135a4a4c9e909ad0d364d6834c8137258404d401b9292006a4a3c9470035507e27c941ea75321fc9d448a1926a22829c3c883270d4e264419388a77f15249df533391024cca44dc3931135198622a8660a69b220c9a6535591064d5260dc87f18354bd644192f484f7220c13d449b88ae126a24ac45709294a7e22b929ea5330dec94c491191022442486c8811219153622c854c913f21fc44f447988aa11e2053c31d014d0ce618b83388e0b220c38252ad91064ab2384c8830e111c0644187008e07220c381470791061c1a24bc457092d1a9622d86a488ef115423b447f88aa11fa23ec45508f911ee22a847aa54722149514595910a16522cec8850b39165e44285968b3722142cd53e388aa50da95dc531257520f641e93e2a78f11549e35381924e4e02992c753264915fe22a857ea877016c29592d494bf1f243228a5d144b297c512539b80c604fc04a939b00d550e61b5810b065e034aa1bc04b0a0615b436b847ea86b14a427652698bc649a2a19c207006150c62c184d7091227ac54489dea85f13642718624a85b0b341b54a6194522982a15c6bd0d9a212aa14c455097e11ea9e4c52f0bbe1a1c9e454278a620b4c3f253e18a624f82a12c42d05a20c32a11c76d0f91507e232941ba6061e6298bc503262d50460418f96a5a3232c30449ab869a20b496889aaa81b09b41b552bb80b20b7c03c525f90d623d2803c383071a034a4eac4c913aa497c80384c913aa497c7dc52698bc2212a933d2bb2809497e28985150ffe497a4eac4c924ce27549345409a7aa1e72933c51124ce241426487ed2809499e9339409281926be1a689cf135d503628e8fd0a4cf13243f6851124ce2414a0254098a6a1322a03c9412836250a4bbca8912ed501616e8974a8030e2c22053f18f0a507a9f7c7690ece1a7438453ed912e25129dac4b90ec549a693487ff24a5499e9da924f0a2e499a9dac7f30ffe49429cfc1a314a545b62f581b722d9452e8a59033204e04f482b514ba29604e40a99158a297461c0a3914a92ab2a244aa5397845a09d2983c455009611ea851d0a30292056c84750a3a132050485152f986324aea50cca1914be275a8b6d161025940b68b69081029240b28b6c14502ba))) (q (ReplayFast.packedGroup 6 0x580e0a28f32ac0318440fc85e50bbe138c419856d10e2219cafd95bb28ea580421e8431087e070c1b280f701ea580c3e48c192c0b03dc1b2870b253e12dc13c95e6ac071c2c271829504e6130424b87052bcd58062f294750e16177c271893f128a241c3e887d7102a070c9f9835506ca03dc1038273253e57fe26095e6a45312c491455fd8a2a19b429f55dd807a56ca391c7232bb957ee27584dd101a1eca970c85525c157e642d83c5065223544a78a92abef29f453255f58e3a32d2af9c9b11515370e39787191b8557c638b872d0e6234e2af7c4fb29a157b627584e32bd7220c44087e0abd3129c25484a32459579eaef897eabcb01447c055e380ba126285ed093028242f2af0c4a51fb1577eaef95e109523f1aaf0cfb92bbf129c2588fba9ba313ac271891f126a1f826e7d3f327e20c6c9344c198fba1f4c49d4a73983229cc6e785ab0b4a37526e7cdd10b6e378a539c5bd14e616c46e75229895a129c9144723abbe578439887231a695786aef8d3b0e5637caaefc72d0e661c9c69955ddabba577c6dc87291b8d577e392872f1b7557766918d250e42347aaedd04d0b064122aecc8850bca177c07b81c328ea0d6420a93f124d1575e2f185e509ba139c27182dd2ade5754a3a87c927e600849f555d583f6562c89955d38eda145c4a455d1920a4f72ae7c7f30f3557360a385d30239572e2e68515135918b6028848a8c4f189c26e862cab9322dc3d455c7a5d61832531c95d14c54a36280928d00d557160b288f6ab87160cae0c05109114fee9fd80b70776182aa3bc5d328ed56fe2ac9468ab7b286430555bb886e0802adcc97d143956de4a9806aab6b118c50c86068a1b143498555b389de118aad0c3772b4156c604f95af874a04c2ad6c27d006156ae11f871304c156a6428888cab4f127c7e355a584a21c0a51ac1050d0225cc51a55a380624f44125836aab43098c9a7d34f084d4b76421883904a24b72acfc8b3116a13b2acec3950229566e20188faab331c3c53855979d9e3be40478f00ab2b0b840d6807aab27115428184ecab23142c0bd8624ab1f2154449558d915e4e9aac5c4070a65562642c860311a1528602d94a0ab0f229447d558590b20de41e0938ea6db214c2de810326da2242ac1c3f9084556061fb8422a773168c53443eb87d64ee2abfc5b5112155f607085bd2af702bc08147a9824a0eba30ec7a90c3a23ca4bfc97f1a4a34843878d1e92ff25fc394871d1b6d25fe6e187131b75067e0418105033e25fc4b6557987ee55de1bd889126e2108aabac8b1121d55ce2ef852d09d954662279518aae319a429f556f85921e0c29893e1261213b401381a32ad94afe48292beaadb51d49f9556b88322442ab4c8c10c45559e51f86eeaacb189431685cb1182558e4a48a4b0f35558612e955f9326268aa54c813295155762ef9536aab705942f28624aab313ac312555780ae2922aaac88f26e21082aa9c68528f151462b99450aaa3059c98c554793be258caa354798a5a51e226bc4d72a9f4bac302554d82be069c98c554b90fe1d82aa4c04f2a89551e24495010b5602d2aa2c52f035e01daaa1c8e50d1618a427587b2aa83012c367847eaa7f0ad403d47798ef61de42b68567109554f64a489f49317262c52a5519a7be1db4a8c553b91ca188aa9cc9e113f154de297865aaa6b174c4d65533835e4c22a98c0831db554be3428628aa5b149c24c541f889a1ab43fe941ea5b71e0c96d552b8eee1f9aa8ac8732a2952de3c194b6a86f50dc4b05529916e14caa93c6a70afd4b5e01f92d6aa4b1db4a8f94fc837306e403b55238bd21e1c27655218bd2179ca81551f8faa2582a8ec03f0d6a11a2a8dca9911f554664f089e8aa2f01040b3806caa2b08cc19b551382ce4c52a88c50b02de01b2970c375111d4b5ea4c92e125ad543e356941eaa1b1c0c24d550b89f2118aa84c6290c4a21b4459884aa9cb0254a72550788360c32a4bc03d292d541651488ceaa071b04368884aaa0316cc2cf8488a9ff1b3c11c4e938aaa3a4aa7ec6b5259d53ee4ae806aa9f303dc2cd52cf8eda4b3a506c463141a171aa7bc86b0db553d62908948a9e704e42ec81950c862884511897713c204740068488a85b01dca168078a9af0e1c19c532b8ab6535c9958462a98b531403554f192d6287216fc2df05c20daaa61c5692985496616a9258a9df06e40dd836aa85b1054a1654ed8a921662a75c16b29d3027c09841b381b606cca6940a18142539e2c8854ca9cb0654a71c5d90239538636e849aa9bf012c26e85ef0bda511423f53df8a3a4f7a2c5c5430b1615845008a06a9bb1f9c39c87eaa9af156ca6b52c182d64b02a6dc05f06d5536604a80b4a9af03f405a48eb8a1223ac2b8862aa9ab083435254afa95e212aa69c38702294a76294929ca96321a4a5854d183322a3aa67c583298d5336069887501a9532e45b83aea9931a2c31454c78a3a1b9c24354c5a7261192a61c77b0ef2212aa60c0d301aa21d419b54bf90e60cf2a5ec9e1142d52ee2c184888f4711543d193c2a97325744f954b785ba0a22a5ac4550a0a13b2a59c703108a165a1d6c5ef075a04c2a58c389113952be050854c81bb160424440d781ba007c06b54ad834601f23d1c5050d821b4423792690c561e8c27654ab8bda212aa54d30905a64aec0d681a9278a) (q (ReplayFast.packedGroup 6 0x3d42f185e50c4e36a499c81ef1ba325149e5880d0f91307660e8e450112395260ec081011e399a544c1770ade012406d46f9906e0c646d982dd059637fc71380891c291aee408876880c303d42f285df09d6139c271887f072a307410686bb02ee042444f88112c02189c06580bf00621be454480610dee1f946e895fa951313ac16e8a891b9e0c641b546f989d6138c37c82d70fc9580640884eb09c624ac4898a3b0fce57ee16d95ef838607f2af2d2291f51576616b82db06d5575e0be88e90c4d57560be843711d20fbaaddc2591a6555be36c82970dbd1aee60e80f5072a21fc2f084eb113e204435d817d086e23a44a086270af643ec934933d062e0fba87dc6bd2add1aee60e80f5072a227c43f86bb02f6044c1ae80eb24d21bcc6e881fc8d770e5444f881110fe13ac27195bb0e761f9416586bb05ba43ea35dc6bf0d760acaaddc4eb2ade49a41ae8112ab5b2394afd556f8de6535260ec5e30bca13ac26e84e709c62384433862702fa05dc0bd8c1d212603d444b839509d6138c16588150516513c3f2956d849209daa38c2cb05654ede4bd89faa6734be4ac5893e9b5310fc40a894481eb03d40be817b09c6139c26e84eb0bca178c0bb8c1d1b52406680c82e51dc20224acb501985ca0204acb4da99b5217942f180f502fa137427184e709d605dc0bd8c1d0516499a6d4c4dd1b52138c27384eb0bca178c07a817d02ee05ec60e8615026a17842ef9019056610fc165881503fe513c3f28945276e09243a38276a66f4e4c0355267ab2e4ce47c15019906e20bc2e595fb2a061a9c363829124ce410c823904f1ffe413480c9025007a13bc2568199012a1194754811ca4cf499c85790c3219642fc01b84f5095a5312933c083224e47f48a995ef23bd400e82d80892005481e35d9268a1f7378c93450cd81e600c26d4cda91b660b2c07a817b02fa13ac0bb84e309ce13742f285e3183a424eacb9011a6724cda6f1cdf92b2e020470a420d863608349344db388ce373a6d4c5e50bc603d40be87a92b1607fa60ec2dd00f255bc00e802700b601649f9831925f214cc93387eb06a22034408935505661c1413c823910660ce207ac5e30bca138c07a82dd08ce56ecaeb95d511ca57eca3a8da91b9d302e7738edf1dc23b8c3368c0a982712fc7e68feb1f823f6433695e11817160c6d147dd8dfa126a233c4eb09c6220c44087ea846b21d419d422b84564144808808920ed08ae115920101064332115c08f010243ca07ac5e503f21f7411580f511c2119a115c5df0bca07e411a87dd276e008411593f305ae0b2c13847dda8ea0f3c100423583f217942ef84e7046a1f74208828328e6070a3eec23503f203d447087dd0c4d03d62f285df09ce58340e1836901ea03c4ad68dce8fbb07e411a861108cf08042f285df09ba139c21b8431087e01b40e1836901ea03c4018820704fa0acc6e78da92bf508d601081f90bca08d414682cb2ad908d6add8467046a30740fc85df0bca008460f81c301ee0da41ae95d909d61374271947518264fccaa187dd05664a7ca6a804b24d2238431388670ec2302a233c235183a07e42ef85e50042307c0e180f72bb20a3c14c820128ea304c48c891f27e630643b08c22846b30740fc85df0bca008460f81c301ee0da41ae8033276e064c2e584eb09c61a9c11a8da924d2581c34e8db310221af435d87e5056a0b2c13f8de3066e0acc02082011232374431387670a9e127484984671f5242f677e80891efd424e4e8895f259643ec84985190112579403950939de6481c84990bd28e1481e77d8f0b1de23bdc3ff8325028231a287dc9d112be3c04b058fb89bc710dc47483ef0c4e034419d4db38bbe07e42f28021183e070c1b4835d1b5249a434e84e301ee581caec85e10bc636cca8182011ba212ec2e08fd89b6708d46d98116983b177c0fc85e50042307c0e1836906ba13ac2718c1d046a36a4934869d0fc220346d98811022d36ce1008437087e4c5c1594da991c221c43134c1d83f2177c2f28021183e070c07b836906ba576427584e3183a1f9c3f082cb1b52184447092690de608044958a7321f536a627584e30fc2189c49d886724d21bcc611cf8b1e1202247e64c1f882a10449f94c1dab76304e4088815004257640fc85e50bbe13ac271947527e6080416d87d3125e24d40e1929f29aa189c1ae836924d215b4605c4b721f617062e08c0b183a30342d48c12983b16c42d58db2981717046d18c0b0b8636a22e0cc230b8230742df8c1e8b8317142e08de29847169c2d685af184543ee93790fb0112481aaecc5df0bca07e49db84e709c61c2cb00862711d22384a3a95d92c1a070c1ae836506d203d407892691b9e0834b0382cb0062583cb08870b097d28b69d18a2cac231c2c27584e3113e080448c892f0fc21a74391560f845609cab06c363082a373ab00d60104014b36173823d259958162808a8eac03580430881f90bc617942ef84e7086e10c421f958b2bb2070c1ae836901ea03c49348dcf041a00c4b028045009611d4afd82b2ac0b138c2ef85e50862070c26e843f087a10dc30885e12c09582e028851f00e5581e37e929eac0b00cc2a7870b113e15ec60c930d253e5814aef86a72b2e4ce4b038f96a673022499c56079dc2581c8ef96098102436ab03c467272613ec03595970102) (ReplayFast.packedGroup 6 0x591645493a6ac87229447e564188921be2b1fc9c52c7b4e8c47d4121802a0482b1dc37915424d74213534ba6960402b1cc89111a228a453d421fa58e087aabbc84f2aed58de34381faac6b23a43145633915e23f2b18c38510e608bc19d562f915e18f447e562b90d258aa9a7c377269e0972b16c389067158ae1c4889eac530e244348336ac4f3bfc4ac536790ea033c9b356258a0201aab11d30113d1588622b845918254ebe1c7891f275d587e0d18161281e01b401284d900ed587643386e2836324240d8865eac37092413956198bca56bab08c5e502e25842b0bd2f90cb956c60b495b0ac2b016c01856138dc60802b08c3a5025d583e27487eaac1b14ac02d916d092e064c2c08642ac170d9413856078a5e06bca015601870e0cd2afdc54501b1464e0489192ab9713c4ae555efa0da1822af6c74d022d579e2748030abb70b4ca5055d9aa7a14faaeac09f28ba17b447b94cd0aea03529f8c0270dba1262752c7010e0e20fc9f88ea506be17ac29955c18d3a1c020d0c0fb0cca07fa051c0a3034204b2ad6c3850669565e02d929c8da705a492d46c38da61b0c4254a5f80ee01e40c982b514bd55ee0f3916caa770dd4195552d91961db494654db86260ff44d75471847e51b2198c047066208e4015831b040a50e2a36c6970de150d60aa866b27db173427e92d0a7bb13ec01c8462a79723043ca53999426285c9659301023a0014231533988c62864302531380ee07fc02b805927a54c4607b8596a60f1ce497a529f834645b2933c0a50a9948ee4368578a26706bc8b65109942e42e69808460a163177c342953a9ccf12d49834a698bbe4b921a1c3732af5041e0738a688203041c1a181009c8b0dd4448405d80ba536a6e8c50708f1373e54288929b87177c29386589b67011423f4da984ba4da44494c059d4e0aca5fac5430ac11e7e3cf8bf5015a30126a8c72926d5308e6118fcf09563eca611d271184648ea602c0ab1aa12fd66028bf49a4b115ca1a4c0597f602c46024c7b80b614ac24b4c658a5251b2611c4ab1fb530661c68444982703bc2cc4a1f943e29ea605d36306551f46281847e8f93147cae0479f97ea31940578c7a8e47140c23b46ff8b7a214c44846f98c3221b447646f38de642c485c86ad21751bce37986b10d6a4422379d0e10d5e437a35dc5992a5a165a1a6c877070203841a64615a88a162e025847e88cf370c69287151a410b5e04a803502424e6403542358b2e126a07ac319062e5752030d5db2089013647093ec804313ac37c802111c2013403088110d7e4f72030c02111d2238416b84670df2018407a85df09d6138c11a843d123224bcaf687e10fce49a437f869d0dfa576498884bb01de44ca11ac0f5004223a447082350c2a07f216dc6370b1508d62f285df28ea58346d982dd0469013601088e911c20b5c02688e505650b5e2f284eb09c60b2c40a8db325f21f9a141c9991395013601088e90c2a178c2f2804d2b1651d40fe404d80420a5414788e108ce1be40308db305ba013444187d324d21bcc34e86fd04ea12ec3918c22809b177c2f280f5004223846d982dd05b608d430a829511ca119c37c84eb09c6013493494d5022e20443f0891903f908d607581c2809b0da4af681c3125e07f2010c4670bc21374722804d261a15ec26e804d1c8a184c07a806d003a177c99384e300c217942f18e67052a0a6499c802127e6306424d8da905ae09c423388710972579c35d8c12841b033411a404d9cce391423386f900c203d4275820d086e251449f93cb101a204444087d10f92013493494d50526045a026c57105260a0c026879f02251f2630983ef10ea36ca106ce671c8a01846d484670df203d42f185e52672374421887c9101a0a5cad695ed10e2373c10682d72bb21e7c9bd804c8f9303d40308da90bca178c99c8dd109c610c42ef8e45264e119c37c85e10f920b5c60c8c0b2bda4f4c9bd929f0af612e4438875f262244ce3918c129817204403085e50bc64ce46d487c9183203d46e881e91c8a119c27191330bbe4c9c26084952626577cacb92670102302a989c4e30bbe4c9c26084951825399e722806108ce03d42f085df09c60d5c085838d07224a8c4a2893f2796203440887d10982125473388332626579cb004e6788ce17842bd95d72bdd119e37c806101ea13ac73386110ada119c23a947106ae0e349348945127e1f44a6a54719cce119c23a80610c2215bc2b686130df203d42f185e509d6044c1b480eb24d2535460c8dcf267210dc0fe44679cce15bc2b6861100c203d423393cb087a044c1b4820d0f3d119eafd86f91cce15b4a3880610c2236a42b785df01ea4c9c30985e30bca172c27584e308ce373c9349339086e0a6c4a2893f0fa25354237849503fa064cb0095df1816581404784f51e2e2a3c79956059e3e3f3cb028f3aac03177c60955fb9cce184c98a4e679cce3916313817b1c89399e30a93151ccd57be2f284eb09c6373c97c87ea8f3f139c074c0ed01d200c23cbc797098e1e7a733c6f911c251c430a88e52bae17842f185e50bbe13ac26e84e31cce11fcafd944506d20d8caf68467125e0b74af7547189d6204487d93ddabda49a2733c8e111ca179427584e30096399c44194711b9e4be49ee82b2abf71b6c34e8e679cce51c43f24e67902a0aca722d5d700c2)))) (q (q (ReplayFast.packedGroup 6 0x3db42298fd0ae070a54b7d8ee08407005410192b9a572048ab7dc49f2e2a12ac0b789d914c2127402d852b09321b94b7d95972e063d7c0488f8cae075c24b818f8eadfb5bf47ae57038fe2145c3b6970282df05bc7138e1523330244705416f82de4664b91d4fd1f715c867e895638eda1fccab149c193822952b8fc8f914755c7603385d9290d5c6e03385d92a4b1134a925719aba627d2a06c26728195c56b72970d81223e02b7cc5e50c55466624f84ab02de47bc048919882df5be4b868ee100b605bc24e845d184614ac24b84990dea0a547e397151eda3f24b8bc5552a395c562c8852b08ae142c2ef84ed052a3db4a8e94eb03020a04a84864f25f505be7e7816f1f0526f63ea879c82df3f2c295849d00b6125cacb8fd102de0a54b88479f832a1764321416f9eaa1db43f984f905323e5c20e93d700ee03dc2cb88350a8e151414c8fc90a1605bc31289bd0c560a54349810f067a3c7c498879eae27019c2ec948729c95c46290876d09f211347b68f3b08a65b7452553d7a86a232c9eb570f8bca04bab6ec0672db95b1e2f596c6ae1b12ac7c284ab2e115c2e0488f5eae1302447ab57078d6a1e62b82d50909d95c0e3e382b529415be622e96ff2df63b8414a811704ea3f34b7c8f831eda1ab43fe82591a662074b80c2dd29415bee25696fa824f104409381beadff5bfc7e684a31f715bfe256849f1f815beeb7d96fd81223e2ab5dc50b2d755bee7aa84ad1eb95be67e784ad1fe553ae78f855b1f8d453e2f294eaa21b448c2ad91ca92e325c4886814b02b2453a886c971221a4452b7bc1912d8e06320dcc05703715bd62e981470c115bce4408885035e198ab78c05928595bbe02d916d035250b28c3c883110a016c24d511f834604ba88cd11f02ba056488c511fa30e055c88f56ed828a055c788539382ae156c231c06b2726118ab75c2cf035a01d275fc5d30b9a3d02754d4971d5251da736c5170a263f12734ce6d0abe15547344e6d9cda156c75f56e98a2614547df56e7a92e4e4ca21519f8a2e144c8cf56e5893e3d4a8ddc66923755b8e28b87f50a7d5b8678f8f3b29ca3f2ab6fc5152dbb17644a456db9f8e12bc7e656d98ba617348b356d78bb2065408f56d5863a0c6409856d38ce24a52b68c19311f21912b67c52f036e01dab13c06b2c4e0f1a8b0c1650346458447b56cd93de1902b65c5ef29555b2629781af00f55b1e04f8132ad8b21cc19b56c3906220fc36f548da78a5232b60c88501ee0daaaa5c8832a955afe0ba937b03ed5a3643586deabbb156caee565f81d650b2af8c0eb022157560af95d4a59b0ddc966532b807a4caaa79c51b29e550160339404abc30bd4b2f55cf8a02573aa68c5d929a10b5e09f82d6aba713ccae955438a12550a9b6c38126d955f61b9957caaf3213cabc4a878a5a2a1a15cc7f30571570e27b968ca6c70dd49b141b18d1206c2ad3c51f2b8555fe25395e0a9fb1284ad34467abe2119a010c68b00415266429957e8d3700fca4c445389f253f218ac4530d35026e18a809aa89b102ca26566d8b3e59b2b35c70d2cd559561ba9654ac670fe4b21462d8a3e18b2aebc3ff2c6551c63899470aa772154a9d47dd8a521f7287dc78521f5567634595d68c3b24b430e551d89f25472ac7c3752b1d5656077959cab1b0ffcac6544b8a625652a21c4ff2895506e0d3944294ef1c4c53b536789f2506c23243dd87ba4d9ab29c3df2ca54ea649493a89ba301146e84db38a0e36caa6ac78529a908361c3820c87d721bc1f556bd81de41a235fc77f0d7d4efe44293be9137219444d56bb8bca3492b5cc0eb038151ee22b947aad6f17940b28628ad6b102417156b38fe61f1ab58c5cd0c855abe1d29674ad5b155425093dca6ff4dfc3f056ab834a10b40fe56a98d8e212ab53c5df13ff1a1c31246618d9e19824b5c96b13fd4fd60b593f4ad4b17940b8862aad4713bc28b87f529325a869d9853ea5bf058c96f569f834e17ac0b1812cad3b00dc035569ba946156c4bc930127b93a4e27b8e92ad33156430356978a4e13b2b4ac49f25d15a4e09684e300ed5a463f48644ad1f1484a1b568d8aaa51a2b45c04f29755a262848624ad0f02f4018568592a22a2c468541988b250624dec50b0302010404f85e5137a0354315968390de0e1c14a8336a9cb04dca7250e982ce496a307c4550ace183c87456818f06204c979567f889e173428d8948acfb0124a14554d8bd65532b3dc6c908f551d62e6860a825304a4a3a56798a8a1652a7ac5cd29e9543e226950eacef129c9ef4c17982e14caa26c1e918311fa61ff88af073a513447d47e38fd213943f15363acaa4d8c97053ed8cd2574c50993ecaceb027c095545388ae017ca2954bb8a3652eab39c15902ae3e6ab38c6df0a0a1b6a3efc0ef02211f6e3ed87df09d9595e45296572b0559be45488d0a297215c4548791119d132e265914aacdb18dc08354d790ea0334a6b566b84821ef4538566990a21ca4b33c37f111d1bfe1c086feaccb0dfc3978894acc71ed447d562f87fe58bab30c0e30205597e1bb872f2aab2154aaa565d909e1cbc447565b90b60ca2b2cc37b109e0edc45484232caf2734467565590aa0c9ab29c3832ca321bc19b52d992560e3c96c564f818a0442b26c0c5030d592e0be9634ac93170c722c8551c89591e3df88af2b35) (q (ReplayFast.packedGroup 6 0x104aa2978d251e57f44fb89d325d2577478a528f9fba5d547b7520fa7d6587c90587ff04065e3c27782992f15482e10184ef1fee5e3c7c68fdb0ff2482c00e80412a8a3ca4b938feca41713bc9f58fe50ce6155429f89f713a656cc01f82951eed36ae9d995b2900354f4afe420384063e3471e944b257614c470b8e15291a0d547c2845d2c3e4fac7c3949d004e016c7c084b905ba0a64b6493f31efa3e242cd85331196160c45b8daa840720041018e3d803a52726ded72d2bf9080e3ff84ef08ba4faca4e804f00b612e41018dbd2efe55c44fb89d325d20a547b74dbd9faa3ef4afe95392975080ea4e805b004e587ca2585311c7a080c14a82dd0f060a64b6493f31f3a3dcc97c853311961ad4a6e88b71b793fe6526853e840714c414a82dd2d9201ec7df8f411fd63dcc0c982029c7b4fac7f08a8785ba5b22400c53108ba3f6c400801d0082551403b8f291fda064c0d195dd0a2a19b47a289d10bb227bc54386429003512c95d85311c7638f4a4683551fb6587c9f58f451fca174c4008fed1ff20094027805b24163f0c4ef94ba9ff320047f685151fb64fac7f286732c3e3d14a2592bb0a6238ec71e845d00ee064c7548f2926f65e0c51096b1150f1604bb485831f8520067ed93eb1fca19ccb0f8f450ba6512c95d85311c7638f4a46835509de06bc89995451f86009402785132416277c4fb848b0a7e1b944008ff9150e3fca905cfdb1fca15543398e3d1c7613bc50a89d30c0e4a3cad981351e5200fca1c8f76a3e3482c8f886e7241d5e3e28b85151cda44cc7f7578d9ee65d547f7578b889a0a54bc5978d25d21ad4ba089d90eda1f54bc28fa2af1b3de47988f6700ce174cb8a578b9fce5d547b85789910a220432e5787a576512c298831707065232bc2c8cb0f2d5e0e4e994971e5201040b98295293a3ddc012803f01aa153cad9478f8f1e5e062558ee28f1f1e3c76c47378dce1cdab11d62325d1027616c82d5006202741b5940d065e3a9abbec8cb029218223c7c4ef02de3bac3ff8ee30f1e3b94bbe8ed725d25d04980876d13f23bb4afe82dd2d923b9a3c7c7ff09de113433985552efe3b9caa2805b1dbe144c29f89f713ea274c3c795dd2b663b44001954d1292174c769577f8aaa19cc277844d2bfa27dc4e9878f2b66000cae5577d9dc61ffc6fc8dfd09de5df4012804f00ae016402d8edf0a265dfc4ef89e113a627e4aee95fd1da23b9c0bb852f0bbe3bbc0d89438aeff52ec2448ee70b024f22bbecee30ffe13bc226977d1da228f476980672a8a3b9cafe85d913ea574ca4e8eecaefb13bcaee930113f257f4aa28ee6ad5f058cb5755718a2a55c2bbdc1a32b893a4e09a8e92aef327e4afe577784fe0fbabbad4d7067221bc313577388ae14aca50916d035a4f14ad18251277e126aa05c24504e51f3e204844283034f148b6416f82de1f3c0c0940aaee313e4232976ba6061e72b81c76d29e93a4e46086269a4b1db428e8948935b1db428e89ac83033f3c7c181811fa21db43f99741052a3db20c0c5311eaa11740c08fcb052a3db497489d113ae4b2c9758d251f9250d4bae4d258f063f1c7e5850b1a4a1794b5d94171f7212e422c85830b2a2e3a692d2ff2dc106062988fc709f2117414a8f6d25d2275c97597031e764b5c78f81811d263f220c0c7830a16177c14c81811a4a13b47cb84b902762b6abb2d5111e755c767e58f3b2e3a5b82b8ac8cb2ac5502e3e78ee093db14c4027940a8f9f05bcbb287cf2ed65c54bb845dd8bba27b2bb8cf8f0fe21db4ba0976f852a3d92bb6c29925f15c56b8087cf1e9a5dac2778f810a260a547b292e913ae4bacb8a8f890ce25db47c392ff1e2e3e14995c58326555db6a1a82991ef95c56974930113f213bc7c286790a7e1fb4b8a8f90ab8f571c4eb576b8f9e3e32bb4c49709361bdc260576784121a923e7c0911ebe1ffc14a8f4b25d21ad4ba089d913a213343b5876d0faa27747b0879705ba14c4a50807900f63d4c0138029009e122c9f986e505321f943f58f4f02521f3c465850b1eb15d660339758aa5f177ca9754e991961db43cd478f89aa274c50a84610f1e18120b3c16729d1290634b8a410ddd5d96bb28ed8adbf019cb6f576581223b52bb1c6650a7d5d864a88a78aebf14c4440888305ba1e0c3f5575d85323e5abadc76d2e671fccba052b98056024c95c541f836e45b2995c0fd2e654b5e04a81372655080e97489d1259600fc27c941f25ae135410157598ba6574ababc0670ce6174cb8cd7190a7d5d563b69740aea715d406c575193b21f543cb574f88160f84220574d87824d8aba5c6b52e555d262e995d314955d1e0ee853eae8b1ad45eb5743a6d2223aba0c03f0d6a4d9ab9fc88f26d20982b9ec317063608e28f9c5130a2a47cab9dc67724115ce63568bd6ae6f232c5ed573584520e141f38334ae6700f42ad8a0ca51f5774a4b928eae6305a4098572f8eda5b72093c0eb06d503c603c84e109ca14bc018828900ea03c4093572da7664ba2b95c76d26cd5ca63fd87f124295c9eafe93b32bb94a5e3fc8801252d3a4e2e9813d1d255c9633891b0adf71454338853eac2306dcb0842e185c24bea0b7c16f230e38ac24f8e22a30f14ac8c3416fadf605bcb915715920a28eab81c2dd0a6206dc03d416fadf605bc4ec87d51f063f3cb8197012e13) (ReplayFast.packedGroup 6 0x12ac27d80391e2e3e3caee87f113b64c044ae89f900d657f409a813f1f1228e4799409d808203ec101809d249212ac27d80391eca1ad4974842b13a2276c7c789dd12ba01ac09a97011c2e3854a2592bb26f614c4a468f81293a00740278dbd29760cba215c7f12e550cbe0d78f88813b03ec22e826d1c2a385c10184ab008200e4034842b1f1e0cbc3f8876d00b64d9c54786a7013a3e2a215c5312576512ca4e82dd14de0a4c012802900ae01ec0949439282e05dc287432f840603ec1368f810a26010427d803900c611347c7876d05263df419789d113b625244ae85cb00d6529cb01432f81f63e3c3b682030fe2117425c8f810956010401c93dd2d5a153c7c38177147a3ccc0a2928d190a230440f868b2e3509b6101804101f6492204ec457013a5282101cf8301f7080c7e7978b0406010407d8fc704da53ac7b6951d13b21f54b8482dd0a625812136c26d00b652747b686b509f600e4b848a4f260211a42aa8fc9226628f4758426dae463ee47b686b525d210ac4e889dd05ba5274b64804f29763f2a07dc2031f8e080c07d80412f162834136832f00b614c4b47432fa41614c427d8fcb1e3e3ee4a4f89d113ba5a2cb47426d808e283407d85312f16080c22e8e271c564aeca25948d26f60d54197826d00b65da49df95fb0b2d09b607d804104065e2c50692bb1c4e38ac298944b291a3f2c90584fb007201a47dc826d08ca2744198c9dd13da52ea136c32f06aa38ac02386a70d5a3f341368c0502ea0cc2506c0fb0a625e2c0d78a5281f7080c7e380412f16080c27d8039089a03ec21597231fa214ac3b692cf1496293c98084690aaa3f2489991611f965dcc79d442b89f600e423289d92eae3f4207dc0412f16080c07d842b2e46016c295968e885713ec01c8f1f293e276c4ae974b00d503ee101804701f61274b91845700b614ac24b842b277e50ca215c2032e4644ccbc540fb840603ec7e8409d808e081c04e40fb80825e2c1018d1b085645b402384fb007211742268fcb1f72160c6a28f3b147a57547e480fb0aaa199c5064d458eda5dcc4a9806b028a5cca215c0412f16080c899954d0a5e13ec01c95450372389c7158f3b1f72009402c8d4500d604d40a2814728723e5c7e4842b23513516aa68f3b0eda13ec031844d12b6254c4ab87d51a4a4c04ae785d327ba23047e4854f0d0e5c6a68dc6ad0d4e080c7e6978b035206bc0d680471a36115c02d918727a250347534d1baf1606a40d7820308ba12e42cd8fcb1a36160c7dc4d1b835206b43f98da7103e389c715940d1a360bcc1748d931a8a0b549e955b7827e5dccadb578b8406543c020520b893a482abc1c3a5229d5d6e4748692aeab44ecbb99112ae1f0594b87574b82ae5cce1498f96ae3705dc313571182ca3ceab02d6c92c0a01eab47d54500ee58167e58193034658142ec8f3aac47176416b561f8a365b72a87c08b1ea91dd63ba9284a8d71fcc3fe9284a733116c1048030a4a30c5c06c51d18d6a1ab48e84775894649422ebc7750bae252295cc86b0dc128b647e8a2d0cf94a3e28b96228bbb176cb424097812e02542ee5281827e3cca93dc6e50f8d49260468f4ca26b0e0c1b54a8f8ff6543a101c08f008105be0c98a8e80831174226816f0406010424e975b1c7a492461197231fa213e402d852b22661264a50876d0dca0ad47e58f3b226a1fcc7c1524980821274101920bae46016c94e96daa26b019c2ec968e9d633f44b888fca80830104101816f2eb63cec71ed20b2c3d0106101816f00ce5d6c758801d00860104aa2978309f238f4947913524925d2ca4f89d90faa5c22924c4d50bb2473cb999280a26b019c89a85d924d938f671e8eb182de5d6c0338203089a4facbc184f91d6245b4bc5946b24f6174cbaa82991f2e27540a488cb2ac649cc8ea85552b7a4ba2758d78309f205bcbad93eb00ce080c0c981af2f163ac4947927b0ba60a647cb8149119644d42aa93990c1544d627c91cb24da5c6c9394eb1af1605bc0d781ad03265e0c27c975b27d6080c75891350ba6155414c8f970292232cade92e91ed944d693b91cd25d227444ee82dd293a528402794bb24913ac695d84f927d63ac48e58eaf24d64ba42e98ea913a2275c89b92cb25d605cc9bd829905ba3e5c95c8149119644d406a578b852a5d6abc1c2031f9d5dce29096dc9d4f3a9c1979772a93f00f4a4f575b84063b82babc7d5259d5d5627c844d2386480c8f692e91a4a274293dd1cd24f65d6c8fd528f89f211348fe91c324061484947574b89f244ec891913f2e371484a92553d8a5e06bc03e478f8fe61db4a4b930324fd080e0b7878f040612aca9e8f84ab671db4a1b553d893e12ac277845d2b6654f4ba580432416308c79e978f1fba3f5cb8d8f6eae9712ac24f953d2b661274277845d089a587c61187ff1f763cf4bc78fdd1fae016c29594a10932019c2ec876d056a1b94a1b5693ab7251dab11c76d0f8d56ce24f84ad095612747ec95971f7554f68998fbaa9bb4f543cb53b38fe25d2a947c0670bb21db4b11520f832645b2905c01d003e068c0b096929b7b01dc01280d3070607da4e9c5d30abe050c303420382de1e3c277844d0406482cbc789d31f1e3e143f8920f003a010caa28f651b7a3e22907c7f12c3e4fac79997571f0d274e101920b09de1ffc907801d0086))) (q (ReplayFast.packedGroup 6 0x58c0fb427b858e09ec9f080272612068c197881508730b4c9f98a3b051a22ec1d7432f85160b1c13d832f05a6528422e84bb27c2007401292bb26121ed403781c505ca1e2401c84fb022e47642328d4713b6257403582831b7210e41868d9504ee0e441c2839307ea0db46078d571b76109c42a80ab077e4eaa21cc13508665b2c21c87fb226d0a0e17283090616347c1418d94865f0b1c13d881327c2009c16994a125764c243c4845d065e513c135826f286620ea197c2c704f614c440982d32d92512cb558781121e1f8c4418e43295109ee1458a8f08ba0b1cb8494a109760cbc03781c505ca1e2408b91d71ff6351c21f8d9507ea0a0c68f827b1b6e09041618997138a109c212836f06f60ec46ab96291b750a0e1fa823d06ee0b0c1418426951f0cbcb848cdf04d62a3c7fd4cdf858e5c2422e878929420cbc7fd8e41087e206c186826904de20ec03a8057004e009403d84e509c60a341448cdf0756529cbbd92a11cde5b9c7634cdf807213ec7bc8fa31e8e4ba40a29336907712e441d4439887e10e47648ecb27890cbe197828b00725caca2f842b1f990cbe145832e951f10fc40d830c865f5c24ba582c729425b247bd843f061a09bc134878908ba0a3488684e5065e46a425c883b00ea009c02b82890b36524466f8a8f1f2d337e01c87f10856369c66f8dc90d6a18fc7b9483b835a06a49e292bd105e20ec43f86e10ebd46a618c831b05110cbe27184d90eda00e427d868b0de60cbc46097710d6a38449e281fd026a5c8c946510dad921db401c84fb089a01e403d8025003a068cba8868b03d6079ca6093931f2e46a48865393807210ac35a8f1527264f02ba8c76d00721bcc9e288432ad6250446097710d6a38427bdc0391ef61ad42158fd2ae971db401c87ed10364d9c35a8f7aae571db435687ef26cd46a64e889db23525d52b91c7f11ed95c5e1fc934eae130b241634da986fe36a2b81c6b52ee153f6a7e972309563eeab7ccfcb09563f5ab55c2d32d92512caf596ab0fcd5b2e219843903d25302b55d4a91086243ab47c2c92d91476635a86ad23b1475e35a86ad23ad5a2e37b8c652bc61f849bf85971082243ab02cf3b027e3c7ab01c6f529a942ce25590b29c7338e471b836aabf716f444955d58eda1fbc3ca51379f2e055c8a042c7858e44dc0418fd2aa5b22043f1550b81063f32a75c5cd0c09517e35a86ad1ee950e626a8604951f00e427d8f6d1f922a3c974510daa164ba4886540d8b9a3e729e0cf9b2dce3c629c9d6e71faa00e427d9392a7631ad4ba892e8a5e34ec429f51d181063db289bc2c71e1d42860ab806a9b5f27dc9d693dc9a8b1bec3b046f390fe22044a142c7858e1bcc850828b2db600e427d91d108ca27643ea8d450fda20547e691371fa1351601c84fb23a211944eb92eb0f12117408b844d1a8a1994344868b1f9613047e38fc90a4617346dc855528721e343024d45807213ec8e8846513b62574035878908ba045c6a28fc902b2051c78f8f3b2a9a13047e38fcb0cce36ba6a2c03909f6474423289db12ba3db40358135087e08044ec89890f12117408b8d45118223a4bb88f970eda3f44a2f8257098208841df8d94a417069c0b183a5284146a60ab94fa9d273a4c1004d459a8a189a89bc76d25e142863798f009d2703ac0fe4d9d8c4e08046a2d61d12891bce04182c71a8a0b1c145843f102a3a4c01c84fb0f121174379846513b226243ea81171e123bdc8d487fb04ae0a346ce879704420f0477d4e93895a3c226a2c0391e121ab4256842b1e19294e2aa855f226d241e1468f9685a3160cb5842c78516482ca0682d109f6018c2268f6d058e1a2c4838fc71f922744b8b42c785a23f447b686b5007213ec52982c72a39294e3b68e271c56206c21f89d913b61f544ae8a530f390b1e7b682d11fa21db42928d451f921ad401c84fb0a9e0b1c52589530f3a3a4c03542c7887e149427d82c704d209bc7138e2b089a53ac0bb820103fa4dec85096ab1f965b7479d42c79036389c715843f061a53ac16382c502ee4f026a2c6b5007213ec22694391a8a5472a1cc06313b227444ed87d5129225743ce85f900d5294e4608a52920f1a243458fd11f965c0c7e442d1920e12747158e272e46017e40d85290dee017caf182d12541241e40d803909f63db47158e2725d227444ed89dd12ba01ac09a8a0d05963ee4a27862d051a1b947cb96810fc6051427189071e76028c950543386324fcaa06cf012417020c90553dd8eda1fc43cd52818eda1fc43cc520b9d62020c905828b007213ec6ff8e011dee1ad4974842b13b63c344ae806b026a0a3477d815d028a3c14779868b0042028cb5592a0a4170a2c40d843f010646a601c8ef70d6a10aca2f8f0c80bf206c02f4eb189563c0a753d6cb0265364e26c865a9a8b15547e34d1b807213ecb568a8f82ba4cda537c15d2a5907eeab581fa80bf14a437b929d0ece578c02f889906d60b4616889070fc5294e4a0806b026a07f4100841901d641ac95082c50619283629486f72d0127b6372968088d3093cad1432f8072188c314854f026a118a136c87910f61f12101c5e502e218a207dc909128502760b596f8808303ec7c680fb1f0a09b404e820301f6010419784ab09f600e42988f172bba5b9c4ed8f8712ba4584940806a865f080c02080fb013a) (q (ReplayFast.packedGroup 6 0x55c23cac4f30fe219dc46586e99b5e14fa2eec49f094a3eaa2edc5d31e75175e1c397748bab12fc23c45c98eda113c4a985c929ea14bc7e545c98fde1db4373851d089e256c4a98a6113ba3494a7a87c727be174c7e582b5009e3cec0db807c8b8f012c281847a864717ac0db953684db129477142038a064f8c02587d10d4e1b143ca92692ad103fe3f887f51fe50036145800d08ba5c2410180ff001a1174240810f0972127c277845d1da23b8c33c80fd2656156c6068ee71dde3024342857684073b5407fc08d001a127c14180b985223d7a006c00d1eda3d2c0468ed6816b1a9c9e54097ab3e212a02ac77d2969004e77388f91da614bc0db8662801b5cac47b82910026015476a8ed11dd637dc6fd8ee51dc619dc0a784f30fe200ec28e84a501fa156429f89f713ea27e450a896513ba283c3068607016a02e42e488c71186173c006832309164f7c44786e92ec1015660784f50a3a1fc40468f131eae3d64252867325e2510a009c50300aa3b547688eeb00263b8c28e84f30fe2129433c853f13f2283c4fb93ad01fa3b6c6fd8df70be64f7446080971da65a942a785c70b065844773409789e614743f884a50cf214fc4fb93ad25021acc35593dd13ea113c03385dd2ba5004e6fd8df70be63b8c27987f10a3a113c252867912d614fc006801313ee27d49d689ad13ba4f7494088a729762324355809680ab140c1368c0f2ea21fc427a803700c6147422782e5011a3d5c7068e09094a5d2c2a78203026a04fc7978a391eb619b42c195fd13ee27d44fc93ad130a26b44ee85d7141e4a042ea94bb0b8e1aac359882d001e015407f80ab132a0864a578262840712947048e0d0fe21db41d884f5006e018c2f9851d089e4a340358a971182254c4aa86ab0d66574c4fb88a70a7e5a1433285db04063cbaba5c4f5011a1fc43b680630a3a113cba58135027e559479796a514725d6aba5ce091c1a1fc43b683b109ea00dc03185f3251a01ac54b88c112a61aac35996a52ba63cbc2eec8a70bb909b61368c0f811a3d7a136cc0f09ea00dc031851d089e1db43f8928d00d623044ad89530faa2984ae9928104da229c35586b32e965d460468f12ae97172c01b84f500d625544fb895712ce140c2f9808d1eae38247a784a5064a57f429f80970cca5c769bb80b691ef5cac47b9722a9b30e5c09949ed8d9211da47bcf551dc23c7c0a5803700c61474227876d0a0236e44a989571a4a259c2e5971d0a06536424e810f1f8e03f447b85011b72255c4b3895313ba14747e980fd043e003404a848929763cec2c08fcb036e27b2b8ecf1f1dc23d542808db912b626fc4a9876d0296018c7e494f50ba63f2c79d81b7051a3e5c0c888cb064a50841cb83caa9b3140c0318501089e3c7c7aa8db912a634942e5895712ce1db40a580370a3a043c7e380fd2e9623de7cb88f71fa623a434286230406153ca6c8f3a91ef3c7c7e380fd089e1204b8e8fcb02e2160c5fb94f9277e23daba5c5011b72255c4b3814b006e0c9410f80b9002a153c09d86a70e455cae7d48f51011a3b72b84d7092e470a447e756c7836e5b1ab84cfa9051e1204a7e82831dc153eea7d8a54938327043cb56fb86fe0972b76c15b2da7232c30654e58d4e4f0a6dcc0351b71262e4c5879892d719e407e853f12d6087a3cfc79f29c95b2e2978a68ad570564a2192ed2b7d490627984f12481597e0a2969ca76f57f42ec93b729451ede24387b72bf9586604a821ea99f13ccb7d479f8f3e28ae4be8a2aa823129c3fa9411295f12a4a67541193c25de2979c00f2ced288e3579410843f00ec0a6832501650656077859a8277055c192821f00d504762c181950f3e176409d8a21144625dc4f092f302394ece3e294c70c6a5b8a932c49f095a4992931d2632506128c9275263893e12b493141b98a5e06e2724c03f2765391e7248e4706d550ce09f9158865f068c1975115909220f411a5111a22205140ae9114a8231db43f78a96a78319dcb69534790724d1a930c133031d303e60792611e25371e2338dc71b821c746915393adda3cd409f8f18834b06941d1970e9d53174c30541a1a92e275c97589690abe3aa404a89d30326068405a5337810601fc88e52f3801a52ea930cc0f02ae3d3a928c08300fe469a8ecd1a11a36468a475c3ad1095237628488eb0c562374a5749ff8bbe05dc4ff41ab83564a828ebc2911ef70a0c8868f7aa3530f4c06d5137a8223bea89ac0831ea944360418fce9ef70a0c7854ecb93ba1b94027848a9cdf02347374ec9881a1f9a737c083215136ee18e92509b73052c0354d95910621fc3b34d478f064bca607c14b02a23c62547d65f00ed276e0b89618808f011cb9e802700ae4982215c31722690a0e13d89db051610ac13d87890072117408b8a8f0d5a5cac3fd8083011a4d147b093e10592016c25d8d47050636e2547c08d1eb925d61658974885710ac13d89db9eaa2a3c01c84fb25d2276c4ae806b02a204e40a9814b1f2e3cec7e497831e3d2a3e1458f6c93db1a14aae442b811a2a3c607827b1ea610ac289828b0a6209ec7a592e913a24f844ee804f13da122a215c27b1ec200e421586b51aaf0a2c7a54c0fa8762a3e6078a8e9a3f02347b14cdf81063c3a607c27b26892a3e13d82c79e0201fc7aa427b858e5c24a5094fd04f520ee0d18132865f) (ReplayFast.packedGroup 6 0x282374c4f50dd1577625595dcacbb14bcb7954ed86fe597275cc0f72d4903ce07994ec9cfb251c73e4a5f9c163ae230bc52114bd183e30b860ea7db13c49f6419f81c2067aa8cc51d2a3154262759508ad3313c43399698ae4f06642ec866d28fd511e2f280490ade4fd498d81eb288d51e62ef9590a8c31b942c0890528f214b4a3057238a624aeca25948ca51f1fc494756b38eda1484b594d25889e3492ae8c52d2ba1017e25a805eada714c4b695557a7c24aecaab570982c24c52b7ac4fd2ddf1db4a8f92ceadcb211436d55cf8eda573ab6bc845106615e2b69d49d0f060b74013802909da01ec09493f2a9ef153cab253078fa64c1a3d2c7a529ed578eaf19488ad9f07e40fe838d02255a963279488834300f40d052ef82b24bbca2156a382ba5a72b4bc19928fd4f7e1b893dead0b1054171567b882a5b028a2d291247a157c8a25129a3c248142af912893cf279c54150418d5a1ac4820540b8606502a3ecc07700f60074127937b1b7a52322edc7d904a2176a1d4c5ef075146a68d496a4ac2b54e4ad3561191ca5322ad8c6a71b65513e169944eaad342c4486555f8bd6115cb4b47798ef2564aa9fc56f13fd1e163c286da82ff05fc98555378eda13f43f9927ea9ff069cae2519da33a4caaa63c4ff2de942c628490b08d4709343518704a353060c04f91a9229d51fe291858328fe1f226e7c0e10b8a536c6e754b58e5e4b82a43c24d006150360e59580a7bf0c9caaf8260a7970dcc057832a9ce3051c738508f828a055c847506789de5c9a076c0eb01da01da813d0572036050c8135049a3f2412404190c4939f177ca3c9067139d4cae22a85032ae54bc603c841500ed4b5e457839ca58314acb77525b8a9203cc05348f7809609ac47b5207810637fa8ccc05b0a5612627ecc01d27c13aae283930c9c770c6418e81a302be04aa705ce0b011e383671d82911c29382e71d829d1bf1382641b8849062e0c742ba80da9b5f145c7554c0f86360c7422b9614981b141436484b508f5284618d8319296d27b628286c90f65279618c831705f22d6c1d98b7092d71ebc3704947a33238541478e0b011a37e2483c455008a4f4247bc31b062e53fa416c505096a27b23e3c4ab25ad1f1642d966e831304640c4479581aa0e1c06d46e989fe13ec91746d382524bea359c6b3095612c47d846b39f5612b47ec46aba81a3e6a34dc4fd1496284c3cc86070d4e153c23e43a9813e0ea4b98467982aa5b4a0b4c00d02d250ec0b542cf896a0b3a2edc6a10e051746439884a859f1b3c2e3416b811a3b7a0b4c00d28763ee205cd55f064d0036147800c808f19cc29f400d80263d5476a80471eba00347a580b9094e1fd437384f50a3a1abc9408a4b149e1f544ee8a1113fa531c39a82cf0a7d003614f816b00263d540238f5d094e1fd43738ed509ea003424087b51e9e176c7a581691eb205742e8969d1ebe254c4aa850513ba27dcb3e93df2ae257040278f631eb62064b67818d1969176e7aa8f5d094e1fd4373848102d23d642e888f71ebd174627a851d14de232c00093dd273a122a0b5c01309023d5476a8f5102d63d7c02380391eba129c3fa86e709ea0a5c7a596a30d361ac44ec89d11296277439a94c7059f16a47ab4047851a011a109c4a51ead06ce3398f56808f004c7a780b900263b547aa84f5001a12043f8816b1ea201240d986a70d9e4a047a58a55006e2574537965f1eb23cbc2b7804683671fc428e93c31eb23d5c46584a50ce61ba20b5d6e50505011e04f93f502d606cc9604013851e00344b58013008e12940468ee2808f12742408ee1008e026eaef8fcc808f01240238fcf0a0a59ea023c76d278e3f240a984ff00c6113c02386a70d9e3db401b806b12b6254c3ea8d252cfe1e742e98fcb11963cec3698f96808f1db49e38fc902a613fc03180490a3a113c23d847d1f8e136426e854f0cea011c7cb829f1eda00dc03589532b62176c692404789fe018c71588cb09ae18342e685d3143a3f2c79d895d036e5a747b6807b2d9e09ac16682cf008d004e4b5800d0136084c0468ee90dce1fd40b48ee50cee13c4b7189f713fa27d453089dd27be531c005858101ca13c428e844f0eda26b4bac87c52b96172c0094213811a084c07245c98b9614bca5a42138a3a084c772828d0f2a3b6a109d3c30d4e1b240468ee31dd619e43b687f109e614fc4fb93ad0f31026e4b5800d1dc2026c7e681691f925c8c3f784ff00c617243b681530dce1474035800127be54644f285cd0ba629847e58f3b0f8e14bc0db953e82d3120404ec4bf278d026e770800d013a3f240a9828b1eda5c8c01b84ff00c6389471480a90a3a113c3b6806b12b6254c3ea89bf13ba3494b3f85cb0b9e17442e98fcb1e7614bc04f925b036e05a40998f97072e232c164879d079601f435986ab0426013c41689470136122204ece271c563b844b5800d0ade4f0c28186a70d921b3c35e86cd1f8e3f3c7b69269120e14043b6851d02a25a744ad87d50f3a3f4c4608623013a19943428f3b023a3f2a604d4fd1f5103961488eea8137039404d496bae120a444b54a978d8e481a4b5c96b011a3baa4b5c481051625ac0468edd1c923b5a507c49f050525ae046932e91ef1b54282967c91930e3408a48c78bb2521cb6b400d851e0032461c49f1c91229e27895cb13ee))))) (q (q (q (ReplayFast.packedGroup 6 0x45269ac1ef2c9d32663538e311931269e06292b292ff25fc4d390150292407a4d3c141134d25fe0ab911084ab0a2c12a47278e4e25fa698c339106a029a419c15d02ae44c212ac387066e20bc12a883308551c9e69887110e561c9c69c4d319a621c6c38f8d349a6334c43998df090670e1c3858277081a0e1c19b88332c525b143858df30e0a1c0c294830b12e909561c39601017a0324b1496c5000a0954bd989bb1be53a9665b8713189d26ee12689ba84ab00bc27482551cf70c041444a5788aa115c38584bd2bbe2e5452b8b9684ab00bc0148e7b04aa0c146f74e7b84a2396e274802f051138c63948721165132665958be90e4a2f62002c387080e0014b0096c5066e58a406480c5105e20c4215958b0416327c64c870b1c620b1472d84e10052136c27384e9263251340f4830701e209540e095d11d49396e10580bd01925a1cbd982531be70c2c6f7cd33255237cc6f78df09c631c2cb008387066e20bc64f80c52c525b14a6b844103d24c6413a84e709ba5a1ca2482532bfd326620380052c020e1c19b882f085620c4105958b018a02f40648c99088207a4a07931909ce5a1c02c9092993f0e1c18b845700ba5a1a64cc407070e001419b882f1062562cb0096292d8a10ac10582c5018a02f406494d303d2503c98c97c709ce5a1cbd9825306161d847e68f0901063ba24ddc2532d0d03c6105805901e117b60439074800b0014a6943c7878e392c72c81551ca10f1e1e38e9502a23a0a1e3c15302ba39ea002c407040e07d40f481ef2f86032405e8333000a0f1c64c8c9f137630bc2f6842b052a396a2f6cf9d29ae07d40f493f503de17b4ac588b7052a41fc8408e310ce641ca718cca911960a5c84343c7880e5e241e39453085526ee00281e92f8602f40648387080e26ec21593472b16503c6fe49bb800a535c0fa81e92f864fd40f782070bda0a547728ed3117b052476d45ed86ce0ccc18b931909ce22f42f69687109608cc12994d4800b535c0fa81e92f864fd405e80c903de081c03491371c625824a2983c7000a05740a2902d2632139ca559686878f55341e3945b2b150016be194d703ea07a49fa8e31000a3f821e3d54d2c2d001627f94d703ea07a40f797c3226e38c4b048367072e106c18f8317078e589c4dd800500724b2c7d794851e82537c98c5609880e10acbc48e349c6344dca6b81f503d25f0c9fa833303de101c103862f1932327c617815d2c1238c42155609985e05140ae960929570ccc18b823329555826b4384e72c1152ae1b38253295622f4b04d3191e7d52aeac5931929aa52aa64fc407062e22049a892f91176248c215941904fe0a14be4968699335f0c0f781e9080e2214be0842a985f30bc64f8c990c7e32aa64fc63d0c6e327a617cc31185e18d461e51379f2e101c89b8e1b085544de0f4808f1efa44dc166c059059a01d29fad3f52e3622dcac5504b811e3e5a805d04b0112402a801d7cf2006023cb0457cfa086477c04190beaf9b5f2c8f587f123bd5f2e3ff87f3246d5f260128253025a138c2f587e529215f1e02c8074a0bb13f4280905caf8b1d0440e4a418f7a2902be1c38702255f0606480bd28a6167442085472632562ab43c0c92d0d5ece12397b2af7f26c496b54bd8942570ca5e94baae3313ccb8c57bd8b025dc2bddd75914964a02bbac51f0332199cbba446589f611920d0c4f703415ee69a887e2af6f40cc0439000acf708a4b3d56618b625982bdac3910eb60c0c13c57b3848600c2bd8c8510e42223abd7d4f9277e16542a38132af5b091417152e38a624b8a0d0c143034155660448efaaa0b137caac4221a2da01dc02b859a84372154970950514f5001e110800704355eae7b88fe304b23e1aad3d5a729064ba208ec51b02394c8622b84550979366e41893209ac335841d98d9aaf53193ca7c57a7908a20fc2f857a589ee1554884860ca7ff13e4974970313ae13549ff5703807e5c0abd1c831107e1b82bcfc845106615d26f7c7191a6934cebcf8def1a661c3c69b4def8e521c746f757a18e425d56baa888eaf3f1cbc38a87211a615e7645788faaf371c34bcb57998e8e4e1abcbc7bb2f155e56bc597938f6a4ab2bc8d6ff1f61124e9df8031092603e42cd578f8f7e1cbcbaa94b4af1b1efcbc5c8fb100e299c54e48278f7a201c5328a4314fa1bbc413888eaf071cac10b8f74aef30d7c1a88270aa070124a81847aad535aa43d94c0d809230323d1c1770f455dd62c19771a8ee28acb585769949a4a02bb0c4a12b4d5d6e1e095548bdf17bc2f6942aaeaf290c5325755abee201aba8c3b7084227348a5574f9152233caf9d5f3274d59ee1c2965091ab0914b3d48d391a6209446a574b8e4256a2b98c73b291d524e20b949288530fa4212c2292c510cfe214833f08495cae2df9576a7570dbc9d59582a70721549c192e0aa7f140ca9f512f82a6052c89756118a1258423e2c3bb0f8950361bc940c8f8f13bc3e34013838a004ab55c4ff2d55419e2559066ac3f113cb0f49d389ee274a940c4f3250151ae3ff946aa7bb13cc9ee550f811e543a924c08f24914a5e3ff9296ae531ffcb94557189e255c2b92c1e52e9d5bce0e29724a37719dc8dd56a5928e389a960d187258159661f996588573149415c54798d0e51e29e5c86127954b5e1ff92d6a48313bc92040a18bce) (q (ReplayFast.packedGroup 6 0x599a286d6830a1931f63df853d2f15143625e82c508160d8c216907f021a0014a6b83872072111c0fa81ef0a1a52c440f8733198616d46544733a96231f462c8ca70b7232047c882f105d232943998c4698fb16d42fe8c39198a40b431e91052d924a5240fd4b1191a315c64985bf1f2231f417882e919223114399c2290eb609ca286c44703de07d40e294d7070e14346358c2d191a315c64b863d2c5e3e4454f82f105d228c46488c450cfa1a0411482730eb614e4399450d888e07bc0fa90850a1a318482c807125265b2487e450da62a420c62c80711f2243f48a282f12f0e143440f8ca4a10b30ec61890838bfa4a4282ccca9187618f46635039870e0c5c1628363205f4f4c08a4df1a10e37c2816cc3900e2317a69cc2952c0134d6162840b000a0e1c69c84eb1a6a04ba4f3c9e7205a021404491a6a05b43c404890ac8baf3e5c7be80910bad34e61c38d351a71409e335866922e9409684d855f2201279e8be90cb010e47fa259c9e7096539ee4468a952bad39c66538ca10e52311a69cc42d000a0b14205967527b6580225ec3871a7212f26e9d1b12de619b48d7454d8a9a17fc3008dd88a9b374c3018de686670ccc05e80c9062e5a1c9cc84e709d258842a645d79efa3e5c04490a889b339c47724255826a5804a108255044600c427084e70cbd12f6162840b085a043400284bd026a175cb008e7b008601b426c84dd00f604bc810d021204a40b48519027011244e2816d0d501123e5a813d0a3028202248b250259efa44ac0a09154a0433a5481080891efa056c0a4910ea043428c84a8143213d3a567cb815b0292444a73dc1351c8e04ac097802b09d60a22738ce7101023df40ab912a9ce342640ab90d4897b0b1409a840b085a043400283872cea12f469d8e711ceb3cfc77281451f3539c698784d900f63e1c728cf0501123f2269dcd3b261e136403d8d4502923ccc6f7cf3b01123bca6a2cf7d2ab23e5a69dcd3b20423b6a69dc15d1a8934c67be815d0292409265ac5b52521322626c84dd0cbd32168168f9c897b04d4a6b942f00f610ae97f9092858b10b483f810d000a535c1c38441085607d40f481ef105e0cdc19c9675040e0a5414482c52a0a34ea216c10d000a535c1c38409088207d40f481ef081210ac41783392cea0cdc43f87cf1be641fc14b8295058a34ec3139505285e24bca8a82290ec257ac6f793c31912010417142c5af122214738420b893612f20b3c409049e10aa086c20b09be001408680271cf632140b3810d06160e1c08a843f296210b414583172d8a0cdc417842b00ba094c25e410d870e32d4be1882f070e043412a80c9000a0b120b3c10d04aa059c7284255870e02f469841678416137c0b3913704aa00141c38027233604542168e750856093c1444e75910a22049f38e71985e38d2728c3871ca220bc65a42c5858a0452728c0050416321423694d3058b10b4162842a84170a2ca6b8387190a5f0c19b882f2d8a512408a84b9085a327c105842a858b0b1410595e70511269e6358c750b6a31b225ec7610979061e52186ee82cf04340f780c5030e0a84b00410d9ca200141c389a7243213740b3812f03d20432728c005070e394406293052ce939461c38e51022117b672c92510bd939668569251207139461c38339106220d4417960104aa321424e800529ae0c5c0fa842d03d207bc21f970f284204bc48792a329be30bc94a908922925b9c9224e47826a175c4bf4d4582923b4a69dcd3b1a8a39c474a4d4582ba051473a4d3b86ce0d8c72c8e4702923942419c4db09ce189212ac135190a535c1c383070616534c0fa842d2a2a34ec12a85d70c4e4f0c26092d92a9620ca69dc42d190a0e1c1509315066e58a441784c1106712e46a2842a84ab0e1ca8a800504aa321424e82fd0616534c21681e9087e20cc183897f296234ec82c9027029239648429082a04f0e1c81790271c8d416664282551ca24164842c42b204f1d844dd86fb08aa12e269dd4d3000a321424e82fd03d210fc4198d3b02ba40860a38f349a77534c0028c85093a0bf40f4843f10663e6c0a28f3e92ff25fc69d911102b250ca69dc97f204d20ce09a94d72e1e04bcb3a84e309ba580403d92190466162c4199021210a056c7d24833a3ae20cc69d521985424c2cb00512d847a36a27f1c00d1ea539be7678ee1010e3b52718ce6f2f6d34ee90c905502b244b2642c30b29ae0e1c69d886f1c6258040628c851a72189a083c63f020d321669d887329ae38c4b0080c908fa0314434886f105e09540028317226e534c21681e92cea486c7f18c850d66457c919521ba5421da27f1cfe31e8605247cf515f8d665b6a642cc810e66321429e9278a26f07d4a69505f986601c462d4e319c6234ee1c38cb585160cda644d15f2436051482f4c8390fe220449d473398fa32242fe8c808e634da4b7d47178e2e32146218adb0e3226ec64147178e2e2bac62689bb0e3e32d238bc7310e2e2b444dd8c4a88cf34ec6e384670e361ccc69b5131a26244dc6258715189944de39795f4a263313c65e8719196d421e843871b0e66312a843cc430e3a320a2a6c54d210322fc425507f910210342154e31870e0ccc0894df58bfe468a12dc37f04b64da44484df38812220c128842a9a77371c2338df50e3e34ea6f8cc87189e1c7c65b4d3983ea) (ReplayFast.packedGroup 6 0x28c425e86830c5e14f4678892319ea18d467492a30a8220d42b080a9067104be0cb824d023600140868387022a0d7c22081e903de07d4a6b86270bfe04bcb3a8f3e825f00140868387022a0d7c22081e903de07d4a6b86270bfe58040978e47262a0abc8ae8041204104be2ff812b025e007c01284e309ba01dc03684d8849b065c1c3810d022a0d7c221844103de07a40fa823b000a535c1268dd71bba35d46738d2b02360dfca8a8dd90e5259a453c8a812746264cb178ddf1246376c29e82f704ba083cb00967522a509361c3810d022a0d7c22081ef03ea535c313819703d200141268d291baa338c6b5884f07fa046c1de88a9274e26d44dc8a7d152659a412995150a9909360cb8387021a04541af844103de07a400294d70c0209346728d7307fa046c1de88a9274e45644dc967515260ce44268252849b065c3008387021a04541af8443088207a400294d7109e09341fd87290e3a162c2d9c3bd1f35162ea6b838716ce35b46b7887313760ce21fdc84f0c0207a4b338a7914f64e8c514825319a20fec4918d770a9318f4202964287f71804427966714f628a412985491ae1094e1de966e849b332c68583fd02360ef445495f32cdd065e1c3810d022a0d7c221844103de07a40fa800529ae1c5c129824d032e31ac6168c8d19263114427966714f22a049d18a672c5e325c4918c9105ee14f440487912a2a323a0cbc387021a04541af844103de07d4a6b824d1182189c1298717088607a40e2823b06ce001484183fb124619fc2fe85b30b1617f443b85b5111a2a0c5428a310d0614f40cb837f1899065e317853d18e630dca6d8637032e326c9df812b22d519fe11d8ca7194a311c64082f706fe4dd22d9c8c1210607142fe84bd0b1732f462785498a7a0bdc8fd44bd8b6a2234247ca2f0cf90fee460908329ae24ec1fd8c2918f231b44d38c75080a207a1fdc8c12106071418988a907f630c46538cab188e0ff443b837f2cce29e44d893a31352421c47e43fb91520c4c460908329ae189c1c385fd07f630e46628c4f10f218f4b178a9915362a7c5148a43141228c4466966d0cfa19fc64e85b32a2a321c62984bd1912123c2cc8541106a151c26783370672197c354858b261614bc801448f8902123ca388cb6897b48240ca808922da43fa1fdc5fd1152230484194d70c4e0c5c43b85b5111a29e453d8a83150a28a451888cd0cfa1a0c3c4862f185e1d0c29c837f07f630f4a6d92a3032e20d442285491d4e45aa1fdcc2f0c5e4e8c45483131182535c1c383ff0c7a561c61587b52a2a5f149518c53186a150434b8950849b094c38b8387021a04541af844103de07a40fa8443000a535c12683fb18ee325465f9083124612f21fdc919125e324465e8c73186e329466088530c7a39ea126c2530e2e0e1c086811506be11040f781e903ea110c1b3800529ae09341fd965126f2246410280c9017a514c8448a412d0e059c62b8c5518b2317c4138c6294832b5c56e8af315c6209c57643fb8476535c5788c61192a330c6288ca9049e092c84196870b6a0bdcb00820f1b5109361c3835f088207bc0f481f50886535c15a97c707f6093461d8c951986314465480710b6a0ba4862424d849a07bc0f481f506be0d9c9bc89191376327c56b8add15e62b8c5769089104f214c73d43fb870e0d7c22082b50fda110c0f781f504760fec48c87e3104e0bc47c748278f7e1ef465d43fb998631446548cb906fe0ba429e882684a71c5c1c3810d022a0d7c221844103de07a40fa823b06ce0014a6b88692c524ebc49a892b0672083c10286272c56094c199816700b230948428c27148231dc6638c51197e32a445783fb05d231f2520c7e31482324461b8ca518963132520c2f1148232cc82f87bf219d309e6138c5507fa3172520c79110ae0bc45208c711976328c45483fb18f93096a8a876284a708141b3825306651c5e385962b195a0e1c086811506be11040f781e903ea110ca6b8c491be65f1c6129379125e1c5a612ce710c4e31bc6198c3f18a2309462285fd0b6a01c487c4cad8e160e1c086811506be110c22081ef06ce0014a6b88732d8a089c11b8339017a58aca298717124624bc1998253097e37c238bc70b2c561c5c898932113753286572803098b72b6c0184c338e5232c462d8c33191e312e2fe8071189531be6498cc318be40b462785fd18970ba48634c4998923a946574c4998de31243878c4a98df1c743948cac8a1b1384b07442d8f7e566a162ced52a1e49248ba4115821a045428682c5081610b400283872ca2424c03d84e527b5207e31e881e98a731bc6198cb3191e32bc650863d210639ea40fc88d1cf629e463b93a32c851d0e629863d18491cce114874304e504568179137022912f66638c9520b232a473d8cc2822b0b141c3811508623f7c1628387022a10c469a850d1a72535c31384bd081610b483f810d2136207c3998cc2a13734d42868d3929ae189c25e82c5081610b483f810d070e0454218881f0b6a1ccc65450998a0a5122844c62f032a30ba817c387058a0d8c18b8869205e227262ecc57184e31546318c6118b6316442e88a90c7a17f4b218e7b1532317c51488cd0f22317449a94b0a10f065c1d04e7b8b6a39ea842c7512c55420e4298859198534e60f7964c8a1b143497f8d38a0730dfca4c4c818e5e))) (q (ReplayFast.packedGroup 6 0x13cc18d83191076381418e895305920a24a1d96c90ed63884b0f8e32863b382c2798947062e0c74035814710922a24717483b8346515441d483d907a3852424ce05027e380a254ce15095220f2423c0371c2120f648392071c4d12a63858e15061e211c421835b06b20d3c254853105a65a949f095332942007438287e50fc6137c487944f04ee08b4a1444a99c2a12a44a3890700d230a475d44a99c2a0a4470a883d0e1628bc2548907093a297c7138e2f109221f47208e210eda1fec2808063089e5464aec804f0cd25514719487d8a2636ba424c5cb0ba6381441dc319063a20ea41ec70b145e21241518a5f1c4e1c2c41e830f0ff630b46e08e210dce3902424c70b107a0c3c41b835b069e09dc43e44a99c2a38b4254884922665a92424c84906ba16649e496a489531c2c22a8a411c4238cc254889f27a2013ca5d89e113f2389c70584f30ff657f244fc8470e160d6c3828837069e227c187804b04ee12fc6e34a4186ba016c29593e12229241e1478df890fb227c233482783da01da187c907061e0a4452f430f920e0c3c40d8e428f0b14bc34381af27f91d0e295805b18f61d0424d458784f637e2187ce270e861e1448382ff29420c24185883d1482251cb648e37185630b471086e710920d742ce8947038a0c3c18c8317104e365c6908da51a9235646b3829f10fa4b341d985871f3930b62538e20904f1e2441b88470db6209c71086e71b6d30ae483878505fe528425f4c2982d239f2613c6a7250128be1ae805b0a5628ba3c2ce27120e0a3c3c24c2580a259da520c7431c8128be8999114945b2654542966694131b9c5cb49079c4e385448380891bfd241e3a18e271c161e2470a80411c821c5c28b8e0b09e6251c71e8e051c3a019c98b89071c5e0a6402d85d31c323884465844f2ac528064e3833e937700d494649a78116394a4b8ce53011639f2466c60111a1209e353835b06b20d3c1ae8e390d5e1ab47088e1d00965cf240fc71b17b11d0e72188150e851e860bc93148f0b37fc0418df88e8738547138089142237fa38bce151c4e023c6fc46a9894a14fa123ca33003a12d463284df0f0211e423d85452855065e12381968cff45ec81391788c4f189c80b93372121189e3138ffd010e4072313d337011a425a2d9c7a10f09162e45f94188a9b04f40a38e4a89b310344874333849e39ba09bc971066640ac80f8137206d12f6020909288d3023c7774247848e39e40478e7e88575e44b7f95e487f7024482d433386664d8480b4333829e04f480a42dbaf7e29e2125c24b1f0d0b1ead48a2f0d05099e0f4807684ab4924a878f82849b09347c3424fa68a0b1a126c08f1f91092e7ac808b1dc9091e045808d1d15090e03b9092840b0e1c0668110832f392c72680911ca904be1b396f0800b0f6c0024115a03e44e4047912a821b02340478083214d0326282847e817b016403b4005870e0014086811506be11040fa81e903de04bc0cb811329ae189c1228243048e0e1c05480c9017a59d4102824b1a7600c426d930b1ce9092ebd9962115ba2b3c5788ae315da2b7c84185fd0b6a039c16d4205ac52099cb154197acf604be1c3810d022a0d7c22081ef03d207d41b3800529ae065c097965126f2081406480bd049a093c9f5930d0496136c234424facea34c47c3883321260164018424d86be11040f481ef2cea0d7c1b3824d049e568c27084db00ee4c2c849424daf8e34ec2158e50825f065c1c3810d022a0d7c22081ef03d207d400294d70c4e04bc4349629275e0ce4b3a824d04aa5f1c69d8e5084ab08141b3824f066509361c3810d022a0d7c220820503de07d4a6b862703d20d9c002833302ce092eb3a8d3b1f0d04be1c3810d022a0d7c22081ef03ea535c3138197088607a40e28005049a04bc1258d891b1e336c68985ff0b6a40e47c38a7915064cd4518966d0cfa1a0c317863d0979092e0cb8387021a04541af8443088207a40fa81c5000a180c1fd8d8716e633646888f8705ee0ba46c68d431246093c1258d912d0e1364b0083390b3e08c441a8d7d04aa4a8a1fdc859032e180c1c3810d022a0d7c221844103d207d40e2800507f6343466485b51f0e136468a89231a1e14f4178868319ee28c46f99515150634cc44644d9914a18f42028a2c87f7180c1c3810d022a0d7c221844103d207d40e2823b000a0fec26c8b6b1f0e0bdc1748d851a8254544918df3049e092c6c08d8b1b065a1c3949669080a580419c8a79046220d451f93a304aa51b4b2184810c7e16746bc44d9800a04341c3811506be110c22081c503ea07a430183fb0b6a40e453c8a83266a28c4b3686830cfa18bc31e9205070e043408a835f088611040f48005097b14f404484d9124612f46bd44d99afe12f60ca916d21f10fee66a85b520722a0c51886830cfa14f43178cd71246337431a8cd3032a48148b6808921f104be1268387021a04541af844103de07d4a6b8627032e04bc30185b2873f0464ac6431387fa0e7a097c313049a0e1c086811506be11040f481f5047604bc6f68d2f17a233b443b885306fe0ff4be189bb1bd21c74b338a79150228fc4d4899301ce37941fd8337041e09821fdc83510e616646f3848128d904be0cb824d0bfe0e1c086811506be110c22081e9038a04bc6798ccd2a2a16d4429903919de29ec54187291402) (q (ReplayFast.packedGroup 6 0x193c2008ce08c3b2154447441f883e27244d08329191e02a46d086192c811446477861d1f42567c3cb85110faa3e5c4fe84f30a7d10064cb84009353037c0758cd3135133661c58307088106261db83f30f120ac4b2c974f038a06223efc5b1019715e42a28dac817f0dd45d28e452932170c2d48da1182a36b43ef96bd110a03bc2a280cb017e01741b594870d7533461fa84209837357410b8dcb0e524d8c10b872906fe0ecc6b4827f1a9631644ca8a852cd110062008071057d2e8e6ae8dcb042e1ca41bf889dacd22a044c982648f970e0c1ed84408f2710241f18cd08c670d041a3842726e259a220dc66503c2372429e82f90836064c3e58ba313221e4c69383772562272c533863303fe3d523c9c7cb0e16064c6df8dc90a7a0be444e92b11396299c40487910f26373244ecdc91b7e1f2c385853d05f21d1c6e28cd71a960e4c0f08ba31486064c332841b06820dbc1bc946d1aba3054240886919b2197460996bd113a151c6d089410cbe0faca178c8b03fa37d25d1c9c9067e4ac41d8836d06de0ddc6ae8d27174321a4114833692c30dbcb158d5c8f97199420d8859032636fc33281e11b9214f420d81ff235a469c4a0872510c6306c69346339b7e19946e4853d05f2106c38588090f2237343c98d270ec6339c37281fd0c66565432e47938e1619940f08dc90a7a0be420d8747085237146ae8cd71a9609fc17d8d6922ea0ecc66d81fc8c770dec21393712f6118ce3328dc90a7a33840e683f708362e845d18d2706ee109c4e489cb1322299c40488070f221e2c3c98dcd19ce07f48d291750c7618cc1868961056a29843e54ce786ee0fac1f68d5d1f2e085c1d98ce598b2338e6b48cdd84fe352a66cc6651b9214f467081cd08361d8c3af8393048a336442381fd19ba36b431b82fb23f9337643f8665083603bc951836b106a103c44e8d6912820fac6ae83b319b70fb466a4cd9a34a18dcaca8dac99af1ef4b359757100d33566e48db50a7a3e5a669c40119c1334617e8440833b046c0ce4ccd8b864dbc4494ccb86e6596a056c0b1015a2ac2664cad115aa085c572448f891e2242544c6011511224e2e18892998f04240024cc58fc209443f3414f829e055480d4cc3aa46460a660c5052a051a8e351870508b600c265fc3811b9d32f63e192149977174c0a494dd0c11305e9f9828d25f2305a526ca4d1e7532e61228126996f4f0c98d93e3254d32ce2f1959f0c552936526808d1e5d29365268f3f02ba32dc79a4a4d827e3c4409a8a4d1e8632cc7a28f49011e3ccc13d8f372a7e3d049e3849d27861a9c2b787fb09ea1a2cb8d88c10f2e1f544fe95fd1e7932ce0478f331e921a2c21f881911ca3672526ccb3052213d47038e05027e3c447a28083011e3bcc79994a904f63d1c79e8f370fe24f0c9e3953f0d4e12747a09281149a57f209fc13f01524e4c79d8cb7851a32ce0478f32995f1a2cb1a4a97ac22205c54b4cad90ce584a655c911127d2a5e54b954299531284a4f4ca78d5e1e5a651d2690c49327e2b392692e09125644288830929327613d8fa089d7140c2f085e3285611dc2b684e309d649a437a86a5004e126264bc6fd2ecd325602593e30d9e1afc3e88c93a4d2159c832959299230d541a881c0991f02c41944bf58b462fd2646c0eb08324af2644c35106aa079c09281be990f0124281856f235131f625886732dc531e6274802f18ef101c63ac409051131ce1ba938298e321b42ba4c6f84fe22fa636c8d711be5062635c9f12845318ebbc940098c321bc19c4969812a174c2af949713a2275c965896925d64fea62fd59f27f1195632a931085d708f417596fa94e312d42b38722936f09043e18a70930321446a843fd818a58020cec3fd274e06744c089b698bb102c0e04c59847a0b9c12e4c57aef6068c012807498ab173429084d698a7177cb254c5185fe01e22f7c04928ba13742f7847a989f146428b851321b25284910431391520c4a625c38b189309141384c4784aa3b62622c4491b6530fe97881be987b19cc61dc4f124ba14fa61cc531185d30de116875e986b144c2c1866d0c8530ceaa78a50986303a40884c2f8c36184c31090e68c1f15b43074c2d8072051c2e995b49857130463d4c29a732212a3e0c3c501621f0254fc37510aa26d44d989a114fa271cb2a966704b21082544c3810b86213cb1c4a4186f6071e0e39580946b1044075865303d6524495d81c0940b16c40e99576820f214c2d18107140a2242517c1d3015a16f4abb834926d9253e7188f9690bb2174194894f152626945019589270657e441586ad0ac9049e20a81269417216c1e083269347077429c8a3492db077c1fc810311fa4e8c4b64561904a20ac2b0490f81c60412483c63f080a041cb218a0b153d23de20d893d1f49227e434962c90fb21442e2889281f303e48664859a43e1b8c4318940909328dc4d143d987b254a23e0c859065226944a78a031526158441588d08f73232c9ee47b78a9e56c2263c58309aa131c26684a50cda1edc51286410f721f04afe9539090d1ede2528583098e13344f189fb0f6d211e2c3831b1c3920f630c85748b0f161c706483b8eda14944f945879c4e38541478e150b0e251a254d4832ec10c6e254835b06b20d3c1ae831b1c710c76372928e8637385448388f7108e20f471389471c16) (ReplayFast.packedGroup 6 0x30540ef8dcb0b860304542935d06f603341d88335066e594443a8dcd127e36842fe8cb52e3646d2066c423067e0fd41728c491a9503066cc8db506f62e94a4c8da1019a30542e18891112a21443858dbf01d2349cb188385045e030406897b304ed03a61bd889110a236fc4278dcd112a1c2cb32871d1b92371434e82330f4903366cc837b1b6a52646d08ba5070e083406681d11a4e59a40748dbe83a336641bd94991b420334b188dbf10a222442d480cb81de36b205fcdcb1b3236d41bd8237017e52646d040bf9b9636d46cc82371c8a16a46d6888503a23054065885506f6151499396bd0a4e02fc1b68d2701de02a406383291916267c0ec8a0081df0e4407781f702210db66e592e10e16215418f837b174a306ca5a871d1b7e37246e288710d3a0c3c983884b1a9617a466889c913420c9c10785b32ce213b205fcdcb1b3236d40e88c15046e39142d48dad25c2032c42a837b06da267c4e381e1017d0db6193832904b202a495a8d26817f3664065837b084636641f98d6906320fc40e88c1506da0bcc05f83911a4d08de6cc8db51b960dec0658a8526ba078421183f507e6338a0e8c0cb06f6170cb2481df15062a144a6935d25860412065c37b07620efc1e083b3191637346b4827f2b92352c67081d101962a149ae8cd2844f188497b40cbac9252647228c151b4216a4063862110da032a074c227046e03a2214c5bd1b4221d430d87de820702a406781030b7a3682074c0e90225107e75c8dac8837145cb8c4411824a10441ec41f786da36640fb8dc9083e372c2e38db50a7a106c6e689410e063e4444d8cd5054e36fc3c89288883707dc6e48d9906da107c6e585c71b6a14f41c9887f108e07142148d5d06de28144e58a67083633541f6820103fa32e46a588590e161d1c40387bd1b89106e2148d5d077e322c4d48ce1264a106a2e3c1c50b8e3734381833f1392268437e962b1aba313c324c85b06de5614324470387260ec41e08ba11ab91bf63a98dbf0f22215c3a38dc51486270cb3592a51a96083c37e833f07620f04b148d5c8dfb271c514827f1ad20edc8a545c788524ea44948d5d182a3e449a4889b06e60bec3a38dbf140a352c6e289c9148659aa20fc1f71b920db46cc81c506f6107c2e38ce7140a35744e4885514fa5ec44478dbf0e161c54116886b0f5e50fc6e245c79b3237241bd8887038a373449e884f1f220bec6a583f519a618ec4e48dbf134229f4116888f0e161c546e2869d04921c0c9aa85292a561b6c43888731b4235741e08ce8883f36646e4837b110e36d44a1853d1f220bec6a583f519a618ec4e48dbf14fa08b4a4c8da110e2107c6e6884f111e224438587150b5237146d6869d04921c0c9aa84912a561b6a20fc871045a339c3d78d5d2512391497096490fde16a43858715182a4a2c6d686db1b8a1bf4b5e41f786da36640e2830903ee36d420f8dcb06f63e4449f8ce71aba28144e489a114fa342c72294990b5236846d6886d0a8a0c2413a820f045a54ec054857b0b8e15e24b0c5a91c89107e184836d1b3207149c087591b9a25845d18d5d07820cfc4e489a119de282a0fbcd9903ee0dbc1bd8d5d14da372a0fbc30906da36640e2841f1aba0e141148ce71b9a29b46e581f71b42336c60a81f103d6322c67083c314823df44e283d113620c4c6b44cdb8dfe2a149ae8a0599a6336c67141f79b3221d41068337182a0ec41e883e71ad2322c0fb83f31d7228146d64a6d926629b220fc41f10b621546e693811b95107e184836d1b32071420f8dcd07820cfc4e489a114fa282c6858cef841e09d2674c6ff0c93323c60a81f11915107e49687ab0c920ec41f683d7191635a41f9841e8c9323cc7be861f077e322a1b6cd9905e60bb417c8d271a9637241b6864899cf0fa4b3d436d86da33ba324cce9139229f44d08d9905da352c1798d2705f237241728ba519e630546858ce706aa0e141c98d5d1b96592437f8e451b6a36842d88dad2912192c3248689104620843d6941699cf342c12282730452357467b8ce69a171c2c3ac874f1b9636fc428888e99e70bb46a582f31a4e091417c8dc905ca0e4413f8d6919e633de1d98ced1b964e043ac8dcd04e6083c5054cf587620f9c1f48c8b06263732679cd5d19e308a41384ceda5c25954385820f04e533a66cc82ed1a960bcc69382f91b920714676839119d233be1b7837b1aba372c1148759281533b66cc82ed1a960bcc69381c5182a0de4674ccdb19cf09fc6b44cdb87e6108c1d883b3076e3574b3d8dcc99a70bb41fa842693530ec44d44c4fa63e36825d1c7592c5526a60f28d9907660f046b495c91b9921de84a861d8102406a288c2292b59100660a81c91e9d0b060f79414812f0c7c1bf888705ca52d45d1861d0e3a37142008dbf0d3a220c6e4830b1b32187438587a7061e221c5d28e45058221ac9ac85111b6a52642e185a91b4230546d684730a8a5af424880968a2336fc43588c11b921e9c5d28665125a14449de83b31ad10b066e482ff1a960c2c6cc83f51b7e1e9c1728dcd07823e947d08cd1127e20544e286651f2e265c62784f30a7e5da41604401910e0c7c1728ba31b7e0dfca5a8dc90616366417f8d4b0c3a1c746e2869d0e161e9c188887707620a7c36d883510e23684a4c86ff1c8a33446da8c150b4627146d689a90b2e)))) (q (q (ReplayFast.packedGroup 6 0x1a2420041d383a654546df41d98e16213c1c381d31b7e21cc11987a703b25b1436d820d15160f444228da1136235a41188cf519c1074eb34870f1a4e371418482490e65071e4278c8b06f629ec5428a2926ba071c67081d3182a07ac07582051b42180c1298d6904fe09da0e9c37b150a4d740e38ce1150625340e98a2f08460cfc6d083f31d7235a46d683d12cc202a428882f31a4d07661198387041a5b146d083d10c06094c6b4419d9b9636640738dcd109e322c06080bf06f607644479383150a02a4055935d182a071c0ce8ce083b3372c05f80c11916039c6e681d91b920c3c6cc884f06f61c2c0fb8ce1044636fc0ef899f138e08dc6938309272d09de6a582ed19a108de1bd871d1b8a4c1c6a582e719a1077e64783270652368410780a90156077c60a4223863e372c6cc884f017e0dec60d870f1a4e37144418249046e391453d899f04460ca211bc84f06f6088c194899f138e08dc60a8a2f0b62107c6d0423781d60e441b58cb907e2352c1768420844702a40558c1503d60e44af841f78e16372c05f80c11916039c6e681d91b920c7c6cc884f06f629044e489a1191e0c9c1948da1041e02a40558c1503be36fc60d870f1a4e371418483912c35077e3858ba510e21e9c08b86db08ea1a7c34e96d71b8a1c7469383090722208c3458c3083b33664427837b03b233841fb8a412bc2272469389a114fa0c9c19492e1041e02ac3858715182a37141c8956c83b3213c1bd81d91b42180c64780b10f8257e442e89a5270608c43c48dbf14061c2c2a08835108a1b6422e856483b3213c1bd8eb91b5a0764a7697b125c239146938dbf0e1616c41168c1503d64c720ecc37b14f6267c19480a9015630540cec1eb021d039e64580c1017e372c6cc837b01ce37240e581d91b4206740ef8d5d27064b840558a85182a4d740f581c719c1077e0e2837b19ce0fa4a6b8d271f4a305417a8689067e27247cc8a7d0b625ec46d68dbf29120d54a8a41d983960dec429888f14f62a144cf935d191e35746738d2705ea075419f41cb8e42072c4358dbe833b36646e58dc9018202fc1bd861910da06746ae81cb270602a4055810f1829072e385872f0e421c546938dbf1b8a08b43d7943e833b37246e58ba519ce0fa4a6b8d27182a1cbc0e99189230a1d9c3b485b1046654543d781052f4636b41aa8841116622d42398599092213b208dd35d067d039e64580c1017e2e9449687ab01a2046c6d0861910da1be49de88a31ad2039cacf86951b324bf42398dbf183607dc69340e78d2a0714346862f0ca2192c6708dad01ce067208dcdcb1b3202fc0608c8b03b224b43d580d11aba21541bd8c8f134a280c4cf8a7b07ae35a44ce89b107e60e6c0e5839d07ae35a408d8ce1105602c442a82990526077c2f9814711da20d44358dbf044608c62de85a3182a36b432792a284472154ac790410ac5077e5fa85611b5a16f43278c1503d61a4a0ecc0bf018224b47d241cb914622dc1ce8d6881a324b41f48fa4818302fc6cc8dcb076203046e680d119160ed41df8d691aba22dc43781cb0c32368442981d91b9224b49b241d9876a35a413f8d4b077e35746738d2705ce0fd41bd8c8115022a144c9935d03b2109c0e98c14839703046e683b51ad209fc6a583bf1aba339c69382e707ea22dc1d8837b037a04146e48dbf2f6218ec54081d31326076460a40d19b96366405f80c11b9a0ec430f80d107d635741d98d6904fe22dcae48d4b19c20fd40828dbf037a372417781cd0c7506f64969372820b1ebc92f40d19b9636641d880bf0182373460a80d11ad20fcc1d98d5d10de339c693810519c203840e581bd0152033c9b68da0837b0cf410782331b7e0bcc3948633269d04160608dcd182a03446b483b31aba339c693886f0c3e0ec40f38105067a064415081db05e63d32082c0a9019e36842de86ff15062534081c1db020103461d880c11b9a187c18c827f116e57246a58ce10206357467380d11a4d040e0608dcd0762040c37f8e451b4216c497b886d1b5a1ec43ef88850a8a540c2ba410383960fd41bd8a83150a25349ae957d084e3684177947d125a3722060c3b106f60f0c1e083b7191635746b480c1182a034469383850a2208a406783371b4220c437f87a9150633844a6810281a30ec41bd80d11b7e21cc1199515067a0d541a880cf1b421bfc53c8a85132e4d74082410381c2072c08140d186f659a453c8a85132e4d74068835506a2041666e83f505ce08f421381c50396338409281bd00de0afa068d669150a4d7454089930e520ec41bd827f1a960fd41738c59084e083c0e5833719c220c43d440c1974a07c41c380c507fa08c41118c30817f372c6cc837b017e35740608a81132603441c38105076254546df81d91b9a0f0c1db8c8b1ad20314b9a83fd1a4e083c3948c5919b907661c383b12a2a36fc1bd83eb19ce59446458d27041e0ed43948ce4820b02fc6ae80d1070e372c0608a8526ba2a044c98d991b6a0dec08283eb19ce0fa46458d272a2a59440ec8dbf041e108c39481d1868e0982082cdcb017e35740608a7b145236d46e6893f109e3e941e883e71ad2322c300966e81d30fcc99d40d181a2349c6da8d99182a077c6e585c3017e35740608a8526ba2a0c4a6837b05e6109c1a4810481a302fc6ae8229017e35741c28db51b32) (q (ReplayFast.packedGroup 6 0x10247644ba18f620cca54fc07906650c2e185844695234184870808324692a2e5968b9f17b65e0c5af469399321a4a413c02909c2209a536c4551ed11f4e76e808f1f510d0622d84570fa64ab2132c4551efd097e132834104bd294e25291e09483168c5db46cb805e008c3658238945f0ecc7c94a0b907a2eba43ec38110f920f6436883c940b415482591da94072cd417c8b42940301e4849480b89d2136c270880b0fca1cfc3d949c3880e396a4dcce0b1d2d26a62158b78934b02448c8499d880e0a224cbc45b08ae2f949c38b2e92d3116c22b8b83270e2c6247bd32117391f3e5f0872117a91bf637e87cf17d123b644088b1283123365c3870f170122ce5a7889b86de282a40fcbdb0e222e7a3efc7df103e2e523efc7110fbd1c7e38e871f1739224e22a845723d61b9c8ee485d90ca1b7a42cc4b7172d212638f84b7172920ae25b8b1a8fbf1c3c5ce46498c922fa45ef87cf8e3a2ca23e2cb9d0e5e2c6a3e0c4b717351ec601484e105fa01e23d2c4e7005a078c93047479f4e3eac2528fa88e671ccc2df85a7177d1cce5ce85a9171d1c0e27384e12c42198a37fcae7090a2b7a324c70b08b6115437f8b250e4a1cbc5ea864917c11bfe22d84550e2a1c643868b2b0c922c8a37ec7150e322caa324c8650625180e1248708857f180c15f86491fa51be643782388db700a42708c508c93347c7774603851e180c14e82bf235a19247c88041010a43da359c87506791a7e5a683bb16c51a5630d80c70aed1a4e5eb8b230e5e2f62324c60308aa48e2301c6030c9119ae26d802307c201b2301c29d05ca0afc22a8091232a01042d9c0891de9005600a8218857f11547db8fd30c06136c15f930d0b65193e1bf81bc857f0afc7c88fd30c06193c328d1d71ddd193e15f8f910052138496a4649851e3e4215fc1c509b6115401184570c9e194483d923924a64fac986806d24fa450415f817922d23e9432485628ca311547db84db0ca211a49868f2c8ca3193c77780a90c06136c2d9c02327d601b40b081790b663e92327c08f1fa5192e317859c8c93128493a460388aa115c301922b094a48f2301c49f0956495a2e3c853111916ce7968f491fd2158e0a085628acb2ea42b08bb08ac713dc01e89688ac3116422b85c30b522ae46098ba68a835bcc935866b24d91246b0a95fc88eb055cb4e44738bbe11542b68567198510a62e981432d31107e1658c16823b19bc08e44018c46033c31441cbab72528a0a8cfe71e0a4f847c3414f89ee4ce20a6c1cb029e05440aa814d203d0fa65298fc8873719cc6cf436d8d66457c7d443439c163ad218fc3792696109a189c6df05461b62015c13100560a22182c2c918ad0c0627e8dd10afe153c35394dd0c150bd63be87b285df12d463242e79dae0a0c7bb42bfa35a058483d42778f56249c4794237934229f444786af064d08c628e93d884470e4465c420588060bc4bc641f7909e229446641f18816079422041df86ea5ec20ecc0af1995074e1ef892f07060c143e741cba232053c80b815b206d071e45b88f4829f071c897814f20ad071e88c9032837b5d0c132419da17227a20c4c73d2b81060e42995fa827b0df44288729112503a629e8f5481cf0c0462540d1839e01c485540cd864e212495240cb8f222022062c2f5084103060f8810e817f16940718342812f02fc6e58d9906f6030407380c51aba032c04b8dcd07da03446e492e1150a4d7417c8a4719a2338a04bc0cb018a357407380c11b96366446080cd1ad20f5447b809704fe071a066d2e114f226c407440cb9b9603146ae80e7018202fc6cc80cd07aa0fb46b48dcd07e6032c54f933a819736641f68dcd07aa35a41f980cb133a26c499d40ef9ba25b5ca3240cb87aa35a41f68dcd1a4e032c6cc88a907e61c2c42a837b064e0ca410780a9031203bc6d096d728ca06f46df40ef90aa36641bd83290152349c324938f182a0e446cc80ef2be236b467085a3039a55e2065cd9910aa0dec2f981830c361f146d08a91134229f49c78e45182a168c06540cd9b9603146ae80e7018202fc6cc80cd012e04f46938d99012e06740e3c2ed1a9506766cc80d11b9a025c385885506f606746df827f1ad20fcc45481bda67626d44dc89a115260c9c35788ce833b0b949cb413d9b96306c38e82e71b7e37149838d4a812f0dec7be819d06120bfc4e48d271a9629f411e809681a3187c0de40cd81a2372a062c0e7018236646e583e7018a0334068cdc9039623da066c70b07ce0dec7d280cd1efa067418488151392349c53e87290e3a074c6df8dc506a6523a066c70b05da0bcc6a58d27070a08a4a0540c581ce0f9c06080bf1b9636641bd813d01a23734427888f150a4d740e38d27070a144411480c5182a076c06641c786f60f9c179819d9efa334417f8d4a827b039c1f380c1017e372c6cc837b1b9223dc67383eb1a4e305417a813d139229f444a86ff0852033c6d0413da81a108467083f32b9235a2073c0c1017e372c6cc837b1916039c6e6884f033a35740e38dc911ee0f446b483f303b2223c53c8a7b150a26c4514935d2c8a094c09e842283b31c2c39787210e2a349c6df8dc5070a08bc43982490d3a09cc15386da838f213c645837b038e223c44881d9182a28bc2d88da11b5a3ae46708a41138a26c41898d6907a23e940e983552912) (ReplayFast.packedGroup 6 0x305e5858b110a7a081417e8af69493073c77a8071182e14f48d2863d0c6e2f0a074c0e91a69198e06582ff057e192440d8663127622041728847151e588421f8c090e1633cc5248bcf0a7a35245a280d123362c32524c2e505fe192438582bf10363024b108663127633cc0658881108e10fc69c823b047a29240758d4915ee2cf459d81cf0a7a16a48d04d4985fa032a679c45b08ae2f345de8be90b52213c9b5823d047e33cc5a146638cc6032a69cc37f1a71198e15f89252c4210fc27384db004600a4270919b021e01dc3318333256e1a3a6a1c20f0f121b826a0c3c1076e2d2a69dc1db158d032e0658649057e206c22b845b061a24f49578cd50ecd34e6131936929d931be1bb83f3076e031221dc45508ae10ea065c2e5057e192440d830d0196247443f884708b6116444b884b09d2139c6374d3588aa115c64ccb9b0e8f53f43a340cb857e192444b881b061a302438582e508b6116422b8941255e4cf40658bdf170a2f345b8823f03c20fccad049cb89722e6a065c45b05fe0afc324889708b2206c4a0933d18120b94065853b0a7a2e4c5bf8b6b0ea20ddc1f997511789032e22d82ff057e192444b84591036250499e8457061a4abc43f82e508aa211c42580cb1932116c17f82bf0c92225c22c933d16c6115c40d830d255e226422a83b10776272c5a640cb90fe0b9422a884708b6116415f88971096226440d870b08ae34d45b581e101960ec41e08b4b139754549da40cb85ca11547cb833f054e0a7c4e597a314ce032c5b64d3590fe0b9422a884708b6116415f88971096206c22b83b719333e5c153829f2f464ed2604c2bf0c92206c594845508ae12e421d8b1a931b115422b8c4909722c8c58d8791184521663c8928690572c541e08b188c93192438cc45508ae10ac4154649857e0b9427484db08b6115422b8719041e21643c488190c921ecc36f8745109a10ac25d8b9b173a0dfcb338a811326299c40287b50e022e5c42ec23f04c5216638c820f05fe21643248455041e045c22b842b09762e545cd87911fe5216622a8719041e045c15f84570db610ac25d8b9507a20a3c424c45508ae12ec08b842b172a2124a2f8fb09093115422b8fb324c61cc67bd8eea8e330a2c15f845b08aa115c7ba83d10c92205440c8701022e21245ea4649857e0f4439887190e8a192238ccbd70e322f523a2c45b08aa2172398c2bf09d2116c22a84e108ae1c1438082510fce0c3448f86930e570a4408b43d189d2116c27084570e261cac39283d119322f7c382870104a21f9c48f830c87a3116c22a8457102a1c0442c42ff88b6115c596873117b60a2c1e882ff1eea1c4c3928be317d61c0440a82be85ff0f443988bdb05fe2fbc59682172c562d7a1e8c28b0e622f6c17f8bef10fe2cb427484e708b6115422c84570e8a085c5af831710d258a4a58884b086a0f4440d830d117e4abc9da47458e160a2c3988bdb05fe2fbc59682e51a6a1d145f1823f131a2d7cb1494b107ce10d41e88af117122dd40ea83f3269d26361728775131a264451f89c9181134d6145845508ae2e7c99f8f6a98130b9422d84590eae1d145f58be32cd629dc5a387bb05fa0afc5f98b89112e4cf45238b748eeb1c2c12f474b88aa00a42708457056a1ef403c92470eea3dec845473185fe2fbc22d845510ca0c4c17f8bef08aa115c3a8874b173e2fac21dc53b18110bfe59682e506fe34d415f82ff168e08f43988beb061a1cbc21a843b2a2a2d7c9ba94b48e630b9422d845508ae205440c881b2b821b6408b8be3109a083c38e87312ccd0bfe17f82bf1a6a2cb41bf888705ca116c22b8beb0e5e0bf449e92af17c608fc9ba8b2d17d61cbc1bf888708b6115422b888f109a0c4c25c87669a6b2cb469c8b47047a34d45ed4d39965a221c22d8457057e34e411f8be306824abc17e893c9a732f6c5968d358e5259a4540899306fe0b94131413b807604ea2c5c40d0b1515862da8560991b0e446464caf82fa32ba63ec4f118f90bae39782ea98a71a146294d3388ba457a078c2d501e1279618789e488cb00e423241838702060a698c6cf1ccd34be27c905c8cab0914bda45478a8e1952627c5871d0d0c0e1818c4e918f019c4634d2b8a525a2a085c10b1b7934a601a95b69a4f17349f6419f811a067a3c7c4fd0f1d348627e93d69a3f13e4a9244df89be542268acd9527dd344e27f92ee939f1a144e7467989fa19e20b4c1c502d11dd693287749a2313e4b834d0d89565dfa685c4fd24fd26b622789ac99ef07b45874cf588b6115cbcc4a8f805213841c68a8e99e74abc5ef4cef879e0a22674c23d047e2d0265ac45508b2033c30d8cb499cb115422c88670af9209e413909299c717cc2be458b89d2139c1b184070b15338622a845914e9337622b96fe99b702bc7904cd588aa115c25c4ccb8052138403e8b3718622bfa65cc45b08ae2e5c9c48b1a996b21d42be4c8f96aa02c45d440ad815a2d440558ab899172ebc0588b5a98cb21b422a84590ae931662d18ab52c422df262bc86d0af53146273802d2b5d104e2098288989f105c3eb97ac989721cc37041c181d6194c0e04c4988b6115443286e0986307340388ef49837034c2bd4c1785fa2d0a60ac86d08aa11642bd47b18f620a3c19946f9805e008c43586f8982711547d44bf588aa3eca5d1c4e909c2))) (q (ReplayFast.packedGroup 6 0x115437f8cb9173e2e745ca887b0cc60dec34b888f14f22a149ae874b03c207340ea81db17262bfc56d8ab712421a5443e85f7012e2e340438b8f114a150c730895090fb477c35a92008e970dec5368cd307e25eb459b46ff8196115422b86ff23ba47b425591ee8dff0cec15b826b057e204440b87590e16116c22b938901961154376874b17c62f84331837b111e2a149ae86ff18ba2d0237fcbe106f62f8c0388cd119a62c241d883c30782076c2fb86ff16b20ff4561474b88aa032c3768485057e1d3c3ac870b0e960fd443e80710bee2c345298a6d86f6109c4e48a7d111e213c4288bda94a707340ed9621155521f61fa8bbf17822ee4427837b111e29e45428a3f26ba26dc2138bc303c224845db474b857e20443ac870b019621f45df8bc11676213c1bd824505c6103c44783f10e962da243ec26b057e20443ac870b019617dcbbc97ad168a2d1c57b884f06f60fdc0e6888f26e2109a15bc26b057e204440b874f0eb6116c22b938901962e045c18b79056e163c529887d18ba2cd2529c45508ae477435a91f690fb11542428b7d0bee2bf403886eda17e127c86145f788b2115c802458f88aa115c02091dd14a6477a15bc75b16f2116c22b938917060afc40b80cb08b200a427082b7008201dc1a58485200a2df21a5c45508ae3e9a15bc74f1702116c22b938917061a5c3ad8b790eb22e1c15f88110e16032c2fb8b7d0b5a1214ad48a79147e4cd437686f1056e08ec1a58b350b1e0c0c1718415171618fc57e45f78eb62de422d845727122e0c3ac8b87154a1d3c5c08b8904d60afc40888170e16032c22a97792c422ad443e8a79147e5eb459a8241136e51b45c5848312422dfc2e2853903ba0b1c2fb8fa91f9e347c7e846b98bfa394219dc26b057e205c3ad80cb17ea0cec5bc86b914da3db404490b297eb11540208f6886772fd413582bf1022205c3ac875b01960cec5ce86b905da23de62e8b448d73115422b91c32382127c8df433b8eb2198c385837b111e2a149ae8a81146e5d343a7875b08b6115c9c484db11ee31745988b41167e2cdc1c286970d72117c59c887506760cdc0bf909298bb0914bbc82e29827108c96b81cd15f52fd613582bf1022205c3a787590eb61c2c22d845727120c3c06584e909ce11645f18b9f17de2f6c34b837b10a2223c53c8a81150a26c451b935d0d72010422f8bb311ee2d1c122830305c609fc5f988bf06c62dd442592d710ea0ecc5af48f785da334c8e18087215d09ae15f8817045209ac47b4a2f9a8a0aac84948f781961c4614a909284d7032c22a802909c2010403c827f052609ac5c48b4d16c60eec7c9426b88aa09ac5af8a2f16e909ae22a826b07823e4a135c45516960edc7c9426997b62e045ec974d16ad032e1348309019509a6065845b08ae09a4385938704d61c445fa870b19ba1cc438a88f697eb1c44135845708b6032c134870b270e2a44b7f870b0e621c349908b948e634c845cb471188ae116c06582690e164e1c5ef873117d22a445eb871106252a4611687448e63115c22d80cb04d21c2c9c38bdf0e360c4e9908b9a853f14f45e3426b88ae116c06582690e164e1c22a932108560bec5cb8b9b09c213a422a87e504d62cda134c0cb05f61384014807904d2304c22a8efd01060a3c76e426b8f7a3ed2134c31304d20a7c065826b09c200a417d8079051e1cc23a5ca85076e4d74210473188aa115c199827b1dae1ad425c94fd172909a606584e909b60c4c3d98bf5060e1d2c14780cb053e09bc13484e909b60c4c3d982e508ae161c66a875f10fe53f4398802909c24bc4a468f5f1dd602347e7474b851e032c14f826909d2136c18987b305ca116c22a802908ae33d4384874927c20afc54883330e9624f40e292af29fa2e6c5ce8b37172a0fd431d4c178a765d523a5cb8516f214ec7e7472b8eba10945a7843b16b50a7e27484db06261ecc7f980cb06261cac5f58bd708aa3ec41838b8528be08a414f8b5b07823e7a395c4e109d2115c22d80cb270e0bec3f2831309b61ecc3958bd5167e0a3c3a5472b88ae116c065938708aa1e445f18b470f7a491c3a582a128bd0c4e065845508ae1cac9928be906261d5464c431397d60b9422d8455060e0bec1898b85168621cc5ad83f506f65d6a2f6c5ed1cb243c4046900e8e57032c22a8c17045a1caa60bc0cb264a305c39f875508762e7c5ce8b97109e0b9418382fb16f22cdc1bd87bd111e57dc4024c1781960b9422d84550f124c9460b826b0eaa1b84439843b173e2e745a7837525c22a1418382fb26ba2de4604cc09166d305e3c48455045a045a604c3c119a12a3e3da880494931ed4ac3499186fa0d2c11e8b3d168a0774666466388b611544268857109e1b845ec4649973a2d945a783bb18e50bfe57d83bb15f10bf65c78b8d120e2bfa12fc4e909c20bf43f340cb85fe0afc065843f1812192440d82e504be03a449b89250e16115422b84b91a6a10ec5ce8ba529da34e44528a7904760d1c9d196631a2903a622a8457097234d421d8b93156e0774074425f85fe0afc065843f1812192440d870b05ca139c22d845909c25884331887f126e247c44b8659108e2a3c42588a318ba29245e98bb7160a101431f96431536264415f8937086a0b9412f820f2c522d541b88263047a0bf459e4a499492305a62ec0eb18b9) (q (ReplayFast.packedGroup 6 0x207c38d932517dd1d3e1aa836504f11d2e5bf8b3d18622c122b0c5650ac216f42db8bce8ac32afc2b08ac885b71d2c55d82db15711d2e3a582db0b562ea23a5cbb70b6e2e9a2ccc935124603dc207c599081e2edc2e18bbe8b332afc56485a9157503de273845909c2115c2ca859901ee197a37fc37518163912331c45908ae03dc2ce464997e218d45e745c190b6213c5ae440f8b6216ac5e743038e1e5d3216dc5a50b3e2afa068c09708ae115425b809701a20c0c065840f05b6115422b979085b7116c22b938911f2095c65c8b790b82091413a82db2776083c1c28b9d2e9a2d3a2e0c8f909d213843f58b3705da32f2207c09701a20c0c12b80cb081e32e45bc85c10f6a1f0c40e8b370f120914324829725a5192647c8ab705b64eec0ed8379070a2e745a7884f0782595a2e0c0d10606032c04b840f16f20fe447c95871532267c13a82db041e0e14459440f88aa57a422b96ff08aa115c91492268607032c04b80d111f20e2c16d42ff83d2065c11142fd89b6008c036866b05810b6e22d8457271213a401484e104ea09e412280790fd6424c157881c858f1f0cacd40d1857e025c12b845508ae034449a893912462fc45e98997096e0bfc5d240d185b60afc04b845b08ae4e2412b80cb058e071417e891b12420c0c135932101a225a45c38b790e36279a068c1e1178e2f3c0688b9285fb071412b845508ae2e2c4cb81e113ce2f4c4998bf10e3612ec5d242c785b6025c22b845505fa12dc16342fd812e115422b84b706060afc48d82fc85ff1c6c29c85bf24dd034622a84570e3647d41768b3d2c42034459d42fd812e095c065845508ae10ac65c8b79166e2e7417683f5272e1f7c53642db812e032c01484e100f20adc16387d7103a0a5c13a42c788aa115c2158ba4856f025c990426b84d6076c0ee8b7e84d72ad40f08abe81a31c6c29c84852499025e065809701a209ac15b82bf0e9e248c5ee870b0eb22fc43ad8ba512722f4c2df8539102e101c1c583cf08823e5c0e282c711963f3a15bc09704d603443ad838b0eb2032c15b83cf057e248c49c8817080e110416d9093080e110427384db08aa008c22c84e108ae01b498693eb02c25c940f7958b0cbe20c42be859529fa170417e42db88aa008c7d9900327d6351485e88cb245d0ade068802909c209fc03c426b812e03443ad874f0eb21c2c22d845727122f8c5cf8bef17b60afc49c892317a22fcc2df95a914f228fc4db827f168d03460688811057d03463ad809707161d3c3ac870b08b6115c9c4830f057e24e449180d104d62f8c5cf8bef17b62dd45e885bf2b5229e451f93a3136e575cb178b470c6a2c3c46a8bc084d71c2c3ad87590e9e025c1c582bf1272248c0688817019609ac0e282b716ca2db45b98b6b0b7e14e4ad482c714f218049d18ad70a925c9457d42b788620e2c49c88a510f2095c01484e1056e32e45ce8b9517260b6c03b8aff2f5a152459b8a9b148626da16dc02f004600a4016972503d2316c55b83bd15110ade21b843108b6115c9c4830f08aa00a427082b71efa3e5c04482db00f201dc02081a9048a3a449e942db88aa115c868849f21a50ade1c584db005213841de83bb056e5c940f780772f5a424c986973505fe2cc45ae8b59156209044278cbe856f136c011806d15aa08a4159426b812e0e2c06584e9005e09ac63a844084d71c2c3ad87590e9e025c49c892301a2139c26d802d076219ac1ed83e10c5204c417182b7067609ac5b98b4b05b62b5a19dc02f004600a40168bd916ae0b6c65042b7805a139c098802f004600a432482b718b50b8e5e78b5515c60b6e63982b7815204da135c7590a7209ac57681d70c02468a135c70b0b7e0b6cad440d197e62fc45d28b7717ba2f4c42785bf0a7256a453d8a2904d6034466c83b107c259bc3008af281a300a4270840b08124bc458880d1169109ae0e28437058e3e5c30085fd07762bcc5da83dd16c1025e13582bf102e1d643ad845b08ae4e24065802909c20cec15b8097008201e403b827f0bee103c5f18b9f05c62f02207c0410e16198c207837b111e29e44d886f116de2d941718b688de322a41f983b70739103e0208be1173a2efc171c4850695025e37f833b056e09ac15f88110eb2032c22c845705da025c207836f06f60de45ae8bef168a2b24106824506060b8c529870317622fc41b08b0d0b3a2efc2d08906881f1bfc19d82b705da09ac15f88110eb2032c47b86ff06760adc176826b057e2044065840f18ba2d1a207c0cb04d60cec15b86ff05da025c15f8811102e1d3c3ac870b08b6115c9c484db0046198c4478a79147e4e8c20785f714a62d0459f8b3b0e961a5c24288f92c661bc449f862f0476424c138806d03ce3242529c2452d091d2e40b845716822cfc5a48b3b1242121459e834b0a721ad4927440f8e160afc1358759102e198c4478a83146229e49d180cb06760adc37f82ed012e2044207874b0606248457b8b3d07ee07342df85390d025cac31783b729222cca3a5cc5d1691103e37f833b056e0bb413582bf1022032c22c84572c6618bc62e8af70c7e2cec2ce83552c15025e15f8811102e1d643ad870b173e2e7459b866306f6091418182e3081e223c04b83f1082a2d9453c8a85076e26c49ae8c128dff0cec15b826b057e204440b874f0eb21d6c38582570196) (ReplayFast.packedGroup 6 0x2fb45f2841317e118fe0e0863f17be2c2417887bf00e2433a31fc8a507160b1c54c8a9b153a267c53e89990c7e2fa45b88b5b077633b231fc2f1255516fe5a18b49168a2d0459887bb2b0e1c5454a92e0869b0e2c274802f069a2d242df853389ce136c0118459005a115c21b86890d1607cc0f6859500da2b4c0968af7167618fc642434d89c213a43f381c1005201e42998bdf17d22fb412088a50f86100c1638e3f15361bb40fa81ed158e0d3458546ed871613a401785bf99de1102299c38b03820bc42df87bd0826433c0388533161916fe1788be50f7e433c0388b090a6707b422091810cd601fc829441385e21ef438a9215219e1d5403892030a76021c57f81ed230104363a98a9081a3034401784e9082503464408097019613a422d84e108ae034415f810d124a247c29987b50fca240412487050e161d2439f880b0c061bb43a782f1167a2d1459b8b3f0b7e1e44ba595f710051d3e22d845508b2313c4039201109629943c8884d14fa2e545e28bd90b7e2232376c24908b6115c38287490c060e2c270802900f2136c0118b431e0201c458597250d7701b484946038c062f3429c8b9a8c0714ec29e8b928a6714cca488e5a8a670704065809701a20afc0868925123e2204270802900f2240c2998b43167a2d145a0853d0e2a180c90190f5010a02048d59079086e1aea301c097168613840148079019613a426d845b08b2180c73290c321e2212c3f986ed21e5180e04b8b430716138401480790196180c3f980810e9e19ac22086bb8d763e5a3a7c4e909b6116c22c8de320ea5aa411546ed8d8e1eca35dc4db004601b498681612e6a562c59883bb1665180e0658f828a6707041c585f9012e2f34065838b0a6614e466a8b9a8a671384014807909d21154017802d0c06436c14483cf0a661104aa694ff212e43b42af8577175d180e274802f00e22c2c14483cf0a66069c22045af89b6008c301920321ea02140408071235641e42d78b0a8c07136c22a80230a72180c86790e30122023c77a9013086e01b49f58161261a436488190a50ac64272301c4db0046022404380710106460458585af20a517e6270802900f2032c26d802305e214445e387bd2406433c041808700e2414c8c08b050b5f0794036451185e2139c26d853d2406430c3de807116125c943148ae70c0247ea0e0c45b08ae180a086c4e1005201e404b80cb08ae0adc0e08511021a16bc77a917300e22bf42fc917b0cc62df42c191768bf32e1432991750a7a2dfa2d7c0cb08ae1aec3768cd516f104362888097056e070415f80cb0bf21384014807908ae04343a785af0ddb115437680870fbf477c25091f88e9f0434270802900f2136c01187df218601fc3a790468fbf138401480790eb3021c77c410d88aa1384014807909b6008c22b917322e245d4086849f20621d3e03684e908b600bc270845705120a6445d94910f521f9466582490c9b1d2438245f989c200a403c8c31012e0adc065845508ae241435d85f922e246048ba810d093e40c414a829d22de39248bf45f9812e032c0ed81d503c219344a28b0519ea195c5e385f9176e12145c9464d88aa2474329864d15562c345818acf0d2a2c042d191f9010e431235dd1730b5f430404391ec8a23025c15b81c109c200a403c80cb08ae2cd42d79173039a07843a785108b5f2cd404b82b70382032c2d786bb22ee07340f0874f95ee194c59e46bb812e2d0c15b80cb08aa335459b853b0942477a2fcc09708aa115c4a2875d096d16be270802900f2116422b851122f645dc2c18595167514460ed81cd155e5ae457b42b794060bb41788b848383025c06882bf11f2138401480790196115422c8457056e144433286890d1647cc2ca85af0bf2400c824849f0d76020c8268061201617340e046bb9ffe432486396ad0b9a160cb6689d08bf313a426d802f004601b40b0976d051116be22b8f808a23032c04b84e1005201e406882bf056e13a422b894519ea1f947c08097057e251467a829f019613a426d851115221ecc2d7429f853e2f7a2d7c5af0dce224c90b87fb2e7116be26d802308ae432c041904f24264fac986972923e233945d785fd1799144622a84db00461d7484990bd00da4c3424f81790a222d3c5bc83c11ef90ade15f84e908b600bc22c84e121860adc4a28cf50fca480c2d7933d051116be22b91ed08aa477c44b91ff2dfe12dc50442b788ae47b4028845523be0afc22c86650d121a2c8fc859523fa47ec2508583297a17e40e0cb3b00e251fa068c4e1005201e404b80cb17d62d1c17882b7057e2e241fa81c10d760afc5a38beb05e213a427090c300e22c3c2d7894519ea1f940688be28b5f115c8f6868923f25ea42d791fc8d77071422a84570a7614f45cf8bd1123a12dc5f7870b0eaa29b20e0cb89012e2fac17880cb18622c3c0e08f4c8b5f160c5e041c183b6078456581c117a10ade5a3809717d60bc4270802900f2032c1c582bf124a2f4429e90c300e22c3c15b844122ea19ac03f9046856f032c27384db004610dc0f28f7d15e201b4314904702ba47ea068c7bd2405025e15b80d1012e116c22b938901962e7c3a786bb178216bc2d685a115962fbcb0e8bb28d77116401486ba8e9f03445cf845b08ae4e245f18097019611640148759090a2f0435dc74f0d751d665cf845724aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fac17b8f7d05560ab436c8751173e163c8494097811600bc011823910ca032c22d8455012e1b6415782ad07e1025e15f808b005e008c11c8865041e1c2c3a8873b012e34d421d8b1b16f22d3c5cb82f706ee226c11f9560812f21fc06584e909ce116c22c891f126e180c7cb82ab079e1c5c840408b819613a422a84e1012e0344122808b057e03343c4826907de083c163822d0b7e0c0c67a891f0fc25ad40208295052628122dfc5bf0f222d6c1dd85d184fe2dc22dfcb57077609fc5b6430388b6115c181879117b22d5c9b1870b270e07b2181c45b08ae2d6c5f493630e164e1c18145af96b64d8c5f445338e161c6c3e042c787de09a4066808b01a2025c0658293058d0fbe13480cd0116034404b80cb07de039c163c27f058d144620482fc858f0b1c7be8f970ffe02445c28b5b16e20dbc1f994590de1104e3ff974487df034407380d1048a032c1f7839304e10fbe28882bf012e25142098269019600a427083ef03ce05e4121441388260d541c8851104d20fbc0688097057e24f420b8945019a1e2406584550052138429980770082194c0df816d05ba5f341628d3b170914ce14c90928a2309fc068441381a20914065827085ff116c22a8c4a84d30e140688245019633c2066c09709d2136c06687b305fe09a41c2951484d30344045826904fe0b1c17f80cb019a0a741f8cf9707733df40478eda85ff0a6c066422b88b6116418b85d0819b033414c80cd04d20bfc1c280d12eee025c15f8393128a032c22a802909c208ac03b804103ce0ee217fc0cd01a209140658299045103360668fa104d2022c068838504fe0b1e6a0869e819b032c0688245019a09c2134c0cd01ce0342114c45507e208aa066c22d012e022c15f8413096e0bfc27484db0f66083c0688245019608a4066839304d1033615f845b08ae24f495782c703da033225bc87f110224f2209c4e9012e136c3d980d1048a032c22a838b08265ad41f8c0411d3a0fc2209c38b09d2025c26d87b301a2091406584e12bd609a613483f194be115401484e100ee01049e283b9a3d2464c91a42ff89d2025c26d87b301a2032c01484e10772102417e82ff00ee08aa17fc40905fa297c17f43b989d2025c26d87b314be0344065802909c20ee443f822300ee09a21dcc4e9012e136c3d98a5f057e034401484e1127a22041118077012e13a426d87b3019609a614a822a819b09a442b80cd17062e1c5a692a5143e077a066c85725320ee45f08b5d078203321dcc857111e5d345408b59146e4a92181c1ed17be1c3c5eb42c797be2e145f48bd706062d6a0f6c7cf0e1a1c545ec408b99aa115c22d80d101164abc04b8beb03da0be45c48b9f058e247c15f42c788aa115c2158c3701cd022e068809717d61384274808b048a1f840c3843b173d07b6045809717d6034412280cb09d21154270845703da1f840c382c683db032c22a809717d6115c0f682c7973e14ec3ef91ec83db115c22d80d1255e2f8c0658455189e025c27084e9011657ac3da8beb09b64c8438587550eba1ecc5ed8bef10a20afc1638b89124a2f4429e887d2eaa470c1ba81ec858f0decbd88a79147e56641a3863b03b607345658223161d061e22d84570c99022e04b8beb01a2032c27484db08b6115422b92ad17c6022c3dd8bf3082e5eb40c387b3058e0d3602097cd23d10b1e5f580cb08aa1fe43f980412469061e068809717d6061c0658457012e2fac22a810d173e1d5425b410d8a763e0a045c0d108b6115c9568be3012e2fac065808b021a2fbc38a82c7242a1d545cf853b24050b1e045809717d603440c3c2f9171208b4073408b812e2fac0688245019613a426d8023005213843d9818705f22e2413f838b2d6a2dd403b972515e201b40458bf30fd20ec41dc82b303db08a45af408b89c200a403b84551102022c02097ca81173b3484693c5011646f20c3c0cb1f1d034604b80cb09d2138406887e7038207b4086818717d62d1c5f18bdb17e60bc43df870d19ae485429d875d173d061e274809709b607b408687b30726138406887e70382032c1a682b7030e2fb45f28b490a662f720c3c09701a2138427487e7038207b41c9810d069a0adc26d87b30196115445283f108262f7c5eb82410f860b1c34b91eb242e2a6c35681868827032c04b84e109d203443f381c103da043426d87b307260d3415b83f10f7e485c3c892030a765ca43ae8b9487e32d0c5a08b3f0f76104a1a6c4e909b61ecc15f84e10fce00a403c80cb126e0d341f88b43167a2d0459f87bb0a7a21621f8c4e1005201e406585f917be2f343e185ae869b138427487e717da2f4c2888b4883db034415f809709c213a43f381c1005201e406584db127a24ec1a687b307e207b45f68be516922f7417885338f7a104a0f6c4e1005201e40f68b4316822cfc29987bb0f22442c90b8085237907b645281ed17be2f5417887bf08271e4490b41ed84821f0c1638a9b148607b45f4959917ad07b61638a9b14861f0c178966b219e2f640388715160e08140f6808723010fc627084e90fce2fac5a38be317b62fcc17887bb0e1a335c867808700e233dc8c0434d812e138427480d10fce07040148079019624ec1a68beb168e2f8c2098bee869b034404b893b09c213a43f381c1005201e4065834d06b20d7c1f8858b080e102c43985bf0c7e) (q (ReplayFast.packedGroup 6 0xa4270827f14010a7e15f80cb1efa10dc33580cb188d07d608d870b0116025c0628b2b165a2c541ba85c1111e2a149ae82bf0196115462784b7127a251434f8b192aaa0cfc6688a4707ee07540ed8b13162e2bd45688aad146a194c6448126818b025c22a845707e2031425c8b9c818b0fc4030811b0e16025c065845b08ae0dfc15f83030b82599c53c8a81150a26c49d1899326ba07d41318347047a08fc0628313124a26447c192af053d0c4e11f80610236025c04585af0e7a33a45ac8be504fe2dbc1dd92d6818b116c22b893d018a1cf49578b3683eb046c385809707e20c0c2e09667150a4d741bf808b03ea15da062cb8316b22f7c1e080c483eb046c385837f0196025c03083f106061704b338a811326098c11d8467062629e49d182bf08aa313c04584e909c224940fa838d0b5e1cf43f08ce90a225ad40cb80ed24b116be1a3823b08ae2e945248d148aef0afc22d8457127a33543b38b4f16f24abc604446782361c2c04b806107e20c0c2e096671502264c1bf8ab70e7a217456143138236032c04b83030b820afc4a2893b110210341898ac7157e119629e8f8286271c2cb338a8113260dfc0658455189e13841c682fd04c608ec1b580ed21250c0e1f88cd5173d04e6030811b0e16025c0458139165a2d7c5f783f1173e1cf45f1823f2df6265454292e08273046c385809701161704189813902361c2c04b808b08aa115c1818b2916564b845408a6710120c9e29d84b916350c0e04b85c10272018408d870b0116115c1f8830325c22a044c98a672df608ec66a8b9b151e3452181c3710e162fa45ce873d17c208fc12e898f132a267c5358327100a0eec3de8b7304fe2d1209cc7890196136c0118139026a01b42328303238640f40208083215d0c0e23280cb0f120104045811b012e1c2c09c8303145d11960658264827304e41f8c0cb07ab115422b934286070c0c2e083c506272c543278b5c86072cb45af8bef10aa193a09cc3f100c21a9c06584551efe13e414a8ed9015700e4a6240618116032c017802304723d9427484db0f66032c7c680cb00c23df427484db0f66022c0118c0508260c0a030c0610116025c08d8761005e13a422d845707c20f5415f813912790186065808b012e046c27484db0f661c2c011806d180a0ec40308c5101562cb45af8bef042e4d8a09cd2af051102ae1d884e909b61ecc15f80ab08261e442d740ab805e008c11c9051238a455c66484e709b6051c09c920d195e45fa030c3b109b611540178023005200b422b8bd916ae328415f8c73015202c40558bab15825af45dc85772a5e276c09f80608237025c04580cb09d2139c26d8455005e008c01684670f661a4c11c8f750bf2484c8f386b517b62f645ab811b00da33246028313078a31ccad7813e8237119c04580cb08aa025c34985f923ce00bc01182391eea13a426d87b324261ad45918bd917b62f5ca768a8526ba119408d8b811efa31bc1ea8b6c88cb17e406580970116119c349845523ce00bc01182391eea13a426d87b324261ad409a8465209e0f841818f7c8c7f022c59682f717d517e604585f885e30bdc1788b1288cf022c2fc846689472b4417b8aea8627022c065845508ae410c822904f09460c4c99087c488cb13ec01c806b12ae4c0466e846488cf18fc06580970116119c22d84570e0a1c0495d80cb21251a7e4158b2c8c9b1bf45928bdf0e5e2f8231fc455052a0a7408b45bf8116032c233d32108ce3e2a05cc45b08aa193204bc45b08aa02e4432863f0b7e025c326c6df055e1b6204bc0cb012e02e431f82bf0ea234d421d8b9f169e0f045bc89370c063e0a31fc08b0bf21d4469a843b05ee2c6a2fcc45508ae4c8438c842b05ee2e6a2dfc0b910ca21fc065845b08aa1164627884b0bf25b0c36c820f0b7d17e627080cb08aa313c43f8029188e424c03c807725e20b5415f81a9229916fe05c886508b61154ab7808b01961b2c7b240b9812e0ec404580cb09d2136c01780230f6608e405c82b288270e3c10b8b5b0f222d7a1f8c0cb1ec9046e5ed8b5707822e0205cc0b9011600bc011823901963d9405c80970196115408d830307df1ad47bf438f965a1e44594430381962f6c5ab88cb064a3e1c97f8f16823702e427484db0f66032c7c640b9811600bc011823909d2136c3d980970762032c01484e1019a0e3c9d782bf126e3014036972500ee02e408d82c79f9e09a60448f0a8237032c22a811b082642f208dcf0108aa008c0428f551f524fac35a97371ca1043626d802300da13a401782c10a22267205cc4e1005201dc27484db0f6602e47b684e709c2197c3ff808917da2f34585863d216d02e6270802900ee474c04490ba812f025c05c40d189d2008c01484e1005a115c66286a30fc103360668b2905e62e12066c2f705f22c6205cc08b019613a426d80b90f661d143a880cd165a2fac5cf82f70219033627484db0f661d443c4887f0116032c22a8459057e34d421d8b1b169e0bdc42d8c4f1efa4e1415888a3188e233c0e284371526046c5bc40b98116032c22a8457189202e425d842b0e322a2c0668b9a8173312404580cb08aa115c05c84b91a6a10ec4c680cd972a2d3c17b82170f22471205cc08b165a2fac5af8bdb05ee0dc442f821701721dd204bc08b0196116c22a802f004608e44328097165a) (ReplayFast.packedGroup 6 0x12e40f381d905e601844998b87109e599c540899306fe07c422a80c5047e1b94045845b0eca2de4130820f0dc221c45bd85b908aa115ca7e8faa83e3115422b84bb1351079e11f81d9018a01840658935021a07c42e082330496232c0f38265804609940208e5127d60a7c7aa80851e010a7e04885b284cb11540118fad1f524fac129c0911ea1092e06281d901961154115423380c224d49ef8b5d06fe5cfa0f8c3db03e108ae7d981f780820b1a0f8c38300c224e406281d90196139c26d8023005213840f3806d07ba07c43118077058e35144658e5083cf03140ec80cb08aa12f43e9410d818a032c10781e700c224e449a81f702190856849853900823ea2086c20f00c224d449c80c50196139c26d845b08aa00b408683b10cd610dc1e783e10c5204c4125833b05c618042fe86e110e22b72086c20f00c224d449c80c50196136c01182b300da04342cc822b17ba2d5c5e28bd925c22a0c4a68a792746152410a422b92721664107845508ae045c4088fc71f563f6c7ee88c31f7508565ab8ac1160e077408081e5064a3d3a0fbc1d9041e0ba406280cb09b61154011821703ce2cc45b08b5516ba59a453c8a7b274628a42a48af903ee0acc036851103ca2ac40ee8f510d6a3d7a0fbc3b107c207dc56a41e7870613a426d802f07b60cdc159833510624c34a8b87cb2b1631d2062c1d900c2022c065845b08aa115c3c482bf102e203438c84bb08561c041798b97173e2de44918939126a1e9c5d28b93173a1c9c5ca88a5109e59a434b8a79150229ec9d18a371452152435b88cf15fe083c10b83b1018a2d3a0ecc2bf00c2076406583d508b6115422b8817101a12ec3808b971f0208cc7c541d980c2022c065845508ae079c107821504562c8caf681d8845711540658f8d07de079a10ac1e7019611547c683ef08aa032c1158f8b07aa3e340f3820f00c21fb412995ed18920bfc39c8b4f04ca2e5c5ce92e1042a08fc9b38a790d321db4ab3425388aa0f5422b84b9172908ce3738f8e83b32c6c2c794fd03b108ae38580cb08aa115c7c683d50976099402086ad21262e5414a811683cf032c0118f8d19aa0f545cf82650082424c0f38f65012e28bc9f588cb1f0d079e14a91c2818b102c011802d07060cdc19a844103e221d466380d4812f1d647a64061818a0afc04b894500c2032c22a845908ae12e40f38d3510ea29d42ba857b08762adc34592ff16f2076c1624097857e025c03080cb09ce136c22a845910d2079c2ba857b08024bfc3458c4683cf0a7c06282bf096e025c03080cb09d2136c22a802f004600a4270802d08ae12e469a843b173e2e345bc8f8d0f6608ac11988a304a601e403b82df188e07140f38c5b078656244e6833e83cf0f9c0f3962912890b7e158827f1efa0edc5b2425380c213a426d87b30466115422b84b91a6a10ec065802304a6424c03682b107fa58a455b85bd17390a7e3c4806108aa115c25c8d3508762e7c3c8821b1729094e06580971f09086e11982fe83eb2dec0ea8adc82372ae40ed8b7a818b01841ed809708aa115c08d80c507e2272a08dc0610706025c18b808b0196116c22b844106be162c5d1887310d21c243b085be818b0afc218806109c200a408d80790706032ca8a90930116018408d8383012e032c26d802300da0bf498683dd03e60cd444f8339018a083c3498561109a11945e7912d1679076685e91de823701841c181f5012e0c5c06584db0046102422081d92126046c03641d988aa00a42708077035207620fac4e909b654543d941d980820d3474482de826f43941a6411b80c20e0c065802909c25c9403b9093019601841c184090882136c98682950669031627484db0f66025c04580cb16462c841c7853d2401025e030808b019613a426d802909c2033431f8383012e2ca417883db2a2a1ecc591827f071e2c5c7d083bd09465c9403b82c6812f18fc030808b019a0e0c06584e909b6115401182f705d22d0c1ed951508121ecc13f8b71012e01b425183bd1f2e023c04490550082400204bc63f01160334065806107060f6c22084e709b600a427083dd2e4a07cc5d780770c461ae45e640618116018431f8139012e0eec06282f705d22dc413f8b42818b022c030863f0272025c1dd8b29162e09fc17840978116018409c863f02361c2c04b813725c229ec514899f0b820334065845b08aa31cc9b180a9041e031433581f505ee0bc42888aad03b22c7410d8fa1082651bc591421b89d2136c22a84590f121ecc3638ce311a507d60458061019a032c08d870b0c7e025c2e08137018a19ac09c9363041e4b8453d899f08b6115422c8b2905d2085c5a18bd70a222b1c70c8e1b03b22ebc43886e110961e24451821a818b04e49b1820f018a07d459482e916860acc3c4827f043622a45b841f5a6c6083c17b82f105661e2413f821b11522c5a09ccb1505ee2d6a062c3cf057e10dc1f080c5094504de59582f717d1031601684e702620afc26d92e118e629ec0548a29026e17cc31488d104a624944528b7680c304e4107806102361c2c04b808b019611540628b2d16522c5459585c106ea223c5408a8314ce25340fa829f07620f141dd8ad1162e101c1608aad06060c4c0e48af50f520a74bd1431388b6115418988090f121b84bd188710f522c74abe8af48627115422b83268607))) (q (ReplayFast.packedGroup 6 0x214c0c4853d04ae0dfcbaa87b50b6a116c22b87610e1208ec9b5422b85ee1cbc429837f0a7a5d543da8c811502264c3f6825708aa115cb7d823b097234520c4c0cb03ae214c03082f708aa211c09c81e719022a04533899314f24e8c1bf872f04ae116c5e9822b045a08cc0c48bc7047e1eec12e8d43100906263f6845b08b2115c4418189255a212c3018b3d11460812119c7ed09d213843da87e1100e1cf4301422d8fda116c22c84572a961d8442588a3116e10b45b58b3d07fe598c956422b8196075c42980610fda04e40f38c8114f6267c5408993057e0dfc12b854f08b6115c471886b10de2f143b08b55042e4f2c19582eb157e323c59e8ae308124ab412f82c083af01840eb81e792320afa0ebc139179e14f406582f70fda211c12b806108b611645f882bf03ae220c068870b03ce0774973876881a3116c22b80d10e01079e06582f708aa211c09c8bcf17e20afc03082570a7a075c441845b08b21c2c39e8bd903ba212c470886f0df22d7410b91cd239215548e541dd88b6115c45188b7040a2dcc5a283ff2f29075e5f88455108e1fb403084e908b613843f0864d17c21eec9018ebd250a48dc63687670ec24a1c24e886b05061b84150907882734b6403040e787c60182065c061057e24bc48c89311256032c38580e716522cbc5908b2b0a7a16d42e38a83146204e40e2868103a3075c31e8af48273018415f89310196039c590892b165616d4385892f165214f448c8b2f09d2138409c87e1164a1eec9394139857e24c4590892b165616d42e38a8114ce24bc594853d12322cbc22d845702720b9440387b50f7e4ab45894139857e24bc5948931164214f448c8b2f08b6115c09c92ad16260bc43df920282730afc4988b2112562cac2da85c71502299c4978b290a7a24642a784e90046138401687b517461f9c40387930f960e3409c8aad01b20774057911c81cf018415f892f1262116c22c838b060e039c441824903821d245d1860303a2110433581d98e2e236a0e8c38b0a9e1154011802909c2074403b948d03d207946dd8e97106639a20e8c38b0e2209c2073c2bf060e0184497891909d2136c017802309c21f840ec843101ce5eb4849806d02c20f6414440e780c21384497892b08aa00a422b807903a2039a0ecc1d90716018401484e10f2601e20ecc061057e24bc183892b08aa115c199866b18c6074611684b90ebd05e65e28bcf16aa214437f40cb80c20afc4978931125624640658435087e10bc66c845708b603443808b29165e2c843268b250f7614f494240cb80c20afc497893112562464065843d08621c6422b845b01a21c0415f845509c205e452b81d103b2079c5f68bcd17d22f7c5eb85b50b8e29e451f89b716865eb4122948d00823a6a0f3c1e723fe51ac94141e7a52e5ca490941d986b609e20e8c0610f1207441a18c6c83a30d9c7468eb704e6023c1578e5c82f3018422d845510d655ba086cc1d1cc639340418e8a8197115c22d8061125e246406887011256115422c80cb0c9a295c1c5886b0db202e436f88d711ce065c36183590881032e0308455005213844f392f101960104473844107161c62065d1e7134a48ca062cbd90e3a2f52045c37f047e1c74516826280c30afc0ec80610116115422b80c50e161c6425d842b05e60ba45bc8b37126a0d0438f8b96818b022c0868179164a092c04581d900c20d0458982ed163213840148079165a031406590930cd607420bcc08b021a2cb406281d9019611540bc822b21260a640e8cd45119609920bcc4e1005201dc065808b00c20764062810d165a0744332845504561c64020881103ce05e458c8923165e075c7d7954504a63ea20ebc62f0c6a198c58f4179965a07840eb817883cf0184045891b0eae03dc58d834b090a2c7a0bcc1e1165a115459585f7109e0dec58f888f0b522a0c51886810cfa023c46586011dba3d447c9817915a1075e3178663163e18d4597891b29222cac58b85a907e60edcabb41d1964224cc49c8b2b1632213c176837b111e2c4c53c89b104fe1bc458b410d83b2018417982e903ae04340e88341170624e45e341d1967a24e459a410d80c2076417481d703ce0bcc1198b35124624d40868b49168a0dfc427966714f22a049d189930a922bdc0e8862f0c6a198c59d41d183a2590a119c06106822e0c491893517ca2f84427966714f24e8c2a48b090466575c13f8b6e846718bc31a86631775079e5a3834117c5075e0ec82f3018a018422a844b047e079c5538b89124624e449a824b17e62f445f7837f053e0b7c44a81d714f22a0454180910a72264c51882610cfa2e7c10782332bda2f6a16fcbd10b5203dc5e041d783ce01840ec82f31712248c5f9893917a20a7c49a8bef06fe092c55387ed0896225453c8a83274628c433d81d70466270214fc62f0c7a18d458786631781075e5c495d70d022dd40eb83cf07923e5a119c4fd274628fc43d869710a251c453b851d2ac622b431885cf11fa0d144a841e783b20bcc06280610196079c490892312362dfc5c3837f109e599c540899305d20bcc59a87d711f21fb422a8457045608cc25c8b78846708fc174845508ae14e41308fa91f723f44229848318d6292a0f3c1d905e6018427384e103ce2e2c0f88233127e2dfc3ab80f716f219645be85a70c6a3f5a119c45508ae) (q (ReplayFast.packedGroup 6 0x2b7c2d580e30c6a25b47ce918f1346158c8db411589ce138444293e51d0a18d456f4111857e0014056826b040239f40308111078e3a0c2a68c511e5d044622d845911b60442086c2bf000a02b413582011cfa018422d845915c604341e38111833e212a086c00516fe0ec4030845b08aa1164473871711b623b4442888310fe1bcc5e98bb7178e2f3c1fc837b0846272453e80ed178a1b64385874d112a16b45c940ed90a21c3c44740ad857e02b4030845b08b2239c38b88db08aa04340208e1e815b02b4016806109ce0eb409896d5000a116c22c962101da21bc9af81c710961bcc3d5806081db0184632802d09ce04c400284550046036c0768ad915c62b7456f859f22520bb413f8ad281db008c0308c65005a036c273812d026200140a681a301da04540888b7b16fa167c2ff80b1228504565a98b510b3e17fc8a1922502ae41f2088c3bf1efa0bb443b80b104fe2ce2076c023005a036c5bf8b5503120efc84a861d1ef9037e0f082f901bd02b600280ad09962b6457181e1058902b6030800503fa532c27384550046138401680ad12fe3824b108c6501b621bc4768659190a03b45b58b690c6a2dda076c00500c203b45bf83b51efa0bcc6738b2081db001403080e7076a03547be40e796fa18d45c540d585e6339c065c1d1165d02b6030800503fa532c7498ad915c6032c05682f305da0be45688ad315d60e4412287ab061e4d1c1b5882f11e9032e274802f082a0a22056c0612c42319456f8add0b3e3e12002c4e9005e31dc07380ed09b6008c065806d00c200144988827088d001607684db0046032c036806108aa0014220844703a60d3c6368c4704aa0b1425e83fa800b03b426d8023019601b40028061005213840f28ba915ba20cc0f38bb503de110c4978baf0a7a3e5c05681e90e0601dc08840ad804600b406a9379015a04540ae901c83df10f415f41e781960794419800515ba03b40308029123255d4221921d2a8a069c0f7902083cb03b4030886d03ca2464476834f0885079601484e103ce099c0f281e700c203b406581ef088624ac436845b08aa008c22c802d01a607e4a60831701ee103c14b804103e6236474c884a83e706a418b84e1005201e403092f7107249620f7c023005a401a0f3c0ed09b6008c06586ba83cb305403041d386ae0d8c220419f89ce00b445b88d90262132a076c2bf087e1ec2074c45508b220f2070c45508b2282a065c2bf01960184002845508b224c40748ba881bf14f48ba40cb819601841f2800501c2067c0e9838d07d61e4c06f89191256075c5d7853d05e203b45da41d7818e04e2076cb1d16a22ce4bc78bb081bf074c03083e50196038406f800509ce513460c8407081a5bdc3108bb5175e14f407641d380c2032c06f83e503a62e8422341d38196037c5d0806107ca032c06f819f08b611540118459005a31e422087cb06ae0d3c63682b30df2212c46c97530321067e1f2838b19b21e4c4e140e1925e0c2a06fc06108aa11640cf92ff18e21994065806107ca001406f82bf125e24ac5d78565176214f4076840b01c2336454d8b1d14fa5992076c8f90cca139c27080ec833f1994065800500c2139c270937902722d4406f88f9057e24bc4958baf0aca2ec429e8e4514f24e8c07080ed9602197c0e7863d234903862088b672bae18bc31a8663174d037e030800503ce2ed2065c06107ca001426d802303e607bc0f280ed01964c349f5816102722ea455c80df26f22d441b98b0101c22ea4273845509c223e432f863d1f3a0afc49789a3175e14f4918927722ce158c89d413990da022a065c06103e600140658ba90c4201840028c651751032e06581f309c200a40f2807700c20014273845508b2037c47c865f01d204465d78b010a7a18f415f907321de10fc04091fc81bf001403080df062e0f7443788ed1769037e03080ed03ca07bc0e28005057e24644958acd16c2037c5f88973150a5922076c1ef03e6115422c92d90ac203a643686210ae9037e5da8b11159a21b404580e106e64d5a065c061125e0afa045c45508b218842be400580c2136c065808b0272037c18b886f07be4de4476800507d603a498681e502ee03b4497937281db139c270865f179a2fb45638b0b06fa16dc31e84051dce067c7e540e981be0184b2982950052037c03084e101d2074c54f40e981be018400283eb027203a2002c06101be4de42a784db00461384016806d01aa001466380ed0665037e0308111125e153c09c80df10660f8c9b94189991e2b8a088c0230a9e00b406f80db027220cc04580cb00c22bac6458bcd0bfe06248a340df8272022c065806103ae0afc4978919125606245ad8bcd17da2fa41888371015e21e481c8ac7150a0e340f78793168608f420189af01be0442115c02909c201dc19941d780c204e404580cb0152075c0c4c45b08aa24bc4958b5b179a2fa443085b50dfe083c10b818917ad075e011802d0a9e03640f7838d00c20f942228361004600b42a788c901b104e609c8060831321ac4b5408b80c2022c09cc931057d022e06582f703ae1cbc1bf8853037a1fb403080cb08aa075c0f3813901a2214c22d820f2ca65a3417b808b17aa085c5ac41398196075c429806105ee115409c8c811502299c397845b031214f440487890456083c95c81390fda032c0eb872f05ee) (ReplayFast.packedGroup 6 0x10209bc0df08aa115c09b822d04662dac5b8853d03df411c0f791de84670184056802909c21044121422d800a0adc17c85d0826f001415f80df0de603540e2806108aa0fcc1d98215026e31b44f28c4e842b0184435886310de2d5c5ae8b5b05f218ea09bc3b300c202b41f680df057e001447a88b1128604dc066842505f22d6a09bc2bf000a037c03080ad07da23d4458894307660fcc06a81c5026e2f340f9cb5b07d6033c44f8ac7175e02a42db831e826f018405683ed072e115409b909283df47b48fd8d1b23f107b6632818f8ac2063a0f3c1d7022a063e722889101db214c5a840e387f20fcc5bb40df80c2035405683ed0f56037c10d80ed18ca038a076c02909c2078c12140e381aa02b40028455004600b40ff80d9031e068c25e900281bf018405683ed0f560acc10780df057e245449380d5038a13a4017802301c61be411c81c711ea0a244518341019e03b45ec8be117e22cac11f871307f20bccad040ed86f6079c0f680ed150207a44c98be52b562cba0f6c37b17ba2c8c5d581e92071033e067808a81db59a40768b2483d30fe453c8a8527464d7447e80cb884e0bcc06541e786f62c845e2872905e62272071c061015a0fb43d582b3041e037c15f8915124e116c22b938919ce038c5e78bd3178a2d545e3837b0e1e03b49b18a79076628fc5b589b704fe2cf2071c06119ce116c22b9389015a0fb43d582b3041e037c15f8915124e03540e2800509ce138407188b70f52071c13f92f703fe197c426850d02f22d145f08bf1161a0bb43e1863d242105e6270845909ce197c951837b022a224453c8a8527464d740cb817919a62d220bcc37b07f218d40bc88ff175a1f0c59c419799a62cea0bcc635020e23fc58487c315ed038e0e2817906f6038c5ab8b6d17ba0eccac193532ca905e65ae8bf116e60dbc1d995830273515c96b40e3838a0dec42880e317ca2d645b783b32b063e8411b89c881c721441bd81c511821154387869701da29e45408a7b150a4e8c51b899f26ba1adc69780e3169654ec05481390f4a2d9c9e58ab281c7112c1f9842708460ecc5518b61115e575c47d86390c62558a06fc2bf00c2245449380ad000a116c22b8b7f170e2e2c1f687ab0566083c06f8b8101c64e246738b83169a23349708a7914f628fc4d8899f136e54ec59a80a904fe063c5b1811907fe22bc1d040e3800a2e0410782bf00c2249c5c384e9005e1be458c81c706fe59a41448a810682264cad58b8281bf01843d5800508b61154435956f0e9a08545bc40d5815a05e4071806108b6116406a8319032d0356056818d02320afc06a800500c2139cb7b80df124e24545c38b7317e20fcc45783a113662a6447e862f0c9204363318bbe81bf037c22a8c4f128e25c206fc005057e1bcc27380ad2dee038c06a810d031a046403084e908b600bc22c88ed1096228c14480df170a2dc45f683f3074226cc54c88fd0c5e18d43318bbc81bf001422d845701be2e2c5b183ff074226cc54c88fb03cb1ed43dd819fa55a2e0a086c00500c22dfc5e78927179a0be462340d581c602b4002806109d200bc44382bf021a39f4476894307da06340c880d5023202a45bf8bd30f560dec1fc81c711ea0acc5b588a3041e0a241d08341136a2f1c4d08a7d2a7603b45aa821b1789065e45b81971095035605681910152063408c80e3057e043473e8005110e01844768943033e139c3d581c711ea0accb7b88a3041e03544cf89b32a7607941f983a083cb221c0308b4b07d6033c673821b0ac22d9c58b8b6d10a60bcc319825a81ab0dec54c8a7b293203545bb83f911fa18bc31a81d38cc62da206ac9c7153201841f98423084e0ecc07b81d32bae18d406a8b5283a72d840678bb4833f018447682bf000a139c5c5819f031a04643d581c711ea5bdc5b188a307fe0e844d98a992bae0746317866301cd067e030845b08b2236c73c950f1c95043603080ad000a09ac0eb8887022a0fac07184e908b600bc22c8457021a07845bd8b4d039e214c7228afd150210445338179032202a437f820f05661e2446b87ab0f5e0a243798b8512864abc425853d03da269c404417987da0182086c061000a09ac0eb8887022a0fac5bf8b55039a39145828a7b150a10444cf935d16d6291c1d982f92caa2f3410783ed0f560aca071c0ad000a0184426886d10d6218c43780e304d6067c08a82bf11c6237c0c880a9022207840868178822304445a6419f800a2e1c0f08bce8263158408ac5652c4204c2071c2bf00c221bc431886d015a008c01688e30322036408a80e30aca58840988189979e167c5df41318b6a290208ac06110de218c43680ad000a2d545a68b5116ba0deca4c8a8526ba334c0988b3081c711548c6806111c6064405488df10c621ac4268005022a2e1c5ec836f01c60cac4cf89c719a62d14098c86f004600b443688e30322036446f886b106e20bc2738c0504fe088cb7b41158152018446f88e3109a044637f810d841e0aca071c6b5236502b6002806108aa008c01680ad04d6080415f80e3109a21b4471886b10c621bca6688df0ac205345548add15ca2bb456a80af2236448435a86fe81c7043400280ad04d6080473e806111da0afc273845b08b200b40888ad915522bcc08a88db18da212c0e388a302623cbc07b837915e6139c22a84e10cb2)))) (q (q (ReplayFast.packedGroup 6 0x2bec32f853908be18f4918410986f6078403084db004602b403681d702622244542935d19a6116c22b841104fe05e457b938925620bcc58940c5914604da061c3bf067d02b6056806108b6115c061810904ae04444358863057e205440d89150189044608480c3015a0afc187806111da095c22d845508ae205440c881b124e1b64062c70102220f44062411188ae116c40a881b0e02115436d8111047e12ec2158b968223206c40c82e5000a115422b85ed038a07c425d842b10922e9410797168213030c0568109057e206c38c410981860c2405640c3815a0b94002806109ce116c22c8847057e1bcc06a88db0186501c45188b7021204cc5bf8bcd17a62dac58280e3026e07345aa8111076a067c5714133805a139c03080ad05ca211c15f800501aa116422d86f311b6030ca0388b7021204cc270865f029a14f45c28b7116162fb431e8f9d190a0ecc5758b5b033f5bdc1f581fe829b139c03080ad05ca211c15f800501aa116422d86f311b6030ca0388b70212138432f8f97015a0014030845501ee31940a682db030e049c1da83b3033e167c5a883eb15b9067e56f83eb16a5049e5be859f16f5042603080ad05ca211c15f800501aa116422d86f311b6030ca0388b71146250c43184570212049c5c28b8b16c614f41ff81b50e160814bc59797166a1ed40cf414d8a8205320dacb8b170a116c22a80d10db22e0cbcd8b80824f02b406182e508aa211c15f800501aa1164030845b0de6236ca0388a3116e04240f0812716e214f40a6818781ee31945b4859f16cd049e05680c305ca211c15f800501aa1164030845b0de6236ca0388a3116e04240f081271f2e0cfc29e89c517da4e8caeb866d1f31049e05680c305ca211c15f800501aa1164030845b0de6236ca0388a3116e04240f080e31286218c1da83b3024e07cc5754127815a030c1728847057e001406a845900c2116c37988db280e228c45b810903c2038c29e812715aa061c5588379084e27149d1819196c2063622d8457085a23ec59887b50f764ab45ac418788aa115c0f1918b232e476481a4127815a030c1728847057e001406a845900c2116c37988db280e228c45b810903c2038c4a183892c52083c0c383eb19ce086c568830d15ca049c392823b269d061e05682e5108e0afc00280c308b2018422d86f311b60354a0388a3116e042429e80f718ca115416d814da4e248b4837827b2341042603082e5108e0afc002894310c6116422d86f311b603545bf8bcd17a62dac0718109026e2d5444f80a902220ed457183eb019e2afc18f80f705b504467cb8111067d04de1d98a471f2e04467d089c50fe258f2084c00516fe0b944238061005213840e2826b03aa0e540758ae3285a0fac4a783b316a9030e05682e5108e0afc00280610052138448988ed10d621bc0618109179e2f345aa8bc506f6077c53c8a85147e4d745238b6b04fe01e41868b3d19a659ac0e2826b178e32343a541098186018405682e5108e23b44358459057e116c00286f311b6035445892f712260784084811117622ebc5d5863b07ea0fcc59c827f16cd042606181e100c202b4172884711da21bc22c82bf08b6001437988db01aa22c497b84e70046138401681370212196c0a681912c4203620a6c4e709c2196c002962103fd042606181e1026e138422c80ad05ca211c15f806108b6001437988db1226115c11581ff02121e94a4882cb1a8e0c3412481870c0616540a6410988aa116422b81090b3a12e4301814d8e663f1a09bc4e1005201dc0618061015a0b9442388ed10de21ac22c82bf08b6001437988db01aa22c497b891309ce008c01680db03fa04b40a6894f25f23cbc5758aed15ca2b5c1cc863a8223030c0f08061015a0b9442388ed10de21ac4268459057e116c00286f311b6035445892f71226008c014802d0832044448887b527c204dc06d818d029a253c3138aeb15da2b9456a83210a7a5e820c6c0611162106448882e5108e001427082010596351c646830c826f1154011802d08ae0ccc0f180d90ac212e430183e9245904460618061015a0b9442388ed10de21ac22c82bf08b6001437988db01aa22c497b89130cae044409b818d036e0cca09bc023005a078c0d39222822318bc011802d01b604440a681a712fd04465758aed15ca2b7c1bd87210c760d2454640c380c202b41728455108e23b4437886b109a116415f845b000a1bcc46d80d511624bdc48988c116fe2e145c38b7b17022d3429e872106ea077c2da975514f22a0454187b5266a299c51888090f16037c31789090d0207140e781690bda2bf408880c315b104461728847031a06440da80a925421da437f922d093a5c0a06fc45908ae2444ab5836115fa1674b368b7c81ab001403086f318d902b6002806108aa115c15f80df0de604dc5bf8b850a7a076411b80ad0f1231b44dc8eb31ca63a8468d8eae815b0afc00280df0de604dc0ec8b7f01aa02b40308717046607bc458891311da4bdc5c3884d10de2dec5a685b5022202a405787a5156907be01784e9057e001406f86f3026e07645bf82330512018411b8b850a7a1154270894303de03341228cf507261f8411484bd2f9507be22a845703dd0766030845b08b2076209bc005057e037c37980ad00c20fb409b82379f2e3df422a808f0112393c82a900118da) (q (ReplayFast.packedGroup 6 0x59ac59a82230415035600280cd04460ada05fc45908ae165400280af0046136c056806100da0fb40458b8b116204145c080f7170e03544798915170a1c845bf853d11ea20dc1138b7b11022d345be811114f22a04541933514ce253406f966d0f6a2bf440380cd056e088c13580bf1569035600280af169a018401184db015a01b41f6808b171603dc5c38375116204145c08b7f0f121eac5c2853d057e1c84bd880d515020d6453389110f6a200a07bc8b110c623c2045c005015e2dfc03084e709c223e409387ab057e237c4a180f70cb2039c045412791f2001405780b916c62d345bf80610046136c056806d07da139c27080c5153629f407b865916fa039c0888831011625845c3408b800a2dfc030802309b602b403683ed04ee2e1429e81270116075c986826b2349049e0028b7f024e49b2088c061000a089c47a812710c639145c340c5915e0ffc47c962f11fa074457e40b9800a2dfc030802309b602b403683ed09ce115401484e1116e104413f810500ee2bf459a8b81039e01c477a816125f22e2c32f8295053a18f486e91070d6a42da057c0610046136c056806d07da02bc5aa836f057e04cc0628277122a2f3c5e988550172089c098889114f22a144d8935d02122dac208827f160a2cf40e68cd282130ecc96b40b9815e0afc0308b55018a24545e983f90046136c056806d07da09dc5e7885506de20c445188b716d60ecc0848131017229e453d8a851362267c9ae93a70652108c08c80a9038a062a084c00500c2022c0eb80a904d64eaa062c2bf02660dbc030802309b602b403683ed179a0be40848b6b07e60ecc7d08f970ff655545e78863122623d40628bd282130afc09980610046136c056806d07da001445b8411280e2c140e68110815f0784030802309b602b403683ed057e04cc05788b11226245411388f502120dbc088813707e60ecc2118f97139214f453e8be903ce063a09bc0610046136c056806d07da0afc09988b111ea21340828227122a244c0f0822d16e62dc45b38b6d026214f4a4c87210c762a0cbaa83f514621ed459986810c5e524a088c061122a008c26d80ad00da0fb401484e1072e5db4208822d2a2e058403b8295051e445c8b783250bad0426030821507ee0fcc57c8411169502be0f080ad00c204240578831114622dc071817902224a6408680b914f22a149d1935d084604dc1d98b6111fa58bc317863515f2198c5a9413796ee23f4317863d0c6a074c57d4111822201840848179015e22dc07188a303c2008c26d80ad00da0fb413b813706de053411682f907662fb409c8422829b0dbc030802309b601b41f6827701c6078422d8457033e109c1d989c516e22ddc9d1814d11f504de5ad8ab1030e0be4b1d411180c204240bc80af116e038c45181e10046136c056806d07da04dc13b819f02222ac4598818706f24e94669411181c60dbc1d98111274a06420cfc0610046136c03683ed1f3106465b88b77085a2cca0c3c19116b505e607b8c6505b504de03080af116e038c08481e12532043408889c914fa07b205cc8911c8a2254428870b01722d5a088c42319a62cc41d98b32815f042415f813300c2008c26d80ad00da0fb411388f5109a218c08892990ac20784057827f01c6109c4e48a7d11220432057d299020602bc4e44103884e334c1fc8b48815f4a6453e896f11222ec45ae8ac9015e040a088c2bf02660014030802309b602b403683ed280e116c22b82ed05e604441a093891625044615f8133000a018401184db015a01b41f6940705ca042411388f5109a218c17682f3026e044440e87b501124a642b0802d01b204140f084e909c21fac13f80e302f2061c086cb5d021a2dca0c3c89114f24e8c0c3870f17ca5e745b7418797ba5e745b6417982f201040c390d716ce0ecc5a8417988aa48fc3348178830f0104812417988aa00a48c892432a8a437a088c53905ca1584011802d01b202b438582650cd204443ad8ab7171a336c5a7411182222c4a09bc109057e04cc26d8023015a01b403083ed044e23d443185611f8d04465978b2b163a09fc73d8b1682130afc0998111021104ce030802309b602b403683ed08aa1e2415487ab01aa313c70589e51f2d044603084db004602b403682bf03c20fb4002845b08ae20c445188b701c604444a1813706de04cc1168b7116ee109c4e293a3085a23ec599814d8f6a1eec9568b6e826f07845ad8b6105f20634550935d084e0ddc58a872b0dc504ce0f0836f0766108c7cb89c50a7a4e8c5f695d701ee18d45de411183c2018401184db015a01b41f68277022204cc0868b5c826722dc0718843107207841bd81e714f22a149d1935d19a6109c21182f302650446030802309b602b403683ed04ee22dc07188a308b22dcc5a5818716ee391453c93a311fa18bc31a92a316d1042615f81e100c2008c26d80ad00da0fb400284e70052138447a8105280e218c0848b5d17e204345b9841104fe01dc32f8b0d168a01c431e82ed051e4322086c36f17e20eccac189c52746575cb17862f0c920434586410980c2218c4268837105e136c01180ad00da075c0f0837b0262224453c8a8527464d74669810901c6109c21182f3026e04445b34137906e20bc099c3b3162a2d84598962f04462be2088c4e708aa13845998b1716da2ddc32a822316ca) (ReplayFast.packedGroup 6 0x972065c0b1018a220c0168061122e24b4274845b08b213840e087490e7e1ed43f3884711b6014c1bd827f05f63df40658b57169e214460b40cb86f621541d997550a762d92062c2f900a502c6030802d125a001405880c199ce0332058c02d00c2245c029888310de116c22c8317109622dc071837b016229e454293a326ba109c441886f08b6116418b884b116e038c451845703aa076c0e680c107d62b3421688fb2f262aba060c8a315e62aa4567842d070e03ac96e8ad2817f32d46708aa88173001403081f507d6046a058c061110621bc22d8459062e212c46c8c6d00a60dec22a97b1111e214c97e821b175502b6045805306f600b4030891717ca0be41fc80ad16b202c421389c914fa223c42980e9175902be045805306f600b40308917125a03445f282f907f202b45ac886f015e2a149ae8427016307540ed8ae707d62b0a057c45b08aa5ec44478bd510a61b645d688e518c902b61bd92e12aaa2a141df83b326ba2b9c5b7842708220734584408b805a018448b892d0e161cb4068873080a700b40308929125a00145c28b8700a61c2c38a872f12d1014e0028061005a24b45c289171716014c4948b87015e116c22c80b1109622dc5b180ad153629f446c808b0b8e060c62c40b1800a00b40308917171624a45c3892d170a21ac4378b81169a077c53c8a3f274602b45b180b1170659ac13f8b3481630014016806112522e1c4968b8510de2d344358b8103be29ec4cf886d16f602e458c8217279654ec55a80a90162030456c40b980c200b44968917000a2e145c58929170e21bc5a6886b1702077c53c93a3015a2d8c27484e1038209fc3f340af862e0c645a68b6306ea21540568a9b14fa3204447870b0e2a25a2056c8af07fe116c22b842d11f6079459a4053800a00b40308917171624b45c284e908aa138444195eb17061eec74f80531d8e3b1400280610aaa022e6328b7a80a700140168061122e2e2c4968b8511062e0c3dd888516fa138427495eb12522e1c30c8b7b0b463b12016c00500c200b415f8053124e02b45c3405380c2014c15f88d911c2022c002802d16fe116c22a802308b22e14379853d10963a5c2c382e50e2e01049f58e65010a39f2056c005005a0afc030805311b223845bf84e708b61164270830f122a212c44293e516fa039c065408b80a6018447282be805b014c030845b08b20afc47488e111b2022c05688ed109600b431080af1c36139c27093e510fe22142f980b9018a0efc5a98b5d017e032e2d48ec0818b2bb456a8af315be0dec42a86350b52123a05fcb610c6a2d4a05ccb55077e2b8a057c1d503c22b8a056c05300c223a4011884705ca279438b8f9727d6251a016c05310660afc056808b00c2139c270888506d20d8c43f888127ca02bc0168b5517522f4c5db8bcf06de39140838a79160a26c420881e316d606fc1d9839e805b001415f86f3110221fc44280ad0116014c2f9806103c200b41bd81e715062a14518935d0cfa1a0c29c80b91786065c5c783f90caa032a05cc1e119a618d431b8b49174a2c4432a8411165e038c1798426805b139c27093e5110221fc1b18885005a2fc45df810d0c6a10441ec95c51d0902be43f8885022a06242b240ad815a02bc442887f14e602b427384e127ca008c016808b01b20014135805300c2239426d84551d0239ac7608ec31d3207fcac8955b09f2064c72b939b1ce502be056800504d6018402988d911c223a4273845b08b2212c4238e7d05ca2794ac88236815b022c029806111c211540118459005a188460d408b80c2014c46c88e111d2001422d8459062e212c442835710fe3184045826b081e02b431082011d0102b643f8885081e20cc0bb8e808117139c26d83eb26f9014e002806109b6008c056806d07da014c18b886f07d6033c67388ed04d605e415f80af0266071c071808b17a62b345da8b2f06f20bcc213831f139202a453e889f29322fc2045c0af00a60c5c030886f11da008c26d80ad00da0fb415f8133038e038c10d83eb02f200141358ce701162afc5908b6b178a0bcc05c86331301022e030802309b602b403683ed00a621bc15f80af026623d4451831711da071c071821b07d605e4002826b19ce033c05f8379011607a45b38bab163a04f405c40bf95662ab41798377084e27149d1962f2bae2aac31786350cc62aea045c0610046136c056806d07da014c43782bf015e04cc47a88a3062e23b40e380e307d605e4002826b19ce0de40f49499017e0bcc05c831f01162dca05fc06100a60c5c43788ed09b6008c056806d07d605e4002826b19ce0fb45958277113e2ca4986853d234102e61bc845908ae0bcc213831f13922714054896f2746318444f890f2bae0d543258bbe815f0184029831710de23b426d8023015a01b41f58179000a09ac67380cf07da2dfc05c8ab516f62c645c58b6306fa031454d8a7d12de52640808b87011702a444f4053815a0a7405f862f000a02bc030802309b602b403683ed01162e2c07b8b87116204145c08881169a2dfc22a88f3044e23d448a890516f604c441b8e45170a29e45408a830a7a28fc99a8a6714621a0433d826b039e17ec2fa8afd0cae2df42a193b90b12014c06a80df16f2117c91640df970a2e045c3872110122bf455284550052138424e92730a3a26b44ef848b0dca))) (q (ReplayFast.packedGroup 6 0x3d42084c29d1ebd011e2788046820f205ca4d410585a614c403d93e1004e307c3c1828900ae204c950897508720c3445d81b72aae1362081c00527c6140c298847b08f21b1461c860f193d040616985310f065a046a38289183e1fac20f8815036e4d4207bc28d2da503b614c96d281d70014b6540e9910654b2073c4f109ea40da071c5e10ace499a070c5df2aa5037e0ae92d081b3232c279879b09863fe206acfe31ec103460b183a5223d033e002809f009200c2066c15f2ce9032e3be8288818b21c48b140c3919632ea060c4ab0a7d02fe2f296888173159c31240b192264cca057c5030a5e11ca056c035027e01aa045c19321d5021e3c1932a80db113c2e6943080c33fd412c8f7880a7016ca50852b056a0c7424d402f886e2512016c355249500a61a983851a29008ea8e93031a21001615f8061005a24b4494802f00da21bc0588005062e014c014837b09c213a448b86e50fc2116c225802308b2021c1fc808b0842109c1d881d503b602fc05c8853111e29e454093a314ce02b43dd88fb11fe5d5440288a3115e22ac29a8537011a212c4638e5f0f1223d4a888e76815b109c05680ae81631b9422d84550e161bf452b822f0dbd022e4e293a3139229f402983f900520dec0178061005a24b4447882510a623ec3dd80e0800b01b4030802d125a0014060408780da014c014837b005a018448b892d17da0be4043808b150a4d7421381d503b62bcc1f58acc811700a4017802d00c2245c4968bed0e2a014c1bd888f10a603a45da408780c2014c016891707ea038c13f8b4880db00a40178053005a018448b892d00da2fb45b0871505f24b84542935d148e2ddc04383f71622104457981d50185021e9708a8526ba291c5bb837b2aaa109c1df81cd15e61044588406d80c200b4496805300da08b44578005019a0b941fc802906f60be415b8b5b048a21541d9839d136a26cc4d08a7d138e33b41948e4508460e4407e8ac680db014c1fc802906f600bc030802d125a021c045806d15362a8453e935d25c2109c38a80af815e2dc2036c05307f200a41bd802f005a0184496845508ae01b45b880af084e272453e853325c102be0ea81cd15d61044585406d8052215402983f906f60184016892d09c213a448b802f0dca1f8426d80230f761c54baa88fb11fe4b84aaa88290c5e29e454283bf108e28fc9ae86ef084e08fc12081c503b6073404680af00da2aa45688acf15a6397c11140af805a018430f868e8117014c014837b005e00b40308917125a2d6c5a587150116061c412888f150a4d7421381d5039a2b542088af881170dec22a8a9b154229f49ae888f084e214c0ea81db16a22b5434a8ab0810f014c1fc8029005e1b940168061125224b4457808b16b6021c0c6408b86f6116c22a83b3148e55544e4870b14ae268443586df041e5952043c37b08aa2a6c5508a7d26ba291c210842716b60ed40ed871515aa2ac4447869501d900a60178053005a018448b8929125a2fa45f882f90f760fe40458b5d00522dcc457963f148d00a6029802d00c224a40458b5d06de245c5f883f9005e24b45f487bb05f2138427486e50fc2116c22c8029063222dc13f8079168a0904057884b10d6295c5ec8cd72cd629149ae899b084e021c16140af88aa115c4428e8f1d3e3ab45df8485051e0a447bd8e5e811700b4030891712522fc4017892d17d21eec02982f909c213a437287e108b6116418b886f01162dcc45b83d310960d5c747828b2ca1022e1fc88af11f62a849ae80c506ee339c595402f80a600b40308917125224b422d8457005e2fa45f88be105f20fe4068870b0162228c45b81dd16e614ec0578b9d16ba1d245958377011603162108427076a076c57683eb159102c60168061125200bc5f0888308b611640588b5d062e21bc42540b1805a0184494802f17c2220c029892d17d20be448b8bf108b611640578b730632212c13f802f005a0184494886b17b2014c4968be905f22f8448b8bf1000a13a427087e7168a07043df86f9061a2cac10b91c6815f0fe422d8457148e22bc045c9c52746591c47d9793168900be029802d00c2245c496845b08ae0dec0458bdf17da03441fc870b015e2d6c9708a7915022a144d893a313264d74058802f06320d6c5b88709115e598a017c061005a24b45ad891701a21c2c4418bed00a613a422d845909c2212c435810916e208b413f87e7038200ba058c053005a018448b892d17da0fe400288a3116e23ec5b887b5148e070406640af80c200b4496891701a21c2c0298bed07f2220c1bd800508b6116422b831710de212c45188b711b22dc40578a79150a4e8c9ae88fb015a1ed495682b6815f1154447885325fa2eba056c421084e0ed40ed8aeb07d62b1a045c053005a018448b892d011602bc05680b1018a032c0678b61162a0fe406a8b572cd218ec53c81d5039a4e8c56a8af9030e10444578b4a81ab1cf421d8b4e819f220c06580c500a60dec030845b08aa116442a92e1150a4d7452380cf10d6211c636884b0dc222dc10781bd162d033e06580b1018a014c9708a8526ba291c540899310aa0dec017827f162e2db410b81bc805f00bc011888300a600b40308917125a001427484db08b6115422c84e108ae1f9c18681030e12313c0e6823b11b631b4602828900da104457a8b07042e) (q (ReplayFast.packedGroup 6 0x540430543778a0e5b4a11cc0b729e2182a104c8e927c6012c2818437195e567434585e30bc249a44a29445041258ac98f823886eb14a401081bc86e70d0c416852b0ef10dc67558c44860f0c1c76f436186c23e3a05ec0bd29190dbe36a96c486d73bb40418f0c86cf0d9c7764369811a3d421b3c08d1ec10d96b6c85d922c90d8e00e93ea86c3023c776435b81123c1a1abc32508ea4b1c00343519bfa020c700434f9f2e54c477d424980d20922125d6730495090627e8240869b1294248418389fa060a06fc4fd01bd030627780c082f312ac0bc4105aebe0412014c38900510c8627d832084c718bc131423b89fa08ea0d6d43b0359031644280c4825f0d6c097434b8bce539a1a4cc8320d50d1e2818472818713f406143458fe2106a1a1c4b509d50d06032883a867f13fc616412f86ca04ba19dd4fd1f4d0ce617f8fb8866f03548cb432ba3c219b48f24039807a00e4768412d834604b2194c67f0ce25cea193c4691fa50c6618c8f96863b496c01842e18a520c7417043218072118a18fc31f1ac2362218fc31f07820eec6b2431f9a9a0edc6a9430986123ba218ec419082a1f9a18cc31920e2056c80e431982ba055c89c431799be3bba0c4d3c103110c567be80911e9d0c4e7c38f7d02b63c5a09bc097012204da188d1b10cd2374a084c4f10211073e0e782fc861f5c04849430b8ce63c0a184c08f1f150c1e0478f808607023406a42ffa6623b7a17ecc3f00ed0be625780aa85ef05242e9855518790a261448291057d0bce13b8f0085e317340ad8c3a8547174c61d428985360a2429882dd2da601ec0d187ad05450bb671582eb9c2e023c6fe426184c23ba2144c29105110ba60ae969d25da51a2171d23b0f650b7e2ab855113d50b6e09f908f212902ae35884fb01550b16b3c85950bc218aa161c08f1db90b06b4e92ed02110afe14e82b784aa0b1462380911dc10aa678b808f1da10a8e14d829f85ba28eca4e92f928250a2614e909284f3024406a42779f0602147aa42739ca247ea138c4ff28e909ae2c181d884cf00dc01a912284cb068c06642638cde1502130c2591dad097e04f8030802b25944c2801484bb3f347c182591ed9096e018854b014d04ae012812a84af140c025820484973c640ae8f22849329340a38e74848b051c526422f8e6a0c5411742438ae2530a120c5550d5a118211fc28b01223b6211ec4f10cd253aa11dc5d32ef9077e3bd81de846f59e46f042338aae1544267422f911622244d541ad8a624f84984802700b2068c0d6841e845b0a3477d422b812a050405b42298d16140c0b285e52ab618a42b3822791b243ec4254223803a1f4207dc42f01f503a640980e88437179465740e985a603a4a544217894a3e1210ad6790b2a178431141d79476075c81141d993be288424686410dca0762102c5310206081425f42139f1a1b247c5420b8cd23e44a0d8f88840b4f8c35f86cf192611fa0ffd19d28f107d646093951e0d07ce3c1819683e341940c641ef8cee035200ac03b02b60c9400a832528c507b64398db283d30d4419a41e78a0e1e84b6941e58f060b2cae841e1919650e468541db8a5a076a0efc5e90319077640a92be83b717a43c0818c83b323e43f141d7832623e432341d5893a549a080c1011f21073628585df0a5e06320c5c28d1db5061e46580450a0e374423d854f0d4e502433c418391964fda092c54f0ab251247684101883a3e92078c0672a69035606a8f5281cf408cb688a3a81ab061c0418ef50306035407380f10a0603da078c1831aae060c7ac80d527c2009c29882d300f603c47af92bb03aa3d740c386af051a307c08093f31e9e107c382935502ba232c092941d196103c6073818301aa061c04180f10a26075427a8f5d094e3bd44078777054614143c49427039a4aec9f08f4b26aa007415380c90f6618440c541d59c1e060c06a80f1128e041419940d5830603540788332800b001465941d3800a330a0e8c00518bd073e002947281f3001407c41cd800a4b8a0e3c0050925070600287da837f001453441bd800a505a0dac00525b5067e002959e832f0014ab94191800a548a0c7c00525c9063600284ec8177001405d4031800a00c2073c0e7030e3d44507808f1e99039e7af80e7054e060a0c4d1bb2371039e07380f1058a0a8c7af40e781ce060c7af850901e20ccc07b80d481cf3d4407880e70306144c24f81891e96062e7af8f4f1eb20ccc0ae80d52d3a203c3bb93e1284e3b2c4a94189852240ea0c3c0f11da9060e07882c482f315546d58046829b13cc3fd92c481e30a3c0784139919604e2078c0f1026d04f62e68c3a82734ffc29e93b0826f3bd40448f4c82671294b9341318bb25a5a093c01909a6262c10e410d8ffe232c18040f1851e03c4086811b8a0e03b208ac7b70f2d04262e686690c1103c608682950532011407881090f12467c7a68f611ea63d2c3ff844f022a3d6497f951104263cbc08d8f5d103a09d438386e704b234da08dc0671e9e3d2c78983250eda383c27989471eae043c7b1811b1eb61764400411b815e1a146d98dd10d9a1d443a6833d1ac630042e18d5e822b113c3ff82951e960a647a79315026a011428384f329d2232c5258a4f14a25d644b389871dfe3cbca898f1300760c941e682f3002a518a088c49d0d35043608487890082) (ReplayFast.packedGroup 6 0x6a413e825b03190786bc287b703c1088614a800a817b1a2c05e42099b6230842e28dea8017002c15b41d7893a4f1c79084b11e4d002e005832681f3091c695400b805a13cc3ff835b01f2023c8498ee30cda082476f844f094a160cafe89f713ea4eb44ee89ef2976013c00581d709aa17342ec879b1dca3b4c46085030d165ada104c66d011e14548b694a100b6068c15a8ed300ce176410484b525364664b0683610dca289c53096b28413023c3ff827504c20c2459384b1068a52741b040f9805a13cc3ff835b009603e4367808f21263b8c128866d1dbe113c25285832bfa27d44ee89ef2976013c00581d70b9a3b9434582370fa1075e28a834503ae0d82103c66d0cd23f5207cc02d09e61ffc1ad80f9097e023c8498edf06123b8cabf94110b060d846d3853129f2088207cc02d09e61ffc1ad8515011e424c184916d1dc612c40c981a30cda57f476989fd13ea176453089ef0c86160402980f906c1080eab8906d0211027e345817d086e00bc656959c805b3f3c04f8365005903e6294805b073d00b612f8295005902066828d0f0766345a016c09f04be00b402580f906b500b6770835b013e00b412f837d04123e5c7e9868b0102081c7138e2b196e3c7c0ab80352c4a255c4b3895b0faa1404281804b00b60b840188fd101261db4ae782031182153cb5b80b71e760eecb1142099fa638ac713820886fb097c016835b06fa0a4c7cb8fd321263b847e4815d0b9a018c0bf852b00b60e340048fc70cce130cb8a8386871b3b845378387873e3f42100d3bf0402036a1bec35b013e097c02580f99f7212fc04d8fc70b0603e46d34371893a1222040c0811e01097e04f836504bd0bf60108cae84bf00b412f9317013e09d412e802d04be141c17e837d0f423e5c1b88275239a0cdc6cd826304e638f429594a10be20a040c6437da4f21e847cb8371919634f49918db306e24bda12fc2fd013e097413a802d06b60acc12f817d189a140c7e98ee1195e56742f2856f2c09097e849805b0a563f24849827504ba3b847e396ab1e3e01240ba8079189a09f40a3825f1e750bf604f825d04ea12fc04d8d2281f3166c10380f8805f1a2c474802e84c720d4b72417f8a0213f4838402d813e0d947aa835b013e0adc0bf8263008a4c54a8892ff030a043c1be8f97083a0bcc603852b00b600b417e426386b6027c15b868f04c60a5413a825d1a5905fe25f8dd12cf2026c1b28da702fe0e1c9e3810f06fa30421c3c68f04c636c21b2c7fd1f990cde35795ba82ff0cdc2c191a0813f0d6c04f817f096a37441b28391262e12d46e8854f0afe1a9c7e38fd11f921fcc3b684fd0f32294497582050f423e5a1bbc045181e067a1b2c4b50afe1a9c6e88f5507223f1c7e8866f0fe60d949d0810f1e3e03f4610861b26290d9629087f31eaa3f1c337868f1f922f2c5e485cd2de908162e684fd0cce232c302417f813e0d6c0bf8fb9040a4c5c7e442059f8e13f498a8eab026a058478f95bf1e76284c0339775071a3c020bfc35b013e0bcc7dc817f25fe08120bfc51b089e4c5409a85070d1e3f242e684fd06ca05fca898f971e76232cb6980672e410d9627e8fc71eaa19bc0878f1f01fa56fc55e838d142508167e38f550cde3ee42c1851b008a3c7c3cf9764813f027c102909304a312d463d83872331081604f84b506b60adc8498717064e0bb4a50916d18f6466494d82b504a20b640d181a92d821b942cb93d311322104a4a89110d1607ac49e8365118208148379079205241c43f985210eda019c27e8377286d08167b68fd11e763f2401b87f30eda051c9464201a64e034a04fc35b056e027c36790930e2e0c9c176804b1dc23ee47e38501089e160c1008fc90a064f0c3e88113040a3c7cb3c8f971fa2055c3f9876d193634a4b8842019dc214040318fc70b9a199c1c68a1301be5cca05ec8c12d6d027e15b835b064e0bb438b90931dc23ee47b680370402012404f8fc90a064f0c2b781770d161af43668ca2813f14040318fc70b9a199c1c689531426589406f8135028e3e5c79d809f294e068c96f84e3021602f21c6cfc70cce17342c1851b13de3494320971f1fa108067e38ee11e3e5aac7e482b302271a2c0be843711d23a4c1008945072a044a1bfc53103790df678f80fd81fa3f1a1bbcb99158a17145f3435b9f123f2c044837f1fda3f2c044837d06b60e1478393170f423f8414a8e3d1e823fac3ff8275071a3dcc1bb8b270d5e5eec7f743a1806a3c92170c52b00b61e0c51d839f037a0b8445c439f852628ec16e902321ca2404a5683ae873b419464b43938afe37448cc869d28c90a16142827f0da606321c6c2591ee5089611281ce86b70d6c7c4438b8aaa19ccaee815b2b8d053e0a7878d03390d6e7e5835b01120dfe7d780411e0d0d6e1ad837f1f96023c98b8ee681eb140c07a8caf086e1bcc1a1435b9fda3f2c1ad838b00823eba1c5c38b06fe3f2c1c6835a872312d437b85292bc60bba1c6c7ff0f423aac71e9315026a0e342648fbf1fc23f5c7928ebf094a19cc1c7c55918750e3602284b5181e15fc6e88c7b0d7a1124062438b870a3f2a1c3c04b040e071a1c2c08f1dcd0dfe7c4837d9f9602447ad419f8a0e14ac25a8dd10afe016c24c86f518f603140cf85450df64a6cb98868f0b2e251414c802c86f73a8cac943798476))))) (q (q (q (ReplayFast.packedGroup 6 0x14aca50819f22d9045698a81851efa0114a8880d52e1a3e1479984a502390176179835b0a2a03d401680d700163e44194868f00ba3e1c2e6809706ee52848b6827f03263d347c296fd0ff612c4a678bcb179236144fb89f52ba604544f7969080bb141c06a81372e1a3e142c1805d0fe2053e0768f8e81eb002c07a800b01ae025c7c140f580823dfa06bc02d0016035c0a7835b001600b407a80d6822b4eb450a88cb022a081207acf830cd2173427987a1262a3df409a88cb0c12286c3ea93dd01ea097c7c7414fa62e3e1a089c49d0a760c0207ac6690b9a13cc77c87a1262a3aac7be813502c23c5c4658f330c120664b4940d786b6002c7c8802d1f0603d406b91e306561a2c0bd90bd1c7a4bfc8a8912502263df40a0825f2f9a329206bcf8301ae03d47c3802f0a160a547b28e4906ea3e3a07acf7f0082113433485cd09e6145477c8f85005e0194686855501ea0aac7b2803f0d6a053a07acf7d04125dba06bcf7f00823e0477c8f8504425dba069d3eb1f0d027e257824080bb37840ca94f918420724675402d805a0ada017cf7f09563e12016c00b1db2034c016800b108e3e4406b805d00823dfc47484370d162504017959d02fa140c07a8caf2c3a178c17e81fa80bb00bcace886711d210dc3458941096e05f40e1809f022607f474981a50752453c44c85692ad6522402e87dd2679035e03180d305e613cc1ad8515005a002c4238311212645b47c382071f0a064c0d185cd1e66051c06b82a9039656fa06bc1eb22da05d402482c701ad07ae3f887fb06c24a6c18440d782ea0bac6528ae9187607ac1a2854f01ae0d841969722858f45b424e853b18f632949df8eb92799034e0058ed906b60bcc016800b1f220c4416380631f2210dc423909305d60c1c7c382071f0a113c10b85cd068a0d8495d853128965c8c06996ab0551034e2e6817500924dec085832d065e034c0c98f33012630d451595cc862312f47bf42f380163e0a163d59d0ade044a12dc9532c4900b60058f9106b612f415b8f83005a3dfc76c909303f20bac34584f3108e3ccc12d830722da064c9cd82a9196e0aca12dc5d900c6140c279844f2da60d843b68d251a52292c15494e5250107e6345944702ca068cbbd81f903fa10f499641f7806a4282016ced9005a3e0c2798f7d1efe424c7c385cd119619a40ae80df1436284c50e87d513ba25747c293dd00d63e3c000929b1f02085ca5d402d9f063b6428a8f7d21263e1c18485cd0cd21fec06f802d1426127425389ef2c1a0c1a0f0c7ef14dd00b6465815d0405002e00581f71f6607dc005802d04a6096a016c02d03c207dc005835b04b60b1c7db92ff02261a2c97f817b052a38f427987ff0a2a097c2858f931e363cdc7b48fb502820c94033876d15d231a43599564858f096c0fb800b2179096e0fb800b1f51070e0be868b11d210dc0fe8e93128210640e141f780820b1c01684bd008207dc12d835b05c31ffc13cd2ff1de2419c78142739e625cbc7bc425b811207de02082c7008207dc17942518eda008a0fbcfd3005a01041ad8f01212605ec28582950a46019434584f9089a3db47e382211f720dd47e887f30eda55942a78022818312a4654402d801600b47d981f7005b002c0608fad04b60944060800b04a60d6c12880c10ffe002c920802d217a3edc13c8272853f1274ab842799c7a3cdc0338e1d1c3e173433487ff0a2a097c7da876d04f23e9c295805b294245b4978861705aa064c0d488f9278a4f4c44c8fab292a24f40f588c10f36558c5258be7158a27bc2d896b084f3113c2ee834484e709d408b8f69066e3ec2060c25b04e6010412887ff06b6145404490b521f219b4255972d018109ce128835b0ffe3434020826181123c0a128c00b04a23ea212fce3d05320a7a128c04104e6094412dc29500590946016975d06b63db41048fc684431284ad342098aaa547450c8204805b002c01682c3005a1ffc1ad8041011e02248058d0d20110786016800b011e12f476e402d801600b2086c7fd066d00b625e8fa880170784005802d021a073c030410d83c2002c1ad802d021a082413c8515058e4c547e18fe51e52079c09a86690b9a3fdc3fc8fdb094a0e3a104ceab04f10786005802d2e1600b4005810d046e09a20ead2eb02110436016800b00c3023c775400b801600b4030810d039f4c5c13c410d80c200b413c835b005a002c03084f30a2a4c540b08207021a3ef47288f3f089e079c03385d91fce5bbc0c4c1d50689043698a8161026a1e8427987ff0a2a173407386a7039e113c086849d0a7e27dc50a93ad03c24b3c6a281e71f45043698a8161026a1e8408681891e6a079cbdd8fa2839f3e540618f3881cf15fc6d9854f093a30ea030c0e700c2002c0168045026e52848b695110a56016c0cfc27d039d039e005931700c300b4030813700c2002c1ad802d0f42039c72884b50b9a06266a29315026a0432073c2071ca21e843ff8515011235147558ef11e063c242ac84b105e1018611084810016011401687ff08ba0d6c607823700c21c2c0cf84b503121a442bf8dd1233231ec6d89441264e37ac1048c21070212cc44a4061846e016c27987ff0a2a09d41c9849d06221a3c5e48bcb0a7e34b44fb89f52f56572c4f785cd0eda039c030423780b614ac02285071c7a3aaca50916d0502) (q (ReplayFast.packedGroup 6 0xbc2132c52f0719096e4658f7c847f145414f42018c2a51142b9839d28a1066e25a91990afe1ce4016418182ea012425a91990df631ec8c38201065a0602065c0550252151ca7080ca830f45b4a50852b00b6015416a97a70a8e5432096c7ed005901b6132828f00da211c0968143051a035404693e1004e0b4c298807b25763b6c0c38395036e06ec082841e830f0a24775943514361f5411f8105033504b60c3806d025a00341b3412d851a04b2124c037028e0c42119c0670a2608ca096c18700da04b418185f30492018c227806d05920a2cb648ebf05823e8c7b3803705223e84ae9825a85830b24b64828b0be6092422784f10522075446583171ef20b047f7431780c60d0469380371ee50c0e7768edb1da60524033844f05925b247738d2701c904b60c3806d025a08f603181a30a26113c27885f305920a4403d96c909c6529c12581d5047a3e8c78c86ab0eda52e4a21423d919608f47f78f2b0b9a19a4689423d80c6349c1d0834083ab018c2898ff71fda035c7ed412d83463bb476d82c9052201ecb6480751dd6138c77380250f72232c0968a51026a0752119c0d71dc5061e03688471dbe061c0a18302830f3b7c7e2828d030d04463b687f10ba65d640888344830f3e5414582911ed63f0c01b834080db0a3c03640f9893a061a036c38100da0bfc07c8669062e08cc04181e51e0d08ce0f28ee681f30a24278823301063bcc78585d301f108ce11981e5062d08ce7698ecf03933b9c0998ee283370e7c1cd406d870201b41998083039219a40cd41c981060ccc0e4819b83363c1a0e4c28901063c2c27885cd01f303e40ae80df143a2574145837880db3b7c199806d0cd20722036cecf0a320ccc1d482cb051a01b40e4cee70337506c18b406d85123bac76795311196204c028851900ca37dc6fd87b509e217341d9853b1dc601b4a5d8583039251fc3b7877113c628540cd8a25047a1904119951a876713c41a68ee287533ba4253828b09e20a241cf853f13ee4eb41cd818a87030e041d4836b05220ce40418ef31e160c2c227975913ea1fc404184f103863c0a1d4ceed1dbe3b4c1488eeb075e13c4227975913ea1fc41d6438187520ccc1c0954d06d6020c778803505223c2c1a0920b069d0ea61c08eed1d9e3b7c199829107520ebe3398ee287533bac3f884f1075227dc1d6c1c31dc50ea677593ad24161ee4a9843819cda0dac19c838100c6020c78380d71e050e061b58ecf1dce01940288ee309e21294263806c84cb0994a1d8380872b3b9c0468f5a87030a3c1c042418ff612c41788f3504823c621c0c381108e0a341ca836b069e017c1d683a901063c2c3fd8f08875b017c1d6815d01063c2c7848f0309620bc21d6cecf1dd23b8c28c84b1008e27dc9d6828b07350ea6776805f073f3bac3fd8ee887373bac76b8ee91196329a1cac28906d50e061478380872700dca7d814c836719dc0d9405d80ba212a1c3c669279d0e06423828d069e0e041c380831de200d41a0838f85223c2a1c3c34f070213c4768815b05223bac4658ee30ce615641c3860c871b17ac02a438186660df43f8834f11960e041c68063010629bc77993dd00125d221c6ced31dc619cc1c3823a87070a2c76b4381aa9a057c1c08063010605741c18f06870355341a887f11dce3b8c1c089f7144255c463e849d1dd217bc0c981db0b4208141c3d3d50f710e0e33488cb0fe217cc6938ae915c22bbc496868c87034eb43dc437d85220dda1bcd69d1ded0dde78580831dd50dbe02490990f2a0dbc06d4365a722076a1adc52b00b631ec24d84b52b4a1b742ed88452f4e0634053846d0061091e41f9466814315ac05040ef897e03bc2bf41db8a2a19a4b58414381d206b202fc1db0a5212d424a805e8213050c08441db902614b425a82ef0dee12542c98591048e1f849bf890b254250ac3b140f9851a0d3a02fc813096a017c07c40c5896a15fc35e8dd10a0e0bbc1c881db01890a7e334916d032651dcbb8897b0b0227ec14f8c7a8677483ca024265851e3b74145884704ca3e4c7b4803706763ed41a0832e86774e2c1ad836884cb0a2c423808d01063d447b48efd04ca0cbe1488fb284cb0d6c7da80370866387c278833b288601ac78d81471e6e068c132832f059a0e8c9bd433b8fe2145c278895513ee3eac3398047038650ec19d435b9c3e52a40d643418fe229ba19bc8cb065313dc35a951d0652276426a89bc86572044016432989ee56f4a8e4311aeb2096a184c50318a5086e281821a860316dc05b413d8cd204f217ec6690b9a039a179c56f2e350bc6465867303950086010931a85d719b418f42c7867a58a419a8383106232aa135c32502ae02ca12fc8cb1866342a120c4b1030907ee2558555073507ae41182891041072e27980d909861354af7853e82130664a3b95b9021107262e6826a8387144c35441a58a321454806419f89e6144c24f96a12d2906564ee862d28c21f220c2c6730ab2174c0a18c3a823b25741a040f19196113c2e980f11292277c5098378822b1a240d394ff02ca045407981fd1232197208ac5df034e53fcb5b80f31b2503d633482f0807b00f40bc40d78cda160c25284c7089e173445395cb13be288424387bb0c810176a159602805b00b40058f8c805b002c1ad802d01ae03d402282f300ba544408a809700b6) (ReplayFast.packedGroup 6 0x255c78388c112ce177c343971c80e30d3c42387f10eda0d44039828b01063b5c7698ed1064a3b8c04180510e161db43f881c5108e129405a8eef0d0e10fc40d804d067a356c6aa8071056a0bec13f82310102353c37583992b4101c640d843f061a34fc3ae807101f606ac6674073a78e1274085401980320a3c3da88471dca020c0468f0502a23d64298930928964aec01380e90346107a00cc28f00320a447f240199dca3f9c7de828b1ee200dc0418f05011a3d6416496c91fc21fc427a8063089e3f5410384a503860d144fb85cb0bb2255479f806b294e0a341254011851e01b442380112bb60ccc0d880191d9e017c2948f0305163c2425882891e161fec27a850300e63bc40c08f072bfa27dc4aa81bd0bca02b2039c2891e163bdc78484b10ff613d4a23953f1de63c1cafe89f712aa597c11640198362020c28183751ddd0046423806d036201cc14880a9002250ec78540118032004405880f928763c3207cd43b1de23c0c78484b10fe213d407c8f072bfa27dc4aa80ff83ee08b207cce010a06149c14583471dee5a9c09a8a2281630064008943b1de23c0c78687f1059e0424783866d051a3c343b68ef7006e3bec0ab8f0f01f24a32039c07301060392039c06f00da06c41998083108e01cc7738eed0eda13cc0588ee91dc619b425896e313ee4eb40a6838281633b8c42380731dce3bb40088ed11bfa02c47698eef00bb059407f86cd0d16017207fc4b50a0629c4391960308f615b400f88ea816b3bb43f884f31dce57f44fb93ad0cda3b6c9ee80f91ddd02c61678ed7096a02c40c5809500760c940a08a7f12f2259c05b85bb016502c62ec866d00ca0d145c8868b1ddd01ce77186870bbe149c6fe87890a0602c41a3862311c23bba008c073002250ec1c7407380e602a6a1d833280e700449d081772a7e50ec27987890152075c9e18f0d1c023c247818f0701fe1db4afe89f7275a02d40a685e30bc2511477b4019a8763b3a008c06f06660044041953f02ee4f0c2b78dfd1dd60a9c36886c106de49a49df88dc802301bc19993c30d4e02a49d081d7288e54fc04184f30f1214640328dfb1bee3ba47718ed31dda0e7c773866d033217643b695fd068a27dc4fe89f50032004400b8451275a25dc4a5895f13de01cc09195d50c8a190c15e82bb11521f0c2c2822e8367081c7f041b1836250ec78241b181063b92050c0a10401065619e856d03d9064628185e506fd06062ef81bc823f1304960919918f60d541a994b282231a2c21f881b00b644cc96096eb11325252085c4f32786042c35e86cd0faa49a44fe97632635042e9e181770d7a1b3493480b4814f466497a87228063016c2b380a70b2e00c42388c7a8213149c25a8495021102c634385df0a06149c1a3819103a65a9c311859102fa23bc32d8dc30362078c0588a72821312d42818527068e064423c8723003e0d2ca1540f99182206c06c40b58a0615bc9e180b50c5501761a185030c52189446c856700b9036621f868b12822514a489629063d032634588e505e501b60368f7f0192036408d82891f1a3be407c8097262a1e8409a81611efa3ccc46585d3022604247c0810b0fda14f411d8f9114261a240ca410b85123e3404b931502c23ccc3d08f7d026a174c465811305e23e12084c097262a058409a8eab0f423be428c82891f1a211c7c280c504823e2a07ccef905123e340848f8881b301b40649093056e2a1c03680c905123e24096851501f23e0484985311db2036479981470ba6527416e802700f652dc0c98397023e25ec4fd824881f301b418780c881b3424c298939f056d03260368f7f09e23e3c064804502164c5409a80d91e66019c2e9829d1f1a1db43f880f91f1205b47c0844f1a4a044452581ef0f361e8412d416d8fe21db42e99315026a145c278916d2266064c0d9940501ce292c61340f989e2145c022829d1f1a1fc43b68067262a04d433482fd02221a9c22792811f020cec52540d9a62a04d40858f8f09e238f40b68f4d062a19dc14e8f8d0eda1fc407c80d882173e3c04b93150f4204d40b08f7d1e66174c14e8f8d1196044c14f8f848213025c98a87a11d5605847be8f171e66232c08440c980da3e3c28b8f7f09e23b64031909301923e343f8810b1e66174c15b818122663e044d689f704933e1410b804683033e3c76c90931f1a042c79985d3028e0adc3f8806309e23e243348181055208fc7c0844f1a4a09241a28a131eca127425386071f16153c33041819f123e3c7c6814700c6145c18186690eda145c278884722da064ca02802d1426207411d81811ef9042e8498ed91f1e0adc0d1916d1f02042c7c48a392a9a058c1548f7d006a0d02085c2c11db103260368f7f21263b647c7851709e2211c15b831104ca3ccc08582a92a8a007429785050a2e385c2f988470efa01542f39521019211ec24e82e3030a3e12171c5050fda0b8a085cf3322663e04aa2804f004e0074b6481af037214bc28281df1c2e1df414b805524b23d942f39521021633040648175093a51447be86a52cbe1b94a408952862301b47bf90931db23e3c28b8f8906223ccc18b835a8583145c03182c086b7145c0318302862f19a415b85f3294245b40c981a9062e0aa4bde835a862f30340c34311856e3b640318517034645b4181cf810583035c7c2429f8fe2))) (q (ReplayFast.packedGroup 6 0x64029829d1f19014e28b800f1eca01b47c380191efe00c498b8f4d008a385c42384f30eda1fc40298f81089e4bfca8882991e2e3ccc7be9713012a3e2429783471ba236cc24e86a72502293c3ea896713fa5d1c10f4053801e01b47c380191efe01147b2803100b601c49408a4b13e24bfca8894a100a609f418e40718d4e1abc2bf84b51f1500c600780711efd00660078f7f00da3e1c28182b7003200c403a8f8905123b640398f81025a13d47c282172bfa02d619889f480e700c4b8080188063003c0188073052e3e32039c00f1f1e006476c8f7f00da3e1c3f880bd1f1202d40398f80816b003c0368f871efe3b6400c8f8f017a1e2401885031a62029a018c00f1f1e02d40188f81001e01b47c38ed909ea00647c680eb1f123dfc2818f852822084c03987ed1f22239417a4073801e3e1433684c7042e113c28b82b700323b6427a80631efe01b47c395d90bb23ccc0fc8f908063003c0368f871db213d400c82b71f1e02d47c680eb1f123dfc70b88470a5652848b6837322c201cc0c981a91f1600c47c28f3305521fd424e93b6816b003c0368f871efe3b6400c8f8f1eca02f47c484f5056e02d47c0844f0eda1fc428b80631c2e211c7c28217282219b4afe8f8b068a27dc08585cb0bb225541548f3308ea03447be40bd8fe2145c15b84f50a5e1e14b64953f22c223e415a82a92846298c05640b58f12016c29594a122da44cc8b0819303523e24799939b1e2e4e849e1826325ea08d2058c50b032e1dfc294817b28f21a1c9ca84df03a2164407040a7903a00b2043c4470202301a041c21128c501d62ef96c903821e12018c52b27e200c405340738f464f1a038c019008a003c03680d3012d00d625a849506860dea00cc00f212500462818a3305de12d400e888508f246741c8400f851e01b40078fad108e3b740088fa7011a020c7a88efd003206b47d380191f4e3ec47da80831dfa02347a884f52d1e3ebca088faa8033020c77e808d1ea2387ca548fb5065e02347a880831dfa5a3c7d78019060a3cda00cc76d0fe2113c27a96df13ea01d47d54011801e01b47d688470022576c007938c80233b74008938d06d244cc08f40119f6a4e340b48f5102223eda007c28f00da004400c8503108e01c407b833302860a241bb800f05fe027401a80831e123bc425380871e0e3c2427980ff0ff613cc4aa89f72bfa3c0a01ac00f05fe0a241bb84f3073e021c05a400f85120ddc17f8073010602c47788073006a020c0438f0706a2204c27982cb0f060a2c77b8f03001e05942f2828d0056028c1a7839707564a8419281572a0e589a007c5830cda1294041851309e61ed477980ad0bb2254c4aa82d713de587c4fb81d90c8257f400787e90f1604ea058c08706a2204c28193c70ade4f0c0bb87550d7a1b3439e942524d24c6c315868b2aea0b2c3f140739d9e021c773835110263b8c0998ed31dde1a2c21f804d045101c60368011003201c403980d506ce00340b54073802201b403980b105223fda058c06d002201cc00c807101620394008806d003213d416496c9060a0a44145828d1e8a3fb47bb8fa12cbe254cb0f84c71fb502c61488fc280e70064038884700e501d633681c280e713cc1648305017a01cc776828b00ea3fd425380b1015a027479540b18ff65b247f784f312aa27dcafe8fdc80eb3de41828f4705925b247f785d909e60a347d1965f12a6587c3b580b11e564e6c16b8193072e4b2403a40b1a78e4f0c3aa874d061a10fc7fd4073817a39b43b680e900e602c416496c909e60a2c7ba8f7328223dba058c2c92d920c1414680f901b202c207cc4f31e8629341c940d989e6587c5258953029a597c7cf40b189e63d047ce80b11fd501ce3b687f1089e0b24b64830509e60a2c14680d91c263dcc1398f6700e6254c0fb8f1481b300dc3b687f101f2293479a8f41251a23047a4881b01b219b479e40f98eda113c27980f92c3e34a452589532502597c35393c31e3103e601b80630eda1fc427985031f3a38d4b2f814500e6254c4ab928d1e4a34944b388c1012a0c942e58ff1016e1a2c9bb40e98eda1fc405e82c92d920c142798e6d1da63b9c033961f0bb227d44d689df14b203a477484a70dce4eca074c3051da6019c05e844f0eda39b427982c92d923b9c2ec89f312fa587c4b18a4b1bfa0a2c76b87f100e63b440c580950076050419294e3016e4a040c9854f0d4e088c03a40bd860a13cc7368edf1f8a3ce43f8876d017a3f041458f6b072605141468f94817b0c1479c82c92d923efc2ec8e2309e601cc78e939b05ae064c1cb807b00ea1394964407180e20cca05acecf1dc60d34773407180e20df2040c0831e1501c6038828d06d613cc05a82ff01023c2478194111e1e045478340818516020205ac36b05fe0d3c145876d09e602047678f091dee3bcc058c145072502063b680831dae3ba40a6939d184901c61b5876d0fe239b4281884705160d440398071051a0d3c04080831dee3bc401b81571e1e02f4946408186723b8c25280b5022a3bba038c8471cda0dac3f8876d05160d440398339089e13cc281807102fa02047678ef71de63bc401b813f1a5207d494640818672020c76981c906123bba038c8470fe21db41a88073089e0a2c2798503069e01c47678ef71de63bc416d80372cbe34a404a8325251a) (q (ReplayFast.packedGroup 6 0x3bdc1558efa80a7007c00182e5008209a2018c003003e0b9425e40038512000c14e801386c20b9400f4003853a000c01880530026007c17287f9011e424c51e80eb1da202947734031853a000c14480531cda117400f82e50ff2023c849830701d64cbc7698ee700ce176477184ef089a19b426395d880070a7414480531cda004c00f803105ca023c1838ee500063b8a01cc1a3019a529c0af83ab09c61f62001c01f0ff205e4001803901ae55341c2401381aa0adc199801302d500c6018801f011e3b947718053003e023c3fc82891cda05e401f82ad1dad00c614480531cda117401882e50ff2023c1dc932f1dca3b4c17b8ee28163022400f40a986ca55c2029c29d00a500f6781803d1de1014e00f82e5056e007c172828906c20a6c00f82e500a6424c075808f22da528429582ed077211a404cc68b11ca06a477387891c160a240c782d524b2178c09493d32ad624fc1c482eb1dc5014e029801f05ca1fe4047909322663b9c772916d03463b4c11f82a902ea06a4a5082ed0f12382c193843711ce5ddc196925880a7007c3fc82e50902023c84983b922da44cc6fd8df71dca064c0d18ee71da63afc017978100ce19a428b84ef089a55c409e820305ee57644fb89f50aba154c029408dab2e34ca00fc031051a007a038c387036500c600f800f108e00c4038828f0132035404683331dbe00341b382d30a6201ec0db83950ce20a24775828b020a3b5c1cf819e81330a3c06a808d06663b7c006836705a614c403d93e1004e4aec0828081983e107a038c01f00620a3c0544059852a3bda018c01f051e003c00f807100b200c4040978101320c1405e4099810212ac0b285e52c223f7a040c30501323dec773828b060a3dec7758ecf01020b9a04cc305013102968338ee2813317940b296110ca1016600f828f00b1025e3b6951f2501016600f800f00b20a4404b4073828a293202cc031003e003c423805904f65e04039828b04f63b3c7738ed7010339247768ee325d24c044fc878909de0884afe8edf141a0e7a039c27b05163b5c72481431dd90166018801f001e211c0399781001e211c00f803100e6127c02c8fc328760202039c0e5051613bc22691d7052250ec7bb8f451f863fb4b74965f1fb605144a982f92dba3fcc26381051fed00c6038801f001e01cc018845d051e5a3c05280c7013202c2052d4ff014a1a1c0b2954d0a1202fc62b96b68163031c7754073803e0a3c038801f001e025c1448073069d00c600f828f001e007c018827b01335e041c18e491dda07947774031803e0a3c01840738a1244cc9e487852d9214bc0dc841703be41a4ab4403180e2007c00780591e8a3bac0a280311e5201cc1458f7680e73bac277969d12ae4c04aee8fda80633bac22e8031016101c600f828f00b2007c0078099012e01c40698073017a3b3c77381a500ca5e047758ee30b9a19a446584ef089a1554686820509ae1e2c8844073801e007c069845d03464a7c98480d91dd63b9c9978edf1dda19a43f8819f00e5036600f81a326124a7c007827b047a3f0a069c09709de5534b4780c71dd63b44465838b1dc5031e22e827b0163308c7bd4097993a3b6a038c00f003e016404c845d089a01c40588097095a02f47758ed3265e3b9c7748067005e349c5068eec817b09ec04040b1801e007c02c809900e21174287844d01623bac7698ee700ce00bc69380f71dd902c6007801f00b2211c04c807104f602c40a18ff68163003c00f827b0f6a50ec0ea8fc281333b9413d8fe480e35a3c03840979ef63b4c0178f7b1dd604e4039c28b05cd01c622e8071184609ecbc040719ef63bac7698ecf1dc6019c28c807280b30a4400f402f9cea051c45e401f801e007c0388096803f016404c802f1e66003c97f95111e2e007ca7f8f89053a04b48338f84805f016414c809900b2003c0178f4d25fe3c5c3e38f84812f010404b402f801e1174017800f1efa016404c92ff1e2e0a547b2807100823be47c68141012a211c72492e91f1e274400c92cb14fe3e2204cc00f01323e240388f8d1f0e04b46868f848133003c22e802f001e01c402080971f0e016404c8f332a9a3c5ca4b89d913ae1f5497582991f0e003c78b855f00e2010404b8f8d09de3df418988cb27ba18341058f8e81333e1c00780711f1a016404c8f7d029204e4bb7409985320162039c5550ce6174c277844d1196052417b84d70f165e92038c29d00b30adc00784bd001e11740178f9100b2424c075850911ca1a2c0388f811f12003c22e8f85097219b42c182151b4501c602c909301d63e24284868b11ca5adc79985d91db245b40c985090d162394b5b8f331c2e003c22e88471f0a5a6c78b81772c222a5c2a38c2a80b3003c22e802f1f0e0a247c780591f12424c76c82891f1e3e14334851700c6003c2aa80d7067e3e0494f8f3280b3145c7c890932a8a0164027800f08ba44cc9a08f81037206bc2978e17108e1a249e9931303fa01c415494970342274479989dd01ba0c8a038c00f08ba031c7c284b903f501b624d8741092d014e462877312ee27bc26794e30c86281c04c858c8063177c9e481af22661a1cb2e81772d9206e4aa280f303fa41a400e816701b50066285817b272a51e434385df0a5a4f940e880b1139d003e00c8295006200640078f7f00da3e1c281814f001e) (ReplayFast.packedGroup 6 0x1d447c85811dda508c52d834713c20dc423c401b802e0ebc00a8003001e024406a82e5002e424cb648edf00363b6c16e80130006003c3ff84f31dda007ea9b87d513fa0eb200dc0150006003c04880d505ca005c8499545004a5b24b4f8ed300ce174c00d82dd1dd9006e00a80171dbe113c009826d0689005e00a8003001e073c00b8071002a000c00781cf0036024406a8e51150e0054001800f012203540e7801b1ca25b24aa2804f0a5e4c540b08f3f00ce3aac79180951f7a113c00b853900261ffc3c487a1099204d428384f31fce0a541408f71031a00ec2e595d3135a551c7ea401b802e000c0078015039e007c00d8070803f000c0078089003d006e01780130006003c3ff80150122035400b86731f76113c29796c90f121e84264931502c2141c2798281031a172c7cc8fdd1e7a019cb8a40178026000c00787ff0f12005404880d50f42132498a81610a0e073c279803f089e00f400d80171fc23cfc03385d92da63f9c0c48096802f0054001800f039e024406a87a1262a058401e801b007e113c00987ff0f12132409a85071d7e039c35380172da6011a00bd315026a004c001800f0ffe232c00b404780263e8cbdd8f34807b4c5409a8003001e022400987ff05ca3c146a2803d1bdd006e001800f002a024406a8a87003500be00a8003001e024454380d480370054001800f01220354aa2804f0a5e5b2401f844f00261ffc3c487a109924c540b081351d56141c02281cf09e60a0414a818d0b9600bc7cd8f231e7e3f9c7b8809500ce1db4692803b064a5bbc4f489631306020c00d402f8006003c283852f002a024406a96c9050206342f385cb052a004c3ff87890f42132498a8161026a3aac0e780e70d4e004c001800f0ffe13cc3c480ef0d9a15e46e8849d0a7e27dc50a93ad250200ba01fc0150006003c04880d5262a058409a87a1039e004c3ff8fbd1f2a3ce401ec8cb0ba6005e08981ca802b005400b803c803f0c2c78240178026000c00787ff05ca022409b9315262e1e847828efb026a058400b88cb05e237bc2e98112802f000c130800e802b5c0401f80150006003c17280130f123bb4053803f002a3b9c8b68003001e0b9415b81a31da6176403385150352528415a819300261ffc27984b518f646642c086e5251e56cc52c8a5d002e25dc51294e303b6190c09a8ee50cca007a00ad701002a000c00782e500261e24053403f8006003c04891331daa5c04899941f1e5e52840098f6102da3d6414081cc805f014c7ee401f8a06165c2a380b8802b000c00782e500261e240cd40138026000c007808f1dd60a54009801f0006003c04880d51f66023c7758507261a3ca41348e3d1e8a02540e78fe50f423e8498a81351eee079c01d83251fee1fe400a8dd10a9e02dc4b38a1708523f6a00ac0130006003c00f8fc304d2024406a808f1dd638f47a28fb3039e3f94283930d1e52144c24e81851fb5004e14e8297053600fc001800f05ca007c00a808f1dba00bc04e82a91dae3ba412c828900261b9c13a8edb064a011cae094bf1a05011e001800f007e023c76b82e5003e005476e802f013a0aa476d83251dd2096425382750a0a12fc23b8cfd0ada0cf2017c003001e023c00a8edd0d921df40838468802b000c007808f1dae0b94772802f04ea005414d8eda802b000c007803f011e3ba412c801f0512004c37387f9002a57043d38d36802b000c007803f011e3ba412c84a705ca3b74282801f0512004c3fc909301220354736967d055200ec1928015003a5514773957113ee27d44c289dd25e6086200ac003001e096425387f905ca424c0478edd08fe00542a789df01ea59dcaa48384805f0a6c001800f007e023c1368003001e023c76e86c91dc6000c007808f1db61df477282e51dba141400f828900261fe41769093012203547368e0b024a011c33989f7142a00bc01c82a902b603d4b4c85c9070900be7728ed3005e0a8a01fc29d003e000c01f8ede803f000c007801f04d20a7400f803d80064064007401f807a000c7d9801f001e08dcb8540539e5610a47a3403d853a007e7058003001e018401e828900b614ac8c38003001e0b94029947b06e60a6c00f82b7011e0ee403b80991ddd014e01e828900b614ac001800f05ca014c15b80772266068c0c3401f80b614ac00f40538a56015425a8c7b0a8e45b201fc08f001d00f600182c3001d00c62958284803f032c97d40038162000c00f82e500823c2c01f8f05006200f41708f06807f000c00f82e5008200f47838f0b0ffe016201ec031003e000c17280411e161ffc01e8f0d007e3c1428581970ed6014c77b8eb12e81014e0188003003e0b94020803f1e0a37fc01e8f0d0556006409b403f803e0b94001804100623c2c3ff8eb100a60aac77b803f2e82133405e40538006007c17280411d6204dc77d8f030006007c17280411e16232c3ff84ef07160bc477881492a9a3bca01ec01f011200f4001801f05ca01043fc80311e0e014c13c8e5080a7000c00f82e5008200f478380530ff201666868f02807b000c00f82e5008204dc00f8089003e014c3b687f9006200f4a3c854f0046000c172804100b100f600f80890006007c17280410ff2145c78280a51de6553401e40bd82f23c0a052c003003e0b940208f0500a600c428b84ef089a019c2e98d1f2e2a)))) (q (q (ReplayFast.packedGroup 6 0xfa093c1c500de049a078c4fd01e1051e27e825e803f13f400f40399c7600e20a1c289065504fe28d82d0815b1314056400b85ca002a082ca11020904be1a9812e827b15b4649413b89fa5c52081c04b0205049e849828b0045047627f82e881d71fdc12c852500ca13f435796ef015b0024093406d8da215cc84c4023804644d40754023a12600cc011806c811f3aa40584023806602b40478023027604f408e8c0d2a150476146803701f204cc4ad89590faa4bac0ae804909fe016407384b50eda232c3ce86a708fa153c138860b01ae1344aa6811c827b0a3401b80f903c20a44073413b851a04ea08ec4ff016209142e9811d00d504ee19c80f90266254c0ae84ff05220144227852500ca039c3b680f129ea02c409bd54d01ad04ce27f96a2821312d4024960328a211f2047d1d1011d008e011824f01d5008e849803326b600cc089802323a202b4148828d012502de06b920b0161024e2ac815909fe03e4014832512b6255cb5589bf12ce08ac05b80b10126039c06b85eb1196069ca6c83ca815b008c0214029823e5a72011c03d0052424c0368022805300a484993c305ca211c05686bd0d9a140c2b7803d01f605dc93481230c4902b60118091007a0a44a2393c30d4e016405880e70fde1db4280879914aa2574b2f81388053424c0148023049e01b6148805d81ce09ec023402980464d6c148802305ca211c09991d1049e4434089814300da00a428080fb01ae029ca68805d016100a628185010f6a0ce406b94d10b0602c42f281650146166c056813d01f2055c1928c6700520cd2056c81b014d01b608981090a0604dc280806d027e02b40588957012a259c09c8325027616ec05b41438a06127425a910d026f140409b806101ae0144a6894bb0162277c2f2895503ee03e409eccaf014d04de03683390a0202b44ab896712a627743e4813f0162025409c83250276169405b4133a1260a44099935b004504ce0998023026e542a09dc03704d504de09b8139851a03e209bc15714464432099d1d1004504ae28081f682530c944ab8967045503f607e80be82430eec09041258086008e011803c80a71fcc128402380a600cc14e9317184601c40238023052a0242011c28f007e1fcc27c844d0a4a01943b6817b0a16008c2a7956502471a2c053405380664bfc03880a5017e0a74073876d0a4a01940bd850b052a014c0918091089a156c27c86b5118206742e594c9014d048e14a80532e060242001c00302fd026e001809a81fb000c07e411f80060c6208ac00304b9044e00182668223000c13b410b80063a52083c0032dc104060018e2481ff000c71340fb800638aa07cc0031f2d03d60018e5281df000c83c40ed800641da075c003206903a6001902881cf000c7e740e58006474a06ec0032279036e00191de81b3000c83940d780063f2a06ac003244d034e001922e81a3000c91840cb80063a5a063c003227d02fe0018f1e817b000c89340b9800648da05ac0031fa102ce001915a8163000c79d40a98006418a053c0031fa502960018fc6813b000c71440998006473a04bc003238502460018f6c811f000c81f408980064752041c00320b501de001904680eb000c72a407180063c02036c6870bbe059405181a72d9d01860018fb880b3000c7e64053a62e011e0018fa88087000c7e4403f80063e0a01ec0031ea900ce0018ee0805f000c8384013864a004a012c55f02b60cda00fc5592dd9007619285d30037025411c40178a1607ca00ac2df1535004e04a8141060202ca007c1bb05b24bea001c003001e0b9400a808f217a3b7400d8fb500263eb428580ec80270054001800f002e3e9c12982e5217a006c7da853100261ffc5438faf05ba01ec0c9801f1f55006e0018015001e0b9400b8fa7217a023c76e82531c7a3cdc0338513089e004c3ff84f30eda006c7d692ff27d6581c0bd850b1e3600cc0218faf012a3da4b6f896305323e4c0a083251f6e02dc34594f68037004c0018015001e0b9400b8fa7217a023c76e82531c7a3cdc0338513089e13cc2e9971505323e4a00bc003002a003c17290bd2e02000c00a800f05ca42f40018015002e004c00d800f05ca1e2404782531dba14ac02d8fb7005a1a2c40e806d0a56500c0d485470b2e1514ac840178006005400782e5002e42f200dc0150006003c17290bd002a000c7d680172e02004c00180151f6a1db47d78515001e1ffc172878922da52840c982b5005a20743a1858103b602a4513849d14c249ec8cc4017a26600540018253001d0056001800f011e000c00782e5002a005c76f909300363b9c00e8ee30cda004c001800f0ffe13cc0e184a50169007600b801b1dce005476f844f0026000c00787ff09e63bb43b6801d1da65dcc4fa80252bfa3b8a012c017002a09b476f401d8006003c00b801d1dca0b948498015012203540fc8468803b005c001800f05ca424c00a801d1dda14c400d8ee71dbe004c3ff82dd00f6064c771801f894a160c054401d802e006c7738669002a3b7c001800f00261ffc279801d003e3b6a00ec0170006003c1729093002a024406a801d1da603440d18163074a138c0958076803b005c00a8edf003608cc773401b802a005c76f85131bf2000c00782e505da424c04880d500261ffcaa296c90a5e007402782b500363b9428187852792) (q (ReplayFast.packedGroup 6 0x537c06c854f0cce051a004ceab00ee03e4a9b8a4b00ce174c692800f0151000605a803f000203e40ae80e7017e1db446587f31375000601f84ff01f2057403180e701f61db4a9b87f3149629bc000800929ea035c01c91330162275407880608027004c00c804301f200cc71e810b01ce024405f80b109fa232c00e401980d2044c12680190112024c063401980d2047c08980f909fe01ac4ad87d5003254dc04b809301790066089806901ba024c072401381f200640108eab0065003e755802f01f201dca9b8a5125d6004c074823b0cce003a010c04101a602e404180db1f6638f4a9b84fd119602cc5258a5100ce174c0a492eb1a4a182406a86672266034200cc0f9016a09340738091007e1fcc01b8a6e800f0a5c05a8007053a00ca007d13301b1001e05280070122093401b80f9001e04cc4ab8967003202fc2ac83252d5608ac06b82650161006607f80fb02662564975895b129613fc0ae877d0a0a01b401086c92132153c2b5811d01ae14bc0e985cb0032029a010c061007e045404d967d00b21a9c3fb873680331b2484c88170a9e522c4f6400f8e8e09340ae8019008d001e048877d01f202940078505000e008402180b1017e557c011d6ab01ad008601b80f9008602fc09985590251001e6068115000e02c4009c05b034652840668287019d001e29580550b96141402d80a50086001caa280d6800f04cc4ac92eb12a64b2c4ad8989028a00dc333811d298e153ca2486a7000e048410e400f80d203e405286e9001e00a44ab895912ce4bac009929f0161004e0238037008602fc00989d2801f03e4052800f008e010c05881370aaa0472007c52b00b603e40528145001e045413a836d098246649f88c43017655ec03c8bf91a3a56942db979f1a31003e07c86e9008e597c4ac92eb028a016c02180ff0ba61554ae180a70642182cb7c88170d121274460953d001e31ec16a85930691002e00580a48023107446583c88017002c00880b4803717940a740118512004200cc5550641004607380110046006403780230022008400c8295012203ec07f81ff0086009407c88cb09fa141c296803b0ab2056c19281b5037a02c42e5801a804b1e840114019804603fc0108011008e01340488051003203e402188cb004a155419480bf02925534058405185320042026c2950021007601d8559003900ae2ac8204804300440118021009a035c07f80c500c200ac021805101625dd4037ceab017d0146b848022809b0084008802301ae016401580430cce5c24058828f007e1ff402680910d5e030c0b0404d83320aac98a80f902e608ecb4980be80574c5c011402180220084021802b01ae011c0268143014d013615082a50122082407c402b808e035c02180590aaa027c4eb92eb040a03aa010c011008e035c27c802b00a2008c06b8047004202c4026849d06c64a72026c04d033213e404a949f13a24b2ca71814101d500ae008804709f200ac028c0610182013697f80be8057004401180590a160a3c01f829506ea045c13a809103d60432010c7832d750046037909300220794053401181ce4044019801101ae199c2e6828b0122026409c4011808600cc1728847010a0084008802b0046018407d80d7017e4f1c9e19447093a1b3435e80b124d204c4332931a8057008c04280330042204c17288470022140403080fb01ae147c028858329a202c42f281650146166c02680e3091a1b943c182cb2f7200aa071c9df12aa04ac09c404d81c6204c28182e5108e10fc345804d044e5ada010c0a7010a008c3458111004202fa088c0230d16205421f86f30a020b9442380d702225344058411181ae1a2c281816504360444aad80f90a5259e40ab8061013612fc2c18c7e8223140caad807f0efe04f204cc13325da037a042c06f212600cc02e8023804600f203fc5e50319008e042803f00fe008a02fc31b00bd0196121818c800717cc27f800301d9014e27e92ce8017014c005811080a7008c03f800b0079008e0af80328017002c02981c500de01a414b802280a700cc14e800b824e002c04c80e700de0714034812500a6035c33384f70aaa1134032876d18aa232c0b34099824e002c073806f038a01a4092805300ca0264075c29901f1026627b8555089a1db446580eb0132199c62a40eb8d6a5daca8e400b808e058c03781c5024e01a4092805302b203ac15580f90f6a035c07385cd0cce04ec40e800a81d701bc0e2812700d2049402980d701ce02442e6866701d601640b0813b8fe61db42928065028e04ec2a7844f1ba212d40304163824e057e172814c82a301740194053824e0a7403781c5024e01a409281510aaa058c07380530122057c0b3c2ab01f1057e03781c5024e01a4092845d089a149403295370276292c52885cb0ba627c497580b10572069caa888f9017e057c3c785270e8d058e0738151024e00fc0b182a501f1058e03781c5024e01a4092855502c602fcaa682a1016202440a4833682c701bc0e2812700d2049401282a1012105460ac8047024e05440b0c7a101f1054603781c5024e01a409280e709fa54dc4658a4b14a227c497582b911f23aac05f855902b6007c0af860b0cca138c2e980b1034e05420afc8cb09fa15640ad801f0c1619942e585d30cbe069c0584159829a049a0a8c161029f028cb67414d851e) (ReplayFast.packedGroup 6 0x1df4148949b007e09d408a94bf0fee341200bc0330007000c0a6400f801a00f2001c00b00120b940018047262e005c01e4003853a009a000c00b22662a1c00080212792000c543852f0372516c0074021950e1e140004003800606bc543852f0002500cb478021037e0aca010c1af150e0004012800302fa23a421b959d2c6e0834b5e977725f5000e01180030042211c065802785ca0102010c021004a44ccb5e81af0d125e242979312800700940108023004e1514543857500064ca2013c021004a44ccb5e81af0d125e2429788372625008e0128021035e1a24bc4852f0096008c9fe93e3120644cc2a280f320d20d7402b8c28804300940d78689150e009c02597890a5e00042ef93e30a0600842c88c0f03a5009e54380012162011c1458040804b1a240d7955d00472a1c0004021aa821752007c90d0376003a00ac015007900762ad80a4801f105c03d400d802a03e40058017054a003c00695db00410036006800b002e005407c82a5001e0074aed84be801b002400b800b001a039c00a80f9054a00cc0078023008e140c172805f0042177c1bf4021804a12740308009038a002c00680e7002e005407c82a50066003c01180470a06029406b866f0b0653cc0588171190e02fc07e810f02960082012c06100120714005800d01ce005c00a80f9054a00cc0078023008e140c0528501278e02fc07e810f029636e44a992cb003a035c083858302e200865fb97af07ae0b1200ec01501f200240058017054a00cc00680e7001e008c023850301f603fc8ce8fd908f1005e0e282b701d6005600a80470016005c048801d007e0a84019802101ce003c14195db0e8d008600b801f852e024200ec00b038a005402382e50082005c04882af003d00560058009003a06441d8800901fe03ec00b8091003a002c298850327c6012c010847f0d8a49a40c68103002a009464a80590512039c01f87fd04ae016c01381c5044a45b2013c7810a0607142c880a10936038407e810f0f9a021a012c0fb01fe002400b80910016007412b801d2bb6002a010c1030a624f8c2b3813d08de0e7412b401d802e0244005801d0542003a00ec0170122071414a82b6802f002400e803f001a039c012802100321fcc00b80b480430714005800d003a01040238025008a00fc20e80a501f603fc10783b125fe544407e810f017e0654058832500422fec6008963088e24e449a92cb17fe300c08385b5015e2ff2012c1c5056e007600680e700160a3c019800f0a621e0c00e80b10bca564c02380238506127404694fc803b002c08c8531059204bca1d92d5020a007403d402181fa586405f400d801a071415f400d8512002c0e2943b00190076013808080331e24096400b801601c200ac6d708d607c2000c00b0001002600580710012011c00a8041051e143c0a8803d01ee003a00ac00b0029001e0c980068013002c00480e7002b0a2400040098032035c0218015017e002401996ab0149002605f80eb01ae002401580a48013141c3c48a1b0faa002c1d88071051e5b4c004803e802b002c021801900020054005970100e1005606b80a500c2002c14480e70cce1734038801d142600540198eab053200f40c180f8802b002c038801d14260a2407386670f6a173407d809d0202037c07c8293012200dc00a8153048a00e401e401580c613f400a806a803b0b743c1851b0b06199c29885cd13ba27bc09f8641032623e403e87eb009e50f200ac51b0b0613f433385cd12a625644f7967f25d604fc320876f0ee251a43048405002a561a00cc00b0002002c00c80a7001601c407d80ff00420b7400e4021a57614bc169881503ba576caab807b2ba21a8418694ef04de1c1200fc2e5056d0076b6482b68033046c038401389f61ac41ab401199fe16d4683400382ee142429781af0bbe1e149ca93e92c224ccc1ac85090a5e177c03289fe800301c40218001051e00040528003001a50ec000400f82d202d2006c0b5001a0182001c0032d1e00cc01180be80070b944238291001e10cc00181a3019a0e8c16680fb2d7d000e1488003006602d4122806305925b2475f943b01ce0184692828b12a65a74048400fa94a5a3c0198ebf01f20a2c07380d70122199c04c400180860294000800f05320ada007c03f057e003c01e80f9016a039c33a953714a24bac00f80be801f03e412a82bf007a19d400780f9016a19d400480e714a21db43f98d2125d6035c11d90e90161003e0aa80ed01de54dc3b687f314a2348477f92eb01b2004411d83972d8e03a2004c0e72a6e02d2000c0010012093401782b10f420104069400980020024020800f00661e84023400f80120004052800f01ce02d405f96ab01ae06bc05b944312a613fc03185d31a4a001a007c293001e039c048803f016a004c0d196ae802700dc3f9876d01fe03ec02484ff00c60914058969d251a174c4ad8953118234943ea80a700c2014c35386af00b212d4084847b0f0e0e9c26e88bf120631ec8cc8049038e09f4a50400f8082011a004c29b0001001e8b680608003029400380130002093414a802e80030004004829501dd002607c800100420024007829500ed003e07c800f09fa232ca9b8a5125d600cc05f8e3d0ab2056c047400f852a03b2004c0f91d5603b407a807500ee000c3b687f3001203a4a53954d0b96))) (q (ReplayFast.packedGroup 4 0x2400980110016010402385670ada003c29580ff006a2072007c00f002e000400980110006002c298800901f603fc07380d7097a4584b918501008e02c41aa860f0ade30bc2ec80bf02de5b3a009c01101ce0024053801300160004008800310362054019800d01ae016405a80630a0200f402e81f90162176400a94a100c226b44ef94af01490056164800a8027002c0008011000600cc00680d70a0200f402e8503014e07e421f80b101ee02d43b682c90022003401e800300660174a50830d00c2113c69480bf278e4f0c3aa84be800300040074011803e0a6c006803d01fe03ec004801100262a5c053401381f2000c0198013008e13ec006803d006e002409a816502ee01ac05880bf12ae0c944b3801d0455004e00480110026205c05340138d92142417a88e5014d0046008829b01f1004610780170016002402c80150022011c0108305147a045400980be804300440238059002e01cc1b680aa8023005400082890012142400580170762083c01080230d16239406488192d6e02fc13a811500e60c943d380251882340468480270a5600c402a8cf9014a184c1db80110e46228467d4027816a016403086e71a064d34380870706be091a012c1e9058d008e010829103d500860538015051202d400480590762083c06480bf064a) (q (ReplayFast.packedGroup 3 0x14c40098041008e140c07f80fb001e51240bb93c7000a14c428182dd037a01e42f0805b285612fa00ac5d92736022c16b40078012004c008800b0082011c28180030066039c280800d007a000406b800f0eda0054aad80b1002e02fc694939b089e001a00bc0150002035c290801101ce1db40048013001601040238503000600cc280800d007a018c00c80ff01f6003cb8d944902ee32dc98d88b50d4e559404885e128560454056401580120034091803c801f00040098011001e002400b8015089e002c00680e701ae02d4020803d0a021db4023856f017e34a405881a30246059400d401580c200040098011005a) (ReplayFast.packedGroup 1 0x100260044001800b001200cc07380d7008214040238503000e02d42988005017e1e0c00a807f016100160048011001a00f40058007016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42994 : (runProg 6 (evenMask 217) (s42994,get4 s42994 0) p42994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h64 h68 h85 h86 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2878,Z6890,(R u1 Z3 1)⟩,⟨(R Z829 u72 72),Z3708,(R Z7664 u104 104),(R Z829 u72 72)⟩,⟨(R u27 Z1570 27),Z4987,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2345,(R (R Z5960 u4 4) u68 68),Z2345,Z2345⟩⟩,⟨⟨(R u8 Z356 8),(R u121 (R u91 Z3038 91) 121),Z7022,(R u8 Z356 8)⟩,⟨(R u86 (R u85 Z1072 85) 86),Z3862,(R Z7810 u104 104),(R u86 (R u85 Z1072 85) 86)⟩,⟨Z1765,Z5150,Z1765,Z1765⟩,⟨(R Z2460 u64 64),(R Z6324 u108 108),(R Z2460 u64 64),(R Z2460 u64 64)⟩⟩,⟨⟨(R Z587 u4 4),Z3239,Z7159,(R Z587 u4 4)⟩,⟨Z1232,Z4220,Z1232,Z1232⟩,⟨(R u37 Z1915 37),Z5345,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2641,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2641,Z2641⟩⟩,⟨⟨Z715,Z3465,Z7432,Z715⟩,⟨(R u27 Z1404 27),Z4532,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2170,Z5687,Z2170,Z2170⟩,⟨(R u101 Z2740 101),(R (R Z6820 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z2910 u104 104),(R Z6916 u64 64),(R u65 Z22 65)⟩,⟨(R Z909 u22 22),Z3752,Z7703,(R Z909 u22 22)⟩,⟨(R Z1628 u64 64),Z5038,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2374,(R (R Z5994 u4 4) u68 68),Z2374,Z2374⟩⟩,⟨⟨(R u65 Z441 65),(R Z3103 u108 108),(R Z7060 u104 104),(R u65 Z441 65)⟩,⟨(R u86 Z1133 86),Z3886,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1820,Z5172,Z1820,Z1820⟩,⟨(R u121 Z2525 121),(R Z6570 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z643,Z3298,Z7199,Z643⟩,⟨Z1319,Z4288,Z1319,Z1319⟩,⟨(R u37 Z1972 37),Z5377,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2658,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z751,Z3566,(R (R Z7461 u104 104) u108 108),Z751⟩,⟨(R Z1473 u21 21),Z4585,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2225,Z5760,Z2225,Z2225⟩,⟨Z2780,(R (R Z6836 u4 4) u68 68),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z2940 121),Z6956,(R u65 Z66 65)⟩,⟨(R u27 Z954 27),Z3786,Z7756,(R u27 Z954 27)⟩,⟨Z1653,Z5075,Z1653,Z1653⟩,⟨Z2403,(R (R Z6022 u4 4) u68 68),Z2403,Z2403⟩⟩,⟨⟨Z495,Z3158,Z7109,Z495⟩,⟨(R Z1170 u21 21),Z4100,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5189,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2573,(R Z6636 u108 108),Z2573,Z2573⟩⟩,⟨⟨Z677,Z3314,(R (R Z7271 u64 64) u104 104),Z677⟩,⟨(R u27 Z1364 27),Z4404,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2064,Z5525,Z2064,Z2064⟩,⟨Z2679,(R (R Z6774 u4 4) u68 68),Z2679,Z2679⟩⟩,⟨⟨Z775,Z3604,Z7503,Z775⟩,⟨Z1513,Z4644,Z1513,Z1513⟩,⟨Z2241,Z5779,Z2241,Z2241⟩,⟨Z2817,(R (R Z6852 u4 4) u68 68),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u57 Z2956 57),Z6998,(R Z139 u68 68)⟩,⟨(R Z1013 u4 4),Z3824,Z7789,(R Z1013 u4 4)⟩,⟨Z1733,Z5113,Z1733,Z1733⟩,⟨Z2433,Z6121,Z2433,Z2433⟩⟩,⟨⟨(R u27 Z518 27),Z3196,Z7134,(R u27 Z518 27)⟩,⟨Z1194,Z4163,Z1194,Z1194⟩,⟨(R u101 Z1894 101),Z5276,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2592,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2592,Z2592⟩⟩,⟨⟨Z699,Z3410,(R Z7362 u104 104),Z699⟩,⟨(R u91 Z1388 91),Z4468,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2140,Z5636,Z2140,Z2140⟩,⟨Z2695,(R (R Z6791 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u8 Z797 8),Z3645,(R Z7645 u108 108),(R u8 Z797 8)⟩,⟨(R u86 Z1540 86),Z4700,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u101 Z2307 101),Z5819,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2853,(R (R Z6869 u4 4) u68 68),Z2853,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z2885 u64 64),(R Z6894 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z866 65),Z3719,Z7673,(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5012,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2353,(R (R Z5969 u4 4) u68 68),Z2353,Z2353⟩⟩,⟨⟨(R u8 Z363 8),Z3066,(R Z7030 u64 64),(R u8 Z363 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z3868,(R (R Z7816 u64 64) u104 104),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1787,Z5155,Z1787,Z1787⟩,⟨Z2471,Z6456,Z2471,Z2471⟩⟩,⟨⟨Z592,Z3247,Z7167,Z592⟩,⟨(R u86 Z1240 86),Z4236,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u101 Z1939 101),Z5350,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2646,(R (R Z6744 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z719,Z3495,Z7440,Z719⟩,⟨(R u91 Z1424 91),Z4548,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2191,Z5691,Z2191,Z2191⟩,⟨Z2753,(R (R Z6824 u4 4) u68 68),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z2923 57),(R Z6924 u104 104),(R u65 Z27 65)⟩,⟨(R u86 Z920 86),Z3756,(R Z7734 u108 108),(R u86 Z920 86)⟩,⟨(R Z1632 u64 64),Z5061,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2379,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2379,Z2379⟩⟩,⟨⟨Z459,(R u57 Z3112 57),Z7071,Z459⟩,⟨(R u86 Z1137 86),Z4052,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1826,Z5176,Z1826,Z1826⟩,⟨Z2547,Z6592,Z2547,Z2547⟩⟩,⟨⟨Z660,Z3302,(R Z7231 u108 108),Z660⟩,⟨Z1330,Z4300,Z1330,Z1330⟩,⟨(R u101 Z1996 101),Z5383,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2662,(R (R Z6761 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨Z755,Z3572,(R Z7465 u104 104),Z755⟩,⟨Z1483,Z4596,Z1483,Z1483⟩,⟨Z2229,Z5765,Z2229,Z2229⟩,⟨Z2793,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z2944 121),(R Z6975 u108 108),(R u65 Z70 65)⟩,⟨(R u91 Z971 91),Z3799,(R Z7770 u104 104),(R u91 Z971 91)⟩,⟨Z1658,Z5082,Z1658,Z1658⟩,⟨Z2409,Z6040,Z2409,Z2409⟩⟩,⟨⟨Z499,Z3176,Z7113,Z499⟩,⟨(R u85 Z1177 85),Z4112,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1878 37),Z5196,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2579,(R Z6698 u64 64),Z2579,Z2579⟩⟩,⟨⟨Z681,Z3321,(R Z7286 u64 64),Z681⟩,⟨(R u27 Z1372 27),Z4420,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2106 121),Z5546,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2683,(R (R (R Z6778 u4 4) u64 64) u68 68),Z2683,Z2683⟩⟩,⟨⟨(R u8 Z782 8),Z3616,(R Z7523 u104 104),(R u8 Z782 8)⟩,⟨(R Z1524 u22 22),Z4657,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2249,Z5785,Z2249,Z2249⟩,⟨Z2830,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z247,(R u121 Z2976 121),Z7006,Z247⟩,⟨Z1022,Z3830,(R Z7795 u64 64),Z1022⟩,⟨Z1737,Z5123,Z1737,Z1737⟩,⟨Z2437,(R Z6206 u108 108),Z2437,Z2437⟩⟩,⟨⟨(R u91 Z541 91),Z3200,Z7142,(R u91 Z541 91)⟩,⟨(R u8 Z1207 8),Z4175,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1899 101),Z5290,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2606,(R (R Z6727 u4 4) u68 68),Z2606,Z2606⟩⟩,⟨⟨Z703,Z3417,(R (R Z7376 u64 64) u104 104),Z703⟩,⟨(R u91 Z1392 91),Z4484,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2150,Z5671,Z2150,Z2150⟩,⟨Z2699,(R (R Z6796 u4 4) u68 68),Z2699,Z2699⟩⟩,⟨⟨Z809,Z3661,Z7649,Z809⟩,⟨(R u86 Z1544 86),Z4712,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u101 Z2316 101),Z5845,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2857,(R (R (R Z6873 u4 4) u64 64) u68 68),Z2857,Z2857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2890,Z6898,(R u1 Z11 1)⟩,⟨Z887,Z3739,Z7680,Z887⟩,⟨(R u91 Z1591 91),Z5017,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2361,(R (R Z5974 u4 4) u68 68),Z2361,Z2361⟩⟩,⟨⟨(R u8 Z373 8),(R Z3075 u64 64),Z7038,(R u8 Z373 8)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z3876,(R (R Z7822 u64 64) u108 108),(R u86 (R u85 Z1125 85) 86)⟩,⟨Z1808,Z5161,Z1808,Z1808⟩,⟨(R Z2485 u104 104),Z6496,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R Z614 u108 108),Z3263,Z7177,(R Z614 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4252,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z1958,Z5360,Z1958,Z1958⟩,⟨Z2650,(R (R Z6748 u4 4) u68 68),Z2650,Z2650⟩⟩,⟨⟨Z723,Z3510,Z7449,Z723⟩,⟨(R u91 Z1428 91),Z4563,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2207,Z5706,Z2207,Z2207⟩,⟨Z2764,(R (R (R Z6828 u4 4) u64 64) u68 68),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2931 121),Z6934,(R (R u65 Z34 65) u69 69)⟩,⟨(R u86 Z926 86),Z3762,(R Z7743 u104 104),(R u86 Z926 86)⟩,⟨Z1642,Z5066,Z1642,Z1642⟩,⟨Z2385,(R (R Z6008 u4 4) u68 68),Z2385,Z2385⟩⟩,⟨⟨Z478,(R u121 Z3132 121),Z7085,Z478⟩,⟨(R u86 Z1141 86),Z4072,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1835,Z5181,Z1835,Z1835⟩,⟨Z2557,(R (R Z6604 u104 104) u108 108),Z2557,Z2557⟩⟩,⟨⟨(R Z669 u69 69),Z3306,Z7251,(R Z669 u69 69)⟩,⟨Z1350,Z4372,Z1350,Z1350⟩,⟨(R u101 Z2000 101),Z5403,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2666,(R (R Z6765 u4 4) u68 68),Z2666,Z2666⟩⟩,⟨⟨Z760,Z3589,(R Z7469 u108 108),Z760⟩,⟨Z1500,Z4612,Z1500,Z1500⟩,⟨Z2233,Z5770,Z2233,Z2233⟩,⟨(R u86 Z2799 86),(R (R Z6844 u4 4) u68 68),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u57 Z2948 57),Z6979,(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z3814,(R Z7774 u104 104),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5086,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2417,Z6060,Z2417,Z2417⟩⟩,⟨⟨Z505,(R Z3181 u64 64),Z7118,Z505⟩,⟨Z1183,Z4128,Z1183,Z1183⟩,⟨(R u37 Z1882 37),Z5249,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2584,(R (R Z6714 u4 4) u68 68),Z2584,Z2584⟩⟩,⟨⟨Z685,Z3341,Z7333,Z685⟩,⟨(R u91 Z1379 91),Z4436,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2118,Z5599,Z2118,Z2118⟩,⟨Z2687,(R (R Z6783 u4 4) u68 68),Z2687,Z2687⟩⟩,⟨⟨Z787,Z3632,(R Z7542 u104 104),Z787⟩,⟨(R u86 Z1531 86),Z4668,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u37 Z2284 37),Z5793,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2837,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2837,Z2837⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),(R u121 Z2980 121),(R Z7010 u104 104),(R u8 Z308 8)⟩,⟨(R Z1036 u68 68),Z3837,(R (R Z7800 u104 104) u108 108),(R Z1036 u68 68)⟩,⟨Z1753,Z5133,Z1753,Z1753⟩,⟨Z2444,Z6252,Z2444,Z2444⟩⟩,⟨⟨(R u91 Z550 91),Z3207,(R Z7148 u104 104),(R u91 Z550 91)⟩,⟨(R u8 Z1211 8),Z4184,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1907 37),Z5308,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2618,(R (R Z6731 u4 4) u68 68),Z2618,Z2618⟩⟩,⟨⟨Z707,Z3437,Z7424,Z707⟩,⟨(R u27 Z1396 27),Z4500,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2162,Z5676,Z2162,Z2162⟩,⟨(R u37 Z2708 37),(R (R Z6800 u4 4) u68 68),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z816,Z3668,Z7654,Z816⟩,⟨Z1553,Z4728,Z1553,Z1553⟩,⟨Z2325,Z5854,Z2325,Z2325⟩,⟨Z2862,(R (R (R Z6877 u4 4) u64 64) u68 68),Z2862,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2900,Z6905,(R u1 Z17 1)⟩,⟨(R Z904 u22 22),Z3746,Z7691,(R Z904 u22 22)⟩,⟨(R u91 Z1598 91),Z5022,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2367,(R (R Z5986 u4 4) u68 68),Z2367,Z2367⟩⟩,⟨⟨(R u1 Z417 1),Z3096,Z7047,(R u1 Z417 1)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z3882,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨Z1814,Z5165,Z1814,Z1814⟩,⟨(R u57 Z2499 57),(R Z6544 u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z618,Z3294,Z7191,Z618⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4272,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1962 37),Z5373,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2654,(R (R Z6753 u4 4) u68 68),Z2654,Z2654⟩⟩,⟨⟨Z739,Z3540,(R Z7454 u108 108),Z739⟩,⟨Z1450,Z4575,Z1450,Z1450⟩,⟨(R Z2220 u108 108),Z5716,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2776 u22 22),(R (R (R Z6832 u4 4) u68 68) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z2935 121),Z6942,(R u1 Z42 1)⟩,⟨Z933,Z3776,(R (R Z7747 u64 64) u104 104),Z933⟩,⟨Z1649,Z5070,Z1649,Z1649⟩,⟨Z2390,(R (R Z6016 u4 4) u68 68),Z2390,Z2390⟩⟩,⟨⟨Z485,(R u121 Z3143 121),Z7091,Z485⟩,⟨Z1158,Z4088,Z1158,Z1158⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5185,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2565,(R Z6618 u104 104),Z2565,Z2565⟩⟩,⟨⟨Z673,Z3310,(R Z7266 u104 104),Z673⟩,⟨Z1356,Z4388,Z1356,Z1356⟩,⟨(R u8 Z2029 8),Z5409,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2674,(R (R Z6770 u4 4) u68 68),Z2674,Z2674⟩⟩,⟨⟨Z768,Z3596,(R Z7478 u64 64),Z768⟩,⟨Z1506,Z4628,Z1506,Z1506⟩,⟨Z2237,Z5775,Z2237,Z2237⟩,⟨Z2808,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2808,Z2808⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u57 Z2952 57),Z6988,(R u65 Z126 65)⟩,⟨Z1002,Z3820,Z7782,Z1002⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5108,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2429,Z6080,Z2429,Z2429⟩⟩,⟨⟨Z509,Z3187,Z7126,Z509⟩,⟨(R u85 Z1188 85),Z4148,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1889 101),Z5255,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2588,(R (R Z6719 u4 4) u68 68),Z2588,Z2588⟩⟩,⟨⟨Z689,Z3376,Z7347,Z689⟩,⟨(R u91 Z1383 91),Z4452,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2130,Z5612,Z2130,Z2130⟩,⟨Z2691,(R (R Z6787 u4 4) u68 68),Z2691,Z2691⟩⟩,⟨⟨Z793,Z3639,(R Z7563 u64 64),Z793⟩,⟨Z1536,Z4684,Z1536,Z1536⟩,⟨(R u37 Z2291 37),Z5805,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2845,(R (R (R Z6865 u4 4) u68 68) u108 108),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R u57 (R u27 Z3012 27) 57),(R Z7014 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1040 u68 68),Z3858,(R Z7804 u104 104),(R Z1040 u68 68)⟩,⟨Z1760,Z5137,Z1760,Z1760⟩,⟨Z2453,Z6304,Z2453,Z2453⟩⟩,⟨⟨(R u91 Z558 91),Z3211,(R Z7152 u108 108),(R u91 Z558 91)⟩,⟨(R u8 Z1221 8),Z4204,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1911 37),Z5340,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2627,(R (R Z6736 u4 4) u68 68),Z2627,Z2627⟩⟩,⟨⟨Z711,Z3445,Z7428,Z711⟩,⟨(R u27 Z1400 27),Z4516,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2166 u108 108),Z5680,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u101 Z2732 101),(R (R Z6804 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z825 u72 72),Z3691,(R (R Z7660 u104 104) u108 108),(R Z825 u72 72)⟩,⟨(R u27 Z1560 27),Z4942,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2339,(R (R Z5954 u4 4) u68 68),Z2339,Z2339⟩,⟨Z2869,(R (R (R Z6882 u4 4) u64 64) u68 68),Z2869,Z2869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2880 u64 64),Z6891,(R u1 Z4 1)⟩,⟨Z830,Z3713,(R Z7665 u104 104),Z830⟩,⟨(R u27 Z1571 27),Z4988,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2348,(R (R Z5962 u4 4) u68 68),Z2348,Z2348⟩⟩,⟨⟨(R u8 Z357 8),(R u121 (R u91 Z3040 91) 121),Z7023,(R u8 Z357 8)⟩,⟨(R u86 (R u85 Z1073 85) 86),Z3863,(R Z7812 u104 104),(R u86 (R u85 Z1073 85) 86)⟩,⟨Z1771,Z5152,Z1771,Z1771⟩,⟨(R Z2461 u64 64),Z6328,(R Z2461 u64 64),(R Z2461 u64 64)⟩⟩,⟨⟨Z588,Z3240,Z7161,Z588⟩,⟨Z1234,Z4224,Z1234,Z1234⟩,⟨(R u101 Z1936 101),Z5347,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2642,(R (R (R Z6741 u4 4) u68 68) u108 108),Z2642,Z2642⟩⟩,⟨⟨Z716,Z3488,Z7435,Z716⟩,⟨(R u91 Z1421 91),Z4536,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2175,Z5688,Z2175,Z2175⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z2911 u104 104),Z6917,(R u65 Z23 65)⟩,⟨(R u86 Z914 86),Z3753,(R Z7704 u64 64),(R u86 Z914 86)⟩,⟨(R Z1629 u64 64),Z5039,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2376,(R (R Z5996 u4 4) u68 68),Z2376,Z2376⟩⟩,⟨⟨(R u65 Z443 65),Z3105,Z7062,(R u65 Z443 65)⟩,⟨(R u86 Z1134 86),Z3922,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1821,Z5173,Z1821,Z1821⟩,⟨(R u121 Z2529 121),Z6578,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z644,Z3299,(R Z7207 u104 104),Z644⟩,⟨Z1321,Z4292,Z1321,Z1321⟩,⟨(R u37 Z1973 37),Z5378,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2659,(R (R Z6758 u4 4) u68 68),Z2659,Z2659⟩⟩,⟨⟨Z752,Z3568,(R Z7462 u104 104),Z752⟩,⟨Z1476,Z4587,Z1476,Z1476⟩,⟨Z2226,Z5761,Z2226,Z2226⟩,⟨Z2784,(R (R Z6837 u4 4) u68 68),Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z2941 121),Z6972,(R u65 Z67 65)⟩,⟨(R u91 Z964 91),Z3787,Z7759,(R u91 Z964 91)⟩,⟨Z1654,Z5078,Z1654,Z1654⟩,⟨Z2404,(R (R (R Z6026 u4 4) u64 64) u68 68),Z2404,Z2404⟩⟩,⟨⟨Z496,Z3166,(R Z7110 u104 104),Z496⟩,⟨Z1173,Z4104,Z1173,Z1173⟩,⟨(R u37 Z1873 37),Z5190,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2574,(R Z6644 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z678,Z3315,(R Z7272 u108 108),Z678⟩,⟨(R u27 Z1365 27),Z4408,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u57 Z2067 57),Z5529,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2680,(R (R Z6775 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨Z776,Z3613,(R Z7504 u104 104),Z776⟩,⟨Z1516,Z4648,Z1516,Z1516⟩,⟨Z2242,Z5780,Z2242,Z2242⟩,⟨Z2824,(R (R Z6853 u4 4) u68 68),Z2824,Z2824⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R u121 Z2973 121),(R Z7001 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1014 u4 4),Z3825,Z7791,(R Z1014 u4 4)⟩,⟨Z1734,Z5114,Z1734,Z1734⟩,⟨Z2434,Z6124,Z2434,Z2434⟩⟩,⟨⟨(R u27 Z522 27),Z3197,Z7135,(R u27 Z522 27)⟩,⟨Z1199,Z4164,Z1199,Z1199⟩,⟨(R u101 Z1895 101),Z5278,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2593,(R (R (R Z6724 u4 4) u68 68) u108 108),Z2593,Z2593⟩⟩,⟨⟨Z700,Z3412,Z7365,Z700⟩,⟨(R u91 Z1389 91),Z4472,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2141,Z5647,Z2141,Z2141⟩,⟨Z2696,(R (R (R Z6792 u4 4) u64 64) u68 68),Z2696,Z2696⟩⟩,⟨⟨Z804,Z3647,Z7646,Z804⟩,⟨(R u86 Z1541 86),Z4704,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u101 Z2310 101),Z5820,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2854,(R (R Z6870 u4 4) u68 68),Z2854,Z2854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2886,Z6895,(R u1 Z8 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3722,Z7674,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),Z5013,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2354,(R (R Z5970 u4 4) u68 68),Z2354,Z2354⟩⟩,⟨⟨(R u8 Z367 8),Z3072,Z7032,(R u8 Z367 8)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z3873,(R (R Z7817 u64 64) u104 104),(R u86 (R u85 Z1122 85) 86)⟩,⟨Z1788,Z5156,Z1788,Z1788⟩,⟨Z2477,(R Z6464 u104 104),Z2477,Z2477⟩⟩,⟨⟨Z603,Z3251,Z7170,Z603⟩,⟨(R u86 Z1242 86),Z4240,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u101 Z1940 101),Z5354,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2647,(R (R Z6745 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨Z720,Z3496,(R Z7445 u104 104),Z720⟩,⟨(R u91 Z1425 91),Z4552,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2193,Z5692,Z2193,Z2193⟩,⟨Z2754,(R (R Z6825 u4 4) u68 68),Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2924 57),Z6926,(R u65 Z31 65)⟩,⟨(R u86 Z921 86),Z3757,(R Z7740 u64 64),(R u86 Z921 86)⟩,⟨Z1635,Z5063,Z1635,Z1635⟩,⟨Z2380,(R (R (R Z6000 u4 4) u68 68) u104 104),Z2380,Z2380⟩⟩,⟨⟨Z471,(R u57 Z3116 57),(R Z7074 u104 104),Z471⟩,⟨(R u86 Z1138 86),Z4056,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1829,Z5177,Z1829,Z1829⟩,⟨Z2548,Z6594,Z2548,Z2548⟩⟩,⟨⟨(R Z665 u69 69),Z3303,Z7232,(R Z665 u69 69)⟩,⟨Z1331,Z4304,Z1331,Z1331⟩,⟨(R u101 Z1997 101),Z5388,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2663,(R (R Z6762 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨Z757,Z3574,(R Z7466 u104 104),Z757⟩,⟨(R u85 Z1487 85),Z4600,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2230,Z5766,Z2230,Z2230⟩,⟨(R u86 Z2794 86),(R (R (R Z6841 u4 4) u68 68) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z2945 121),Z6976,(R u65 Z71 65)⟩,⟨(R u91 Z973 91),Z3810,(R Z7771 u104 104),(R u91 Z973 91)⟩,⟨Z1659,Z5083,Z1659,Z1659⟩,⟨Z2413,Z6044,Z2413,Z2413⟩⟩,⟨⟨Z500,Z3178,Z7114,Z500⟩,⟨(R u85 Z1178 85),Z4116,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1879 37),Z5199,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2580,(R Z6700 u64 64),Z2580,Z2580⟩⟩,⟨⟨Z682,Z3326,Z7296,Z682⟩,⟨(R u27 Z1374 27),Z4424,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u121 Z2109 121),Z5550,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2684,(R (R Z6779 u4 4) u68 68),Z2684,Z2684⟩⟩,⟨⟨Z783,Z3617,(R (R Z7539 u104 104) u108 108),Z783⟩,⟨(R Z1525 u22 22),Z4659,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2276,Z5787,Z2276,Z2276⟩,⟨Z2832,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),(R u121 Z2977 121),Z7007,(R Z272 u22 22)⟩,⟨Z1028,Z3832,(R (R Z7797 u104 104) u108 108),Z1028⟩,⟨Z1750,Z5129,Z1750,Z1750⟩,⟨Z2439,(R Z6208 u108 108),Z2439,Z2439⟩⟩,⟨⟨(R u91 Z544 91),Z3201,(R (R Z7145 u104 104) u108 108),(R u91 Z544 91)⟩,⟨Z1208,Z4176,Z1208,Z1208⟩,⟨(R u101 Z1901 101),Z5294,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2613,(R (R Z6728 u4 4) u68 68),Z2613,Z2613⟩⟩,⟨⟨Z704,Z3420,(R Z7377 u108 108),Z704⟩,⟨(R u91 Z1393 91),Z4488,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2152,Z5673,Z2152,Z2152⟩,⟨Z2700,(R (R Z6797 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨Z810,Z3663,Z7650,Z810⟩,⟨Z1545,Z4716,Z1545,Z1545⟩,⟨(R u101 Z2317 101),Z5847,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2858,(R (R Z6874 u4 4) u68 68),Z2858,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2892,Z6899,(R u1 Z12 1)⟩,⟨Z892,Z3742,Z7682,Z892⟩,⟨(R u91 Z1592 91),Z5018,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2362,(R (R Z5976 u4 4) u68 68),Z2362,Z2362⟩⟩,⟨⟨Z406,Z3076,Z7041,Z406⟩,⟨(R u86 (R u85 Z1126 85) 86),Z3879,(R (R Z7826 u64 64) u108 108),(R u86 (R u85 Z1126 85) 86)⟩,⟨Z1811,Z5162,Z1811,Z1811⟩,⟨(R (R Z2486 u104 104) u108 108),Z6500,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3291,(R Z7180 u104 104),(R (R Z615 u68 68) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4260,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1959 37),Z5361,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2651,(R (R Z6749 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨Z724,Z3512,Z7450,Z724⟩,⟨(R u91 Z1429 91),Z4564,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2214,Z5709,Z2214,Z2214⟩,⟨Z2765,(R (R Z6829 u4 4) u68 68),Z2765,Z2765⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z2932 121),Z6935,Z35⟩,⟨(R u86 Z927 86),Z3763,(R Z7744 u104 104),(R u86 Z927 86)⟩,⟨Z1646,Z5067,Z1646,Z1646⟩,⟨Z2386,(R (R Z6010 u4 4) u68 68),Z2386,Z2386⟩⟩,⟨⟨Z480,(R u121 Z3136 121),(R Z7088 u108 108),Z480⟩,⟨(R u86 Z1147 86),Z4076,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R Z1842 u4 4),Z5182,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2559,(R Z6606 u104 104),Z2559,Z2559⟩⟩,⟨⟨(R Z670 u69 69),Z3307,(R Z7257 u104 104),(R Z670 u69 69)⟩,⟨Z1353,Z4376,Z1353,Z1353⟩,⟨(R u8 Z2020 8),Z5404,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2667,(R (R Z6767 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z761,Z3591,(R Z7471 u108 108),Z761⟩,⟨Z1501,Z4616,Z1501,Z1501⟩,⟨Z2234,Z5771,Z2234,Z2234⟩,⟨Z2800,(R (R Z6845 u4 4) u68 68),Z2800,Z2800⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u57 Z2949 57),Z6980,(R u1 Z103 1)⟩,⟨(R u91 Z982 91),Z3816,(R (R Z7775 u64 64) u104 104),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5087,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2418,(R Z6070 u104 104),Z2418,Z2418⟩⟩,⟨⟨Z506,(R Z3182 u64 64),Z7119,Z506⟩,⟨Z1184,Z4136,Z1184,Z1184⟩,⟨(R u37 Z1883 37),Z5250,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2585,(R (R Z6715 u4 4) u68 68),Z2585,Z2585⟩⟩,⟨⟨Z686,Z3372,(R Z7335 u104 104),Z686⟩,⟨(R u91 Z1380 91),Z4440,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2122,Z5601,Z2122,Z2122⟩,⟨Z2688,(R (R Z6784 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨Z789,Z3633,(R Z7543 u104 104),Z789⟩,⟨Z1533,Z4672,Z1533,Z1533⟩,⟨(R u37 Z2285 37),Z5796,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2839,(R (R (R (R Z6862 u4 4) u64 64) u68 68) u104 104),Z2839,Z2839⟩⟩⟩,⟨⟨⟨Z326,(R u121 Z2981 121),(R Z7011 u104 104),Z326⟩,⟨Z1037,Z3840,(R (R Z7801 u104 104) u108 108),Z1037⟩,⟨Z1755,Z5134,Z1755,Z1755⟩,⟨Z2446,(R Z6268 u108 108),Z2446,Z2446⟩⟩,⟨⟨(R u91 Z554 91),Z3208,(R Z7149 u104 104),(R u91 Z554 91)⟩,⟨(R u8 Z1218 8),Z4188,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1908 37),Z5310,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2621,(R (R Z6732 u4 4) u68 68),Z2621,Z2621⟩⟩,⟨⟨Z708,Z3439,Z7425,Z708⟩,⟨(R u27 Z1397 27),Z4504,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2163,Z5677,Z2163,Z2163⟩,⟨(R u37 Z2712 37),(R (R Z6801 u4 4) u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z819,Z3670,Z7655,Z819⟩,⟨(R u27 Z1554 27),Z4732,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2329,Z5857,Z2329,Z2329⟩,⟨Z2863,(R (R Z6878 u4 4) u68 68),Z2863,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2903,Z6906,(R u1 Z18 1)⟩,⟨(R Z905 u22 22),Z3747,Z7693,(R Z905 u22 22)⟩,⟨Z1606,Z5026,Z1606,Z1606⟩,⟨Z2368,(R (R Z5988 u4 4) u68 68),Z2368,Z2368⟩⟩,⟨⟨Z429,Z3100,Z7049,Z429⟩,⟨(R u86 (R u85 Z1130 85) 86),Z3883,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨Z1817,Z5168,Z1817,Z1817⟩,⟨Z2511,Z6556,Z2511,Z2511⟩⟩,⟨⟨Z621,Z3295,Z7192,Z621⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4276,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1969 37),Z5374,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2655,(R (R Z6754 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨Z744,Z3543,Z7455,Z744⟩,⟨(R Z1468 u21 21),Z4576,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2221 u108 108),Z5736,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2777 u22 22),(R (R Z6833 u4 4) u68 68),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z2936 121),Z6943,(R u1 Z43 1)⟩,⟨Z936,Z3778,(R Z7751 u108 108),Z936⟩,⟨Z1650,Z5071,Z1650,Z1650⟩,⟨Z2391,(R (R Z6018 u4 4) u68 68),Z2391,Z2391⟩⟩,⟨⟨Z486,(R u121 Z3144 121),Z7092,Z486⟩,⟨Z1167,Z4092,Z1167,Z1167⟩,⟨(R (R Z1867 u68 68) u104 104),Z5186,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2568,(R Z6622 u104 104),Z2568,Z2568⟩⟩,⟨⟨Z674,Z3311,(R Z7267 u104 104),Z674⟩,⟨Z1357,Z4392,Z1357,Z1357⟩,⟨(R u8 Z2030 8),Z5412,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2675,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2675,Z2675⟩⟩,⟨⟨Z770,Z3598,(R Z7482 u64 64),Z770⟩,⟨Z1507,Z4632,Z1507,Z1507⟩,⟨Z2238,Z5776,Z2238,Z2238⟩,⟨Z2811,(R (R (R Z6849 u4 4) u68 68) u108 108),Z2811,Z2811⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u57 Z2953 57),(R Z6993 u104 104),(R u65 Z127 65)⟩,⟨(R Z1010 u4 4),Z3821,Z7785,(R Z1010 u4 4)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5109,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2430,Z6084,Z2430,Z2430⟩⟩,⟨⟨Z510,Z3188,(R Z7129 u104 104),Z510⟩,⟨(R u85 Z1189 85),Z4152,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1890 101),Z5256,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2589,(R (R Z6720 u4 4) u68 68),Z2589,Z2589⟩⟩,⟨⟨Z690,Z3378,(R Z7354 u104 104),Z690⟩,⟨(R u91 Z1384 91),Z4456,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2132,Z5613,Z2132,Z2132⟩,⟨Z2692,(R (R Z6788 u4 4) u68 68),Z2692,Z2692⟩⟩,⟨⟨(R u8 Z794 8),Z3641,Z7633,(R u8 Z794 8)⟩,⟨(R u86 Z1537 86),Z4688,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u37 Z2294 37),Z5812,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2847,(R (R (R Z6866 u4 4) u68 68) u108 108),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R u57 (R u27 Z3014 27) 57),(R (R Z7015 u64 64) u104 104),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1041 u68 68),Z3859,(R Z7806 u104 104),(R Z1041 u68 68)⟩,⟨Z1761,Z5139,Z1761,Z1761⟩,⟨(R Z2456 u64 64),Z6308,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z565,(R Z3233 u64 64),(R Z7154 u108 108),Z565⟩,⟨(R u86 Z1228 86),Z4208,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u37 Z1912 37),Z5341,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2630,(R (R Z6737 u4 4) u68 68),Z2630,Z2630⟩⟩,⟨⟨Z712,Z3446,Z7429,Z712⟩,⟨(R u27 Z1401 27),Z4520,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2167 u108 108),Z5683,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u101 Z2734 101),(R (R (R Z6805 u4 4) u64 64) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z826,Z3692,(R Z7661 u104 104),Z826⟩,⟨(R u27 Z1564 27),Z4980,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2340,(R (R Z5955 u4 4) u68 68),Z2340,Z2340⟩,⟨Z2871,(R (R (R Z6883 u4 4) u64 64) u68 68),Z2871,Z2871⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2881 u64 64),Z6892,(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z3716,(R Z7667 u108 108),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5003,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2350,(R (R Z5966 u4 4) u68 68),Z2350,Z2350⟩⟩,⟨⟨(R u8 Z361 8),(R u121 (R u91 Z3041 91) 121),(R Z7026 u64 64),(R u8 Z361 8)⟩,⟨(R u86 (R u85 Z1077 85) 86),Z3864,(R Z7813 u104 104),(R u86 (R u85 Z1077 85) 86)⟩,⟨Z1773,Z5153,Z1773,Z1773⟩,⟨Z2464,Z6332,Z2464,Z2464⟩⟩,⟨⟨(R Z590 u4 4),Z3245,(R Z7162 u64 64),(R Z590 u4 4)⟩,⟨Z1236,Z4228,Z1236,Z1236⟩,⟨(R u101 Z1937 101),Z5348,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2644,(R (R Z6742 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨Z717,Z3489,(R Z7437 u108 108),Z717⟩,⟨(R u91 Z1422 91),Z4540,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2177,Z5689,Z2177,Z2177⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6822 u4 4) u68 68) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z2915 57),Z6920,(R u65 Z25 65)⟩,⟨(R u86 Z916 86),Z3754,(R Z7712 u108 108),(R u86 Z916 86)⟩,⟨(R Z1630 u64 64),Z5057,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2377,(R (R (R Z5997 u4 4) u68 68) u104 104),Z2377,Z2377⟩⟩,⟨⟨(R u65 Z450 65),(R u57 Z3106 57),Z7066,(R u65 Z450 65)⟩,⟨(R u86 Z1135 86),Z3930,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1823,Z5174,Z1823,Z1823⟩,⟨Z2537,Z6580,Z2537,Z2537⟩⟩,⟨⟨Z647,Z3300,Z7228,Z647⟩,⟨Z1324,Z4296,Z1324,Z1324⟩,⟨(R u37 Z1974 37),Z5379,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2660,(R (R Z6759 u4 4) u68 68),Z2660,Z2660⟩⟩,⟨⟨Z753,Z3569,(R Z7463 u104 104),Z753⟩,⟨(R u85 Z1481 85),Z4588,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2227,Z5763,Z2227,Z2227⟩,⟨Z2790,(R (R (R Z6838 u4 4) u64 64) u68 68),Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z2942 121),Z6973,(R u65 Z68 65)⟩,⟨(R u91 Z967 91),Z3792,(R Z7762 u64 64),(R u91 Z967 91)⟩,⟨Z1655,Z5079,Z1655,Z1655⟩,⟨Z2406,Z6032,Z2406,Z2406⟩⟩,⟨⟨Z497,Z3168,(R Z7111 u108 108),Z497⟩,⟨(R u85 Z1175 85),Z4107,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1874 37),Z5191,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2577,(R Z6648 u108 108),Z2577,Z2577⟩⟩,⟨⟨Z679,Z3316,(R (R Z7277 u64 64) u108 108),Z679⟩,⟨(R u27 Z1367 27),Z4412,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 Z2093 121),Z5543,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2681,(R (R Z6776 u4 4) u68 68),Z2681,Z2681⟩⟩,⟨⟨Z777,Z3614,Z7509,Z777⟩,⟨Z1519,Z4652,Z1519,Z1519⟩,⟨Z2243,Z5782,Z2243,Z2243⟩,⟨Z2827,(R (R Z6854 u4 4) u68 68),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R u121 Z2974 121),Z7003,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1015 u4 4),Z3828,Z7792,(R Z1015 u4 4)⟩,⟨Z1735,Z5116,Z1735,Z1735⟩,⟨Z2435,(R Z6138 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u27 Z528 27),Z3198,Z7139,(R u27 Z528 27)⟩,⟨Z1201,Z4168,Z1201,Z1201⟩,⟨(R u101 Z1896 101),Z5282,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2594,(R (R Z6725 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨Z701,Z3413,(R Z7371 u104 104),Z701⟩,⟨(R u91 Z1390 91),Z4476,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2142,Z5656,Z2142,Z2142⟩,⟨Z2697,(R (R Z6794 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨Z806,Z3649,Z7647,Z806⟩,⟨Z1542,Z4708,Z1542,Z1542⟩,⟨(R u101 Z2311 101),Z5821,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2855,(R (R Z6871 u4 4) u68 68),Z2855,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2887,Z6896,(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3726,Z7675,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),Z5014,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2355,(R (R Z5971 u4 4) u68 68),Z2355,Z2355⟩⟩,⟨⟨(R u8 Z368 8),(R Z3073 u64 64),Z7034,(R u8 Z368 8)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z3874,(R Z7818 u108 108),(R u86 (R u85 Z1123 85) 86)⟩,⟨Z1791,Z5158,Z1791,Z1791⟩,⟨(R (R Z2482 u104 104) u108 108),Z6480,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R Z612 u68 68),Z3259,Z7173,(R Z612 u68 68)⟩,⟨(R Z1252 u72 72),Z4244,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1941 101),Z5356,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2648,(R (R Z6746 u4 4) u68 68),Z2648,Z2648⟩⟩,⟨⟨Z721,Z3508,(R Z7446 u108 108),Z721⟩,⟨(R u91 Z1426 91),Z4556,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2194,Z5702,Z2194,Z2194⟩,⟨Z2755,(R (R Z6826 u4 4) u68 68),Z2755,Z2755⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2929 57),Z6927,(R u65 Z32 65)⟩,⟨(R u86 Z922 86),Z3758,(R (R Z7741 u104 104) u108 108),(R u86 Z922 86)⟩,⟨Z1640,Z5064,Z1640,Z1640⟩,⟨Z2381,(R (R (R Z6002 u4 4) u68 68) u108 108),Z2381,Z2381⟩⟩,⟨⟨Z472,(R u57 Z3117 57),Z7078,Z472⟩,⟨(R u86 Z1139 86),Z4060,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1830,Z5178,Z1830,Z1830⟩,⟨Z2553,Z6596,Z2553,Z2553⟩⟩,⟨⟨(R Z666 u69 69),Z3304,Z7238,(R Z666 u69 69)⟩,⟨Z1345,Z4308,Z1345,Z1345⟩,⟨(R u101 Z1998 101),Z5399,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2664,(R (R (R Z6763 u4 4) u64 64) u68 68),Z2664,Z2664⟩⟩,⟨⟨Z758,Z3575,(R (R Z7467 u64 64) u104 104),Z758⟩,⟨(R u85 Z1493 85),Z4604,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2231,Z5767,Z2231,Z2231⟩,⟨(R u86 Z2795 86),(R (R Z6842 u4 4) u68 68),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z2946,Z6977,(R Z87 u68 68)⟩,⟨(R u91 Z977 91),Z3811,(R Z7772 u104 104),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5084,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2414,Z6056,Z2414,Z2414⟩⟩,⟨⟨Z501,(R Z3179 u64 64),Z7115,Z501⟩,⟨Z1180,Z4120,Z1180,Z1180⟩,⟨(R u37 Z1880 37),Z5206,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2581,Z6702,Z2581,Z2581⟩⟩,⟨⟨Z683,Z3337,(R Z7299 u104 104),Z683⟩,⟨(R u27 Z1377 27),Z4428,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2112,Z5591,Z2112,Z2112⟩,⟨Z2685,(R (R Z6781 u4 4) u68 68),Z2685,Z2685⟩⟩,⟨⟨(R u8 Z785 8),Z3619,(R Z7540 u104 104),(R u8 Z785 8)⟩,⟨(R Z1526 u22 22),Z4660,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u37 Z2278 37),Z5788,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2833,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R u121 Z2978 121),(R Z7008 u64 64),(R (R Z295 u69 69) u72 72)⟩,⟨Z1030,Z3833,(R (R Z7798 u104 104) u108 108),Z1030⟩,⟨Z1751,Z5131,Z1751,Z1751⟩,⟨Z2440,Z6210,Z2440,Z2440⟩⟩,⟨⟨(R u91 Z546 91),Z3205,(R Z7146 u104 104),(R u91 Z546 91)⟩,⟨(R u8 Z1209 8),Z4180,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5296,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2615,(R (R Z6729 u4 4) u68 68),Z2615,Z2615⟩⟩,⟨⟨Z705,Z3432,Z7383,Z705⟩,⟨Z1394,Z4492,Z1394,Z1394⟩,⟨Z2160,Z5674,Z2160,Z2160⟩,⟨(R u37 Z2703 37),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z813,Z3665,(R Z7652 u104 104),Z813⟩,⟨(R u86 Z1546 86),Z4720,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u101 Z2320 101),Z5850,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2859,(R (R Z6875 u4 4) u68 68),Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2894,Z6901,(R u1 Z15 1)⟩,⟨Z897,Z3743,Z7683,Z897⟩,⟨(R u91 Z1596 91),Z5020,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2365,(R (R Z5982 u4 4) u68 68),Z2365,Z2365⟩⟩,⟨⟨(R u1 Z411 1),(R Z3077 u64 64),Z7042,(R u1 Z411 1)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z3880,(R Z7836 u64 64),(R u86 (R u85 Z1127 85) 86)⟩,⟨Z1812,Z5163,Z1812,Z1812⟩,⟨(R (R Z2487 u104 104) u108 108),Z6512,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3292,Z7182,(R (R Z616 u68 68) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4264,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1960 37),Z5362,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2652,(R (R Z6750 u4 4) u68 68),Z2652,Z2652⟩⟩,⟨⟨Z728,Z3515,(R Z7452 u64 64),Z728⟩,⟨(R u91 Z1430 91),Z4568,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2217 u108 108),Z5711,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2774,(R (R Z6830 u4 4) u68 68),Z2774,Z2774⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z2933 121),(R Z6938 u104 104),(R u1 Z40 1)⟩,⟨(R u86 Z928 86),Z3764,(R Z7745 u104 104),(R u86 Z928 86)⟩,⟨Z1647,Z5068,Z1647,Z1647⟩,⟨Z2388,(R (R Z6012 u4 4) u68 68),Z2388,Z2388⟩⟩,⟨⟨Z481,(R u121 Z3137 121),Z7089,Z481⟩,⟨Z1148,Z4080,Z1148,Z1148⟩,⟨Z1847,Z5183,Z1847,Z1847⟩,⟨Z2560,(R Z6614 u104 104),Z2560,Z2560⟩⟩,⟨⟨Z671,Z3308,Z7260,Z671⟩,⟨Z1354,Z4380,Z1354,Z1354⟩,⟨(R u8 Z2021 8),Z5405,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2668,(R (R Z6768 u4 4) u68 68),Z2668,Z2668⟩⟩,⟨⟨Z763,Z3593,(R (R Z7473 u64 64) u108 108),Z763⟩,⟨Z1503,Z4620,Z1503,Z1503⟩,⟨Z2235,Z5773,Z2235,Z2235⟩,⟨Z2806,(R (R Z6846 u4 4) u68 68),Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u57 Z2950 57),Z6982,(R u1 Z104 1)⟩,⟨Z985,Z3817,(R Z7778 u108 108),Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5103,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2421,(R Z6072 u104 104),Z2421,Z2421⟩⟩,⟨⟨Z507,(R Z3184 u64 64),Z7122,Z507⟩,⟨(R u85 Z1186 85),Z4140,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1885 37),Z5251,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2586,(R (R Z6716 u4 4) u68 68),Z2586,Z2586⟩⟩,⟨⟨Z687,Z3373,Z7337,Z687⟩,⟨(R u91 Z1381 91),Z4444,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2128,Z5604,Z2128,Z2128⟩,⟨Z2689,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u8 Z791 8),Z3635,(R Z7544 u104 104),(R u8 Z791 8)⟩,⟨(R u86 Z1534 86),Z4676,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u37 Z2287 37),Z5799,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2840,(R (R (R Z6863 u4 4) u68 68) u108 108),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R u121 Z2982 121),(R Z7012 u104 104),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1038 u68 68),Z3841,(R (R (R Z7802 u64 64) u104 104) u108 108),(R Z1038 u68 68)⟩,⟨Z1758,Z5135,Z1758,Z1758⟩,⟨Z2448,Z6272,Z2448,Z2448⟩⟩,⟨⟨(R u91 Z555 91),Z3209,(R Z7150 u104 104),(R u91 Z555 91)⟩,⟨Z1219,Z4192,Z1219,Z1219⟩,⟨(R u37 Z1909 37),Z5312,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2623,(R (R Z6733 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨Z709,Z3441,(R Z7426 u104 104),Z709⟩,⟨(R u27 Z1398 27),Z4508,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2164 u108 108),Z5678,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u37 Z2714 37),(R (R Z6802 u4 4) u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z822,Z3689,Z7656,Z822⟩,⟨(R u27 Z1558 27),Z4910,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2330,Z5863,Z2330,Z2330⟩,⟨Z2865,(R (R Z6879 u4 4) u68 68),Z2865,Z2865⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2908 u104 104),(R Z6909 u104 104),(R u65 Z19 65)⟩,⟨(R Z906 u22 22),Z3749,(R Z7697 u104 104),(R Z906 u22 22)⟩,⟨Z1620,Z5029,Z1620,Z1620⟩,⟨Z2369,(R (R Z5990 u4 4) u68 68),Z2369,Z2369⟩⟩,⟨⟨(R u65 Z434 65),(R Z3101 u108 108),Z7051,(R u65 Z434 65)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z3884,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨Z1818,Z5169,Z1818,Z1818⟩,⟨(R u121 Z2516 121),Z6560,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z640,Z3296,(R Z7194 u104 104),Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4280,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1970 37),Z5375,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2656,(R (R Z6755 u4 4) u68 68),Z2656,Z2656⟩⟩,⟨⟨Z747,Z3563,Z7458,Z747⟩,⟨(R Z1469 u21 21),Z4580,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2222,Z5739,Z2222,Z2222⟩,⟨(R Z2778 u22 22),(R (R Z6834 u4 4) u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z2938 121),Z6947,(R u1 Z44 1)⟩,⟨(R u27 Z941 27),Z3780,(R (R Z7753 u64 64) u108 108),(R u27 Z941 27)⟩,⟨Z1651,Z5072,Z1651,Z1651⟩,⟨Z2392,(R (R Z6020 u4 4) u68 68),Z2392,Z2392⟩⟩,⟨⟨Z488,(R u121 Z3150 121),Z7107,Z488⟩,⟨Z1168,Z4093,Z1168,Z1168⟩,⟨(R (R Z1868 u68 68) u108 108),Z5187,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2570,(R Z6624 u104 104),Z2570,Z2570⟩⟩,⟨⟨Z675,Z3312,(R Z7269 u104 104),Z675⟩,⟨Z1358,Z4396,Z1358,Z1358⟩,⟨(R u8 Z2031 8),Z5413,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2676,(R (R (R Z6772 u4 4) u68 68) u108 108),Z2676,Z2676⟩⟩,⟨⟨Z771,Z3602,Z7486,Z771⟩,⟨Z1510,Z4636,Z1510,Z1510⟩,⟨Z2239,Z5777,Z2239,Z2239⟩,⟨Z2813,(R (R Z6850 u4 4) u68 68),Z2813,Z2813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u57 Z2954 57),Z6995,(R u65 Z129 65)⟩,⟨Z1011,Z3822,(R Z7786 u64 64),Z1011⟩,⟨Z1712,Z5111,Z1712,Z1712⟩,⟨Z2431,Z6088,Z2431,Z2431⟩⟩,⟨⟨Z511,Z3192,Z7132,Z511⟩,⟨(R u85 Z1190 85),Z4156,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1891 101),Z5257,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2590,(R (R Z6721 u4 4) u68 68),Z2590,Z2590⟩⟩,⟨⟨Z691,Z3380,Z7356,Z691⟩,⟨(R u91 Z1385 91),Z4460,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2134,Z5616,Z2134,Z2134⟩,⟨Z2693,(R (R Z6789 u4 4) u68 68),Z2693,Z2693⟩⟩,⟨⟨(R u8 Z795 8),Z3642,Z7643,(R u8 Z795 8)⟩,⟨Z1538,Z4692,Z1538,Z1538⟩,⟨Z2299,Z5814,Z2299,Z2299⟩,⟨Z2850,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),(R u57 (R u27 Z3015 27) 57),(R Z7016 u108 108),(R Z352 u69 69)⟩,⟨(R u86 (R u85 Z1069 85) 86),Z3860,(R (R Z7807 u64 64) u104 104),(R u86 (R u85 Z1069 85) 86)⟩,⟨Z1762,Z5148,Z1762,Z1762⟩,⟨(R Z2458 u64 64),(R Z6318 u104 104),(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩,⟨⟨Z578,(R Z3234 u64 64),(R (R Z7157 u64 64) u108 108),Z578⟩,⟨(R u86 Z1229 86),Z4212,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u37 Z1913 37),Z5342,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2632,(R (R Z6738 u4 4) u68 68),Z2632,Z2632⟩⟩,⟨⟨Z713,Z3449,Z7430,Z713⟩,⟨(R u27 Z1402 27),Z4524,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2168,Z5684,Z2168,Z2168⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6818 u4 4) u68 68),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z827 u72 72),Z3694,(R Z7662 u104 104),(R Z827 u72 72)⟩,⟨(R u27 Z1565 27),Z4982,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2341,(R (R Z5956 u4 4) u68 68),Z2341,Z2341⟩,⟨Z2872,Z6884,Z2872,Z2872⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2884 u64 64),(R Z6893 u104 104),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3718,(R Z7669 u108 108),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),Z5008,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2351,(R (R Z5968 u4 4) u68 68),Z2351,Z2351⟩⟩,⟨⟨(R u8 Z362 8),Z3052,Z7028,(R u8 Z362 8)⟩,⟨(R u85 Z1079 85),Z3866,(R Z7815 u104 104),(R u85 Z1079 85)⟩,⟨Z1786,Z5154,Z1786,Z1786⟩,⟨Z2465,Z6454,Z2465,Z2465⟩⟩,⟨⟨(R Z591 u4 4),Z3246,Z7164,(R Z591 u4 4)⟩,⟨(R u86 Z1238 86),Z4232,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u101 Z1938 101),Z5349,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2645,(R (R Z6743 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z718,Z3491,Z7438,Z718⟩,⟨(R u91 Z1423 91),Z4544,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2188,Z5690,Z2188,Z2188⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6823 u4 4) u68 68),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z2916 57),Z6921,(R u65 Z26 65)⟩,⟨Z918,Z3755,(R Z7733 u104 104),Z918⟩,⟨(R Z1631 u64 64),Z5059,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2378,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2378,Z2378⟩⟩,⟨⟨Z455,(R u57 Z3111 57),Z7070,Z455⟩,⟨(R u86 Z1136 86),Z3966,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1824,Z5175,Z1824,Z1824⟩,⟨Z2541,Z6590,Z2541,Z2541⟩⟩,⟨⟨Z656,Z3301,(R Z7230 u104 104),Z656⟩,⟨Z1329,Z4299,Z1329,Z1329⟩,⟨(R u101 Z1995 101),Z5381,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2661,(R (R Z6760 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨Z754,Z3570,(R Z7464 u104 104),Z754⟩,⟨(R u85 Z1482 85),Z4592,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2228,Z5764,Z2228,Z2228⟩,⟨(R u86 Z2792 86),(R (R Z6839 u4 4) u68 68),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z2943 121),(R Z6974 u104 104),(R u65 Z69 65)⟩,⟨(R u91 Z970 91),Z3795,Z7764,(R u91 Z970 91)⟩,⟨Z1656,Z5081,Z1656,Z1656⟩,⟨Z2407,Z6038,Z2407,Z2407⟩⟩,⟨⟨Z498,Z3175,Z7112,Z498⟩,⟨(R u85 Z1176 85),Z4108,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1876 37),Z5192,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2578,Z6668,Z2578,Z2578⟩⟩,⟨⟨Z680,Z3317,(R Z7282 u64 64),Z680⟩,⟨(R u27 Z1371 27),Z4416,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2102 121),Z5545,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2682,(R (R Z6777 u4 4) u68 68),Z2682,Z2682⟩⟩,⟨⟨Z780,Z3615,Z7510,Z780⟩,⟨(R Z1521 u22 22),Z4656,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2245,Z5783,Z2245,Z2245⟩,⟨Z2829,(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R u121 Z2975 121),Z7004,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1019,Z3829,Z7794,Z1019⟩,⟨Z1736,Z5119,Z1736,Z1736⟩,⟨Z2436,(R Z6140 u104 104),Z2436,Z2436⟩⟩,⟨⟨(R u27 Z531 27),Z3199,Z7140,(R u27 Z531 27)⟩,⟨Z1206,Z4172,Z1206,Z1206⟩,⟨(R u101 Z1898 101),Z5283,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2600,(R (R Z6726 u4 4) u68 68),Z2600,Z2600⟩⟩,⟨⟨Z702,Z3415,(R Z7372 u104 104),Z702⟩,⟨(R u91 Z1391 91),Z4480,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2148,Z5667,Z2148,Z2148⟩,⟨Z2698,(R (R Z6795 u4 4) u68 68),Z2698,Z2698⟩⟩,⟨⟨Z807,Z3658,Z7648,Z807⟩,⟨(R u86 Z1543 86),Z4711,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u101 Z2313 101),Z5841,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2856,(R (R Z6872 u4 4) u68 68),Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2889,Z6897,(R u1 Z10 1)⟩,⟨Z883,Z3727,Z7676,Z883⟩,⟨(R u91 Z1590 91),Z5015,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2356,(R (R Z5972 u4 4) u68 68),Z2356,Z2356⟩⟩,⟨⟨(R u8 Z369 8),(R Z3074 u64 64),Z7037,(R u8 Z369 8)⟩,⟨(R u86 (R u85 Z1124 85) 86),Z3875,(R Z7820 u108 108),(R u86 (R u85 Z1124 85) 86)⟩,⟨Z1799,Z5159,Z1799,Z1799⟩,⟨(R (R Z2483 u104 104) u108 108),Z6488,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3260,Z7176,(R (R Z613 u68 68) u108 108)⟩,⟨Z1254,Z4248,Z1254,Z1254⟩,⟨(R Z1957 u104 104),Z5359,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2649,(R (R (R Z6747 u4 4) u64 64) u68 68),Z2649,Z2649⟩⟩,⟨⟨Z722,Z3509,Z7448,Z722⟩,⟨(R u91 Z1427 91),Z4560,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2195,Z5705,Z2195,Z2195⟩,⟨Z2758,(R (R Z6827 u4 4) u68 68),Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2930 121),Z6928,(R u65 Z33 65)⟩,⟨Z924,Z3760,(R Z7742 u104 104),Z924⟩,⟨Z1641,Z5065,Z1641,Z1641⟩,⟨Z2382,(R (R Z6006 u4 4) u68 68),Z2382,Z2382⟩⟩,⟨⟨Z475,(R u57 Z3118 57),Z7083,Z475⟩,⟨(R u86 Z1140 86),Z4068,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1832,Z5180,Z1832,Z1832⟩,⟨Z2554,(R (R Z6602 u104 104) u108 108),Z2554,Z2554⟩⟩,⟨⟨(R Z668 u69 69),Z3305,Z7242,(R Z668 u69 69)⟩,⟨Z1347,Z4312,Z1347,Z1347⟩,⟨(R u101 Z1999 101),Z5401,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2665,(R (R Z6764 u4 4) u68 68),Z2665,Z2665⟩⟩,⟨⟨Z759,Z3579,(R Z7468 u108 108),Z759⟩,⟨Z1496,Z4608,Z1496,Z1496⟩,⟨Z2232,Z5768,Z2232,Z2232⟩,⟨(R u86 Z2797 86),(R (R Z6843 u4 4) u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z2947 57),Z6978,Z88⟩,⟨(R u91 Z979 91),Z3813,(R Z7773 u104 104),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5085,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2415,Z6058,Z2415,Z2415⟩⟩,⟨⟨Z504,(R Z3180 u64 64),Z7116,Z504⟩,⟨Z1182,Z4124,Z1182,Z1182⟩,⟨(R u37 Z1881 37),Z5243,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2583,(R (R Z6713 u4 4) u68 68),Z2583,Z2583⟩⟩,⟨⟨Z684,Z3339,Z7301,Z684⟩,⟨(R u91 Z1378 91),Z4432,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2117,Z5594,Z2117,Z2117⟩,⟨Z2686,(R (R Z6782 u4 4) u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u8 Z786 8),Z3620,(R Z7541 u104 104),(R u8 Z786 8)⟩,⟨(R u86 Z1528 86),Z4664,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u37 Z2281 37),Z5789,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2834,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2834,Z2834⟩⟩⟩,⟨⟨⟨Z300,(R u121 Z2979 121),(R (R Z7009 u104 104) u108 108),Z300⟩,⟨Z1033,Z3835,(R (R Z7799 u104 104) u108 108),Z1033⟩,⟨Z1752,Z5132,Z1752,Z1752⟩,⟨Z2442,Z6228,Z2442,Z2442⟩⟩,⟨⟨(R u91 Z548 91),Z3206,(R Z7147 u104 104),(R u91 Z548 91)⟩,⟨Z1210,Z4183,Z1210,Z1210⟩,⟨(R u37 Z1906 37),Z5301,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2616,(R (R (R Z6730 u4 4) u64 64) u68 68),Z2616,Z2616⟩⟩,⟨⟨Z706,Z3434,Z7399,Z706⟩,⟨(R u27 Z1395 27),Z4496,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2161,Z5675,Z2161,Z2161⟩,⟨(R u37 Z2706 37),(R (R (R Z6799 u4 4) u68 68) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z815,Z3666,(R Z7653 u108 108),Z815⟩,⟨Z1549,Z4724,Z1549,Z1549⟩,⟨(R u101 Z2322 101),Z5853,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2860,(R (R Z6876 u4 4) u68 68),Z2860,Z2860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2896,Z6902,(R u1 Z16 1)⟩,⟨Z898,Z3745,Z7685,Z898⟩,⟨(R u91 Z1597 91),Z5021,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2366,(R (R Z5984 u4 4) u68 68),Z2366,Z2366⟩⟩,⟨⟨(R u1 Z415 1),Z3089,(R Z7045 u104 104),(R u1 Z415 1)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z3881,Z7849,(R u86 (R u85 Z1128 85) 86)⟩,⟨Z1813,Z5164,Z1813,Z1813⟩,⟨(R u57 Z2490 57),(R Z6538 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3293,Z7190,(R (R Z617 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4268,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1961 37),Z5369,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2653,(R (R Z6752 u4 4) u68 68),Z2653,Z2653⟩⟩,⟨⟨Z737,Z3536,(R Z7453 u104 104),Z737⟩,⟨Z1447,Z4572,Z1447,Z1447⟩,⟨(R Z2219 u108 108),Z5712,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2775 u22 22),(R (R (R Z6831 u4 4) u68 68) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z2934 121),Z6940,(R u1 Z41 1)⟩,⟨Z929,Z3767,(R Z7746 u104 104),Z929⟩,⟨Z1648,Z5069,Z1648,Z1648⟩,⟨Z2389,(R (R Z6014 u4 4) u68 68),Z2389,Z2389⟩⟩,⟨⟨Z484,(R u121 Z3138 121),Z7090,Z484⟩,⟨Z1155,Z4084,Z1155,Z1155⟩,⟨(R (R Z1865 u104 104) u108 108),Z5184,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2563,(R Z6616 u104 104),Z2563,Z2563⟩⟩,⟨⟨Z672,Z3309,(R (R Z7265 u104 104) u108 108),Z672⟩,⟨Z1355,Z4384,Z1355,Z1355⟩,⟨(R u8 Z2027 8),Z5408,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2670,(R (R Z6769 u4 4) u68 68),Z2670,Z2670⟩⟩,⟨⟨Z765,Z3595,Z7474,Z765⟩,⟨Z1504,Z4624,Z1504,Z1504⟩,⟨Z2236,Z5774,Z2236,Z2236⟩,⟨Z2807,(R (R (R Z6847 u4 4) u64 64) u68 68),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u57 Z2951 57),Z6986,(R u65 Z125 65)⟩,⟨Z989,Z3818,(R (R Z7781 u64 64) u108 108),Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5106,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2427,(R Z6076 u108 108),Z2427,Z2427⟩⟩,⟨⟨Z508,Z3186,Z7124,Z508⟩,⟨(R u85 Z1187 85),Z4144,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1888 37),Z5254,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2587,(R (R Z6717 u4 4) u68 68),Z2587,Z2587⟩⟩,⟨⟨Z688,Z3375,Z7340,Z688⟩,⟨(R u91 Z1382 91),Z4448,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2129,Z5611,Z2129,Z2129⟩,⟨Z2690,(R (R (R Z6786 u4 4) u68 68) u108 108),Z2690,Z2690⟩⟩,⟨⟨(R u8 Z792 8),Z3637,Z7562,(R u8 Z792 8)⟩,⟨(R u86 Z1535 86),Z4680,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u37 Z2290 37),Z5800,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2841,(R (R (R Z6864 u4 4) u68 68) u108 108),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R u57 (R u27 Z3003 27) 57),(R Z7013 u104 104),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1039 u68 68),Z3854,(R Z7803 u104 104),(R Z1039 u68 68)⟩,⟨Z1759,Z5136,Z1759,Z1759⟩,⟨Z2450,Z6288,Z2450,Z2450⟩⟩,⟨⟨(R u91 Z557 91),Z3210,(R (R Z7151 u64 64) u104 104),(R u91 Z557 91)⟩,⟨(R u8 Z1220 8),Z4200,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1910 37),Z5328,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2626,(R (R Z6734 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z710,Z3443,(R Z7427 u108 108),Z710⟩,⟨(R u27 Z1399 27),Z4512,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2165 u108 108),Z5679,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u101 Z2729 101),(R (R Z6803 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z824 u72 72),Z3690,Z7657,(R Z824 u72 72)⟩,⟨(R u27 Z1559 27),Z4913,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2332,(R (R Z5953 u4 4) u68 68),Z2332,Z2332⟩,⟨Z2866,(R (R Z6881 u4 4) u68 68),Z2866,Z2866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2909 u104 104),Z6911,(R u65 Z21 65)⟩,⟨(R Z908 u22 22),Z3750,Z7700,(R Z908 u22 22)⟩,⟨Z1627,Z5033,Z1627,Z1627⟩,⟨Z2371,(R (R Z5992 u4 4) u68 68),Z2371,Z2371⟩⟩,⟨⟨(R u65 Z437 65),(R Z3102 u108 108),Z7057,(R u65 Z437 65)⟩,⟨(R u86 Z1132 86),Z3885,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1819,Z5171,Z1819,Z1819⟩,⟨(R u121 Z2523 121),Z6564,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z642,Z3297,Z7196,Z642⟩,⟨Z1307,Z4284,Z1307,Z1307⟩,⟨(R u37 Z1971 37),Z5376,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2657,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2657,Z2657⟩⟩,⟨⟨Z749,Z3564,Z7459,Z749⟩,⟨Z1470,Z4584,Z1470,Z1470⟩,⟨Z2224,Z5754,Z2224,Z2224⟩,⟨(R Z2779 u22 22),(R (R Z6835 u4 4) u68 68),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z2939 121),(R Z6951 u104 104),(R u1 Z45 1)⟩,⟨(R u27 Z945 27),Z3784,Z7755,(R u27 Z945 27)⟩,⟨Z1652,Z5074,Z1652,Z1652⟩,⟨Z2401,(R (R Z6021 u4 4) u68 68),Z2401,Z2401⟩⟩,⟨⟨Z489,Z3155,Z7108,Z489⟩,⟨(R Z1169 u21 21),Z4096,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5188,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2571,(R Z6630 u108 108),Z2571,Z2571⟩⟩,⟨⟨Z676,Z3313,(R Z7270 u104 104),Z676⟩,⟨(R u27 Z1363 27),Z4400,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2032,Z5517,Z2032,Z2032⟩,⟨Z2677,(R (R Z6773 u4 4) u68 68),Z2677,Z2677⟩⟩,⟨⟨Z773,Z3603,Z7502,Z773⟩,⟨Z1512,Z4640,Z1512,Z1512⟩,⟨Z2240,Z5778,Z2240,Z2240⟩,⟨Z2815,(R (R Z6851 u4 4) u68 68),Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u57 Z2955 57),Z6997,(R u65 Z130 65)⟩,⟨(R Z1012 u4 4),Z3823,Z7788,(R Z1012 u4 4)⟩,⟨Z1726,Z5112,Z1726,Z1726⟩,⟨Z2432,Z6096,Z2432,Z2432⟩⟩,⟨⟨Z512,Z3195,Z7133,Z512⟩,⟨Z1193,Z4160,Z1193,Z1193⟩,⟨(R u101 Z1892 101),Z5273,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2591,(R (R Z6722 u4 4) u68 68),Z2591,Z2591⟩⟩,⟨⟨Z698,Z3382,Z7358,Z698⟩,⟨(R u91 Z1387 91),Z4464,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2135,Z5634,Z2135,Z2135⟩,⟨Z2694,(R (R Z6790 u4 4) u68 68),Z2694,Z2694⟩⟩,⟨⟨Z796,Z3644,(R Z7644 u104 104),Z796⟩,⟨Z1539,Z4696,Z1539,Z1539⟩,⟨(R u101 Z2304 101),Z5816,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2852,(R (R (R (R Z6868 u4 4) u64 64) u68 68) u108 108),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),(R u121 (R u91 Z3029 91) 121),(R Z7017 u108 108),(R u8 Z355 8)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z3861,(R Z7809 u104 104),(R u86 (R u85 Z1070 85) 86)⟩,⟨Z1763,Z5149,Z1763,Z1763⟩,⟨(R Z2459 u64 64),(R Z6320 u104 104),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z581,(R Z3236 u64 64),Z7158,Z581⟩,⟨(R u86 Z1231 86),Z4216,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u37 Z1914 37),Z5343,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2633,(R (R Z6739 u4 4) u68 68),Z2633,Z2633⟩⟩,⟨⟨Z714,Z3460,Z7431,Z714⟩,⟨(R u27 Z1403 27),Z4528,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2169 u108 108),Z5686,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z6819 u4 4) u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z828 u72 72),Z3696,(R Z7663 u104 104),(R Z828 u72 72)⟩,⟨(R u27 Z1566 27),Z4984,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2342,(R (R Z5958 u4 4) u68 68),Z2342,Z2342⟩,⟨Z2875,Z6889,Z2875,Z2875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42994 ok42994)
