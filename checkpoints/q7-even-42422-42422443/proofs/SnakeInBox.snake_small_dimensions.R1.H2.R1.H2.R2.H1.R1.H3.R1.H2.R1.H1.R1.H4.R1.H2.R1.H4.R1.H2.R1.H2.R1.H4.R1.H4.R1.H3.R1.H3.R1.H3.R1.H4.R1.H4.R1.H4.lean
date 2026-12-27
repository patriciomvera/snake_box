import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s31236 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7969714100451206758426) (lf 155653)) (node (lf 8412526040113757855876) (lf 131950456062064) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1843401) (lf 1080981565829988410) (lf 1843401) (lf 1843401)) (node (lf 16980484325) (lf 1022420480646676518) (lf 16980484325) (lf 16980484325))) (node (node (lf 1384593) (lf 125353386082332) (lf 8191327234213792120864) (lf 1384593)) (node (lf 8707709976289488486540) (lf 113258154016796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348809) (lf 8855473100950141190230) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114405) (lf 5903597691702104670220) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 98964972453940) (lf 8191345279398627213400) (lf 12013756563)) (node (lf 12416622761) (lf 9150611975841031946284) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 1022398488668962828) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523849841) (lf 8117414146134136815628) (lf 8523849841) (lf 8523849841))) (node (node (lf 51131384602653) (lf 113258154016773) (lf 51131384602653) (lf 51131384602653)) (node (lf 8486466157489772093574) (lf 9298122882434240004148) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500755045) (lf 1022413882503069718) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260711) (lf 8117261028144852451348) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3359083) (lf 6936804518712649908250) (lf 1204359)) (node (lf 7046766631) (lf 1035922479140667420) (lf 7046766631) (lf 7046766631)) (node (lf 1728659) (lf 126452293746746) (lf 1728659) (lf 1728659)) (node (lf 16175194343) (lf 1130512369932877872) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 810742494416699399) (lf 8117450188125295378468) (lf 13624270987)) (node (lf 11879686289) (lf 1117015860944044060) (lf 11879686289) (lf 11879686289)) (node (lf 16711950553) (lf 8486529214475047567450) (lf 16711950553) (lf 16711950553)) (node (lf 7986798679) (lf 7969660049559096819724) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 3892756485) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064438813) (lf 131948912001070) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690018337) (lf 1022439170599796748) (lf 53332690018337) (lf 53332690018337)) (node (lf 3383707) (lf 8117234003248553295886) (lf 3383707) (lf 3383707))) (node (node (lf 1269911) (lf 117656804900950) (lf 1269911) (lf 1269911)) (node (lf 1777865) (lf 8855473082258443518004) (lf 1777865) (lf 1777865)) (node (lf 136904835915945) (lf 1022407285701640218) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 8191102047635353419796) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3375485) (lf 8117306070738196004896) (lf 1613957)) (node (lf 15637881001) (lf 138546786975772) (lf 15637881001) (lf 15637881001)) (node (lf 1098999269854691524) (lf 8855419053356566134862) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 958515) (lf 1044959920468590648) (lf 958515) (lf 958515))) (node (node (lf 9961448974183116652550) (lf 94566456066053) (lf 8117414165925346115632) (lf 9961448974183116652550)) (node (lf 33538661720085) (lf 136347898544156) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439179) (lf 9298185957018279116896) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 8191048000041778364428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805780631) (lf 138546787041285) (lf 10805780631) (lf 10805780631)) (node (lf 1515681) (lf 1135026961187029038) (lf 1515681) (lf 1515681)) (node (lf 811075) (lf 1022420479036063758) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 8191075022739054264334) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471455658000) (lf 1035951066443415557) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13624713357) (lf 1135020364117164086) (lf 13624713357) (lf 13624713357)) (node (lf 909387) (lf 1022408385615937568) (lf 909387) (lf 909387)) (node (lf 3440955) (lf 8191345242015231868948) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335889) (lf 9060139013) (lf 8191183119025716002848) (lf 335889)) (node (lf 90673421238059478307651620) (lf 8456159260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441748119) (lf 8265123247394833252438) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 1022439174357893188) (lf 2023603) (lf 2023603))) (node (node (lf 1187983) (lf 125353386082350) (lf 8560280143281303289912) (lf 1187983)) (node (lf 9002839869819446395028) (lf 1135001672419328044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810651) (lf 1080989263351119972) (lf 1810651) (lf 1810651)) (node (lf 2072827) (lf 8191093036038052151308) (lf 2072827) (lf 2072827))) (node (node (lf 119857170497674) (lf 131950455947322) (lf 119857170497674) (lf 119857170497674)) (node (lf 1614019) (lf 98959939256372) (lf 1614019) (lf 1614019)) (node (lf 9003074083391570215076) (lf 1022413882368851988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440925) (lf 8560280120191559106574) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 125352782102533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198023) (lf 1035953265466703926) (lf 13893198023) (lf 13893198023)) (node (lf 1859755) (lf 1022408385884373028) (lf 1859755) (lf 1859755)) (node (lf 3457359) (lf 8117360108436166410262) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548871) (lf 3424613) (lf 8117306067439661121562) (lf 548871)) (node (lf 88858040197222780681601030) (lf 136347898544133) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1974417) (lf 1080983764853276730) (lf 1974417) (lf 1974417)) (node (lf 16980484269) (lf 1130512369261789222) (lf 16980484269) (lf 16980484269))) (node (node (lf 1646761) (lf 131948911755271) (lf 6789149506826970382372) (lf 1646761)) (node (lf 26941189316623) (lf 1080981565829988380) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900407449987498008) (lf 9150666042126304673878) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2072821) (lf 7231763265011608305676) (lf 2072821) (lf 2072821))) (node (node (lf 83417800140907063963435012) (lf 1008905281503756340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622825) (lf 9150666019036560490540) (lf 16711622825) (lf 16711622825)) (node (lf 15101321431) (lf 1022407284762116108) (lf 15101321431) (lf 15101321431)) (node (lf 8523751521) (lf 8117450174931155845132) (lf 8523751521) (lf 8523751521))) (node (node (lf 51131384569869) (lf 1008923973335646294) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973286983) (lf 981883683269722164) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 1130506870629826582) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457325) (lf 6493974571253223391252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3506539) (lf 8117414153830718210074) (lf 1597579)) (node (lf 3825606697) (lf 94566456066076) (lf 3825606697) (lf 3825606697)) (node (lf 14698569923) (lf 1135043453861691450) (lf 14698569923) (lf 14698569923)) (node (lf 7584161841) (lf 1022439173015715888) (lf 7584161841) (lf 7584161841))) (node (node (lf 1155085) (lf 94566925942828) (lf 8560081975002093977638) (lf 1155085)) (node (lf 1080961228892078224) (lf 1080989262411497500) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 136904298930377) (lf 8855473103149164445786) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130775) (lf 5682272791614206427148) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 117656804573238) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 981897974504865838) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321697) (lf 1130484879860072462) (lf 6510321697) (lf 6510321697)) (node (lf 3260681) (lf 7305586271203111387150) (lf 3260681) (lf 3260681))) (node (node (lf 1826971) (lf 1026940570868416602) (lf 1826971) (lf 1826971)) (node (lf 6107553867) (lf 9150666023434607001652) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803273) (lf 1022420479841370138) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408183) (lf 8191147083631627206676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3473789) (lf 7969741125347505913888) (lf 319495)) (node (lf 3959791659) (lf 1026919677798285340) (lf 3959791659) (lf 3959791659)) (node (lf 1098999269451923604) (lf 9150593980134220103758) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 811091) (lf 1022435875286089788) (lf 811091) (lf 811091))) (node (node (lf 13892722831) (lf 3624255493) (lf 8560172052492199690288) (lf 13892722831)) (node (lf 93091568025196665124454420) (lf 810742494819418156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956933029609626) (lf 9298194964217533874272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136904835801273) (lf 6493974566855176880140) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416393365) (lf 8926511158) (lf 12416393365) (lf 12416393365)) (node (lf 12685025441) (lf 1080987063388209198) (lf 12685025441) (lf 12685025441)) (node (lf 1859747) (lf 1130512367651176462) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 7305703364793423233038) (lf 3277077) (lf 3277077))) (node (node (lf 1319057) (lf 1080987064931844192) (lf 1319057) (lf 1319057)) (node (lf 1810573) (lf 1117010363385823286) (lf 1810573) (lf 1810573)) (node (lf 614443) (lf 1022418281220735008) (lf 614443) (lf 614443)) (node (lf 3350935) (lf 6936669408524805292054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598057) (lf 94566925828124) (lf 7969840204539308245024) (lf 598057)) (node (lf 95119232770189) (lf 125351036928028) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415303) (lf 9298140915524447191126) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 1130524466037358662) (lf 1859795) (lf 1859795))) (node (node (lf 1319057) (lf 131950321729582) (lf 8117459208518689669180) (lf 1319057)) (node (lf 31339772698647) (lf 8265105209906579554348) (lf 31339772698647) (lf 31339772698647)) (node (lf 2072797) (lf 9150666050922397696102) (lf 2072797) (lf 2072797)) (node (lf 8389566557) (lf 8191102043237306908684) (lf 8389566557) (lf 8389566557))) (node (node (lf 51129505521691) (lf 138547391594554) (lf 51129505521691) (lf 51129505521691)) (node (lf 1630279) (lf 1135006070465806388) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1022425976996937748) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 6936651393026784149524) (lf 3211553) (lf 3211553))) (node (node (lf 88255274378863047984037892) (lf 1117019159478976517) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165199) (lf 126452293746742) (lf 13893165199) (lf 13893165199)) (node (lf 9224444023323630321834) (lf 1022420480512458788) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3211609) (lf 7969840199041750106134) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 7305658335394219212826) (lf 286739)) (node (lf 1035920284480454790) (lf 138547391611004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728595) (lf 1080987063388209210) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 1022439172344627238) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812045835) (lf 138546786828293) (lf 6789194542823244169252) (lf 1812045835)) (node (lf 26941189365801) (lf 1008926169741606940) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564384969) (lf 1117010363788755030) (lf 14564384969) (lf 14564384969)) (node (lf 2007221) (lf 5682263784414951669772) (lf 2007221) (lf 2007221))) (node (node (lf 12147925139) (lf 1035926879268028468) (lf 12147925139) (lf 12147925139)) (node (lf 11585104750433446281242) (lf 1116987274044571692) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14967070927) (lf 1022420478901846028) (lf 14967070927) (lf 14967070927)) (node (lf 8121098337) (lf 8117540246923703418892) (lf 8121098337) (lf 8121098337))) (node (node (lf 1319067) (lf 1080981565829988357) (lf 1319067) (lf 1319067)) (node (lf 7047159881) (lf 9150593965840568942644) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487591464) (lf 1022435872735952918) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457327) (lf 8117288049742616723476) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 8117540254620284813338) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 113254932529180) (lf 11879653543) (lf 11879653543)) (node (lf 14832787605) (lf 8265105228598277226574) (lf 14832787605) (lf 14832787605)) (node (lf 16175177961) (lf 1022424879901212728) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887652990688889487364) (lf 1008900883457245228) (lf 8191201136722760400934) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 1080990361923141660) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 9298239996915272777818) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131097) (lf 8117243009348296425484) (lf 8121131097) (lf 8121131097))) (node (node (lf 5972893719) (lf 125351036895237) (lf 5972893719) (lf 5972893719)) (node (lf 16980091061) (lf 981902372551442478) (lf 16980091061) (lf 16980091061)) (node (lf 15101321377) (lf 1130488178395004942) (lf 15101321377) (lf 15101321377)) (node (lf 3195149) (lf 6789095451536813932558) (lf 3195149) (lf 3195149))) (node (node (lf 1826959) (lf 1135026961791287386) (lf 1826959) (lf 1826959)) (node (lf 1663115) (lf 1116991672091082804) (lf 1663115) (lf 1663115)) (node (lf 8855486620552901755048) (lf 1022435873004388378) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522871) (lf 8191183112428646236180) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3383707) (lf 6789194540624220913696) (lf 1368199)) (node (lf 11611234467) (lf 1135006070465789980) (lf 11611234467) (lf 11611234467)) (node (lf 52232775720983) (lf 1026933973194670158) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 999902478013808700) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 8925954094) (lf 8191345257408394657840) (lf 1140973581)) (node (lf 99517816152213) (lf 94561892745260) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057755) (lf 1080987064327864416) (lf 68725987057755) (lf 68725987057755)) (node (lf 9187586568371679461560) (lf 7969714092754625363980) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139161) (lf 123151745236997) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 125352782102574) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1022439170734014478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 8191201123528620867598) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 123154228822112) (lf 1335331) (lf 1335331)) (node (lf 15906611341) (lf 1080983764853276726) (lf 15906611341) (lf 15906611341)) (node (lf 2056429) (lf 1022424878290599968) (lf 2056429) (lf 2056429)) (node (lf 3293509) (lf 6493974572352735019030) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253511) (lf 8925921308) (lf 7305793446681575456800) (lf 1253511)) (node (lf 103915728511117) (lf 8456192028) (lf 103915728511117) (lf 103915728511117)) (node (lf 135804653068487) (lf 8855446079352376918102) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 1022438076188426328) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 138547391594542) (lf 8560262131081817030716) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 9298140892434703007788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 1117019159881777254) (lf 69825498701915) (lf 69825498701915)) (node (lf 1139548161054703836) (lf 8117360102938608271372) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537051025421) (lf 963883579015348302) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217785703672605851654) (lf 1026919677798334516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1022439171136667668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326241) (lf 5903651739295679725588) (lf 3326241) (lf 3326241))) (node (node (lf 125905692565667) (lf 126452293746693) (lf 125905692565667) (lf 125905692565667)) (node (lf 8781650092016033906830) (lf 136347898544182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194605) (lf 1022435873675477028) (lf 7584194605) (lf 7584194605)) (node (lf 3342681) (lf 8117540252421261557782) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 6936768489915630878746) (lf 1204357)) (node (lf 1384489) (lf 94561624227868) (lf 1384489) (lf 1384489)) (node (lf 6107586627) (lf 1135032458745249850) (lf 6107586627) (lf 6107586627)) (node (lf 7449927727) (lf 1022420481317765168) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 8926511132) (lf 6936804524210208047140) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 119855223881756) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930391) (lf 8855446081551400173658) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 6789068428839538032652) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632912558071889926) (lf 1135006071070359604) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548349) (lf 131948911968302) (lf 1548349) (lf 1548349)) (node (lf 53332690051161) (lf 1022435872064864268) (lf 53332690051161) (lf 53332690051161)) (node (lf 3416479) (lf 5903624714399380570126) (lf 3416479) (lf 3416479))) (node (node (lf 14966595735) (lf 1135024762768031830) (lf 14966595735) (lf 14966595735)) (node (lf 15638012103) (lf 8855464075059188760628) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 1130525562327777302) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211569) (lf 6936714443421567451156) (lf 3211569) (lf 3211569)))) (node (node (node (lf 565253) (lf 3424633) (lf 6125057710773940551712) (lf 565253)) (node (lf 12416524453) (lf 125351036829724) (lf 12416524453) (lf 12416524453)) (node (lf 14564237461) (lf 9298122896727891165262) (lf 14564237461) (lf 14564237461)) (node (lf 1085498367919587504) (lf 1022438074040942648) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11611021453) (lf 1116987274514333740) (lf 8191345251910836518950) (lf 11611021453)) (node (lf 1482805) (lf 1117024657037197340) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 1135026961321525338) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8120901689) (lf 6789095450437302304780) (lf 8120901689) (lf 8120901689))) (node (node (lf 3825475609) (lf 126452897726518) (lf 3825475609) (lf 3825475609)) (node (lf 1548473) (lf 1135024762163740718) (lf 1548473) (lf 1548473)) (node (lf 15101272225) (lf 1022408384407977998) (lf 15101272225) (lf 15101272225)) (node (lf 3326221) (lf 6493974567954688507918) (lf 3326221) (lf 3326221))) (node (node (lf 53328528777233) (lf 119855828156506) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698504387) (lf 138546787074102) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 1022439171539320858) (lf 893027) (lf 893027)) (node (lf 3277113) (lf 8560136008302017871892) (lf 3277113) (lf 3277113)))) (node (node (node (lf 204805) (lf 3506559) (lf 8191147090228696973344) (lf 204805)) (node (lf 33538393350181) (lf 123151745204252) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232641372183) (lf 1080977168723214414) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 1022425980218163268) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 119852807602181) (lf 8560136028093227171896) (lf 3288473613)) (node (lf 103915996881045) (lf 94566456148012) (lf 103915996881045) (lf 103915996881045)) (node (lf 1567305453124927516) (lf 9150621013826612281444) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1024123) (lf 6125057699778824273932) (lf 1024123) (lf 1024123))) (node (node (lf 50031738724379) (lf 125353251864634) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 131949851967534) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022401787740766228) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162395) (lf 8560181040999756775438) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 1117018059967332357) (lf 12013838499) (lf 12013838499)) (node (lf 43435743043599) (lf 1080987063388209206) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056431) (lf 1130524463487221792) (lf 2056431) (lf 2056431)) (node (lf 3260743) (lf 8117288050842128351254) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253509) (lf 117656804573212) (lf 8117459193125526880288) (lf 1253509)) (node (lf 130303739076749) (lf 1035941170838618140) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076770979996205891734) (lf 8486529212276024311894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 1022439175968505948) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094675) (lf 9060728878) (lf 8191345268403510935620) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 9150593961442522431532) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232909938767) (lf 1135039055949430896) (lf 52232909938767) (lf 52232909938767)) (node (lf 9335178535360133824700) (lf 8117396131735627300876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537319477269) (lf 1117005965339246597) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023109831) (lf 9298086853637220974644) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 1130491477466808342) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 6936669407425293664276) (lf 3309861) (lf 3309861))) (node (node (lf 6641602578041397330052) (lf 1135039056419192944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695889) (lf 1135020364117164090) (lf 1695889) (lf 1695889)) (node (lf 16175177957) (lf 1022413883576811558) (lf 16175177957) (lf 16175177957)) (node (lf 3473755) (lf 6125039693076896153626) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 8117288053041151606810) (lf 548869)) (node (lf 1368103) (lf 1135043453861691397) (lf 1368103) (lf 1368103)) (node (lf 1974473) (lf 1135024762163740730) (lf 1974473) (lf 1974473)) (node (lf 1941733) (lf 1130506871703568422) (lf 1941733) (lf 1941733))) (node (node (lf 1646737) (lf 126452897726492) (lf 8560262115688654241824) (lf 1646737)) (node (lf 8707709974640019669132) (lf 981902372551442460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769431) (lf 9150621006130030886998) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040053) (lf 6493893502061884063756) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 98965106671668) (lf 8560280160873489334360) (lf 14161240211)) (node (lf 12416622745) (lf 9298185928430976794668) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195727) (lf 1022399588180606988) (lf 123710025195727) (lf 123710025195727)) (node (lf 8523849825) (lf 8191201122429109239820) (lf 8523849825) (lf 8523849825))) (node (node (lf 33537050976269) (lf 113258624172110) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 963869284760207412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498697) (lf 1130500273559961622) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309863) (lf 8191048004439824875540) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3391851) (lf 7969822186842263846938) (lf 1335431)) (node (lf 3288670245) (lf 1080958476085461020) (lf 3288670245) (lf 3288670245)) (node (lf 14698602707) (lf 1117024657037197370) (lf 14698602707) (lf 14698602707)) (node (lf 16175194319) (lf 1022435874480783408) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 810742499986800684) (lf 8191345250811324891172) (lf 11476885643)) (node (lf 16174686381) (lf 1135030259721961500) (lf 16174686381) (lf 16174686381)) (node (lf 15101272217) (lf 8855464095949909688410) (lf 15101272217) (lf 15101272217)) (node (lf 7986798647) (lf 8117234002149041668108) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429659287) (lf 8925954102) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860077) (lf 136347495383086) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338081) (lf 1130525561656688652) (lf 6510338081) (lf 6510338081)) (node (lf 3178761) (lf 8191020979543525720078) (lf 3178761) (lf 3178761))) (node (node (lf 14966546583) (lf 1008926172358901850) (lf 14966546583) (lf 14966546583)) (node (lf 1908937) (lf 9150620987438333214772) (lf 1908937) (lf 1908937)) (node (lf 136905372803301) (lf 1022408385213284378) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 6789194534027151147028) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3391869) (lf 6494001599448057430048) (lf 1105927)) (node (lf 8560118009301034123428) (lf 8456093724) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990910679371776148) (lf 9150566958536455831630) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 974947) (lf 1022424880169648188) (lf 974947) (lf 974947))) (node (node (lf 9961593089371192508422) (lf 94566926499884) (lf 8191201142220318539824) (lf 9961593089371192508422)) (node (lf 93091568025198314593337380) (lf 138546921832476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733373595) (lf 1026943868799320160) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775325369) (lf 8559982881516640485388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416393367) (lf 138547391594550) (lf 12416393367) (lf 12416393367)) (node (lf 1450145) (lf 119855223881774) (lf 1450145) (lf 1450145)) (node (lf 1876195) (lf 1130506870092955662) (lf 1876195) (lf 1876195)) (node (lf 3293455) (lf 6125057700878335901710) (lf 3293455) (lf 3293455))) (node (node (lf 1297089471455625232) (lf 1035951068523839584) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14832722061) (lf 113258154016822) (lf 14832722061) (lf 14832722061)) (node (lf 909355) (lf 1130494776672829472) (lf 909355) (lf 909355)) (node (lf 3473723) (lf 8560280123490093989908) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598033) (lf 117656804573189) (lf 8560118000500578123808) (lf 598033)) (node (lf 90673421238057828838834188) (lf 113254932627484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122610110881991) (lf 8412697199984778100822) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 1044959921273897028) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 126452763508782) (lf 8117450201319434911804) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 94566456180780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843421) (lf 9298276031209849946212) (lf 1843421) (lf 1843421)) (node (lf 2056411) (lf 6936723446222775697420) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 136347495383045) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543875) (lf 1008905279020384308) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1022418280415428628) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 5682272796012252938260) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 125353252077668) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 125352782102582) (lf 14966972619) (lf 14966972619)) (node (lf 2056395) (lf 747687706351681572) (lf 2056395) (lf 2056395)) (node (lf 3424599) (lf 7969822184643240591382) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 6494001596149522546714) (lf 155659)) (node (lf 88859811084653856798556166) (lf 136348368355448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079625) (lf 1135026961187029050) (lf 16175079625) (lf 16175079625)) (node (lf 1941677) (lf 1022435873809694758) (lf 1941677) (lf 1941677))) (node (node (lf 7379454317793767374980) (lf 131950455947292) (lf 6936723459416915230756) (lf 7379454317793767374980)) (node (lf 11142328842871013457958) (lf 1117010363385823260) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12691900403601495359512) (lf 9298239994716249522262) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549813) (lf 7305550241306580729868) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182728842672787832836) (lf 1026919677798285317) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 9298239971626505338924) (lf 16711622809) (lf 16711622809)) (node (lf 15101321423) (lf 1022408384273760268) (lf 15101321423) (lf 15101321423)) (node (lf 8389599345) (lf 8191237151226128269324) (lf 8389599345) (lf 8389599345))) (node (node (lf 85837127663780156267462668) (lf 1026938369496236037) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047028807) (lf 8412724202890844700724) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 1022424877619511318) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522861) (lf 6789122476433113088020) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3285391) (lf 8191201130125690634266) (lf 1335443)) (node (lf 7046832169) (lf 98959536537628) (lf 7046832169) (lf 7046832169)) (node (lf 14832836819) (lf 136347898544186) (lf 14832836819) (lf 14832836819)) (node (lf 16175194345) (lf 1130525564072607792) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957921293) (lf 94567060160556) (lf 6936804525309719674918) (lf 24740957921293)) (node (lf 1466419) (lf 1117018059967332380) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 9298194960918998990938) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577781975) (lf 5903633720499123699724) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 119852807667717) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810909) (lf 1008919572671741998) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510288929) (lf 1022399588314824718) (lf 6510288929) (lf 6510288929)) (node (lf 3293449) (lf 8117243010447808053262) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 1035947770123173978) (lf 1237135) (lf 1237135)) (node (lf 1695947) (lf 9298239976024551850036) (lf 1695947) (lf 1695947)) (node (lf 136905372803241) (lf 1130506870898262042) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 6936804515414115024916) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3506557) (lf 8117315077937450762272) (lf 581639)) (node (lf 3959808043) (lf 1035926877187244060) (lf 3959808043) (lf 3959808043)) (node (lf 1098999269854576788) (lf 9298167932724164952142) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 811059) (lf 1130522266342981692) (lf 811059) (lf 811059))) (node (node (lf 13892706443) (lf 8925921326) (lf 8560181059691454447664) (lf 13892706443)) (node (lf 101716973740181) (lf 8264952087519248678956) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224362949183415074970) (lf 1035951068054077536) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121531563521933528) (lf 6789122472035066576908) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563877013) (lf 9060728886) (lf 14563877013) (lf 14563877013)) (node (lf 12416589985) (lf 1117015860944044078) (lf 12416589985) (lf 12416589985)) (node (lf 1876069) (lf 1022435872199081998) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 7969786151448175050766) (lf 3293461) (lf 3293461))) (node (node (lf 1843361) (lf 1135030259721961477) (lf 1843361) (lf 1843361)) (node (lf 1941645) (lf 1135024762163740726) (lf 1941645) (lf 1941645)) (node (lf 109412288176133264657432618) (lf 1130504672277626912) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3547567) (lf 7969687076654419230742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 94567060045852) (lf 8117414157129253093408) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 131948912001052) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311441649815) (lf 981902374967394390) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 1022439174492110918) (lf 1859763) (lf 1859763))) (node (node (lf 1450129) (lf 136347495284741) (lf 8191246184813662093372) (lf 1450129)) (node (lf 30239992635415) (lf 963864886713696300) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 9298240003512342544486) (lf 1826911) (lf 1826911)) (node (lf 8389369917) (lf 6789194529629104635916) (lf 8389369917) (lf 8389369917))) (node (node (lf 15944730714125) (lf 138547525812282) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151028807) (lf 98964502659124) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563297027211302) (lf 1022435872601735188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 7969669061156398088212) (lf 3244321) (lf 3244321))) (node (node (lf 88255274414891845003001860) (lf 1135033558256893957) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040845519) (lf 1135039055815114806) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 1130506871569350692) (lf 1941613) (lf 1941613)) (node (lf 3227993) (lf 8117414151631694954518) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 7969741122048971030554) (lf 548883)) (node (lf 1035920284480454790) (lf 138547525828732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107619411) (lf 1117015860944044090) (lf 6107619411) (lf 6107619411)) (node (lf 7584210991) (lf 1130525563401519142) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812062219) (lf 138547391594524) (lf 8117360116132747804708) (lf 1812062219)) (node (lf 26941189365777) (lf 1026940568519524380) (lf 26941189365777) (lf 26941189365777)) (node (lf 16711885015) (lf 1135024762298269782) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 5903624713299868942348) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 1080962874132037637) (lf 12147957909) (lf 12147957909)) (node (lf 11585104750433446215706) (lf 1135001672554086444) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14967038159) (lf 1130506869958737932) (lf 14967038159) (lf 14967038159)) (node (lf 3195139) (lf 8560262104693537964044) (lf 3195139) (lf 3195139))) (node (node (lf 14966595739) (lf 1117010363385823237) (lf 14966595739) (lf 14966595739)) (node (lf 13490512069) (lf 9298167918430513791028) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205353373736) (lf 1022438071759241238) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506479) (lf 8191075026037589147668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 106501) (lf 3424627) (lf 8560262112390119358490) (lf 106501)) (node (lf 12416524455) (lf 117653515911196) (lf 12416524455) (lf 12416524455)) (node (lf 14161584277) (lf 8412679181188222074958) (lf 14161584277) (lf 14161584277)) (node (lf 132507057856689) (lf 1022425979412856888) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9887652997285959254020) (lf 1026915281966759980) (lf 8191246172719034187814) (lf 9887652997285959254020)) (node (lf 12148170915) (lf 1117019159478976540) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905995) (lf 1080983765792981082) (lf 52232909905995) (lf 52232909905995)) (node (lf 8121131065) (lf 5903651734897633214476) (lf 8121131065) (lf 8121131065))) (node (node (lf 2214797333) (lf 125353251864630) (lf 2214797333) (lf 2214797333)) (node (lf 16980091053) (lf 1008923970718318638) (lf 16980091053) (lf 16980091053)) (node (lf 15101305049) (lf 1022405085873045518) (lf 15101305049) (lf 15101305049)) (node (lf 3244301) (lf 6936669404126758780942) (lf 3244301) (lf 3244301))) (node (node (lf 999887088542466190) (lf 1135026961925505114) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13893198019) (lf 1135006070600597556) (lf 13893198019) (lf 13893198019)) (node (lf 9150634525732254580904) (lf 1130522264061280282) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178809) (lf 7231970434992514236436) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1630343) (lf 3408255) (lf 6936768493214165762080) (lf 1630343)) (node (lf 11611234443) (lf 98964502642716) (lf 11611234443) (lf 11611234443)) (node (lf 48934106488855) (lf 1035941172449427534) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 1022439173821022268) (lf 2056437) (lf 2056437))) (node (node (lf 2214731791) (lf 113258757996590) (lf 8560280138883256778800) (lf 2214731791)) (node (lf 103916265447589) (lf 1008900880973873196) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555816989) (lf 9298276029010826690656) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531562716496056) (lf 8117288045344570212364) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7969822190145161576596) (lf 123154228576314) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624729795) (lf 1135033558256893998) (lf 13624729795) (lf 13624729795)) (node (lf 107598382910851810972958756) (lf 1130525561790906382) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277079) (lf 7305793436785970806798) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 123154363039840) (lf 2617548835) (lf 2617548835)) (node (lf 1062970471896088716) (lf 1135026961187029046) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941707) (lf 1022425977802244128) (lf 1941707) (lf 1941707)) (node (lf 3342661) (lf 6789122477532624715798) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384583) (lf 9060139036) (lf 8117450185926272122912) (lf 1384583)) (node (lf 130304007577741) (lf 963883575726948380) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571270) (lf 9150593984532266614870) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 1130524467245318232) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812127763) (lf 138547525812270) (lf 8191345264005464424508) (lf 1812127763)) (node (lf 1515577) (lf 981879285223211052) (lf 1515577) (lf 1515577)) (node (lf 53332690001999) (lf 1135033558391292006) (lf 53332690001999) (lf 53332690001999)) (node (lf 1139548161054703804) (lf 8191147079233580695564) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51129237069837) (lf 1008919575289135182) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821732469624815622) (lf 1080962874132086836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 1044959918052671508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 6125012668180596998164) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 126452763705446) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695945) (lf 138546921832502) (lf 1695945) (lf 1695945)) (node (lf 8389501029) (lf 1022438072698765348) (lf 8389501029) (lf 8389501029)) (node (lf 3359067) (lf 8191327228716233981974) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 7969786158045244817434) (lf 1335429)) (node (lf 2751782949) (lf 94561892663324) (lf 2751782949) (lf 2751782949)) (node (lf 1761491) (lf 125352782102586) (lf 1761491) (lf 1761491)) (node (lf 8523735119) (lf 1130506872374657072) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 9060728860) (lf 8117396144929766834212) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 1026943867054456860) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709622509721) (lf 9150593986731289870426) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800679) (lf 6936642381429482881036) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 1135006071204577332) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064504365) (lf 138546787041326) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338141) (lf 1130522263121756172) (lf 6510338141) (lf 6510338141)) (node (lf 3482023) (lf 6789068429939049660430) (lf 3482023) (lf 3482023))) (node (node (lf 1319055) (lf 1135024762902249558) (lf 1319055) (lf 1319055)) (node (lf 1646789) (lf 9150611980239078457396) (lf 1646789) (lf 1646789)) (node (lf 132506789404873) (lf 1044959918186889238) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244337) (lf 7231862348601457147924) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3449251) (lf 6493992592248802672672) (lf 1155205)) (node (lf 15637749925) (lf 126450682675228) (lf 15637749925) (lf 15637749925)) (node (lf 16443449493) (lf 963883578411368526) (lf 16443449493) (lf 16443449493)) (node (lf 974965) (lf 1130524465097834552) (lf 974965) (lf 974965))) (node (node (lf 774698310208405636) (lf 1135001672419213317) (lf 8560280133385698639910) (lf 774698310208405636)) (node (lf 33538930286629) (lf 1135039055815114780) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584816600607743361050) (lf 8486529217773582450784) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66527500640313) (lf 6936669403027247153164) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 131948911968261) (lf 5972959257) (lf 5972959257)) (node (lf 1548465) (lf 117656200593454) (lf 1548465) (lf 1548465)) (node (lf 1013431976714764448) (lf 1130494775464869902) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162383) (lf 6789122473134578204686) (lf 3162383) (lf 3162383))) (node (node (lf 1297054836503805968) (lf 1026943867054456837) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14698504331) (lf 8456192054) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 1130525562596212762) (lf 893003) (lf 893003)) (node (lf 3309881) (lf 8117450179329202356244) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335877) (lf 3539327) (lf 6936804522011184791584) (lf 335877)) (node (lf 26941055082509) (lf 131948911968284) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 9298276019115222040654) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 1022435875822960708) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 123154228576302) (lf 8117540271112959230008) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 1008900880973905964) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1567320846489067548) (lf 9298194966416557129828) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1040507) (lf 6936714439023520940044) (lf 1040507) (lf 1040507))) (node (node (lf 10404368996933625331722) (lf 125353386082362) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1459205866317692932) (lf 1135043453861691438) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9003074085041039229124) (lf 1022405086275698708) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244315) (lf 8117540248023215046670) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 1135032458745249797) (lf 11476983971) (lf 11476983971)) (node (lf 52232104501263) (lf 1117015860944044086) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 1022439171941974048) (lf 1958091) (lf 1958091)) (node (lf 3342663) (lf 8191075027137100775446) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384581) (lf 123151744991237) (lf 8191246169420499304480) (lf 1384581)) (node (lf 6936768500368374268044) (lf 1080977167783411740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076798002144061472918) (lf 9150611998930776129622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 1130525567025397852) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 98959670804485) (lf 8560262136579375169606) (lf 12013707411)) (node (lf 94300641405253634983526424) (lf 9298167914032467279916) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364451415) (lf 1135043453995942008) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523800687) (lf 8191183108030599725068) (lf 8523800687) (lf 8523800687))) (node (node (lf 51129505521685) (lf 1135020364117164037) (lf 51129505521685) (lf 51129505521685)) (node (lf 7896134315035445444742) (lf 927840487741177908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 1022407285433204758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326245) (lf 7231817312605183361044) (lf 3326245) (lf 3326245))) (node (node (lf 8412490009117514285188) (lf 1135039056553410672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16174932169) (lf 113258154016826) (lf 16174932169) (lf 16174932169)) (node (lf 16980517101) (lf 1130500274633703462) (lf 16980517101) (lf 16980517101)) (node (lf 3490139) (lf 6493974574551758274586) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3375461) (lf 8191075029336124031002) (lf 90119)) (node (lf 56628540153895) (lf 1135043454465704056) (lf 56628540153895) (lf 56628540153895)) (node (lf 1974497) (lf 117656200593466) (lf 1974497) (lf 1974497)) (node (lf 15906676909) (lf 1022424878693253158) (lf 15906676909) (lf 15906676909))) (node (node (lf 1384601) (lf 131948911755269) (lf 8191345248612301635616) (lf 1384601)) (node (lf 8707709976289488437388) (lf 1008923970718318620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12691900407449987498056) (lf 9298194958719975735382) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712114357) (lf 6789041407241773760524) (lf 16712114357) (lf 16712114357))) (node (node (lf 7748434236364146507923) (lf 927840488210939956) (lf 8560289170271767347292) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 1026915281496997932) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 1022401787203895308) (lf 15101321435) (lf 15101321435)) (node (lf 8523817073) (lf 8560136003903971360780) (lf 8523817073) (lf 8523817073))) (node (node (lf 51129237020685) (lf 113258758389838) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 8265123228703135580212) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 1022418280549646358) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375405) (lf 8559982885914686996500) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3441003) (lf 8117396139432208695322) (lf 1204363)) (node (lf 3825541157) (lf 1116987273641295900) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 1135039055815114810) (lf 14430134467) (lf 14430134467)) (node (lf 16040911055) (lf 1022438073504071728) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 94561624227845) (lf 6789194543922755797030) (lf 13624369291)) (node (lf 16174686377) (lf 123153758814236) (lf 16174686377) (lf 16174686377)) (node (lf 16711885001) (lf 9298185953719744233562) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 113258757996598) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 138546787074094) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321753) (lf 1044959917515800588) (lf 6510321753) (lf 6510321753)) (node (lf 3211529) (lf 5903633721598635327502) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 1026940568519524357) (lf 1269903) (lf 1269903)) (node (lf 15638143177) (lf 9298194940028278063156) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899593) (lf 1022413882771505178) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473717) (lf 6936768486617095995412) (lf 3473717) (lf 3473717)))) (node (node (node (lf 122887) (lf 3416479) (lf 6789149504627947126816) (lf 122887)) (node (lf 1400875) (lf 98959939239964) (lf 1400875) (lf 1400875)) (node (lf 1098999269854691476) (lf 9298140911126400680014) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 974931) (lf 1022425979681292348) (lf 974931) (lf 974931))) (node (node (lf 81605370723237347941498886) (lf 98959536537605) (lf 8560136023695180660784) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 1008900880973807660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675210) (lf 8855473106447699329120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 6051252709085342334988) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563877015) (lf 138547525812278) (lf 14563877015) (lf 14563877015)) (node (lf 12685090993) (lf 1026943867054456878) (lf 12685090993) (lf 12685090993)) (node (lf 1892579) (lf 1022424877082640398) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 6936714440123032567822) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164750401552) (lf 1035951068658057312) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1810629) (lf 1008923970718318646) (lf 1810629) (lf 1810629)) (node (lf 811083) (lf 1022413883174158368) (lf 811083) (lf 811083)) (node (lf 3506491) (lf 5903651740395191353366) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335897) (lf 138547525812229) (lf 7231970441589584003104) (lf 335897)) (node (lf 97318390292621) (lf 119852807700508) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653084887) (lf 8855419057754612645974) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 1022435875957178438) (lf 2056403) (lf 2056403))) (node (node (lf 1187981) (lf 126452897726510) (lf 8560172059089269456956) (lf 1187981)) (node (lf 9002857885867424645268) (lf 8412643133699505373228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980386013) (lf 1117018060370149476) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 7969741114352389636108) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236557) (lf 136348502523962) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646789) (lf 1035926877187260468) (lf 1646789) (lf 1646789)) (node (lf 57731273252903) (lf 1022420479438716948) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490077) (lf 5903633724897170210836) (lf 3490077) (lf 3490077))) (node (node (lf 55528894341157) (lf 125353386295396) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893197967) (lf 1117019159478976566) (lf 13893197967) (lf 13893197967)) (node (lf 2056363) (lf 1022413883442593828) (lf 2056363) (lf 2056363)) (node (lf 3490135) (lf 8117396137233185439766) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3539301) (lf 6789149501329412243482) (lf 286731)) (node (lf 88859811120682653817520134) (lf 136348502573176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079569) (lf 119855223881786) (lf 16175079569) (lf 16175079569)) (node (lf 7584211047) (lf 1022438072832983078) (lf 7584211047) (lf 7584211047))) (node (node (lf 1138699) (lf 136347495137285) (lf 7305658340891777351716) (lf 1138699)) (node (lf 11142328842320922066958) (lf 1135024762163740700) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12691900407449987383320) (lf 1080981566769725526) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007269) (lf 8117206980551277395980) (lf 2007269) (lf 2007269))) (node (node (lf 10182836929063844724740) (lf 1026919680013271092) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424494424216) (lf 1080958477025542188) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610245099727) (lf 1022413881831981068) (lf 122610245099727) (lf 122610245099727)) (node (lf 8389599329) (lf 8117459182130410602508) (lf 8389599329) (lf 8389599329))) (node (node (lf 10805797015) (lf 1026938371845161046) (lf 10805797015) (lf 10805797015)) (node (lf 5973286981) (lf 8486511179185817124916) (lf 5973286981) (lf 5973286981)) (node (lf 108807456308923179341512744) (lf 1022425977131155478) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408175) (lf 6936696429023057936404) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3482023) (lf 7969876230037792391194) (lf 1597587)) (node (lf 7046897705) (lf 3624255516) (lf 7046897705) (lf 7046897705)) (node (lf 14564352197) (lf 138546921832506) (lf 14564352197) (lf 14564352197)) (node (lf 132507192074417) (lf 1044959919931719728) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 80999653353768227677749252) (lf 963864884028997637) (lf 8560118003799113007142) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 1135032458745249820) (lf 3691421747) (lf 3691421747)) (node (lf 9150593986187843141784) (lf 1035947769519194202) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136356019618006) (lf 6936651388628737638412) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 2214797335) (lf 123154228576310) (lf 2214797335) (lf 2214797335)) (node (lf 68723570745373) (lf 1135020364117164078) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321437) (lf 1130485979371716622) (lf 15101321437) (lf 15101321437)) (node (lf 3326217) (lf 5903651735997144842254) (lf 3326217) (lf 3326217))) (node (node (lf 14966513807) (lf 1117012562409111557) (lf 14966513807) (lf 14966513807)) (node (lf 1663171) (lf 1080962875072053300) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 1022424877887946778) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473719) (lf 7969822183543728963604) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1171591) (lf 3539325) (lf 8191102054232423186464) (lf 1171591)) (node (lf 3959775267) (lf 1080962874132037660) (lf 3959775267) (lf 3959775267)) (node (lf 1761367) (lf 1008919574685155406) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 1022438074309378108) (lf 679987) (lf 679987))) (node (node (lf 927820697673220230) (lf 9060139054) (lf 8117540266714912718896) (lf 927820697673220230)) (node (lf 103915996995749) (lf 9297969755648862617644) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956382669815962) (lf 9150666047623862812768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 6936696424625011425292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416458905) (lf 117653516009477) (lf 12416458905) (lf 12416458905)) (node (lf 103366442483872) (lf 1135030259721961518) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731139018789) (lf 1022438071222370318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 8117360104038119899150) (lf 3162391) (lf 3162391))) (node (node (lf 15100813465) (lf 1135030260326170720) (lf 15100813465) (lf 15100813465)) (node (lf 14832672909) (lf 117656200593462) (lf 14832672909) (lf 14832672909)) (node (lf 1958125) (lf 1022420480244023328) (lf 1958125) (lf 1958125)) (node (lf 3178821) (lf 8117261029244364079126) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1106053) (lf 9060073500) (lf 8191201133424225517600) (lf 1106053)) (node (lf 103915728511141) (lf 136347495383068) (lf 103915728511141) (lf 103915728511141)) (node (lf 135804250415255) (lf 8412724221582542372950) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 1130525565549002822) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 136348368306222) (lf 8117540273311982485564) (lf 1204243)) (node (lf 11437512781245968695334) (lf 8265123224305089069100) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 53332690034775) (lf 1080990362862747750) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852565098911132447113276) (lf 6936768482219049484300) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537051025429) (lf 8926511162) (lf 33537051025429) (lf 33537051025429)) (node (lf 56630687948871) (lf 981883680853540916) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 1022438071625023508) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277089) (lf 8117243013746342936596) (lf 3277089) (lf 3277089))) (node (node (lf 95119098552483) (lf 1135033558861054054) (lf 95119098552483) (lf 95119098552483)) (node (lf 14966972559) (lf 131949851967542) (lf 14966972559) (lf 14966972559)) (node (lf 7584194661) (lf 1022424878559035428) (lf 7584194661) (lf 7584194661)) (node (lf 3277145) (lf 8191201127926667378710) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 8117315074638915878938) (lf 77978150488493595035746308)) (node (lf 126455112851590) (lf 94561087356956) (lf 126455112851590) (lf 126455112851590)) (node (lf 5839151171) (lf 1135030259721961530) (lf 5839151171) (lf 5839151171)) (node (lf 8523735143) (lf 1044959919260631078) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 138547525812252) (lf 8191147092427720228900) (lf 9597722763)) (node (lf 62125695688749) (lf 1117012562409111580) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564384921) (lf 8412724223781565628506) (lf 14564384921) (lf 14564384921)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 810731505810817156) (lf 1116991671687872517) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 98964502642734) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008928926708973774) (lf 1022424876948422668) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260675) (lf 8191345237617185357836) (lf 3260675) (lf 3260675))) (node (node (lf 10805764239) (lf 1117010364392734806) (lf 10805764239) (lf 10805764239)) (node (lf 1646791) (lf 1008905281033994292) (lf 1646791) (lf 1646791)) (node (lf 132506789404901) (lf 1130524462816133142) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522863) (lf 8560009907512451268628) (lf 3522863) (lf 3522863)))) (node (node (node (lf 172037) (lf 3506547) (lf 8191345245313766752282) (lf 172037)) (node (lf 15637749927) (lf 119852807602204) (lf 15637749927) (lf 15637749927)) (node (lf 14832836805) (lf 8855401038958056620110) (lf 14832836805) (lf 14832836805)) (node (lf 16175177905) (lf 1130512370469748792) (lf 16175177905) (lf 16175177905))) (node (node (lf 9887652997286160605188) (lf 1035922481221517356) (lf 8117540261217354580006) (lf 9887652997286160605188)) (node (lf 12148170899) (lf 1135033558256893980) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357961290) (lf 9298276025712291807322) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121032793) (lf 6125012663782550487052) (lf 8121032793) (lf 8121032793))) (node (node (lf 3825410069) (lf 125353386082358) (lf 3825410069) (lf 3825410069)) (node (lf 139100905971885) (lf 1080981565829988398) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890961569) (lf 1130491476929937422) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260685) (lf 7969687072256372719630) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 119855223881733) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 123151745237046) (lf 14698537163) (lf 14698537163)) (node (lf 9150666052579047833768) (lf 1022438072027676698) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211577) (lf 8117414150532183326740) (lf 3211577) (lf 3211577)))) (node (node (node (lf 139271) (lf 3441023) (lf 7969786161343779700768) (lf 139271)) (node (lf 94569476931722) (lf 3892756508) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232641470487) (lf 9150666037728258162766) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007267) (lf 1130525564877914172) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 117653515911173) (lf 7969840217733447778360) (lf 3288473615)) (node (lf 103916265447573) (lf 1026915279751790636) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605853) (lf 1117015861346893920) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121530463204868280) (lf 8191075021639542636556) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269787) (lf 123154362794042) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 126452293746734) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 1044959917650018318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 8560172033800502018062) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 1035953267547095140) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 119855223881782) (lf 1695823) (lf 1695823)) (node (lf 1941675) (lf 1022435873407041568) (lf 1941675) (lf 1941675)) (node (lf 3162439) (lf 6936696430122569564182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646727) (lf 3892543493) (lf 8191237162221244547104) (lf 1646727)) (node (lf 103915460010125) (lf 981897974504865820) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191327264458147414166) (lf 9298167937122211463254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 1022439175700070488) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570224147) (lf 8456093701) (lf 8560289152679581302844) (lf 5570224147)) (node (lf 31339772813337) (lf 8412724198492798189612) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825498701911) (lf 9298276037806919712880) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054572732) (lf 6936804511016068513804) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51131384569883) (lf 1026933973664432206) (lf 51131384569883) (lf 51131384569883)) (node (lf 127008023060679) (lf 1135006070465839156) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 1022401787874983958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 6493947549655459119124) (lf 3227941) (lf 3227941))) (node (node (lf 125905692598437) (lf 126452897923174) (lf 125905692598437) (lf 125905692598437)) (node (lf 1843407) (lf 1008919572671742010) (lf 1843407) (lf 1843407)) (node (lf 7315693613) (lf 1022439172210409508) (lf 7315693613) (lf 7315693613)) (node (lf 3391835) (lf 8191345243114743496726) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 8117360110635189665818) (lf 1597573)) (node (lf 3288670247) (lf 1008900880973791260) (lf 3288670247) (lf 3288670247)) (node (lf 1794259) (lf 1080990361923141690) (lf 1794259) (lf 1794259)) (node (lf 8523735087) (lf 1022424879364341808) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 94566925844524) (lf 8560118002699601379364) (lf 10403045515)) (node (lf 11879686313) (lf 1035951066443415580) (lf 11879686313) (lf 11879686313)) (node (lf 136903762043033) (lf 9298167939321234718810) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 7231790286609372577804) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546404981246148614) (lf 98964502642693) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504349) (lf 8456159278) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051105) (lf 1022438071088152588) (lf 53332690051105) (lf 53332690051105)) (node (lf 3514795) (lf 6936642382528994508814) (lf 3514795) (lf 3514795))) (node (node (lf 14966595727) (lf 117656200593413) (lf 14966595727) (lf 14966595727)) (node (lf 14564270277) (lf 9298185932829023305780) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 1022405086678351898) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260721) (lf 6936723450620822208532) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1220741) (lf 3187075) (lf 6789140497428692369440) (lf 1220741)) (node (lf 12416589993) (lf 131948911902748) (lf 12416589993) (lf 12416589993)) (node (lf 14832672917) (lf 8265123242996786741326) (lf 14832672917) (lf 14832672917)) (node (lf 958563) (lf 1022439173552586808) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 1135001673023848492) (lf 8117396151526836600880) (lf 1171471)) (node (lf 33538930286613) (lf 131949851967516) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825607806998102042) (lf 8855464099248444571744) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 113643491687329514818043960) (lf 7969687071156861091852) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5973155865) (lf 131950321729590) (lf 5973155865) (lf 5973155865)) (node (lf 1548449) (lf 1008926169741606958) (lf 1548449) (lf 1548449)) (node (lf 827491) (lf 1022413881966198798) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 7969714093854136991758) (lf 3211535) (lf 3211535))) (node (node (lf 10625756950164750401552) (lf 1026943869269082208) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1810635) (lf 1008919572671742006) (lf 1810635) (lf 1810635)) (node (lf 892971) (lf 1044959918455324698) (lf 892971) (lf 892971)) (node (lf 3359035) (lf 8191237155624174780436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598021) (lf 9060073477) (lf 7969822190140798730272) (lf 598021)) (node (lf 33538393350157) (lf 136347495350300) (lf 33538393350157) (lf 33538393350157)) (node (lf 103367511432038389123694614) (lf 1117005965742243918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 1022438074846249028) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 123154362794030) (lf 8191327247407931654200) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 1026915279751823404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305051) (lf 1035953267077333092) (lf 15101305051) (lf 15101305051)) (node (lf 1007707) (lf 7231862344203410636812) (lf 1007707) (lf 1007707))) (node (node (lf 14698111123) (lf 126452763508794) (lf 14698111123) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 136347898544174) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229092) (lf 1022407285298987028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277083) (lf 8191327224318187470862) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 1135032459349426276) (lf 12013854883) (lf 12013854883)) (node (lf 12322920488879339946054) (lf 1135030259721961526) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1958059) (lf 1130525562998865952) (lf 1958059) (lf 1958059)) (node (lf 3408207) (lf 8117315072439892623382) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646725) (lf 123154362794012) (lf 8560181050895361425440) (lf 1646725)) (node (lf 8707709976289488486564) (lf 1117005965339246620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9076798001593970114710) (lf 9298185951520720978006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 1044959922884509788) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 98964972421172) (lf 8191345269503022563398) (lf 14161191059)) (node (lf 11511308765289750265880) (lf 1008900882987483180) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451407) (lf 1022395190134030348) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529118) (lf 7231970430594467725324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 33537319477261) (lf 1135020364721520718) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486430125394151096454) (lf 8043744285419708792884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1022408384944848918) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 7305604288900155785236) (lf 3211559) (lf 3211559))) (node (node (lf 8412526037914533249156) (lf 131949851967493) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16175079631) (lf 981902372551442490) (lf 16175079631) (lf 16175079631)) (node (lf 1974509) (lf 1022418281623388198) (lf 1974509) (lf 1974509)) (node (lf 3539291) (lf 6789122479731647971354) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155655) (lf 3391845) (lf 6936714446720102334490) (lf 155655)) (node (lf 56628540203047) (lf 1135043454599921784) (lf 56628540203047) (lf 56628540203047)) (node (lf 1843345) (lf 1008926169741606970) (lf 1843345) (lf 1843345)) (node (lf 2072813) (lf 1022425978204897318) (lf 2072813) (lf 2072813))) (node (node (lf 1646745) (lf 131950321729564) (lf 8560280130087163756576) (lf 1646745)) (node (lf 26941189349391) (lf 1035945568885194780) (lf 26941189349391) (lf 26941189349391)) (node (lf 12691792317210438467608) (lf 1035945570495938646) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980549861) (lf 6936615359831718608908) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 981883680853491717) (lf 1220629) (lf 1220629)) (node (lf 136901614280873) (lf 1035922480751755308) (lf 136901614280873) (lf 136901614280873)) (node (lf 123710025162959) (lf 1022405085738827788) (lf 123710025162959) (lf 123710025162959)) (node (lf 8523817057) (lf 7969876222341210996748) (lf 8523817057) (lf 8523817057))) (node (node (lf 51131384569877) (lf 981902375571374166) (lf 51131384569877) (lf 51131384569877)) (node (lf 4899528773) (lf 9298140896832749518900) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 1022420479572934678) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 6125039689778361270292) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3457387) (lf 7969840201240773361690) (lf 1335435)) (node (lf 7046766629) (lf 1135001672419213340) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 131949851967546) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1130524464560963632) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 94566925910060) (lf 7969786164642314584102) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 1035953265466703900) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 1026940570264436826) (lf 16711884953) (lf 16711884953)) (node (lf 16712130791) (lf 8559955859918876213260) (lf 16712130791) (lf 16712130791))) (node (node (lf 963853893275631750) (lf 117653515976709) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661785629) (lf 8456192046) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555800609) (lf 1022398488803180558) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227913) (lf 6124994650483552600078) (lf 3227913) (lf 3227913))) (node (node (lf 14966546575) (lf 1026940570734198874) (lf 14966546575) (lf 14966546575)) (node (lf 1663051) (lf 1035926878798266420) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 1022418280818081818) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522869) (lf 8117360107336654782484) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3441021) (lf 6936723457217891975200) (lf 188423)) (node (lf 3154485291) (lf 1008905279020367900) (lf 3154485291) (lf 3154485291)) (node (lf 1098997070428668052) (lf 981897976920883278) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974899) (lf 1130512370738184252) (lf 974899) (lf 974899))) (node (node (lf 9961593105863934074886) (lf 98964972404782) (lf 7305793455477668479024) (lf 9961593105863934074886)) (node (lf 93091568007182266614972436) (lf 94566456082476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956933029675162) (lf 9150621011627589025888) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 6125039685380314759180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805780629) (lf 8456159237) (lf 10805780629) (lf 10805780629)) (node (lf 12685090977) (lf 1035951066443415598) (lf 12685090977) (lf 12685090977)) (node (lf 1859779) (lf 1022425976594284558) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 7305649321597894688782) (lf 3227925) (lf 3227925))) (node (node (lf 1319065) (lf 1080987064797626464) (lf 1319065) (lf 1319065)) (node (lf 1613965) (lf 1035945568885194806) (lf 1613965) (lf 1613965)) (node (lf 811051) (lf 1130500274231050272) (lf 811051) (lf 811051)) (node (lf 3522875) (lf 6125012669280108625942) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 9060728837) (lf 7305757417884556427296) (lf 598041)) (node (lf 103915460059301) (lf 123151745237020) (lf 103915460059301) (lf 103915460059301)) (node (lf 122610110881943) (lf 9150566962934502342742) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 1022438074980466758) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 131948911902725) (lf 7969885255928744820796) (lf 11879587985)) (node (lf 31339772796951) (lf 8043744281021662281772) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980386013) (lf 1135032458879664228) (lf 16980386013) (lf 16980386013)) (node (lf 8389566573) (lf 8117315066942334484492) (lf 8389566573) (lf 8389566573))) (node (node (lf 33537319477275) (lf 138546787074053) (lf 33537319477275) (lf 33537319477275)) (node (lf 1876165) (lf 1080962874132054068) (lf 1876165) (lf 1876165)) (node (lf 108203214782563847118798918) (lf 1022424877485293588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 6789077440436839301140) (lf 3178785) (lf 3178785))) (node (node (lf 88253503491431971867082756) (lf 1080990361923141637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966972615) (lf 1135033558256894006) (lf 14966972615) (lf 14966972615)) (node (lf 1663147) (lf 1022418281489170468) (lf 1663147) (lf 1663147)) (node (lf 3178841) (lf 7305757412386998288406) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 6936723453919357091866) (lf 548875)) (node (lf 92370185240710) (lf 138546921832453) (lf 92370185240710) (lf 92370185240710)) (node (lf 1080987069697294480) (lf 1035951066443415610) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8523751535) (lf 1130524463889874982) (lf 8523751535) (lf 8523751535))) (node (node (lf 1006739467) (lf 136348502523932) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 1450033) (lf 117656200593436) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 9298276023513268551766) (lf 15101272279) (lf 15101272279)) (node (lf 16443547829) (lf 5534689831825006821388) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836931263069331460) (lf 1026919680147488820) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11585104750433446281258) (lf 9298276000423524368428) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14967070935) (lf 1022418279878557708) (lf 14967070935) (lf 14967070935)) (node (lf 8389533793) (lf 8191246158425383026700) (lf 8389533793) (lf 8389533793))) (node (node (lf 10805797007) (lf 1035945571099918422) (lf 10805797007) (lf 10805797007)) (node (lf 7047028805) (lf 8855446060660679245876) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 1130512368188047382) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440943) (lf 7969714097152671875092) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597603) (lf 3359091) (lf 8117459189826991996954) (lf 1597603)) (node (lf 11342766245) (lf 3892690972) (lf 11342766245) (lf 11342766245)) (node (lf 14564352149) (lf 8043744299713359953998) (lf 14564352149) (lf 14564352149)) (node (lf 16175194289) (lf 1022420481854636088) (lf 16175194289) (lf 16175194289))) (node (node (lf 9887580933094851559428) (lf 1008900880973791237) (lf 8117414160427787976742) (lf 9887580933094851559428)) (node (lf 3959857203) (lf 125352782102556) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 9150666044325327929434) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 7969669056758351577100) (lf 2039929) (lf 2039929))) (node (node (lf 3825410071) (lf 123154362794038) (lf 3825410071) (lf 3825410071)) (node (lf 12685058221) (lf 113258154016814) (lf 12685058221) (lf 12685058221)) (node (lf 15101321433) (lf 1022401787338113038) (lf 15101321433) (lf 15101321433)) (node (lf 3178765) (lf 6125012664882062114830) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 1135026961187028997) (lf 1826967) (lf 1826967)) (node (lf 1794251) (lf 9298276004821570879540) (lf 1794251) (lf 1794251)) (node (lf 9150666052579048063144) (lf 1022425977399590938) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506487) (lf 8117396136133673811988) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1237127) (lf 3359103) (lf 8560036935707285307424) (lf 1237127)) (node (lf 3959775243) (lf 1116991671687872540) (lf 3959775243) (lf 3959775243)) (node (lf 52232775721031) (lf 9298185947122674466894) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 1130524465366270012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 3892690949) (lf 8191327243009885143088) (lf 1187857)) (node (lf 103915996995733) (lf 810742499382820908) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810525) (lf 9298240000213807661152) (lf 1810525) (lf 1810525)) (node (lf 1121531563521802424) (lf 7305631306099873546252) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563942553) (lf 117656804573242) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 123153758814254) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1130524462279262222) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 8117414147233648443406) (lf 3211543) (lf 3211543))) (node (node (lf 15100813457) (lf 1135030260460388448) (lf 15100813457) (lf 15100813457)) (node (lf 15906414733) (lf 1008926169741606966) (lf 15906414733) (lf 15906414733)) (node (lf 1941731) (lf 1130506871300915232) (lf 1941731) (lf 1941731)) (node (lf 3195205) (lf 6051252714582900473878) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187975) (lf 98965106622492) (lf 8560136014899087638560) (lf 1187975)) (node (lf 97318390243469) (lf 138546787074076) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 8486511197877514797142) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 1044959921408114758) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 138546786975749) (lf 8191327249606954909756) (lf 1543675923)) (node (lf 11437512781245968695318) (lf 8412697176895033917484) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 53332690034767) (lf 9298276032309361573990) (lf 53332690034767) (lf 53332690034767)) (node (lf 139104664395965) (lf 7969786150348663422988) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237069845) (lf 9060728890) (lf 51129237069845) (lf 51129237069845)) (node (lf 98530627489893313900199942) (lf 1008905279020417076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 1130524462681915412) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293473) (lf 8191029990041315360788) (lf 3293473) (lf 3293473))) (node (node (lf 99517413499043) (lf 1135033558995271782) (lf 99517413499043) (lf 99517413499043)) (node (lf 16040714383) (lf 1135043453861691446) (lf 16040714383) (lf 16040714383)) (node (lf 8389533805) (lf 1022425978070679588) (lf 8389533805) (lf 8389533805)) (node (lf 3293529) (lf 7969876227838769135638) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138821) (lf 3506535) (lf 6789194537325686030362) (lf 1138821)) (node (lf 126455045701766) (lf 810742494416699420) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839151123) (lf 123153758814266) (lf 5839151123) (lf 5839151123)) (node (lf 7449927759) (lf 1022418282294476848) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 8455946245) (lf 8560081973902582349860) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 1135026961187029020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709622509769) (lf 8486511200076538052698) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 6493920523659648335884) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1135006070465789957) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 123151745204270) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 1022425976460066828) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8560280119092047478796) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 1135024762163740677) (lf 1319063) (lf 1319063)) (node (lf 14564270279) (lf 8486529193584326639668) (lf 14564270279) (lf 14564270279)) (node (lf 136904835916005) (lf 1022439171270885398) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178801) (lf 6125057704176870785044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 303109) (lf 3252619) (lf 8560280126788628873242) (lf 303109)) (node (lf 11879653541) (lf 123151745138716) (lf 11879653541) (lf 11879653541)) (node (lf 14832836757) (lf 9150548944137946316878) (lf 14832836757) (lf 14832836757)) (node (lf 16175145137) (lf 1022435875017654328) (lf 16175145137) (lf 16175145137))) (node (node (lf 11610988683) (lf 1116987273641295877) (lf 8191327237512327004198) (lf 11610988683)) (node (lf 98968060313746) (lf 126452293746716) (lf 98968060313746) (lf 98968060313746)) (node (lf 104576584825608357357961242) (lf 1117012562812010586) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121032761) (lf 6493947545257412608012) (lf 8121032761) (lf 8121032761))) (node (node (lf 5972893717) (lf 126452763508790) (lf 5972893717) (lf 5972893717)) (node (lf 138551150149804) (lf 1117010363385823278) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101304993) (lf 1022407284896333838) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 8117261024846317568014) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777241) (lf 119855693938778) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893197963) (lf 131948912001078) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 1130524463084568602) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227961) (lf 8191201126827155750932) (lf 3227961) (lf 3227961)))) (node (node (node (lf 139269) (lf 3473791) (lf 8117360113933724549152) (lf 139269)) (node (lf 1417261) (lf 119852807667740) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 9298239990318203011150) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 1044959920737026108) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 117656804573230) (lf 8191201146618365050936) (lf 2214731789)) (node (lf 101716973625493) (lf 1135001672419295276) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057693) (lf 1135030259856408672) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 8560009903114404757516) (lf 2056315) (lf 2056315))) (node (node (lf 50029725442067) (lf 125351036928005) (lf 50029725442067) (lf 50029725442067)) (node (lf 8338874188302428700867) (lf 1135039055815114798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 1022399588717477908) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 8117459183229922230286) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 1035953267681312868) (lf 11476967587) (lf 11476967587)) (node (lf 52232104534087) (lf 1026943867054456886) (lf 52232104534087) (lf 52232104534087)) (node (lf 1958115) (lf 1022438072430329888) (lf 1958115) (lf 1958115)) (node (lf 3211591) (lf 7969714098252183502870) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187973) (lf 9060171804) (lf 8560172043696106668064) (lf 1187973)) (node (lf 130304812884133) (lf 1008919572671741980) (lf 130304812884133) (lf 130304812884133)) (node (lf 9076798002144061571222) (lf 1008923972731666518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131061) (lf 1044959922616074328) (lf 8121131061) (lf 8121131061))) (node (node (lf 10134659219) (lf 8926511150) (lf 8117459212916736180292) (lf 10134659219)) (node (lf 66524279136309) (lf 8855446056262632734764) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701903) (lf 1117024657439916144) (lf 69825498701903) (lf 69825498701903)) (node (lf 1139548160517701820) (lf 7969822179145682452492) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18143888187405) (lf 1080977167783411717) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151171) (lf 98964502691892) (lf 118211393151171) (lf 118211393151171)) (node (lf 8781695141208057757862) (lf 1022405086409916438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260709) (lf 6789095454835348815892) (lf 3260709) (lf 3260709))) (node (node (lf 125906229502117) (lf 1135039055815114757) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974479) (lf 1080977167783411770) (lf 1974479) (lf 1974479)) (node (lf 8389500973) (lf 1044959919126413348) (lf 8389500973) (lf 8389500973)) (node (lf 3440987) (lf 8560280124589605617686) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 8560081968405024210970) (lf 1138823)) (node (lf 3825541159) (lf 1026915279751708700) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 1135033558256894010) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 1022425978875985968) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 810742499852582956) (lf 8191201135623248773156) (lf 11476787339)) (node (lf 132503030833321) (lf 1080987063388209180) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272265) (lf 1008926171754922074) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 7305577262904345001996) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044238889312262) (lf 98964973010996) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 68723570860085) (lf 123151745237038) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338137) (lf 1130524462145044492) (lf 6510338137) (lf 6510338137)) (node (lf 3547567) (lf 7231790287708884205582) (lf 3547567) (lf 3547567))) (node (node (lf 1826977) (lf 117656670683222) (lf 1826977) (lf 1826977)) (node (lf 15638012101) (lf 1026919679543509044) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 1130491477735243802) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309873) (lf 8117315071340380995604) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3219847) (lf 6936714450018637217824) (lf 1351813)) (node (lf 15637815465) (lf 136347495284764) (lf 15637815465) (lf 15637815465)) (node (lf 16443482261) (lf 8412697195586731589710) (lf 16443482261) (lf 16443482261)) (node (lf 958547) (lf 1130525564609478712) (lf 958547) (lf 958547))) (node (node (lf 43433863553039) (lf 1135001673158066220) (lf 8560118009296671146032) (lf 43433863553039)) (node (lf 31339638464533) (lf 1135043453861691420) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350171) (lf 9150612004428334268512) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775456473) (lf 8117261023746805940236) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10268893333) (lf 136348368306230) (lf 10268893333) (lf 10268893333)) (node (lf 1515697) (lf 1080983764853276718) (lf 1515697) (lf 1515697)) (node (lf 843875) (lf 1022418280012775438) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 8117288046444081840142) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455658008) (lf 1026943869403299936) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1663117) (lf 1080977167783411766) (lf 1663117) (lf 1663117)) (node (lf 909411) (lf 1022407286104293408) (lf 909411) (lf 909411)) (node (lf 3391803) (lf 8117459186528457113620) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204817) (lf 98965106622469) (lf 8117396142730743578656) (lf 204817)) (node (lf 33538124849165) (lf 138546787041308) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610110882003) (lf 1135020364251758670) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 1130524465903140932) (lf 2023635) (lf 2023635))) (node (node (lf 11879456911) (lf 125353251864622) (lf 8191345261806441168952) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 1080958476085575724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305051) (lf 9298240002412830916708) (lf 15101305051) (lf 15101305051)) (node (lf 1007675) (lf 8117306059743079727116) (lf 1007675) (lf 1007675))) (node (node (lf 14698111115) (lf 131948912001029) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259681832964) (lf 138546921832494) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 8707908163813707907236) (lf 1022408384810631188) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375389) (lf 8191345238716696985614) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 1135032459483644004) (lf 12013887651) (lf 12013887651)) (node (lf 100949364644899552838074382) (lf 123153758814262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 1044959918857977888) (lf 1859787) (lf 1859787)) (node (lf 3440975) (lf 7969786155846221561878) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253521) (lf 125351036682247) (lf 8117540257918819696672) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1135020364117164060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777753) (lf 1026938371241181270) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 1044959923018727518) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 98959939239941) (lf 8560289158177139441734) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 8855464070661142249516) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 1130481581190922252) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523849849) (lf 7969840193544191967244) (lf 8523849849) (lf 8523849849))) (node (node (lf 51129505521677) (lf 1135020364855738446) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466154191170060422) (lf 8265105214304626065460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 1130494776001740822) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227943) (lf 7969687075554907602964) (lf 3227943) (lf 3227943))) (node (node (lf 8412526040113556504708) (lf 131950321844336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16174932113) (lf 1008923970718318650) (lf 16174932113) (lf 16174932113)) (node (lf 16175177901) (lf 1130504672680280102) (lf 16175177901) (lf 16175177901)) (node (lf 3342685) (lf 6936696432321592819738) (lf 3342685) (lf 3342685)))))))
set_option maxRecDepth 524288 in
private def p31236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c10091b912d622fc48d831b03ca0ce46f551bb8d361a8c5f951b7855e0ac45b447ab90761eaa8d8c67d235720ec89fc8330c9d1fae41b87ea9bbb1d9c39dc83d0e75314641b876a973b2e748d58c68973b13ec27f8c4493bf1a6c30a847913be11da5b8d17d0df9277e27583690dfa45f42b349bda3421f0a4d4c63712b5269e41f873081cf053c073808a92b717644ad8638913f0c8c18f889e92b7194c32d833f0d99238649a86630cb617643298c5111c2168c31c855b0d9a157411e80eb0082022c011823d060a0a8c0fc48e1926a17644d388e1047a16ac31c49358cb6194c2d4890f87421b2a470c9a7067e269c62889a90bca176431c85990d92277c470890f01ca0a0418289351bba2dc249ac31f1739243e182890f2272256418f890c921f256c18f890e91c3392c4de913f1c0646c44eb8935040e23828d8c6650ca644e48ac8041088d26f6074840d1b9e26f42958cc293bf27744ef91b8986703a404549a798a2194c32d86cd0b5616a436789a7186627744ef91a8934f26a462886530cb61b342d585a92362269c0da834ca36327744ef91b1011546d618f8aaca36303a41a64b9d973a0c945244c51935231426eec32915b9318e31b834c98a30c2c32d86530d9a1b3c31b814f069930ce15389e50e0646da4d3c6530cb61b342d485ab0d9e1b8c4d380e9081a0ffc4de8ca7198631442778ddd092614524dec7031379269e37189e5134e1c0c8da84990a7214bc6ee83fd1865313e2788c629353194c32d83390d9a16a42d586cf2362313c4d484a7081227924d4c6530cb61b342d485ab0d9e1c0c25384a11379269e4d489a7011530ce27d84fd186526f64de89bf2373102404551b7894e0a9c25091b5937a26fc04547a9a2261ea28d9c48d0e5301ac39487ec8eeb20dc3ba49e593c6279404551b18cb6176432985a30c720d143664e7b81c2022a6ddc1510115313e60c86e3194a339c18c86d7155a056473d84cf189e1fec63e4c4fa3621b8c6528c19155a0564627819f0a12367c660852b092636ca627c6e3194a339c6dd84f109fa33041fe8c4ea36339ec26786e3194a3064556815919ce0c6436b86650cb606a40d087fb18fa46be24984768ff71a7427d8413096e1fec40187c510b20c4c2e186fca35b187434e91269cf72ab42028cc10dc6329460c815909a636dc67384f1035239ea8d5c4fd187146a615382a50115112e12483230625110e22186570895469e3e387cb0ff945c637091708fc720ec3f151a581d6022a8d1c7cb0f8d1eb63d691a1905a20528bac5cb22ea1f0a8cfc3790ae546768978840a3370ac48ccc6df061d465e20984ed096945e629f9178a32b177c33484caa3270db42b351918bf61bca8c0c39f01151fd63fa88232301463e1d7841d09c2132a3acc83d0eb146363b6918b8e5201aa3dbc8370f6d1fbe3f787bb90021eea8c3c48f2315209e41385ca908717fc1da91868e331c64421518b883611da8c4c6590cda11123f9c8510fe545a6035916905fd107e20f8421006111ee247847588f6197c23a516382c6458a8c3c6230bd115ae29f856aa30b08d4117855ca30715142a48210a30312d432485ca90431bb42e5884110a2208238ec71d0ff545fe42287f4875b0ec41d68030a25744ac3fa517da2f621523dfc5470a9200c23cac4230a1e133237bc4e70ded1e3629f85cb10461c643c6881110a60a342b583db0df91c6e29f87bf0f861c6438d878d1022209c146856b07b2172a38fc71f0f291e3e3c7917b9076204a884d1090b9545e61b6856aa2d71bf48b5828aa2ef172c3fc9175905a209a893c6dd0496056489386fca2e7092c1588316a2e3139434486f0a2df20b43c8516d8db6092c14686fd22d71e444168856a2d31ee4394c82b0e51459e1a8837c85cb00fc11781d503f90b6e16d865905c945960288231041d02ee01d82710175458e09980f1021206fc8b0c74522bf20fc3b4515d8846131a07ec0d7037503ee07e80fb0cdd456e22f84650cdd456601e8149011515c62a285710bd1455e11d85b2a2ab1a4416f507d80a60d4c1d5837aa0ef455483e838720ed45561c5838f20e1454e0ed8254a2a30144119808aa29f03e408a514d81f2052408a446f88e211bc337514b80a60e640455149861a165c0fe514784ea450a8a2d1430c1609f28a1c03b01751dce41f8772a27f014489f5141845e01440ea8212a27f084c00d808aa27b014411882148fab20f43ea513b8802022a390c6d90f7a1f14390871d10821fec25b84b90c7e16ec37646878dc2180434386f2a2730c24185808aa26f0e8c04545b98b721bb442087210f7a20bc18785c70c9d16e62dc85bd0c9e0c3c89ac83310761f02899c4dd2237128429d4503883a13743718503223544c60ae815f0061442e21186e3221613341dc837ca25f21443de512d8dc61074262512b8e32214a894c377006133a66748ceca24f4454189510f8a7a19f42fa910e99d31c0c3838ceb19d2449633f910d8dc24432891c6e10c121a2419986f2a243150c2ad511f8dc60ebc26546f78c0e1bda88ec30505bd446e1da84c4a2331b8c211850d076a133288bc54306ce158288ac853222721143df5111855e0c3a887c1e50aa9443630384e90de1442e1da8423099944264228822a20f0ac418a484f90a2213a2d7c353070516b62d680890b5d) (ReplayFast.packedGroup 6 0x101430e869f0a7a1b644a98e350f861c0c41689c3102a3fe6103856892a71c0c4a9489f807600fc18c8f97113e240419488a89f2f0a8c1424e47807a0104723487191fa1b64020855b0cf6248c49988cb1c6a17cc3de8851108221c437648b18cf61b64020855b007a227445488b31c6a17cc3de8851108222c2230c65708c21b3a438c40510e10846020855b13c6230c1518e13042227ca7c3c6ed0c9e133c208868308913d0e29e88050f421544161857d05e61b32458c6ed1162133c7234e218a8a388276cc53d100a1e142a882611cdb15f414786389c971e943c4c82d0f11391e25084429c7f05ac6ce492d9ff63e240b58ec890e321c426b892c9c6b092c8884e2b9ff23b1c0b58f869c43166435387f49c37384c101828f0515384e2cc8e098c4218e26f1c6830d99363e20984fb096d1f8641687e09aa727b4766816b1ffd27b60b181771d7508462f9853d0cf61b6401d804112da084447b824b055e0c3c1d389438f7a214442086ed1063133c1e9421192da23dc12582af061e18648ba401d906200742cc89ed00da006c01f807b11e208444a18d8f040e3782691c03d007e354a418cd23003a16644f6857d0082156c4ee853d007a01b400d803f00f6080447882110c32363c4a186a3040e378c2b48811108a20c47048305067a0b6a704c59913da250c35180410ab6277429e803d0032006c48c867d055a193c2088683088e1afc701c2b70cdd363e00e85991b1e27b26fdc6df04960c3a405c2c3101620b43d24d23803a16644f6803d007601b400d803f00f623c41088dfb1286081c7cb8ed91a4640e26ffc80910761e1a6fdc01d0b3227b44788d8f8c3215f4020855b13ba14f401e803f1bf62464342830505b60b844a18319065e0aac3518207117a25a42b482470dbe363a6fdc01d0b3227b430c857d0082156c4ee853d007600fc0f288bd054609fc1428245063225a436f82af12861a8c1038d998ad2363e4de830e9b1345bc3e14d839076104489f4d7fa26a193a4ccc1e51bd1007601f801d133215144f6806d003601ec47882111bc2081c4a14999803a175c31c80410ab626644ee4d2382ee224a4ccc6550cba1b344cc82a3117926660f283051231256e10d8e149213348c03548e180d6348c05a4813807600fc31c85dd04fd0076341801c8feb18842ba401d803a28423c6c33f0c711b5e36d86fc803b00741fb897c803b007427b84ff139a26641ecc6a909321b2a00ec61b003a250c34f82a30dad0076020855b13ba01b400d807b117a00744f686a70c42083c2ba401d8bea005c1ea806d00ee0334478801b00f6158c108878d128601f400e83d500da158c1be869b048e186c36d803b007e081c1ec916b04b2096c771478d8d3617d447882470c361b6c18c8943040e1c6c8cd896887b31a6c30d86db040e3d0c84683d90f19156e2a1855a8daf00ec01f828506320cbc48c827f0db609144b486fd055e214c889830e8bc7204c41d87de8ab71a042d1855a8403080401d803f0082256c2cc857d11c21b8c36b85e50bc618dc13f840507ee0f4c26787f5116217cc01e803f0cce194c4848d53860a0b823fac9b1142225a44f688bd139a25f4124869b0c2a17d427883a90fea211442986fc9a87124c23949098cf214f436b89090652079437688a30aa124d6416880a9163230c38188b09213247c38189089207128422348ab8c2a159a393c8370e4e01aa451c8091076211a41ec14301151f9e25386ce8e9b1f9c332c83d0e99152e255808a850f2114418864e84032384100895b0b56152c49a865b0bca194c31b82870d9e10246bf8023060a07f419c827d0cca228c45583291205228e18f832311451996332804f0cb6014c23c8051009a392c6a18e031c36391c6a98d889aff196c32991390d9d31460de8c510ea1354e144845311ad1d1641f87449a930c7c56d4d3b959e0c7c5714d23934e1c92469c76b03890a1e31b85990b56189c364828701ca103407083ff0926033c03786e30a2a0e048df8d231c7e38ac7368d53011e08a402588d3119934b63cf88010e85234e14482151c25233614c879f10021d0c06042878d9218dc2cc85ab0afa0a1c255852f07fa12645b8914b009e013469d88cd1b0636646968d8f05120f6c46948cd809a23346a48d7f1aa5233669d8dfb1afe38fc4668e2a9aff11646bf4dfb9c42233471a4d7f8dc625c44d084fd130d34ee028804d009e34ec6bf8e091c260b9e22c83db12e10a1e33c85f30a7a1b5c24984a70116013c02680512392471c8e591cd0c321a8c10385691a7637fc6fd8d7f1022204c14382e7108a20ec411883110aa172c327841309661bf44d051cd93ea1c0c4e251cb925e1c0c4a551c98dc6268c38189b8919b0ba414488cca38f23e438188dca38b03bc08d51bfa37e470e8e184ed09de13c461d51c3a386313427c8c76a38713ec27e8c30a37f1b8c8df8c9f238330f427f8c60a37f1b8c48d91bd98d613cc623491b89ea13dc617420192b616642d5857d11c224d4100891aa2bf335c6f5cc9d09f631d2398d15f0e61246e32d86530d9e1b5c371891b094e46e25b8c4ab13531034045491b8a7a26cc50989ef0942185434d88f3128a273c10384f116e215a2100c95b135216ac470854b126a1794182830b0402246c89c802303fa0ce413e491b8bca039419c82808403)) (q (ReplayFast.packedGroup 6 0x4482851c24b214543e63009170a1470c94376919d0625423634486f4a117118c25650398d1244327fcc4e90de13f1626e84c490431b64125832510413e5e33f86cc9f0f08fc2d84f43875212d271ac2a1053a022a6c7c7250f3e0a6a5b8c5f30dd927b612583168fbf1f7c3f1845a93bf0d441bf48e18cfa3d0a46fc6db13bd1c6e30f871a919b035446648ab80662382454c6db22d5214611c91488b731b642dc48458a8622a241fc40b16e11fee36f87fa90771a848c948398c3a45b241bc053221520d629f88de8dfb1b6c37e44618cbe11823c8c17b0f2120be0bc89ec905b1b7c71a482b808e4712414c53f1155209e2ff8f96904b1b6c6c7444b8dbe112a40dc6dd232d0c4e36f83128a9f14f42a74109806a04222b3c53f0acd07a601b81e883d700dc0f541e7806e079a1adc03906b50d7601c835c816300cc05840b3806602ca056c033015902be01980ae816b00cc05a411d808e047208dc0470235047e023811e8233011c08c410d806a0432060c0450181031602280c48187011406140c7808a031a105c04904150836024820c84130124104410f806a043a1afc03906bd042e01a810a901f1b7c883437180960dc21b9c04b06e50dbe025836e8ad314fc2b44807908a201a396c8510e59200e428880e8e2b20ac38a478190561e023bbc82b0eed1cd641587348fb320ac40d479d90561e723a0c82b0e811f2e41587d88eff20dc3bf4751906e1d423a3c8370e8d1ec63e587b08f4f1f2c3d3478b8f961e2a3f2c8030fc91d964018764903f20b44134809907620e23d1c83b0f451ffe41d88088f931f243ff47d38f921f4a40ec7c9103d1fc63e487f08fb71f243ed4801900220723cfc8010f3d1e0e40087828ef320043bc4713907e1c4a3e7c83f0f9d193e41a864e8e5b20bc32745cb9052172a395c8250b9501ae396806a8e4b1cac03547238e4a01aa38bc72300d5005638b80148e2b1c5400a47138e260052796c61d224d1f1e3e387cb10b61b5a18bc6df062d0c4636f8310862b1b7c18a46ed8db21bb225cc6dd097112f636e84bc896b1b7425a44b78dba12da25dc6dd0975154629e85508aa714f42a945558a7a15521a9c05306a5348e3428d228feb15143fa42018dc2080278cc6e1232102ee07180ba9db3150c8c24e6d80a6459a37bc6e10ded1e5637187949b331b8c8ae49c38146454a4bac03d2299257601e914e841f0144107421380a2084a10bc051042d0dfe029837e8707014c1c1437d80a60df21bdc05306f50e0602983808b5f014c2d7421580a208520fdc03f03f5132637184c8898f1b8c26344cd8dc61332262c6e30989132e37184ca8deb1b8437a41e18a9207821abc54706ad045601e8114819b0134066457b8a8a15ea093c04f024d15762a1855c8af315142bc45778a8a15da2bac5450ae915ce2a2857283f300fc0fc41fd807e07f20ffc03f03fd157e2a1855e8ac3150c2b046f98dc21be2379c6e10de51bc637086f0916b1b6445a49598dc6463a122c03f0489156e2fc855a92a71b8c8ca494380a2460a491c4a1076d24161bf854706aa19ba481ceab1eca05ac7e249018cde04144714427884a109c01848e38bc2177c05387be91bf18542b4435387c20d4c1be48d18caa197436548c78d02168c36542618bea079413048b58dba1b6c65c48b38d52188c2a28599233d22c602984748dfb186434d86fc915315242f081fd04fd1f9e34187e6913f1a6c34e8c8490e321c427b84f5187121c662584ff18e91ef688290a30a9a43e236ac7bd0da920ce35486831063124c36748158836111a3dec4f709e2311236acc4b09fa3272369c68312050ede36986510da9032e1db80cb014d152e254854a8f23058c0bb8ebe861f0c3c0bd817f1d490c3e7e081771e290916039802303f908467968e8102d63c62036c683121d007600e80410ab600f4036801b007e01ec1088685060a348c16d82ab0cc219b41078319065e1b34710857d0db200f402087910bee0914124830f0f7a1f0c428882d10822054419883111bd20ce419893313aa208e29f882290671b6401e8041106319e437684cf0891208e30c86a31ff109162fb86d9007601044ac88d11246257429e8679048e081c30c86a30ad2203c4088851108a210441182448f2322d4453889d115214fc30c86a3040e092c6cc42458dda172c26783a707a5084600e889f0db201042ad806d003601ec438820f1c420844463890d1202244429e85f304960ac418782070d4618643e1871b105a1e44482421180da01ec00d801d113e21c41078e210db201042ad82110bee091446f895913aa091c71a853f040e1a8c30c87c30e3620b44ba87918f222054311828b1cda15a2409c57d0c71091600e889f10e208442fb82ad0cf601b403d801b041e388436c803d008214f412288d111c6092418786a30f7a1f04428883b108220cc7c34245803a227c438821103ca006c2fb867b00da01ec10786d90076010412382451c6a1ef442888411db21bb42ed8830848b079412b8e21003a227c01f895d040e0cdc845421180da01ec00d820f1c421b64020855b0422237c4ac88b313aa38d4151853f040e1a8c30c87c3102620b42be88150ad10846156867b0db200ec01f80410be6084444e88d1054609fc12285e712860c3a108c06d00f6006c1078e21042222c415188130afa) (ReplayFast.packedGroup 6 0x11dc1f3837ca5c74b8c972c6b50d6e38da971ce410d7239da554c5430a8a2ac42c08aa8a5c30c5496fc5c909754b762a18549047607f296dc15925b313b496bc413096d211603b808101ca03ac42252d58a8a151c231837ea5a70a7c1208638a5a30ba46bb52b1807a4ac2967cdf71ae60afc72052cd8a8615145558ab90afe2aca965c5430a8a2934525857f14914b2642992c7a2260c42962c5430a8a01d403985b0a5874b0c68e81771ad94b0e0bd817f1a014b066f3854d1c614afe95f8dd71a3a05dc0b28d6d252636d295fd2bf1a0e05a40bd8d052526340295fc17f02e606146ce92931ab54af654e857f153d4ace73e816925654a8639392a0a5770544045823d047209fa487c65d0caa0e8c487415d82be05743df52b9847207f2930c133044249828e0d1c323814ade6e48dbf057e356a95ace6b1cea114c6cb52b39b7a39f40bd817f1ae63494958c0f9012e1efa957c5430a8a021c04285b0a55b195437852ab8ffa468c18852a9875212e2953c3a30c6e03ac2074ce98d1e33a2952c4fb09e22ffa5fecbfd09ea301a394c729090d1fbe17e87ef09154a76172929d0c0a4482951c14508d6049a950c76b03854a7e1198212a53b07540fc529b81c6450a94cc14702294a5e2bd91950ae5401e2b0823b22413e668038edb02d63e6294ac60b05054a4e0a5895ca5233c0c84f825b21854a3e31a862f0bd113261d784df09914a3689c808b0b560eda945c3af09894a2637f8a3ea50f124c8f75285888e0f34222483b8a7e20ea941c42308e50de61bc86ab08e5234e39388d2a5030d642a7527f875e1e5288bc68d222d49f62808fc4a4f744345205171934e1e62886c689222128ae2fd91708c0319c48868a370c0228e433c867d148228ac272927786621bd2300d277148218048869171146d1f863f083dca4ef443451b8673147e128433d8a2b24ee28f493cc5a324d549de3808a42a21b4434521527584924662886d10d0e062902939c60724054436338910c942b092450a527186ce156a937c1d5041d49b633082dca4d70c141db5269883612b22d2c60307a6448407285a70b4a022a933c285050207bc1298030a3db15fc2a74ce98c0a47b23d8cce919891b16411820710321ec417842fb8b56007404541218d8a1afc337410d80560094090922080d3019c03482fb24ce04320f3c2bf03cd0f461e883c30bd1499e3dd874aa4cb159410552638cca0462930c0d70066011c07787230e8a497292fc177016918c6318862b0bd149760bb810aa4b703c40b1810a8eaf1f6c3ab5259810a12b292bc0e5081d004608c80110411442e1d7910aa4ab194432f8444a4a7269c0595251829e12b2641c57f1905493e0448081081d16d636485b4a49b0e2c393524b8d161be2924c3bf079617a2923c225006e011c097918aa48b12b434186a70cdd490e1f480cca483025c0b04101820219ba91fc0ef021548f60ec81fc8e6f019c031806903ce1de43a587372477042400580aca4731a343188560a46f0ba40e9820ca46b116428d8c7118ea1c0463b473d811e030c05789a70e7948ce0849219023548c6079815b02361d443ad5129876a14442664427884e48842398125225148be11b81fca45b08e40fd518180824602009d18b00d61d4c3ed811d00260dba915c42308ed2cc62788b30a4531a4420f8446a44f13d427d8c94a44b024c0614f9b806a00e401b8f9aa447399470585651ced4886213847693bf0e4c4ef521f83a6079a90ec26f03f5313e63f8c4f18d9486e3818abaa4331d143a752178c3a1b5a90ac7350e91484e8c587ed09154846304920f86661bca454c61d115148360f2867d0aa1482e2e48316a4130c7c41652078c12481634486f2a4071a2c19886f2a4030c9418f8a4ca3ff16f437651fd864a05648ee51e58dfe47928fdc49923dd47e6355866ea3ef1a3c89045798d0215e225ac5c5096947d62be8822a3e7025401851c58d0247123fdc1590ff547c63538684a3df1aa434251938cf6464a342c685060a1b3a8f6c1f70ab91eb6351820710461eb417651eb8a7e1a8c8d551e98e061c3467b51e7a3ce1c3437f8cd0a3cf33dc8f2c7031999478e1248323233547863968840a31b46340dd511d8d0a44728efc2b106214776390831096e72dcc5d5831d18492dce195832516e5476e1198214a3b32a7c55d870d1571475e20d844484ef09dc2f451d583ee18142b051d384920c4a8e8c0992285473e0f7827c9f8b0ebc7e245798d4e15e2882c597220947362cb86ca8af3165c2bc51cb8e3a12da8dfc52f227d15e62b985790b9a3b648df51c9883a11028e2c6a70b2e1b2c366847f0612116c1b485730af217348dfc20f03aa15721a8c35106f5467e270841d227e44141b383a5095a052c224511189ce4442254c4a90b3e1b2a8cbc41b0881465611a820ea31f03ec1658114904b463c412519386561bb28c8c35b0fa601aa8c7c71d10b21b5a8c2c3a50d9d460e34184a50d9d45d6016837ca2db0544256516b86721bca8b3c2410b61457612085b4a2a7124c365514f82920452882c6032209453607d8114a2931c943cf8298a27f10742708367088140ce81186b7206544d63328716a24f138c1b3841b091e1a3422051118c0e1bc2414c6a110ae21548d087e31052116c2be847f076d442e270912ca20f180c346910586ce))) (q (q (ReplayFast.packedGroup 6 0x4ece0729376a76315fc67953af8b0e33729d4ccb718ba13e464853a5995a321c27c8c529db33b6410950078ac2401c0fc526d8ca249b28e7c251239d4e7e2f986790aa14e7621483b9098907be30583d283c307bc0f0513b880e44ea981c24b0c321b7c9814e1b9c36388293ec42324f94c8e2f6857f26464e324d4c40b13514e362bf8822a4eb0abc18d9274a6e719f43e187c1126a1e8c2a886b705851fbe09e87ee85f716a417d45a58d021692922c545248900060238000884f144c21348df8a7e237a9b3c23f273d4cee1c3933a920b014c4824851807e2142952c391275131460798c50a2c314748b04bfda54a2ff2086c07902191b1635186c4a3fb13548fe519f8d1a467a8b1c03522c54d961589274a6970e449d25335826a4e72619c04f18650f2e1e483caa66303649984371871e0dc2999c1312665487e10d921e9ad704ec6b552d38bfe4b4a92ec13324b91cf6068873ca4cb088493241e7844a079a2dac2410b6912a635384a8a3d31c3c8f451e58e02479208ec1450239000e11d80028ab308ec2ac531b829e4d2a1d8c3b126e548a60889228a61b09049b252fb876a4cd2422c5cf108949be2e7931a99130594644483b8c2e20ea90ec237243944163409104a27f1a3489f48358d3620d2415c12b105548e61188212a2e71b7c8b951d581aa0a6497d879687df02541f7515d845e49ba06ec0dd26191a3e34791d48727181c902435187260d421a9c39506a508062e882009cdb0e4c7364dbb856a4e322dbc1771f5512e60ac84b8891313f425c4485847a36ea236c3a30c6e08fc2db411d88da049a033c48500ce1222009c3a322ba48e43124003873e4d9a000c013000600043a9811ca75b011c0988726a3ef07e48fb81fa83d308842a681d303d14eae340855c8ab315640fe410b81e204dc0b7810aa75308b49d3c13d0e4d4e9609e86bb09190026004835aa747038c9bb53a18bba179c1f8539f8c6e445c2db539d857e043a9cdcc9f0dfe32729ccc5cd0bba09f29cbc29b272b1e743b6539381c2033289bc23f226d4e4605280a30bd14e3e075823f0c6e0aa29c6c2b3006130ce0a08c328f530ac417887a923314e2e2e485c30fc1444633f9110a3c3464c15691e0a713195c32f86ce88c311d4354846108e54e1e2a385450cd219742399385872a0df29c1c705199d0f2e37183cb012e254c04c53818b320eda9bfc1f103c14df61918a66a6f71c2455d51ed8bda47b29bcc31d06214dde04b9142a6eb1c0454f5373816e094c053523f8996064c2624b9981de2e62081c12b247d04060818100a6e3023c9b851178c06445a9b8c0d1015d4dbe13485e88033008400c814b0742022a9b6c731015d4dae1cb808a850b1aec245427b84f617541425229804a008400c802b24514da63ab8372a6cf15642d9536582a21b2418652f9a5f206ea2abc6910aad4d8e04880aea2c304cc8b04c51825a314408d53618482022a9afc41d09954d76097822d26b7046417e92198f761d525ccc12b24322e629acc0d101854d5e0a89150a6ab0e5c1bd53538ed207128b0c0ef22c14d461a7845906dd4d3e11d914aa69b1074263534b874214e42565349809649329a3c0190042022a9a2c1d9056d4d0e00b801f011548ee4d3923aa6830e841f3846306f54cfe08a868301f54cf635486a706fd4cee025834f2321189612085b28aeb18942ba533985aa453a92dc13324b54cde081841d02c14c6616a89748133026404d85e889b71bac26d51b5806a4c62534ca69236a29221b8c34f0aca0dc21f7c0dd22850f961f283ef0bd11f5e1c3834f06de0d6c3e787d6a66b1444262533388a6046a998c25b0161155e2ab82e48e4b012439287bb05f14cbe01480cc83d7086c0e981eaa65b106c2498683088d486690c810a80071f2c8c5800306dd4a8606d92a0a657103c994c5fd07a545860bd81bd22c2042a89bc0eb226d4c9e04980c0905f20bc74881671d35483e3048655241d48be917817d02ce3412992c4531b354c8e2a89321900e204292fc0d724bd148673b85211cfd4c7e04e87bea57b4af454d531b8bc24c6a98ed3171bce38bc1608d62a6370a0c63d8280a62b19a432a8359088d2e6e2278ba8973303bc08c4b978a8615145cb8b9b0b0e2e624add31512b637da90fc2c1243d4c668c58749021548be6d481651a21322606b8c83812202b263dc5430a9248ba5d4c5430a8a32246418c7a97472ea45d15317a62e359415d8d5ca62f0af415f8de8a62b089c1108de0a6274c4c0bc81671ab14c4e6b281631b514c4697a8aa0a4771d1491d530ba61634440bb8d64a61705e4985530f85ae4ae2986c09501994c2e0be8d009bf337e4716821d1c2937e611582211bf14b561cb92d4a61337440b18daca60f18dc8b353058c4e459a981c81f0f860c52980c0951a654bfe73c81691b712a9e2a18545154d35ae09681331b224bdc6b552cd8a6e1bc2554c4b11b251d363b287c4890f046c3a68486954f4b3455485870b162a9a5d4c57f17514bf64ae807125614bde09f92f6a5f71cec06047318e6206f297cd2630ecd4bde07b8114a573150c2a492b8a5eb150c2a28a9d0b022a6a979d2f31976162c66252f38b02161c65e48cd80920a2446652f187d20df2977c54d1ba14bb6096811aa5d7036c6c752e98096011c6c652e78cba19a42a2854708f2) (ReplayFast.packedGroup 6 0x1a3e197868f03ee0f1c413544fa33a203a2afc5950abd492e198924aa8730c048ac5425856237ea919c0ef2465501666784f119614ffe128820ea417444c8bf920aa7db10748945171a2e20a5a940c57d2501121e098848685e3012402382f0a6e71a44220844506ca4dca9bcc15926f1482e90584bca73744a462551bfa37e442a9b2c2a3283132f633a82b105ee079493a831b28721f0257bd45b09fa501220cc04f024626a21bcc4190dfe1c1c34c837927062a8c65e8c9d02b24d9457b53738226022a9b2d1a310b6516c9cd4cbd8e0e106437f83790d322564885815509d632f436b885322262bda65ec61d16992bde8b98b4c86f3106437f87050562101455d94651962056457b86ff0e0a1a643e187c1234650b48d087ab10b6322ca2d837918ad2bde8b98b568d0f14142624419883232f43458f1924221a1c382870727da2a7c1908af6997b1a1c382870708324fb49ff831d27e62a7a343d2730e0a1c1c20c868727da4fcc8918af68d0f106434387050e0e0ac49b293ed27fe4dcc9f98cbca7ff2e3c9f9c6891e314fb637b84198e0e1062281ce6d08f1106681c86ff0a064e0c20c939b87ee312a963c5112215106618c86ff2072140c20c832f15f64d948d1885b0d32186ca2d86d727da4e6a281c4190dfe1c1481c869905624fcc963850328be2aeca1281590f861f04a1691a10f56322c1bcc41b091e141c1bc93ff19d550b68d1885b0f8a1c7420984fb0dae170425e53f388320ff437f90390d3251949f9942586324d94197945d144d4fce37f91a310b65094a3684e327e550968d1885b0dfe2e74a2753f3891e072c29d44198dfe1c1481c8419199e1c1437f9039258e140c6588bab0cee0c6434c82b10dbe2aec0ac83110f861f048d087ab27e6322c20d848f284a141c1bc8ceaa84b40e437f870505624ffea168b56a7e7468c42d87c1082613eca1291aaa58f40e437f870506321a641588abb0dfe1c1462b93f3258e32c29f9c6ff0396107426e8505098e14ec0aa848f06224454a2c44198dfe40e418c869908322e4c1fb8aa30562312c9f992c719394fce62593ff0c36468c42d86d727db13ac885441987fa1bfc81c83190d320ac4a32946710aa214c3d187ab2226477c8cd824f049a092ca3582f70cee0b1417793ed006a03bc0238b4102b210649f98102a8d72e1c0ac8a50a8cf519437f903906321a64a3382f70cee51ac3e091df105a2d04a2d815914fd51ae15886df0f461eac16282ef020e045ca35946928db13aca27d44f0dad51ae5ce86d70b7e186c8d58c45082630e2a34c41b091e11d423b86510d5639b4223546796f2516c5c354658a0a442aa31d039066d4b1e963945aa8c314149a652c790a6056496353cd82b24f329b9c1e50bea4dcaa2fc705196151768ef936502b22bc2a2dc61b09fa1b5aa2cc7051916315ca2bc61b09fe1b5aa27c61d289d515677a905b02ca4082a29c5d30bb618e2a28c08100fe0c32a27c61b165951360e5834c8b3745941a6457786a215da2b9d1a110450dd62cd86ab0c420dd42b9544b81ba06caa24c13f024d511e125943ca3f315148fc5445a25e20b2a21c701193151062ff8638a87b50f48cc543fa3c650f68ce86eca8331884a0c543b93a61bfc4e754398f460b0aa1bc5cd07a60e6c2075435847a4562154c07f055146e61818301237150ce1bb8356a70750a49c18cd6a863010401d83d2a3f3108c8fc539986424d92969c23927324b4a25ac2070f821eac17641c1908e21048d587f3096906fe0df805f0381509ea138c14a85b1a64a16542f8f8e0c5aa16c20710461adc17651ffa2261c648ff9198a85745cc4de8822a83317e4a0c54298d5e1c2c8f354278dfe305aa12c5bf0dad508e9c88160a84317b414a920d1bfe0982a0fc2af05911d363a6818aa83b17d4157831b24ea07949b9541ba25e2012a0cc5950c71187e1d4861ea82f35fc18a54158bba0a02a09c5f9224150462ff827ea81f17fc140530384960c52304c53f26050cd63458609066a1bcaa06c5fb0de136662878d98a8170b343375409807e00f41715407840e15aa9f6c6df22264fb2a02d12b1e85500e04780d10161500632b847c901311dc23a842506f91af640486bca7ff20b45a653fd8caa1bca9f6d3ed050d0d561aa837aa7f744d408d4101a72204029fcc1831d654fde0ea827ea7eb14fc30b83a9103d4fce38a8748a7e3177c33753ef9b7619ba9f6c5c70c964662915c4990d5248aa9f5c54d06b94fa60b58ed2a7cf2c142bf8b06a7cb1a9c2b953e38cb2198436853e18f3a1d4a30fc61f103d4f7e02880530af54f762f3827ea7b708243c08752a7b30224109536d8122035c0b2936ca79714fc9e54e03805a00bc70153d78a7e185c40f53d5884619ba9e9c4bb0b920c4a7d9d06502ee3eca970c7f3225e4b82080c10102c1132628284c9273a44c29e8c7f309754f3e0b19024a79b12ec2e291aaa7971a848d5478f85161e3c2b441e1856609440f047f58d561fd29e4cfb51e0205dc83553c78306061483553c5875212f29e1ccf52783337c2c08cea879f162c67743c187820f3c2f453bfa04a417c0b28ef8a77305e40be8ea6a76f05e40be8e98a76b4ed49db817b27714eee9dd9052a77b3fec0b88ec8a7773bb40b29018a7734edc0b78ffaa76f3dd40b48f88a76b415c7d381632039)) (q (ReplayFast.packedGroup 6 0x1514a69472581b21c92a6acccb09a232b2a69cb9f0afe2e9aa68c60d0c22314aa67c6cf0b595236267948ca99b08d44a154cb8cba19a433586630caa065c0c88900a993150c2a28083810602042d854ad8a8a151ca5653af8a8a4eba9f3c5430a8a4f9aa62c4ed194d4ebe9d7858b0afe33c29d7c5430a8a4ebc672426d8a86152413694c3846e07ea725c1e516190b0e157867d049207941308e4b05854976005925ca97b15142a185ad0cba19541a6947b8d9e0e947c3531f81fe4c7a8c2c65d0a86151432a85ad046a4612a18c3a50b6146168c285b0a85b0e842075421848e5082a14c3a30dcd4fc62708959075e17f41e9840926ed4f069e08aa10e1e161c67753c18e1a1c449e053e597622e7c2c08ba6a78b17542ee8638a7072b043858ac2a6d71bfc3808aa0a4174dac8f2d1e52852482c9c151e5a3ca16e29b5d28b269f16e43848aa0a5171c1c9c1520b8e2233e28f2d1e919f539ee1d08e7aa3a7410482b825b1da544262d485ab01152586884896112a944264b78703207225aa67bc42325152596381896e92c325bc25089650dfe25ac515870512c133d62cc93e4902f17dc88447e58826204440b917f0fca3d0c292845a99ab00fc9a74cbf8466083a657ccaf09ea13ec64c4caf98e213c46324c9b809e014c23e4c739046303a62ac707154127b690b911513d93126029936a9847179c2ea943095432a848f4903919e9304e157937897230c848e94b4b9cda11d2584c549042e384255cc6191b112a862dc8aa115712be634e942c954333dc57c8b09154233d419986f6954351946578c2302b213541928c2315421ff438e91a310960c4c18885bd29892a86a328aa1195d2be6a328caf1846056481c8cf509aa531c38e8aa189120fd462a48218bee0cb4376474d8e0616e2347c4fb082650b4905831710a619262e186d68c7b104c9e2463b8e9a0c522dcc3d70c79112e1ca837e87af2a8460983251696092c31d8af90bee112c5ed85b9172219e41eb8cbe889718ec57c8c1319aa47943248c9b0d1e31cc1fb8959189205549159115089516e631d8af90bee33545a5861d1826092c55083250c92326c2dc86ed21462084a1e884102aa0e9c323884f0dae13ac663c41d099918ee66a91e507ee18ea5edc2af0cf650f231dccd523ca0a8c6248cc70c76506465f867917b6304c66a8b4b04962a84192864919360ac4a12943d23461a3c42d922b18e5331e6248cd516961874609824b15420c94663869b27e22f6ca1282070f86468c2b5916f10b60a341ed86d6a7e3304c408911323362f6a9f7c6a129794d9634886e30bbe0eec9f74cd38dc64fc42664ccd8d361b5a25ac6a30969192e88a922a8c93333431ed03919a516e6324863d0c86192c2dc4ccd95421354609815929861c7466a94c9091233341fb8c48a183092c18946e78a8a150c2d9468f8a1e108c267928a8c7717cc2fb8cbf26ca2be21ebccd52992333460986df28f6532c860868f0c7618f432086e723321f0c8d191072342207c42d857d0b2a1b5c663856707ee0f5c62454cb9826092c5a5547b8c3a2d2a347c69129923334550868f15f217dc88b836729961bb426784d519361b8c20e947b05a21122a65cc13108244bc8f18bdaa9931c0466a428b8c26208c10386290515531e19185f704921f1442584d502b21bb43208314a98b190437654c399aa304c5a58bdb0f8a45cc0aa88590c3a1a7c36b84eb2986326ca628c7324564fb462454c588460ebc26654c398262f6c3e294c322e5172e1d485caa98705645504d89a84a081c6c4828aa983090418654bf847607eaa5ec61722f112261d48488a977025c01853d58dc64f52a5cc333211952de32686450f8e27b2a5ac691007e00f417051bda38646f2a59c3252963135ca1e54af864628a294bc621252d52b61cc837c9f67075c12a4efd9f663bf2a51d4a3181d52ae27a8c02a953302c1bc8bd2a94f142423954a5899e3d0aa51c37917cd52865f583791849527e1908ad6a183304c1928aa0a15f43047a78289215d442612391088c3f092c30f4d7f8db60ac46bf919aa93b15fc41d549b864a2b02319c6330bd152663828cde904b13ec41245878b0e15fc67154978942525634186cea9270e5c1bf548d86b21102a07c2a3281d4d8617d86cc983f0e8c9b04c1d8d121bc2607d039183e3074a468c0e984313547a14c1d983a3082a48c5051f89307638084051839523e346855ca91b1c0c61051af883646baa45c02700560582a44c231290f076c10740118ea21dfc0085485811e0302a41c67f0de152061ce8041009a037c242547f84e24e8aa3ececb030a3e2aa3dd10b0a86467c8ad913ea8f301fc08a4f43882613e47a1546189ba518297dc41d25f54aa60ac84d309de4aa2a3bc359020e1122a2bc0ef23694b4e14f92d2a7d70e3c9f553c782ee4f1a086c0710219467e8cf91bf8d1a46fa915c69d28ad47e637191f88a031404915520d8bea48322dac3a50b6951d62fd9202a3c319ec8f04725806e1c92a2fc30128bd202e2fa920d03ca202aa39c5fd0c7151c62ca9106a8df1604670546d96722d4c1b68b2c861f0c3c8428f93030a3b5225ac2b1096a509250ac24b142951ae3fb87fd2356468c2e38314a8cf081c38d46bd8afa1af2a2fc23b05b5517618d8b12a4ef076c10b468b8d1649daa2cc1f304f9) (ReplayFast.packedGroup 6 0x1bcc5894d899b1229c26becd7d1b3615946c64d89997a52bc32a85cf0de62b0a65ed20f16be2c9c1928a42960f4b446e0496f8a8a2d54162c2c50a8a152410b878d0cba19ac2e786551c9637f44b7833b06861bcc7008c2d160e30ac36694bd0546530c16e8d3a960f1abc35b86b91c2a5434705496f8a8a152410b878d1c9637f42a185cf12de0c6419e8dc1160e30ac35b82f71c2a2ddc2d69203185a1c342028c16960f15143c68c0f0a86306c32e85cf0caa1b342be88231022201c38c8b07185a483c9018ae3241a2dda583c6790be61bb42949497182d25be4b7878d0cba173c32a86f3289a0d346168c17038e0724386870f18564d8461349f5a56201bc9bb49859b0e0ba470042c5997a0ac42a282c5130a0c646fd87c32342208c58389f519e52c1e2e7920f24062c1a4fac54513e6150c66e89f504960ac42a485470cf217cca1e84cf1b1244c44a94d898f1a19742a2949729a9261632e86550f1a0b1436686cf074a092c15885450a92085c2a185cf0de63624a26834d029e066c0e4819f130a081c66e8cf319962adc33c946e930b175c2ef93af1a72384401f8cd50476381c1f8808b07b626126c4c6550b9e1bcc32e878d058a1b3436783a5197a092c2a28549042e19ac2a1828f1f0e0a8ca6182dd160e18641038d8929ae3782583c5430a8a3374583941b174d0b1665e878d0b9e151432a8ff9040e54cc162833b0de619d46798545064a2ada33ace2f1cae1ae4a8383a51c910b162a28ff92a66150c1038cdd0cea092c158878d0b9e195416286f3289a33cc66585f329662ada162c5451ff254cc2a1820719ba19d465e824b0562173c18c8dfb0f861f048d189350f4621341628b07283617d45d3920319e62adca59870b1996101467642c5863215142a18cdd0cea19a432a920f065e33cc5d385f30dda0bdc162854f099e51da7fcccbd0a8a152410b878d0a86173c32a8e151bfa16b497286b30d72382c1d295070dce08ec7fc85450a92085c65e824b0562150c9d783191bf61f0c8d0882319ba2adc9f38cf328df17cca5953e78a8a101466553af9bc21e342f0866b0a86173c32a8e0104fa0b74a6b52e58a8a32f42e7865519e2208c4089113284a0c64379949b19f532f62a28549042e1e3432e85d70b9e19542be86cd28de18e415194d9197a37f435b833b0de638041918cfa997b197432a878d0afa1b34a3785cf0bae18e415194d9298619ac2a185452a3e081ca998cdd13e64b9465e83a127ca46a408982e09c97303c1038b268f1b0cfc3c6480baa2628a23c6c3391016392c72b86550b9e1bcc3c685d70c7238b49d78305060247949f385cf0bc209f498782810cd2195429983c708914f9e2a1854903f637dc12c953116194ebe4058e4b0672395c32a85cf0de617842a192b91bee09f4a6b4e4b86724a7c40585d70bc2150c2e78545275e4f9c19f863928de33b45f68305040e4ae46f0827d1c954f9e19f93af0b9e202c2eb863916b14ebe313952f275e0c14a6985490a860c240fe86550b9e0ce4379951d067e17842e7827d27ce54d41948e18aa6b0a549f3552f8a8615145aa8b590afe2d423c6c3392a5e202c32a865d0d961e34a37929f1c2a173c2a286f32a661c2c6798bf3040e2d7aa99ccf117e2081c5ae553196221c2c589552f9016195432e86cb0f1a51bc94f8e150a8a33b45f6820716b14e0e9c18abcaa5b14ac72d478d90161e32a95c4a111a154a6661857f19a15496a928dd2a8df4ebc2a18545154251bc676552787160e2473b55259b8215946ef5523871e0e4472d529f8a8a152494f450d8a8a151c1bf850d06f954861be8e589bdf39642a68deeaa3f252c4fa820711f154762a185452761546e9778dde9017150c2a2880b2a2f0e8c8b34e4b99c2392c5d6480b880a202a983c5430a8a0e8c98348459b8a14ac711480baa121b242be82f30bc2150c2e78655060a0cfc19c834125ba1bcc13e951b108a330c5ef8b9519ae2bf4156867d0652202a422d509060a4b741a0830b0d9215142a482410426150ca8e95192a2e0e8c103916716a223dc422551d8a862f8ca8486c90bc2173c182833f06720d0496e8b6b04fa545c0f28ad8aa37150c2a28cdd19962e9c58381e52a2d5466705852b1b81545e6f8852b1b7d211658a88f903ca4a344228ac6aa2b544c5898a29064a2b8aa89d513185a0cb4538551386460c84561478b8f16098aa0dd20d283649d2a88c0e32a1f4d0c8a1550d874a541a71fce3f2a1705dc0b28d58aa130904a145507847e1b9aa6cc5430a8a536458254c38a861524a6155059b8a09646e654d79a76535c5d94d3b9a76540e194832316ed54062a1854504820e7c2d954ff9a0e371412d8dbea9fb0a246e054fb9766294c26a8b88a9f336846d2825b1a090aee6df8dc90576373271fce3f1ab553de1d286e6928708c44a154f59bd2386412d8d10a9e738946f9825b1a3953c633c90a2a9df08941148de4a9db15142a482a5042553ae15181faa9d3197432a86cea9cf0cbc1a654e1874219ac32a82df02965382a72c22901b60a6aa71cdfd0aca38caa70c03f0bc2173c14081f301ca022aa6fc5450a8e11ac1bf54dd9bc2153470254db8bae173c31c478d8bae173c3c6499986522662a6ccb110b022c1a977d2ef1b7d4ec69d88ce6a7fb173c9fe54d799ce079458954d38a86)))) (q (q (q (ReplayFast.packedGroup 6 0x398c3668639154d050e72589a7028638741a08dd1068a036c1bf85cf0caa1dcc8b583de8ee7392c4d381431c3a0d046e8834501b60dfc7318e1d0bae173c31c86291116221c553890f22710f7e2a2824128520e8c1ef9139253e220c4398e05040e21b23a0c22b26910dfe07280e11a2a3514906808f0159050e0a18f97068b05dc0bd8d1505a70f2472e41438286392c3a285430a920b4c68a803b012e4874a3f8ded1c860b041a58dd10266042407680ef0f7e013c6c542d39c96269c1bf82d31a8a023c056825729861d046f642d386fe0d1472582d31bda0d2c6e8813324761d0612f91fe86ff035c7cb434585724ae46f682c123fd050e1a28dd11c96269c6d681431a2a05ac1bf834b1c390dfe06c920d19050d166d681431a2a392c4d381331912487c90683451c85050e6d680f1245a392c3a287731ba24c24099810905724ae46f6814325ca088c1139184828715142a3838500c6050c9688e631c5e0e2c1bf8e590ea60df43a083d507d248946a2414381ca00ec72d9523120a0e2473181431cb209048a5522d80924c123b9c34b1c3a1dcc916921f81e2392c3a2816d02120ae416092b91bd91dce0a680e50076392c3b981370256396c6c583a122a230cc70282391bda0d1c7218259243d4b966d680f11c961d146e893090266042415c92b91bda0b0472192e5068b0d1470e5305a53e3812972c0351ba204cc06d9309231948b61a38e42a41b150c2a4825704b648b46f651ff868a390a169c04d047a392c4d385430a9200fc95c81fb243a0b4c15c82571a2a390c0c1923b190604ac6d6931f1b15392e94f8e051c96362c09591ff006a01243a7837f0e460cfc9068e1c86ff362c2a28547070a24149688e63071639641bf844d10554b4612086c9285124161c2865d0cd6198c2a286551cb60e2497389049c97392c19f8e1c9c97392c906c0db25a1392e702821d1c9601243cc8035241a4b94391520d8a8615141c28e2f241a398a972c13325a30d046e84e4b9c0a0cfc70e82891c9548369828298a3ff087411091859c3a4c1c7315179889a15142a3845108b2396ca498e589ff3012411087229f2f0d2c6e84d879b0e0bfa725c1ab1a8938be1c295230716537c72c426d8cd6195413682df18f5361e6c386af2a0e0e9435c8e5a9b0f1adc7314d41886e54b2482c9051cb1082610f82e90411338e06980db1a792d462eb85cf29da533431c4b15a6d652646714ad9846a50a24b7c65d0caa4614366494b8b0215fc55043df8a86151403e83df0b651e363148aa08ceb360407b8d60858b197432a86cd0d9e052c884423f8a860b145f1878d0cba195411f86750d9a15f44b7894b241e0cc456c8b6b28362eea4a5c2c50cea1e3432e86550d9a252c2e78bf3162a10243f382fa962b0b1433a865d0f1a2fb4387949717bd26663878bde92df197432a878d0d9a1b3c1d2894b0a862f8c2f0866b0b9e1514379834d17e6053c4b789990b6125be2e780e905f519d611f8543058a2f8c3c685d70bc219ac2e786550cea1bcc5f9896f0c7250a44ccc23b04fa0b7456c899916d519d61628bf1162a25bc33a8bf2962b0b145f8867517e61c342028bde8ceb150c1628be3241e0cc456c8b6b283a2eea11fc2c5067625244a5878d0cba19ac2a185490caa19d436686cf160e08fc2d482a3054e022c0fd814b05ba4c745b546758caa173c3798bf30a8a2fa42a18be30f1a19ac2a48bf10b0219d44b782a3054a2b640fd832905ba2daa4b7cbf10e162fb2162c2c5067625ba583c65d0a86151432a947b0d992b1e5838dc8930b00f42a48547013a03e401844c98bde17cc67043df8a86173c2a2807b003a16c2162c98512de0b14334854316a22d7c2f984c9065e2c545938a4307be2d3c56391a3109a464c26a949116852b1e156896f06320b1432e86690cd619549bc8311168605542828cd287bf0b144b784c9065e2c541568a43164e26145af854316a217cc33c854516aa1a8c18c878d0cba177c334866b0a8e195426b94b30dda47fc2e185c9049e21043ee8811225e4de41888b4302aa44a43ca8cd3165e0e0c59d84eb06da45e441d8e331c3e0f7c10f857f23a91326162898516be150c5a885f30cf225bc18c8ac709922d3c52184d7287e2c9a47cc249287913261628a43058a2b1c4c28b5f0a862d442f9867911ee23e44b783190a922c9c1588249287a133c26a84c9168532f688494da930b25bc198920f058a1e342a1854903fe32f46f3898516a207945634cbd858a261417b920f0f1a19742a18b51164e2b1c5ae941b0afa3e5a4c2c2c5162925be162896f197a1e3471789850cba19a433586551ff2361c72594b505be03dc0d08197035606bc3df8da919a637346a0808d0272034c0608b2716861cec0ac87670375392e7258b149ff3392c3c68e2f0cba19ac2a185450a9219541748e010426450411a82dd1cae1b349f24e4b8a8a152472582171c01392e3c68e2f05ea0ae42a1854905d2361c7fc8e4b010a04fc0fe93169ff30ae43c68e2f0a8615142a4854701ee4c5c96e81fd1cae02242b28e45024a0dfa725c1a1032e06ac6d48dcd1a82034c993873b0ece06ec08a9312930b013c02889849bfb36245d98b77064a294a6c4cd8906560c746164d8995860c7c5384d3b9a7630b4a2e8bb2997b0b1432a85cf197a362459383250642) (ReplayFast.packedGroup 6 0x4c3c00982d294971c1c11f4905807a177c334814b095a01d421b815d09951d2e0a583a10959055e294874b1cb9050e2a18545047e055c35781430b5a398c38385838a86151497941438286160c72e420981ee1efa0a1c90502ae1abc11f814300ce19a432a84cf1496134c26a844b0882082456c92d11b16381471882e917b9292e26785cf0caa1bc4524c7070dfe2a8a482c1570286150c2a28e63120a39745248a4b25ea134455685811569292e2a1854509a613546648581198129262258905800e359c21b8e6302ae1ad472d45838b06019a0abc06702ae24142c1c0071ace10dc2c1490582ae050c03386690b9e195472e86f108821e04249888787ee14523c0c5b909a2134c55f4583807a15142a3840307ee0f2428a837d0b064b9c2dac04f01ee068c4714157847e4d3c11f81570b6a001c6b385430a8a398c3c092bd0e064dea2dac067000e359c2a292af110e16d44b78e05120a03dc2338126920b38c46c582e914b21c2452d48878cba150c2a28655110d1e0632e86550f021b2a0abc0071ace197432a81571cc61b2c3c08143000e359c45084371cb922862a1854509a613546648cc10afe333a3c0c5cf0caa10dc3784209800e1e046b341578286019c0038d670a86151496288a11cb60e942da85b11f0e38c44b78219047638747028ded03a6055c6a282890412362c3c0c1a3033210dc6d68dd102d23972104c12f05d2082417e87810f71055e0038d67130a36b40ab81ad1b1604bc174935a914319742a185450caa11fc443d5170d9d160e32e86690a2a06b423c4143800e359c0a18e5d086e396c4398dd10a56160c64e80071ace050c72e8437047e1c0444384091931221e4d1803d0cba195438086ff193216e436586cf02924422439c19f00cd1d2e0038d411acd160e0a184e91cb9050e2c189a31522133c0038d670bbe173c1e992b11b5a05a40ba81428b07019c294819f1ba1112e2e792ac80cf177c3348e6100ce3974262844b1b5a12c42c18d1502e6146c54845839cc2019c72e844b1b5a12c42ef8669098a001c6b3803d0cba15142a485470b06013404a83ef0062483c07b8d8b22f21d2c23e839525e11d2e6308a8309ae31a22c1c0670bae177c3a583f1072a160c33486550ee7537c220474b9a8a019c73080071ace19a432a858325ee11043a583db1cb21db61d094de8e9739840338e5d089636b425885df0cd213142e78c3d14ea135c37cd24b1889160e73080671cba112c6d684b10bbe19a426285cf0caa06cc19e8e430df205d43758a968897177c3348067098a001c6b380f90896490468a444b8bbe173c03380a907a50d1633486550881019e0038d67086e019c730851f1cb50af6026898480cf06ec334865d1cc20af4239938707d2351464d80071ace00f423b80f70f7e02341ea844d1cb60f241fb8d1501a2019c39f80c280cf150c2a287eb00ce1abc2d682d38d6a398a15ece5b099e001c6b3865d0caa091472c844f150a13a463a83c9057a2ba4169930f1c621ae436785b885a7150c63685f30cf2151463785e10b9e0a0c18c86ed109224d42a7857d0b0223442dc42bd8a8631b42f986790a8a31bc0038d670cba195419688211c86212449a85550a9e07942be858116fe16e416a86d0848b15142a3844a8377001c21b8d66821310dc72d4007800e06ec68a81091ba205ec1694109800e06446d6816d021106ee00381770306050e6e88109867a390a078c5490a8e00eca5d400782860914083866b0caa0b7c43980071b5a03c40a18e31048a0ae4083866b0caa0b8409a81090e8a1da413681ba848b001c6d680f1028638c409a824502121d143b482bd1ba20d140ddce1d01b606ea1a2c143000e36b40788e31026a0914084874b0f761db46c342bd86860af46f680071b5a03c40a18e31026a091408487490e6a38743b98d1504b602b215ec0071b5a03c40a18e31026a0914084874b0f761db496e8e630d6e0bfa056c09101b202b2122c0071b5a050c718876d026a041c01a865d0cd219ac33185430a8a15242a38655057e0af46f68e43007e09b40fe92dd048a07fc17282751c3a022473182571c0a345406c804919061ccc39393491c5e39649788900800f050c7188107000e0ae415f8ded04da4b741a240078286041c33586550ee634542c18ded05c2001c721926f04be285a003c143020e19ac32a858305c21dcc0038dd1069237b468a85e10b9e387413f886d84b6285a2c1c0071ba21dcc68a886d028638c43b68135006a150c2a28549110e4b740ff82e51cc6095c702923b00921c8c52585831491221e0a1866b020e195416f800710e70cf46e8486d81b20d0c70e4773820e19a432a83de800f050c7188135020e001c06d80d701a6387468a8d4504da00eca3f804d034e4c7c98e8e611b1645e4919476d8a86151410c822d0452398c70e8637074616c2003c1431c6204d400381ba8e6f00d412d80ad2476228400687370e450f7e1e48448800f050c7188135020e00d42a185450ed21dac3b687450f6e1e741ef8ded04da387411487730572042417f80070d5e1adc3938e63070a455a3b9c1431c62041c1368e1d045204d401a85430a8a15242a392dd03fe0b940fe8e6304ae38140449349052e3964144837d07d235121efc7690e8a4cd21bfc5430a9252fc19792dc868b19742eb85cf0caa)) (q (ReplayFast.packedGroup 6 0x2ea61cf8ba90e661cfc9b883c7129e34340638289299a342a5d4c0450e7a1d443a3839f0bbe19a41e283c713ea48fc5d483f7185e341456281971a052b1608180f31a024ccc5624c2f831a064c28c8d2097531d1c2a1839f0a8a16c48b382190476343c6848037266a261c6808ac5887234624fac65d0a86151432a84050a7226ae2d691670d9d253e2a18545129d261e1c493a6930b0f1c39e8d06929f18dc7c349299ce2114c6c9490586461bb23adc6eb1b99000600380010eb60f1c6ce8d071c7e05cc21e8dd68eb70004003891b120a10f43ad833d125205b40b58d10925334040b88d648eb734140038905087a35640c1875a920b0e6c482413f8cd2197423c8e67027e39c2482c9850cd2177c26580bd008203a448284390a72103c4948c33033e143628c850c925303a432e86690cd6198c32a807311c62404092931b227216ac36649058a8a26147368669008a02f40208655088a2414039821911c603b407b894f1b6234146d789291ae9253e4a781731a06345c68c845307121494243494f808a399c68e8e711b2624a601980d1071204c489a9332920b19a432a84450bbe03a44828545130a39b4265804118661fb404592e7135624a47338e711b26114c4c38159129d24a6028817502e634446818d171a32342c16a84531a1e0ba449449ab8cd2177c26580451b6234146d78db51aea0e2401980d1031204c42298da9130e0b5416c84d31b4e36841128728920b0104334808500e201fc0a78904930b177c2eb80bd084e067c1f844278bc2177c05380410cba19a433586630a8a152432a805313be238c09284270872240248dc3c7000d21ce4398c3d09aa312a482d3730fd921ce26b84d318891fb6334865506ca11140a3934702291d6e19e8da88e4f4dac5ce40018322000237cce791cce11646c94519847e197433485451cda11f48e1851192364702286cd711cf2061469042d3a56a0b4c22784511b190b4e73284591b210006000800700ce356a142c04f01fe03c2033c3c51bae0f1c0c28d068003001c0338000827f39f46c986b508a62ea2000c43d087201142a2839b078e0004736813f1cea39e46908ddb1cd600cc04780d10312051c1c48e5312ba4c6416c8e3d1bea04f411287270e664cc41a48e28827f01142a18549032637546838dd71ba6023c06881890712373498c8dc9027a0b4c042813f022607f46bb8dbf29d2114c92386e70fda0a146ef42d383264c646e4813d071200cc4ae81a305b235dc6df8453044a491c39387ed0e66122c99886af0d7637149b38dde80030f1c21e8439017a0f541fb82d307ce144c0c9865d0caa37546838dd71ba603440c48dcd26323724000813f255e35dc6ef86d108a61aec5d44001a632372409e83890a8a15244ae81a305b235dc6df8453044a000417482171b810b4e21c865d0bae177c33485450a1a376a033c007087a10e405e865d0bae177c334854509d6019c6eb82d30a1b0fc40c6847713bd0b4e27585df0cd2131421c8e710a8a39b49c38e6707b6113c61791c30b9e19549668405187230d4380823e80cf13ac07c85df0cd2133c262924109d6133c003843900ce0fd4202853b09d64e1c2ef8669099e13142e78655259a08fc5ce84d505a61c0462042d3847e13fc3808c6480cf13ac2ef8669099e131421c85450a1a39b49c3806707b6399428c82d28a1b0e6c2758439008a02f4020865d0bae177c33485e10b9e15141f883f900a6277c2268477027e4bdc0458219031a37546838519006603440c48dcd26320b646e4813d0e520e446ef9137299a371413f94ff1b820a24562406789d6177c33484cf098a03e49c382d30a32019c94c8dd485a7470411f406789d6177c33484cf098a173c26b84d30df1001e0338511000e14e46e840078bae21cc2888067047e1d6c6d6850d1cba0b4c2ef8669098a39840038d45091e091472c83f107b629d427d8a7290e7144429780668eb71444033852f0a1a001c6a285111cba019c28b85450a8e39844398dd102d20e843ad83d507b654823adc0d3244a1cec3ad48738a2214e40334007800e06ac6c5400780ce144429c8dd1009a001c6b389851b5a14bc730850d1cba05a428b80f322f24bb4332875b8ece06fa288c3450a1b138c03342c58cba19a4027805308f1055e079811a828726ac4e284d113dd042602691f280cf019c0038d670a8a151c0a184af058a21cc25f8dad02ae37442868511033a06641c18d451b16396404980f302b604243ad450d80ce143c0a1415780ce050c28780071ace055c6c581bb81ee51220abc1bb1cb604ec033814310e612fc6d682c5095e055c2868e5908a648c404883c91a29055e4878156837706ec439ce5d10e6374429480071ace050c33485df09960b1401e85490a8e21f48984873828619a42ef923e858b050c2ef8669058a397426582d3247e3742169c0071ace06040bf8e431a2a27d419792fc858b055c0a18067000e359c32e8655097e36b4162843705a637440b38e4326721b3a169c4370cba1a1494c42c580ce050c25f8dad02ae001c6b3803d0cba150c2a2865500420f2468a816502e2374472180e9068e0b1448786cd0a22493c2d841098ea24ccc084415790e6374416981570b710b4e0038d670286019c28789051cb60b4c35c8e3085a7001c6b3814300ce143c4828e5b0a8a) (ReplayFast.packedGroup 6 0x4c3c6ce8dc902e6024409f934a819702cc6ef80410cba175c2f085cf0caa10e495d8dc90d9a09b435b8dc50c721e32059cddf0cba175c2a185cf0a9219540fd94c30472371431c8dc90d9a18a4065406781de377c1cd80e1078e197433586551b7e065421c8d5b00ce02cca7f94811b921b3495b82e10d6e293a059c4391ab6341c02084270e921cd43bb80b5016603640068dc503ce52046e444279ab601342f085cf0a8a040c99a8d771b92537c0a292bb22a25494510419581de377c1e38d07078a375c33486551baa111446885250d6a0af42dc8d9d080a05cc553413fa4a61fa2077c3c71a0e00cc1cd83c51bae038402686690a8a19544a78dc501b203bc09f8dd5088a149415e8d9d02e6320c39987390f92136c26c8dcd0962376c1f68e6d1ba6012c0a08dbf0446261c6e4818f848245620a0c2d925b904fe1e3839b129e03bc6838dc501b210e49688d5b1b92019c09a80b50e661d1c08782b925ba4ada077c5430a92095ca5f94fe81971adc5504069800e0e6c334806901960f1481c83c70bbe48fc09f819d0b6203bc1fa840513ea54ac437413f9a9a33f40b981911a5d03be33485df000e0f1491f8655088a0f1c15e819d032a16c407783f70a3239e469081731b7103be0748007078a19742a185450caa04fc3f694ce819701042ef86690bc210e421a83c70a720504026819d032a063c077923f0a1a032c3df41419a4e35340c28cfc80d3001c21380690282197432a83410d99050629c8069073a053c98d90390082175c2e785b1028216d431c45b18cba19a42a2819d032a11f41ebc3e91cd903be334866b032a063c0824069873a40e421a8439029e0f5c2ef86690bc219ac2a185cf0a8a195407483c7129e27d4968923f01de1abc249892513be16c44b7821904760b8413f8737033a065403440ef8a8615144c240698bc2173c13f866b0caa0b840348d971b0a35ec6c08d571b26340c12d82bf0a362b2a034ca4b00d238cc71c92351c7901a611f82e900d232bc54587090df22f12034c2e9025e35c46908e291bea0afc07780690e492a2e28d8caf14fb1c045ee4a4b9c0e383491a8e10924b173c1fb82fb009e01340288d2b1a7e34e41748924884f001c1eb84270a8619541e2839f13ea03a432e85450fda1b3c4c2c5ad07ee29dc5258a7c8fdb0904a8083050fd91d0e2a28ba3172d14c62c185b8884f23443349039084e0fd429884051f8a2612213c007073603a4468865d0cd2109c207814107da0fa4239813f8a8a001c4ef839b01d2103c1e2903911a2175c2ef83f12216065409f82d30e86319c2dc84d1191d1d0e11f90392515109e1cd86690caa0f1422281470082175c2e7854507ee18e4736848d0e850f5e02085d70cd2173c2a2865507aa39b41cd83c501d240e42138445028e0f5c3a1804d057a2564545840f235218e2545c8d107aa14c42028985a70e21be11f886d8a86151458a936b173a39d473f86b5129633ba3a1c8d11a96351c6aa8d4d0d6a14942dc8531080a4e1c5cd8d5087af0e6c33483c50caa109c2228147207203a41ea85cf13ea103c3a18d4b1a9a149443e8aa305f60f5c3f5ca49047d1d0e074839b0cd20f1432a8445028e01342a283d513ea103c2e7903905f639b40ce8195270e0b4c545823f0e0e2a1239bcd2719fa34fc69e8d37026a4cd415f80d9242a1cda213c04107aa0e6c21c80e90a72103c3f592d1029e109c884804f009a01446958d271a7e1d0c69c44278a8a0f54736839b078e10e40748539081e1fac968894f0cba19a498d8003084e19ac32a82e10bc2173c13f8d2719fa34fc69b8d3d057e21b23f5c5d70b9e0d0c31c45b5847e46a4524888e891b01348d44427833a065423e4141954e3552032c6b51541000600380010282109c0038065078a0e6c1e385b509191d0e1748b988b6b03a41ea86690caa111429c840f0bae178433585430b9e152432a833d06820d0ca39828105be52fc2c4d31d10dd123602080bd2995063604791d480cb001c1e380bd0082019402780f7031a238a032c007078e15141ea8e6d00ca1ccc9b88d1707b6067c6904065800e10e42a283d51cda19a432e847907360f1c1e280410b9e19540cf82d300ca4b3420289f52a5608fc9b58a8c80cb0b4c2ef8669098a197423c80e907aa103c5418a8509de39ac6908e7501a200cc3f58045071201949d6898706823612032c14701d2150c2a4821901160144032895b29d637e2032c06504320e242a185450b661abc245848d0a4a24a2213c54507aa39b4020865d0cd2374c1ed8ddb07360f1c683803301a24dc439987470fd6109c21c8dd5071216d46bb847908a64eb40988a870432122c2c486af0dce377a2dac0bd0b69109e6ad8103035e35da0a0c001000e05044c28007078e109c39e8d16884f150c1cd85451cda0fdc4ef83c7017a109c0c6873d25ce124c2d68aa71a4905060008007130a2ea439e83c7008a02f4692838b0686343406a822b028206341e38d030e863404539c12b28ad1d0e1e38d0307360da42eb85df08723464973845314e6064c1f8414181aa0e6c1e380411a0a050468192250e7e1d1c3a88ac482833414049822b01aa0e2c0748045017a013c619814111c603b407b8d01236a04d468791510472342c684828903a6031493287830e852ea61cf8ba901a203541e3894f1a19))) (q (q (ReplayFast.packedGroup 6 0x19c48d80eb073a01041168221060e343c9ab8d0a860f001c033839d129e000492f82572986250c4ad4213800e019c1ce84350872246c4a780c5000235b468e8e7d060e04cc06b8e6700960e2c10980af24be002c12b8943236a530c4ad4213800e019c21a84391236000468e80d71ada04cc0de80c50e6106f648d800700ce10d40008195040a347406b83071cce084c0de8db4860f001c03384351236347406285451cda0f5c1ea873d1a99084e000800700ce10d448d82051a3a035c1ce894f1cfa06540998035018a0e2c1098d4d26e21ccc4d393491ff208b4706929f1c71084e0038067086a0e7448d894f040a39f468e8195000201040268943263e38349308d92840b14a400041e781ae06f692d921500d506560038067086a10e400085291ad904a61c5918a81df1d143b481be818b001c03384350872000496180c528fe03bc6b681811ac903be0038067086a00040bd81791c9903160038067086a10e4392800080cf001c1e28066811f150c2a48df9243a256a035c16526c5019e00086690caa246c2228067018a14340bf816502fa36d4726931901de019c00080c5036e06e43348655000e11142a2803302fe05947388e7d1c7236d41c886bb045a0af46a68045011e4a94035918b0e7e1fc43dc935909160bfc1ea82b91cda4bdc0f340c580ce19a432a84450002031401980d702fe05940be8e711b6a393409d82bd2632353471c804501de39f41c886bb045a46ca077c00100ce05fc3348655000e0e6c22281651b6a0af46a6808f02fa393498c8e3901ae253ca6681411c4a3834a778df30512096c8b89330818b019c3348655000e0e6c22285471236000402085450a92346468e813b02d206046828d11057a03e498c8cfd1a1e01140698195129e53340a081291a1a342c07794ef00e60214144803112ba023415c81bd0d5e46cc17f83890f66345c39d8e6d07aa03120dec5430a8a16b420286b90b7106566878d190cba150c2a286551a4a1b441c886bb045a16e48d9840513d2252c4ec4129a9d21b9a033c6690caa001c1cd8445123600040948067299a02440de8d1d0a4e065410286e722b253a2102c0070736000468e85271a1601244a78d0d043a162c09d823b01de0e7c4698cfd07120a241028d16837b000448d80070736019c4a7858b299a04a42a1865d0a8a195401981bd135508162a28e6d07ea28da0dec57d000204ec00385430b9e151432a840507ee1bc473684270a56296454d8a7715462a7435186170be619e42a78805100615a441d8567040a0e24394409188125322033c129123600042a2854900ce020407580e10e8e084c048851880cf019c2a28549042d019e2c281290cd21954003839b088a246c000865d0a8a02446928d0d0a321ce41c8804d017a0f5c368806722b20c1c97b40919bf2000448d858b025204ec2a18007073619a432a8445008215142a48033037a4b9c4ef84db084e1c8c45589a704ae02bc9b8808d0122121c3df811101f207fca7c44878a861524039804d03f6121a2c2c1291236150c2a289430e86013c02982c51106220443c8d7d0196114c2c285b51a2d1d0e4a181290cd21954003839b088a246c00080410cba1d0c2da8739286a1b422dac943000204a409d8007073619a432a84451236151401980d7037a4b9c4ef84db084e1c8c45589a704ae02bc9b894c30122121c15e8db51b7a149c2da41bd8002035c019813b000e0104104808d015e269c3b481bd0a4e39f470683911ff11d1e2a1854501d610242038e2d1c4a149c95e47438cd2150c2a4821912b64dcc0fe47399a4a34742938aa7080a4c4239bc5430a8a0fdc1fa92bc8e6b08ac11182291bee4c3c72045198a8615146928d1d19fa342c2938289147228ec51b857f080a28f20cad2c5080a21f2094c007073619a432a84451236000468c80d70e721cbc39d8519129e388c0948d4b01ae53347058289290904a600385190cd21954222891b1a320004738804d01c20af46d887350252065412091808e6b0004294936c8a3319a432a84451236346400080d70e72269c39a80331cee146426d92231c161cdc7fc4739815e4dc40488d4b057a36c239bcd190bc2173c2a28d6b032a0b5498782831c9237c412f8a208a33246c68c873509b639dc732804b0002035c01980070cd21954222804100a21ce46a580e1057a250c6d88e23012208ac05785190e664bdc39b93728e73035c01985450a924dc439982130e6f0864119819526911cd600385451cda0f5c1ea873d1a951c963928db502c635b2392c16902f635622dac5451b6236846ba8037044e011c394844d08a6277c6d745b18b6205a40b38e4c8413013c10445b19b6a06046d4439f800204ec003839f129e162c2a283d71a2e012c1c488d280cf33f468c8d1d1a06345c15e852708a6019c682458b81b6035c686451989b2234c39189a7015e143668c85271a39136ea938e65072239ba26cc13b025a3642243c0ef25d235546a58d4d1a6e33f46958d47072204ec293822701ae114c39444278096012470341e79252399a0cac13b027f04e471b40ef806e00cc68440cb9cee4c9473740b39b360e2c6c640698a8a2e5c3a1894b0b162e82033c0f3090d000600080070cd219540348d33009a0e6c1e283c701c2375c68380ef1bbe019c0598257019637542228525057a) (ReplayFast.packedGroup 6 0x4641b9875725d904660778d1700020d642ef845908a6348468c83ed0a5e0e8421b932a8207001c06b80fd1a06018c0698cfd000a250c68580671a4a03bc68b8565020600041a7804d019e19ac2a286551a0204642298d19074212141368d0f05c2342415f82e916c9065600080ef1a2e0d3c15e81a71a02348422c8119a6d220aa081c0010a86151401f89d50a9a342207ec00701ae034c0d58cfc800f152400285452472034c00381031a9603f46a38001000a019c6aa85490a86487469b854d0cba151432a8d390aca04643658cd88233019c35a8d548207034c00380fd1a8e000400280671aaa15242a1921d1a6e153401d80cf0a8a0e840818d2b128634e42b289d7090a34fc1748be082070e8400080d3000e03f46a3834f000a019c6aa85490a86487469b854d0076018c067804f028a12140458d3f046234e42b281030fa20d72081c1d300c601843c18779100208340f582f70b1d03f606780d3000a001c00080671aaa15242a1921d1a6e1534122839500d60f9c1e48d5100a600041ac86690caa353428e87730076197433485431a5611dc2428d3f128634e417483f517ad03be1f4806a800f001c32a83c900020d6402692b1018b19a422440b580020d646f7856529b902ce34f82b10d1d001e04a80cf000e0332035c5450a8e4e12003c007000a019c03581ab1b3501ae003806b035635d2035c549000a150c90e8067000e0fb41f4806b0cd6195432e866919a6250c0d580010a8615146bd8d7d079215345548ca080d706ac6cb40678746253a003c005012a013401d87bf01da0f24033894300be018c0678001019a0f541f683e900d63844703834f08b2001c08d406b8cd219ac08b810501da001402f80cf00d64bb408c82d305d2006411e8e3d08b238ca035c00500c61d4c33287cb0ece01ac0b480b31cd614740df40b3822e00041a7836f06e211641698e7f0742253a035c0011b724d446d74067819e019c0664069a7b60462033c11700be018c00083d507da0fa437c8e6702360d3c003c7530f960dba002c0db0b1600141e48e24800b036c2c58ce3009a019c002803b012a1efc07681b1000e38a2033c17b02d235849588da4800f14740df87670cca4bb42268459048a387a002c04d007602543df86751b020a146d28163000a03bc92d40059b0206b42918e288003001c000800500ce0f1c2c540678166001c0338435000210e4034891b1a3a4b0c035813301f902ce10280b280d700040038067086a10e43b4806b078e4b0a035c00700d200043a2925b00d6040c1e380b3000e019c21a80011a3a3414681851d03463482059c00100d204cc01a8005000e019c21a8439078e162c96180b3016a03143b4876b00d634343a08d16818b00040038067087210d41e392c3000a162c0348133038902d6059800700ce151473689df07ee0fd42498530816700040038067087210d41e392c3000a162c0348133016a02cc9a98001000e019c21c8435258600142c5806902661d14035810f1a1e0ae415f92dd1a1102ce000800700ce10e421a83c7258600142c58069026602ca05ac001000e019c21c8435078e4b0c002858b00d204cc96880b39a4a4d4c035c9a70e8a49740574069800e019c2a1854500d239b44ef849300d60fdc2d6406b800e019c2a2806913be124c2478001086a10e46b692d51ae214742dc8e6d1ae60fdc2c14069800e019c21c8d690002001400380670872358406d84350a8615241e392c31a0201a46b992d11ac604e40ca81c50ed2269c05a825704b652fc6ae4069800e019c21c83c71a02000421a92c3000a358406d806b1ac64a7c0348d5f01c2349c9b882890e5e1ceca42406b8716001400380670872358411583c71a0200cc00084352586012c06d8d6d02724d2446987330a3a4dc40358d711a4e069c6ac4069800a001c03384391ac20f1c6808001086a4b0c1ce80410bc2173c2a2815122a2357c2b280691a4e013473d92bb0472357412d8a2080d3001c0338439073a054402091511abe15946808001086a4b0c0028d610a8a4dc4144873311ca1dfc04592650472074c6ae4005800e019c21c839d008203ac4a780051ae602cc6b48069045a08846b193571abd02ce48d800700ce10e40028d01018a151473683d707aa1cf46934069800200140038067087201a46b181391236340406b8033073a253c6b981bd018a012c1c588d280d3000448d800700ce10e40028d0101ae00cc1ce894f1ae603ac062804129021214693804f0086014c9b88d571ad21ccc096924c800b06f40038067073a10e448d894f000219ac2a28655000a035c0698d2519fa0f5c4a194811a2e342c13682e11a1e159468482bf171a10142508068800b03140028001026606f43984005837a001c48d80c50a8a121c1cf80051a2e1cdc7364005890e0e7c18380010266084c0038067073a253c062804103ce4dc4057808d000a002c8da848b22c202cc02794df0f7e03fc6d740b38a8a02cc1eb8d2a8917019c003854509b60f5c2458dae89b7351c96a8d50891715141eb81a71cd5121e109800700ce0e7448d894f018a00040208d2503ce4dc46de8d55009a069c98f8e7f22c2366a1cfc04b000204cc01a800700ce246c07580c5073a01041c5830714e61c8c8da87450016043c05782b91a0631ec0278d09090a4cd46874307800e)) (q (ReplayFast.packedGroup 6 0x941e481a3029e0184a5f8449022a0cf416e4061817e197432a86cd000e017c1f78061038a005405f80cf228600941e481a30206053c05d85d7079600041ac86690a861954224811502861a2c03583f70a622a9c0de84d7114232920a1c0150cba19a40cf847c8207197432a86cd2635018e1e4811880c30d0c00a405f817e0054003803b00020d64334866b0a86152432a810303460e840a7844900be48741388e3505ba008408a405f80020d6408186550cd211242ef8015019e068c0a7923f241e02fc003803b00be018c2eb85e10b9e018498d844d0286046c3a787cf035a03bc62480bb067a09f411d863906be06f40e2ce2d01aa35520dec5450a622a9c4a584d7114232aa0d6c01500c6000432e866908fa06740e2834f06b5050e98d814f074219a42ef923f241e197433585450caa03b40798017022a02ec19782dd29c207cc8a080530286326c37381c5032636f42b28da280c300041ac81030caa19a422480150346053c05f805f00c601843578493048a06b40e2834f037a03b408a82b906b61f443dd82ff1c2e035469f41bd838a1abc05f865d0caa06f436641c59c3e03546a341bd817e005402f806300c200042f085cf069e067c19e827d25ba0ae41ad87d10f9a1eec33282ff0236116471e41ad833600520d1c10302310426197811482070f2400340bf800e0f2405f80c5002903c629c8440818b00041ac86690bc2173c32a8347069609f49878448817f00540a68007019e00041ac86690caa450c00f8025079211242208115074250e205dce2501aa353202ac0c50001005600280f11b3a03cc0818007019e19a43358015004200940829143017e02ec1d1818f000a001c08180f11b3a03cc00a86690cd60414067802522861b9402a8dc501aa34cc05f80bb299a00040778dd3069e017c0318ac724c61f341ad40bb800a00041ac951b017502fe1e48dd704ea1d6a05dc005000e1b94334866b020a01546e280d51a66177c1e484cb1bae36742a180bb09ae135464a83f501b902ee6eb800106b219a42a186551526110425884d11bb614bc54d4055804a0f246eb8d9d00020d642a18549243a019c05d951b1b9a05d40888a68802b00146ce80070a86152400b8d3301aa024c6e2921d00ce36fc4a181a3000200146e9834f1bbe015403080391b8254940e980150e261f6c3be8371017e082a078c007000a00041ac85430a8a152408480f1002e01440298d3301aa371490e80672a3654944eb41098002001c1e480f9018b0d6432a80c48207001c067810326ee483c00083590cd219541e4810901f21122084c0050a8a03c400b807500a2014c4f78d332a4a03544a78dc48207001c002800106b2150c2e785490caa042400b8d3301aa371490e80672a36040c1e486f08207019c08181a3836606561f3806a821319a42ef8007004a19ac08283c9099600146eb80cf2286483c0108d9d00020d642a186550882044400c8195021209d498782e51b9a2b1c0ba8a5e8213033c003914301e6001402f806300020d6408482711b8a035469980ef1ba60d3c1ad87cd2a364b4411a8ac724c506562a18aad194a134c2588cc10a5e376a084c3a1019e450c01d80050bc245146e68067090a0a7c0ba8ddf05764b2a081c5430a8a152466d92392a49005e01d85490a8e0422003c007002e03640688d3d000a066c6e24017802e02d4122800701a2001400083590a861514033810312860d2c6bb8d331baa377ca928dd308a631e497781a5261e38fc543410380ce005c05a8245000e0344002865d0a8a19543688943020606b40ca8d911b3636146be81a2835b197432a86d11b9215146ea8ddf2a4a068e35d8be4832b250c32e80670caa1b4405a82450a8a4b8c5f28bc92446114c169819d1a8d040e4a18343158d02d632e8669020611e200bc195000e036406880cf0742068c0a780b51a7a013407781ad081e06f465e8017019906f632e866924a2067423e41ad800202d400380d901a234f40778e1f1b020f541f68e2908b21f5a05ac1a3029e0e840ca800701a2033c000865d0a86173c2a2865500ce02d402980ef1a5635541a58d3f128634e417481ad189208dc69b854d17ae0d248d486cd0de64f020d6c0010a8600fc0d68932816b0d2c0de8067128635f405a81c51aaa351c2b28d38816b250c3358543007e00f4a5a81e7016a538c4868349262d079e33594b5007a00fc70a92cf1c820ba447e41bd80ce0e8433585430a8a250c1a581bd038a00fc01e89d5296a24dc48892cf00020d642a694dd25820ba46bd41c5809a019c0a783a10cba19a432a80e70d9a494423e848d07da493a0dec0010a8615146958d551a7234fc174893917c224dc2a680e7046e34da0d6c54d1a6d068e1d0800701b2034400280cf00020d642a185451a66371402680ef00ce250c6e095250346121401f951b13a9068e6ef8d770cba151432a8dc90d9a0ba435b8be4832b00041ac85df0b9e065429983d2832b1974334819508f211dc283806a832b001c06c800500020d642ef85cf07a610141fa84e70a6e14b426f8dc500ce08fc468886c823300041ac834482070e5497340fda62a0002003c0051a0e001c67e80d506863432003c0050336341a002c063019e000406b80d3000a001c67e80671286349468580ef1a2e0d3c2b280fd1a06065468280f30206) (ReplayFast.packedGroup 6 0x6c8a84031803600c2045c01b011519d630e86748e6f19843674733840e1ca2398c12f0b091cbe33c8b708a0312643548501250606841ca88368e534fbc392d17d24551c8e10a91db046a0eda389c53d0cfa0ab414344298852108c1c146f980360e848d240c581e6031203dc2af00f51bc618f8bda8d771b6440b468f8d3a1a3a343c517237919d634e88248c3f1b7430f42c386360b0a301c5f71209178e2a28b088b6b1874a5b4425884a50ca2cec0d129090b7634882dc85c71a441714519883614622c7c6d923c1162e2ed943683831b740e0458580724cea2c1c26f2745108600d83670842107c1d680b707a515ce38089ce8abf1aac9ef45378e0a16e2293c41b09260e7228ec70f14251466029804f09261aa423c42e18d220b82286c5fd07da38842a282011c26100ca44907d251d141e2ce8e0889bf006c89c44db8036307a25dc3c70792110a1e5c41b0d52350a1cfc5670bc60f721cec68308890d1609c852303850b7e01a80331d25047e10f82e905fa486408f42138d521a0c8a9420d88ae15aa102c029005a05820f5c0e124850796098812f21b5069e04e8161034e442a0ecc1310235071679d90450512414201fc01b007d01e600d80eb007f44dc24286cc807b17e42d193aa8077006c027883c803b1a4419f82db05be08dc0ec81fa8037006c00e82ab296a1a4419c9408803b079410286790be60d1400e803b1196092ca1e803b068a07140f2832300f2229a01dc01d068a079410286790be600ec19188f8807700f400e834503ca081433c85f3003600ec01f81eb0dda2104385912f284a22741cf88e883d70d140e281e5064a01e443440418b9a1774141403d803a0d140e283cb03ca081433c85f311da092ca1e832300f222e200ec1e50dd6133c1e5801b0d2208341e581e5003a24fc3858405127900761e581eb1416133c0f2870b003a133c1e5801b0d22084c474401d868a1a640f282050cf214f436c801b0d2200f40209425003a1f020e2c1eb12da006c01f803d05b60cbc18c81e5040a19e42f9839d03890f2e1a2801b007e00f418282db065e0e7418c8d230556079410286790be607160e2943c86bb208c4de9424868b07ac4b6420580361a440f5835d13c5071626781c483cb40e40f58a1080f719ec03d40a189f247f203ec31f241212343e186290ae501ee18f944680f300ec01f8339067e09ea00dc01b207207ac50889ff00f207ac00d89ff00f6260c03e88410fe640e40f58a11007a01040f284cf09ba26dc7a1899f265a02820f2d03903d60d14508407d83d6006c4ff90391422079403e8204868b391c0504205a07207ac50885ef2326226203ec70b099e391c505407b83d640e4508801b13fe0fd403cc70f13a101de20984ba8037006c0f5807900ee01ec03e820513c9006e1a281e5003640e40f5896d066e092c81c81eb142217cc18c803b007e17fc151827f17b6133c61141e583d6247a00ecd830891006e00d90390039006e0f58a0b03d6247c01d803f104e07ac461903903d6284419488f700f201dc00d803f00f601f41078949061a0bdc84c90ab03ca081c4f283cb13e5132e0bb81631d6d12361258ab887af0794470912f24e90e76125824911390d2610393ee868b07ac47b428589f6485a0f5c3d7207207ac14289f883d70f5c382870903d623c4476834511b507ae81c83d70c4e07ac3828a05069200f402086d309420cfc9c441eb87ae1c1450286270692183c36d803b007e0e744ee853d0bda123418c81eb117a0cbc305891912d209fc416824b18461f0c26f881f07ea26c41d4897c83d70f5c31383490e0a2814246825703d5123601d803f04f622f414a8893007a00ec4b483211f4a3bb40bb81cb20a507ae1eb848d03d62462246c2b9066d0b0616082bf1de9122e2618160890f19fc90841eb808200f40f586d287db188467a43d78dca0f5c9b5834909c6391a1ebc6e5050b00742028284803b17f400e43cb8bf200fc020855e873f0cbc413439d8d020d721b8c69106df0c14366435d807e0104301856086970ac4a1e434986921c0438189c68693273438489f8868b139472343078d4e166436542bd8d3e35fa15dc6b90d6e440a14fc41d09ba1a1a142d039050a1bfc38389cc850b16e43818a04841b01e401e804100fa0832109c079007a010403e844308921014934420d888649a42244205807e010434685f90ac107ae3368d2283d314f48d841e784ba42520e9cf8f1da205ac80041c5807a010434894b50cda11220dec6510cbe11220d6d2ab096d068e7c893e92005050e74d8f8d02ca3de2081c1391f5902c62fb88f881431c2c505400f81b2096c0f4877b0eea1f4c39993eb001e02c204fc0cd0052009c04f80a10ae24f641be40f181c20e541f4932f06f9031609692f8817f10bc21d866e81772afc02fc37914bd00563818a6e800f001400a8d77000e017c00a80d500ce3602030d3c10a61001e00383c9002a366c03080051aee19742ef86690caa364c91f844b017e361436680bb0d6e16e43c084d7152902fe00280151aee001c062834b07de360406a8d2a8177366c32e86551b0a1b3435b87811969018600280151aee00041ac86690caa018202fc19b1a55005600083590cd2195400a805f00c314dc078405f817e005400380cf00020d64334866b0a86152432a805f2286))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc33886cc8aab154c278885905d61f145f3869f0dae170c18b8ab489cf1a74273445b8e0e154c3818bef09e2216438385530e06116a18bc2b102b20c5a2a9c5fb183a0f7681c83dc80db1a9c2cf806c859321643e283110c9a0b2222ec64d06210f7627888590e0e0f743818bef08b71a7c36b861d16b50f7638483dd08ba116c38184870a031664273c2131795121e3818bea88b70f7426784f110b21c2434e84130dae170430e870308b511761ee84cf09e22164384869f0dae516c38185c10c3a1174209845b90361fdc3f1868316ae1a9c1f6859906d21b2c23f845a88bb1c0c210cb57165a22cc59c43dd89e2216417583dd0d3e1b5c30e870316a50f7638184f110b20bac5f343d9863205646fd8a3c85d7185466642c9835a0c4c3238648858f1c3c3888c93090e3242131c1c9038e022a0c5c18b20f205d4833418b82d2059c87440c5883e0d5a02ec2e90189015e02b87df224a0c6401b803500ba182c1978263031621d447f867b058e464c42387a305920ab449042c78fbe00cc2f985ef12ae0bac4af418b8fbe449402e860b065e098c0c5887b0e06225a0c5c7df224a0174305832f04c60c640c5815502b20b1c1ec839f0f421e8c8978847232616f48cc42eb87ee156c2d183c505d50f664ac8906858f0abc15888fa831700cc01a818b0ec21d7c3d1912f073e0b1c40788fa858f092c4624263863200cc01b80351122259c48b82af04c6062c16387630ec216f449a87a30aaa0b244ed8671104a26bc270881684c705541318159132e49fc4d74263855e14fc350826312b226ba163c033006a18ea131c6df006600d40ac88250826062c3b2864e80bb449418c83370d220c1416389cb12ce22ec12483d913ee283c13183f70d9a25ec4a086a900ba265a131c033006e00e42be85a313b617d42a98dff04c50f663848a0e858f0f741638249048e233a163c5f7006600dc13187870f0a1e243ff912f10920b1c3768641084246641ec442188421c0c93889ba884349c44f043dd915e1c0c46043d992a21c3c4af439f8cf61bda175c6050d0244842ae8e6d228209d47868ee70aca3c5a163c037007217cc3f641f183e21084220405993b217cc3f4872e80af139c02b8a0f0dfa1f7c27380570d16276c02c899712820fd44bd805d8e6623ba02cc68109321aa41ec86cf0b4e0c2c432877a80af1bf434587df00ae01644f088670d0201742d382c7133a126435486cf06161dea163c68100ba15f40e5860d0d4212841fa898106da20ec408917f058e13ac282839f13690b1e899853b294a26d202ec53f128e1a8c1ec899d1246072c36c8037006a0bcc182891d0cf60ab416387a10e5a104c4da805b8a0a44ca02cc40513f9015e02b83f5080a1c044bb40578dfa1a2c3ef805700b213ac27f84fd131614044d2405980b224c430a869b0dae215c42a91a10ace15f4250805b076e19ec182890a80b7185434d8037006a1e8c8bd85670afa0edc1798305106e242a02cc36906da262c28483ca80af1f7c37e87a500ae2184399885c80af1f7c37e87a500ae15f4392883a80af1c043ef86fd0f4a015c49d87010e66239a02bc6fd0e021f7c3d284ff06da1cac30a868b0a7e1d042ad89df00ae016439988d9082613fc1b6869b0db248ac3948af710aa1ba43f191eb05d6117202cc92b114a23241d486bb0fba0f7202bc51700ae016402e805b0396141487f907b0b26070c40e87708f4b1cac34d86d910c61c044c88741124e22b42fb88d5040e091c38d91e312991cae34084990d5247ec36788c70d960bcc2be87010c2a1a6c36c853f006e00d449d89130cf60ab416387a50f424684396856708220da4a5346fd8d16276437e912713251bf63ef868b13b21bf41fa89788dfb1a8430b836d237e441c4d6857d09f20e7e1d4839e8d171f7c273868b0e56283c47780370dfa265c8fd89170cfa2504991840513ed1bf64779465135e13ec37e885723422504103938d0e5227dc1fb897a8e5710142f986790fe2201440687a710061cac473870111e91cae2508037006a1cac1db82f3060a1e2c42f8861106f0ab4163478b86160c243bd472b8fbe15f4411893b0e02251a37bc037006a0c7ca0f468b8fbe1a2c47584e7140617cc3f887ff108e1cbc36c853f0c32258c125872b074e223426a829f13591a2e2738a0312c60c9444644e7806600dc01c911121f22764273868b0dee52e448a8319116e443c4b185f5101a09243c54555806e00e433e8554904b190431f8033006a05640c592e10ebd1f7e3ef903913d5205e0198039006a0d9c88b8f091f7609d416c9007004e00aca3c91468fd3228c3f847df8fd210143ef89e68e8300f42d181f50e821de418583b68fe300dc01c87ed8cf215523f4c9c10e0627c23efc70113e102b606c821d121202b23edc215042e0224017837c8fa71a841b6861709f20ea420987df07b9006e00d8cbc8413006c10447cb803639ea3e4c01b22111efe00d93648f77006c624478d80364dca20cc01b08311df600d91b88ef7006c89d4779803626a23bbc01b1b75121600d84848eeb006c89b477380364a323adc01b2565057600d815c8eaf006c93345a5803616923a9c01b24411d2600d89008e8f006c4714743803638d22a5c01b0a95039e00d80e68e83006c41f473d803646a21d6c01b0759107e00d841e8e73) (ReplayFast.packedGroup 6 0x132c0b28e9690ef21dc790486b9de205dc7d3485d8b9e177c1e945eb8bd645521b0c3ad06c203122f5c5eb05b51d8e3b1886a906f05b480147cf8eee4552005c2e900151f2e02387ce8aab0acc1704145840e155207fc14501fd089e41b885d2122089c85f47af8f223e040b28ea282871f2c0a187af27f23dc245dc4cb1ee922e675c81771eed22de7be85851ef522ce9dc8f0502ee3ee2457c31d06562ee2456c08924b122ae0b181651d4d229e71f8d072a1634040b18d04914b05fc0b48eba914702fc167888c914305f475f489d9da605c480148999d6205dc7b64897948e2a8c18f8a668757375c6e681751b3907be1d581ee90eb415c43a8f8891272cac5998b470fa62cf2141c5cf0bc20a0a139c26504e617a22e6c5cd2829224644b889111263a4c0c48f90912f225c0be817903023a8a44bd3c902f605fc74d4893830e4f1c76948919d9a4f1c7c64825a0de3e540c18ed6872f40dc0b18fc2825720940954277872e0e02133c26704ed22360a5914c87830f040de487b812e4cda43bc17702f63a3243ac1851d9121be29e853f19b9183e30794d084f309e49b7486d8ba64f722c3c67d0a9e511440240c5818a00c21e7c587079e336a3f6cb2d16722d4c3e98b40806b303c6018bf90fa6302a019c035007200cc74e47cf80961f3a095c12b1eca04bc7c54215843208543f6483790ba20da434c00104f6343470c8e2d0c923792433c3972115218e1be88618a8e380a417c047105d2096099882490bf088c114903c90bb08ac1118229107a427241fc83f21920e1c865483f871e0e2c8634837906e20f610c929d0fd920de112822d212d20be02480451e4d1fa602387e884630144118808a8fd3011479241038e82040a2b9c7090ae504ae09a813302563f4a3f2c7e90fc91bd602686f4903b08dc11e82da81a3207479c80d11d91209609c812d1ecd207606b80d31d05206e385870f0b71205e34d86d68e7f04bc39f4137826604da3e7c0451e51153612d854c8f6b035406c8e80826f04dc0958fd6825304b409d8f6a824f012c09440ff81fe049a004c03905fe1ed43dc87cf0012462a29bc62723ca1f7c29b468189a2135c54c46058c0a1a04890467f89ea13b454c425f8cfe097a235c39708d620360a284ac900700e48c847ff8e12315236ac7030da91fde768817120011fc63f890bd0446426a3f8c2250452424a3f6c7ed0fe208ac10e90ac8fe31fb48528221217d1fb610f822d045242a23f4c221045a41123f2d04f043e418a05dd38326d602ec53747df8a2e1c248f247dd8e1216e23e5c14302fa20ba3dfc6ab08f11ebe0b681711d25050e6a9814280170a24005411f9d3204e4747811f1d291e9e097811e8f4b3d1c7a4825b1d151e861bc8abc8f2729e44118a308f0f13c4541478587da303a3bdc305292d0d861b080308ee3048c0a947658e0229c23b1c877064622523b0c69128151d7e02687ca8e8304dc09d813d1f150aa60298399031d021604282a88d1f056434741ad82b206b239fc13502723d92396c16902c63f02343c6fd0d0d1cae15782b116d51a1e3438aec8e532a1427d8a908e4b2ccc27d8b3c8dfb1bf427884f515cd1bf657984ed15d51a6e34f869b0d3a2f1a156c2af05591bee14a848c8def30142768c0c82a7071c0a946f581be022a374c49308361aa497b933f235e11e428994ac855b0ab45da46bb80a208d404543d786360f5a345c18302fa3e4a343c4fb15d119fe33f84f109ea2df233fcb8509f62dfa12fcb95171213b45c141e7a522079c12c825f1de5079e0f38ee08ce31c243d8464f9e063edc0bb906c8c93097c2a6c54d0591191e35491ae8587330c1618afc8c8700e401b80331db919062768413035912260ac84888a23470c288401182b2004231dd343268e0582288c5110d0e327a30ac22d025e03541c58d8e8c1b2eec1568b768c0f05645ea42c995ba40e45818a1f160a2b541bc8b010e060b222fac1c703921f222f5c2b303f50b261648af4839f142429d41cd8a72073c0e6840b0ee50b2658282c915de172e0e5805a86271a94103836d0fca4fba164c2c909e213f457a8ae50e020ff457f42c9864a13540ac872105924774189871d0c9a4b7a2e1c3b90f7d16fe337844106b200022c9c619280d15ae0c18eca8acf083c11982350d99157682182e91fa115563d484590ad5154e11d824105c114060f182e089cf1c3c65944b98e1a32420f4c2af03d10f9e1f38514890f124c24785b888b709449bf442185aa4bda1eec23d047209ea188c2dd0566083a060c4d3097101a6079815a8023080c27891ca801b18149d5400b843a004439f80c10016003403442ef8d6e4d7208bc69f0d52124c419841b04260bcc2be82ef022e237a101c4f110b21c24381820306221b5c30e8b5707ba1c1c384870304062a84303948286231c1c384870304062a841ee87c50c8e1a7c243867f0dea0c445db43d98d4e165c34086cc86230c641ec83108407154c21082031649108622d855309e22164175861d0dae1a7c34e850117cd0bb623185148407116c2a984f110b20bac3c986db0406187412586d70c861a7c34e8be71796386c45985eb0b962f02101c55508b616642a9885909e2080c36b869f09cd080e30d85bf08b6155471082030b321a9c2a987090f5e1b6c37d84211636104c15882ed0c9e)) (q (ReplayFast.packedGroup 6 0x27565b98a4d15760c7c53549d1835226424e6c41d0739272e3ba83b6938f3bdc75782e91dc9036e4e380db01a63d2a4e3d05501aa3cf24e0c305241526f62b28ece937704bc7eb483f907e0a2415b49b7a1a6438485d8f6100163fda0efcfb304aa077c16e49b58d0a198488e49b1854623621abc39b072a0d5a471c5f711c50fee1fd83ff09be318c1db49af865a2b224d6c41d0352447a4d5c3230652291202fca6f00be2afa4d4c69d0d3e2f124d2cfd920f2114c83f41e98dbe07a24c9c9590352442a4c8c9911325267e34191c8933b1bfc2dc41e591d607947ec4999a7c60b724cbc4090806022a4c9c9930a3e148c83f49918a362642421c6e31085264e880852b2109264629285292101262e64f84d51549261e5fe8c16927724ec60a498595421c1c55e498389a6135c4a347a18f422a824c0c30f26ee1cb24b6cc9f19ae135457e8c17193e335c5a785f702b219cc85148bd92da017c34084d1117906e629481b70372258a4becdd902ca347a4bdcfa902ee3bca44cc8991fb125e647e84370f0d1e8653587a114b525de13583bf0bd102de05b836090ef21dc79f48bd917a2a5249fc707127d25be7738f9f02ee412a477d4e501b623ba02fc05f158525b653784d114c925a626b84d31961259ea1386ff127524f660b8b9517be332c49e8b4e927724ec66b49639c76389c7078d4f0016365249fc70d127d257e6688c1106f22f6247ec8fd1f263b540b5900492b72a9452c837914cd24967b78f23124a3ec24abcb5d0c3233c24a8c17702c63aa43d38eb491fb23f47c181651d4923f60bb81631d812316a0d8a6c90db292455247818f022a523b0c7610e1a1c1c5614761957e1c0c56042b791fa0e3c1c38f5884a70adc3b088c4818b21b413f82530189253e1c5838f21ed07b61d881ec929b188c1f8494b81b6035c77949499292415c06c8ed29293036c06b8ef0928f32d4a548cb8928300041c783871cdd24fe6168bb316be2fcc679893d85ee12d249dc37917b924e694591e4926f0e1c7334933800200e40038d93008e04bc07993fa9263388424689c4925b486c55e492b98122cfca128bd092530f24436461f8e5e17cc30f8848924f013c0d9492580163e82490d115242d247e05888e32879246e381887c91c717cc16445bd8b7a464a451c9c914021c0c4fd403f809a00fa415c90116551d863b09344903744d4415811b01e63dc23efc7d506e51e4607992ec8e5700041ac925710b902fe39580be803b0cec00e472b8cb2228a0dad1db11c504ce0da8790820704cc08146dd8dba4fd2306c6270fbd122e395860c814b029424540578d5e015a10dc21b246d109640d91e6825304cc094400d8b4e00321d9c3b3084901e61d080789233327c3808c9c91db35bc4768dd8922f40f412d8eca919f233c3848a7c919f26645f940998132233a48ac909169a1c045a74913809601147ab4911a07214da486ca2514360de450c49098e122422485c65128010a5e81c84930a6d031e06a80c71a5a0a5a484c70f16bd241e81c88f88adf15bc3ed483d81c250b2113c83d044d2416755825b1f9d240648084f709e22ca2480cb4309de2cba47fc8ff12022a042788a74920313bc27b8a9891ff2a9453b84fd152101a6049806891fb3d541c58f52919f233c8a148a38cce19ac45148fb9992135464b457395fa0a545a7451d8ae614744e948f991f21c3c3848ac291f32a943808aa291ef034c06d8f4c8d0f1a1c37e8afc830f41b484281871f25217e42f903b044a414247acc4f244e531466148f1a75223c427e84fb186d23c662184ff18cd23be9ca81c28e63418483a8fdb0e6241ea476c17b02c636da473c4d709a62d023c3c8e70f0e05a40bf8ec08f0f40140b98ed48e531ca4552867f151d1ca6394867f0f0d235646a88ed200a060481a48ed82ce05d484248d5a0da40ac0b490f2917b295c1bc8a64906f23b441b88bd1f22059c7c048bd917a05d47b8483791da23540bc883691db23b47c688bd1f6923b646a906b02c640a2475c139025a3f92396c8eb0e5a40140b78f928e5b1cb40bd8f8291d740d47e08163210923a697f8dda91cf3c5481a81652109097606980d71d0d096612c825d1d8923964728167030236da472ce4f02d236aa471d15d042e0acc16e48e1a74622420d1c1331f5d06160d1879111c23acc0c28f7091c305cc0b78e9283eb3a742c28e9e801b07d400645f18bda17c416448df804e076c8a248db81f2058246cc3050699231e46c9084872f0e5c84347b5982a0c745c941ed86c207b446340d18f6a034246cd07907b63cfa45cc8b902ca058c74c48d5830e22f40b78ffe919f182c13585e88997132c49648cb8caa19ac3348748919353f469947918f22068c0b4817f1d211ed606d87b487a305ac0b7816d1e010f0632e83d10781231e30588c584a209fa461d3ff22ba09fa44ec30505b9218643a889d20d50dee430837a918301d403884ac8f5f206c55f87111545037e34882d50d9900fe06f803e83471ebc0d145a18b42022a45ec17b030205a47bc48bb822a4cfc012914310b9229645d88a51d2e05f47d248bba0a63b240c18f88916704bc00548a582ee05e477648a1a18a407c0ba90d290eb21d44528f0102ca40a20c4c17503123aca43ac16703022282435c87510d605fc0bd8e96904b22cc41244cb9176) (ReplayFast.packedGroup 6 0x2a7c6388cd1021e173212fceeb02ee3e8a0aec66b02ba334a0f0c34103c1079e71e8d511c52365c36385e283c30d0c0f0931a83c740e490541e1832e06440cf819b03920cf40f081e30b3217d41fb82e483c740e40a793c51bc6514c3538cc7074211fc1fb85fd05ca09dc44985110116078c4f994590f69078e3e582150c4e3d4486b8fed218643d406190eb025e03548ae82170716427c46f803703ce363a0f0d039067a07240cb8191033e066c0a783a11326078435d81e304be2744505832518220c941ea8c1684bf3d4486b8fed21861b1c85841e3821e04040f1808b1312274c27d89a283c71ca44c385a711ea17b41ea85be83c3378c35381e313a2097c4f987b5076212ec0da926d022207840f987bb0d0d097e81590d71fda430c87a80f3075a18a417780b30da230420f1c10f03c6273c38089d283c7441c47a8de30d4e022c0f18217228206d4017802b11be1ed4219933d03d9078e080810f0e52378c35386930486078c12f84bb03e610dc4f986c1215e22842bf88fa84bf17b429e8613130e092c45a87b504be19f441687c30f8224d440f81e90aa212cc2bf8c968da3326415891fc8d0f0e6c1b04433821e0404343825f11ea508450784328d8f035445946c1821e040414a86868cdb175c12283f08b9b304464c91ad169116fe66b898b075a53c22c5cc150e02305a2acc6611bc5155ea788cc289771a448aa86610d9901f648a8701119e305c665807d1729110e32b865f0d9910cea948cca87cf3bd47d5816b20410f5638080b2875b327c0ac8c16873714744e442e5938a262449789d312e61ccc46e42c1a3061aec6f142bf997e166a094c129026e3e3a139c2a32881097682f8f91057e41020fec6550cd619a42df41f9847207e20eace9b05823b6a0dfc1bf16261c3458841bf8e0e1c0c58741a786a241f4994410b8b9a09ec2ff94410aae0b940ea94191db1030e8618f51051242c2057c38f070e43ea051c6c70d8219ba020c119211a0f9c1398041015e4d344c3915f0e520c9441b8187014643b4814815918c211440d58fea817b26b455240af80820f9c13988d5017a40ac87990ef20da04ec0df936d0ed23c0c3a2810b1f6e030c05783ef030f06ec0d940c3a5ee512c1fb89d0817b09cc02083e711aa2a14552869d14ce2a8c3da89f3063e02bc81a908522c63f044ad81bb14b228dc2dc8ff503660c1405e90df05d220e2057c8d5154a4d344fe89b11179010602089a5030e097c13989870e52457c192851107aa081405190ed20d604ec0578305018627740b040c3811a025c04e8f4f13ce030c6ee81c2830f09cc4d28041130e0abc394915f064a14440aa80a3015e0fec080824b062a468c42691930bde043e6578cd082031c945a740af87ee482a051c5110e52457c4c583f709aa24646574041934a0f9c1398041057204044f990ef20da028c09d81bf0ed2269c3a2810f1f6e03e40b081a7011a025c12e80af1e05040602089a507ce09cc08090f3030e27f2080c041134a0f9c1398101030f0c1430582052916061c07c8161075a025c1e98757073603ac4cc4187a23a19b41ce41018b7227e44ad9085030e05f407c92411e2901064d288b502aa0f9c13987b521e639444c5804101462a8c5428a67143a2a4452384130d3a0924157867b282d028e83690f302f628147db807f812e236a020c7b521e63954a45860b13fa1a0c25d807f088649541ce855906ce040443d830903fa010203fc60b291603e44ae8161284601fc05180970b1610cc14045598d06522c2219255073a1b44080887b0ab2010225dc2a324e20d344f189750975283e65787011bd52816879906d02fe3c0a4fac5950d5926b654284ff14ed269688583e7a11a0f9a33ac9590a290f9e0d881af035227d413989ad0a2a0f541f3902921da41ac7a7813b01a6070c6ee922487cf26b428a89f504e62814505832517fe305c58f8c070cea059c1f389a4941702cc66b4a05954a21b42dc83fb117927ce4f98897912e0cb41928ada912f2bec1908c148f6b225c3da89ff912e0c941958b6e93f72d3c37f8b4c93eb09cc4fa89fa93fb27e42dc49fb931614541fb88bd13f602ce64e8c75182a2f740ac80b29317262c66b49fb89aa510a4fcc95b1276262c26a8c0706f22f3a4fbcecd02e63ffa4fac1a912b127ce551937d143927a626f834c93bb03e43e749d195464dd455249cb8d2e31da45ed37515451e065c98b950e022e3a194c8bd0f020ca46a448bd97262dbc1918aca8f032bec18d8c1484e7423413943eb82620faa13cc27907e703944e543eb827a3f4a06dc0db20aa3cf482e8fd7116641221f1c139025a3f8a139c99107e6277428a88bd13a227cc1f183eb01d61e0443082731397474492447818a2a0fdc49643f393ba145445e833f0f020fdc1f989cb27120edc34187e708821a9c1b38f86917b26444ee851507ee27a41a64781930622f43c049f39bb214ac73949f18e061c1c647499982262662219c1ef252a0a7421983670f1a07f24f5cbfd0ded26663ba808b046e26624f4c9db2415279e06b80d31d1926f676389bd1dad279632f844093c70a8c2ff882705020f7412881fc93c329bc528831b144d277e5358abb0646288a4eec9d1075e4d7a4edc3f907e6137a496c8f91259061e0c381791f8127666c48b77064a2eca457c8af16c1))) (q (q (ReplayFast.packedGroup 6 0xce4270804087631c0419283b0883b2d34a128bdc873b19e440387190a9e5234376430b97be47c45ca86a7047e31dc661853d0d06156c36786e3083a0c2c99f84e10739156e66b85ef0d4a24644c584130b1d0d4603684de86671a9ca4a42e586a218120f0c67b0cf22e2a090c8b9024100fe2ff8976801b00fc006805792b616e201fc03f06664fcc00680570b7215cc0f0800d007e0b94199c03f0ab60ccc02b800d0aeb16e42b9c96712d9015e02b89588acf1a544e54057807e015c2adc68909d25032199c333007e00342dc847f06320cbca13896712762f7c49e8b95169e19cc34c82f70c42482413986bd0f8112de28a85110e59015e0068057112e05542dc94271276259c3398afd17be092440791a3109a20844c989f887f314444c0405787f200fc313800d0b72078412b82a3074212b40a881a907ee264c4fc851100ad0fe61fc800d099e05542dc942712ce335c57e86730c0621048978b9087f3003401f81e105ca0034270803f0b72509c19783f70a2224ec4b3848b061347f464f42e585460e848b6834c807f40e401f41ef8296219a01fc00d127216e2006d039007e003418489d0801b40e4006410f8d4a0ac48d5400d821e31dc172803f09d6003457e895919ae327c4c583f8801b00340878c7705ca00fc0f084b7030a10e44ac81ef0a2912de25284a719ae13ac4ac898b0ab50036006810f19ae2bf42678c7705ca00fc2758959193e0fe62098c9f182e0eb48e594c6801b133c0878cd705ca00fc60b8325094a129c63b89d309d6256428a83ad193e104c1fc84b701161c74006884b0e5e330a2adcc17064a274c4ac80b9075a327c0458413001a12dc66185578e3a212c3974551a57e02fa087c03f021e0c26184888688674c4c6e643d7924220b2087d039007e13ac1848a0b021e0c3e3808c10821f0c94087430985ca2562137c26f1821043e087830f0d3a0c24137439b86ce1692187c70118e90c2648c8f2d12290bbe63084d518e90b960d4803e84df1c0460a41799bb635c40bb8d2082bb05dc78741458cd219740ae41219f163b2c0b58ffc80fb01f432740c991aa1cb447480be80af0514842813921bd00fe81c803f00ae0a8c4f982a7051e129c252873d046224bc46e893112a9015e0f0817900ae03245528a3714ce2964090869f0c3a1f1ca124179a0720c6446c87b4824302f49f687288193015c01f81e101924d341fb826e8193078401f8057019210ac21b817907420bbc9f68cc705ca514c35f85c28193078401f8057094e032481c8121066d03261d0834d0d920c24a29875f030e032407281428243129c02b803f03c204849a6826f0c460ffca2085ab0f921d7c493426f8a221cb43c381bb2895048621b812102f30fdc28883c911f9048621a855b0856080466385df28a624a409085ab2479051686890df11de421202bc155007e0e840f0826f11b20cbc18c8057154a2a1451b8a6714b21a7c30e90c1142a1f0c8d18af92342216c54886d7083a0bbc0a28a9c80af078401f826f11b20cbc18284a7034a06841d0847f02f24ddc06889932916081431d82190b56110c6f1945305de4cf410b87cb129a224c121851105b2260409584cf086a015c398897b2542249441f81771dd10bbe34184a704023884353924503ba159a137c4a7034a00fc1d081e104de0d34364830928a61024064c7391c420322137d0390f6a055401f83370bfe384c1378aa515462a1451b8a67148e296454e86db0d3e092c8b982ad0cf614fc10387c123561ea422a85b484df00fc81c83370bfe384c12b92930342078419c812b094e06941d0862702f2264ca4582050c76085ca4982190b56090ca298275129a0344288830f086a1cc40e1939712f505e6204803e8193022c3dd894d05c901f63458ed502f23a9201fc07d06760cfc81c81e1094e129434180c905de274413781870dea00fc11b926c84df050c40e82db01c609bca8742ef8f6a442c17740c9894a129c03e9039019227cc1cd8742819301f425384a501920a3c1eb8437085e10cc4e48b4917b23044087848d0dc6057c9ce8cc50eee4912219d039094e1294341851d0e8610cc353807887af0ec419f90390a3a1d0c21983d90039032681c89d10d061294253807d067e0cec0f087b5252603241d8c993021d032681c851d122a1d0c4708433099e0f6435385f1019230545c991b715f60f5c66040c98e02032203ec1e100fa1b241a689930632043c81c82ef065e274450585ef123210cc48a870109aa0f6460b83ad0aad0bbe08789d1141617bc48c89150e021354064cc1700f62e5203ec3b105de0784252807d0aa2061c02680c913d1154603e83b1207207844e884b382860f561e4883680fb0ec417793ed20720ce46f186a70632043c03e832f086501f608789d100fa282a1d8d03903c20ec446c87b5069a1b0c4e882ef1326522c505810f057e15d403e43b1a072274419c8de30d4e0c6481c83b1065e264c50583d5021d10ce48a88cf07aa305466486fb15f50f5648a88cf0e02305c665857309190ec619c8de30d4e0c6481c8993141601f408742efa07207841d09257107a441c4c9851113a20bbc0c388fc85df40e428889d108fe0bbc1a688d90f6a25d432742efa072274450583190672043c6f186a707aa224c2c58c4d1316330c437861f193d09de2888786821f) (ReplayFast.packedGroup 6 0x19ec0e09192882b0c949d28cad09aa05643908be9284a2d521c1c5ef18a6311c19284a117860bbc5bd8305076e15f41ae8b2e86af43ac87384511fcd040602d83570202315c6758beb0e662d5a080c35700b600342148415001a016c1ab84290c1e04045ce841d09560db4382854f19690406006805b06ae10a420e84ab06da13fc0e5870502020e0c5f744ab8e0a33ba214c42917f2303c5dc8733164910a6307869d0b962e74214831d0aae12ac1b6855b060a48ac414841317a61ccc5a0455b970e46dc3474557988a05645968bc1056227b2214cb9d085212ac1b6838317a6153e1d480770a831f843fc44ab995601dc38e8859245510a634e8c451e5a2cb2080c505020241ec0c0817d21fa0f24787438386da13fc915885710a64e2c889919a86af4dac34e835707061c046048bf70826135457b43838b9600321abc05b001a172c3808383064a0d5c6548bd10e662cfa1c1c32518820d5e26a87fa82030e0c2d7838108520d5a02dc00d00b651942558c8d19260404a3284ab180a31ac649832509aa1a9c34184a10a82210439791cd18fd15060ac87f3225e02f2255c4ab18d2322c5ce80b31872186c6018bcb0d3e1b5c429911318260ccc5c044ab8e0231946008c3509aa056427e83250e42430459a42e58b2e0b942bc41018e163242059c705191d016e006810100b62fcc62f8c2d16be092c4c98cb9062e469c03b40a1932632e203bc4f90165016e08080a1184e016c38583331855016e5dd870b18561a9c0e5868300b61284a4b8c0d0d96104c2cb80768143040425582b10a820ccc0504541820212ac158854101430ec4050899305e51506353832503961a0c02d84a1292e1b2c2be8597099201dc208863f082615045c48b43194e1cbca4685868a830ac435283251082150489784fba84a2d0a255cb1d17da12ac5b5870b06662fc2255cbed0bde092c378870b09aa0e745f84101820212ac27d8c250a9e1c141998c288a9f2fe491588530d3a1b6c0e58b750e0a30a4353868300b6128460586cb0826165c3898c1889f713ec1bc82b10d1e1a741998c5b16b632d427f946102aa27b227dc2b10d1e0de434e81cb09f6016c5ce8b8708aa2d0227dc69d09f613fc62d44ab839612ac9b5870117ee48ac429917f1842016c60444ab864a0ac434781cb26d61c04255922b10a6444c02d892a8957016c6204101839604045f58bb9178213fc915885322fe02cc5e9870500b62fba080c54f020112a634891f10952236425587428a9f0ccc9b541018d3a04045dc8bc116362da427f8454820304042a78701176d153e380869d16ce2efc58c84ff07ad150642087f3108e1b6420984d527990a16209815909f20a1405942ef8d4a104c26a815905dd13ee22e8705175627541eb8b5688bb2ebc5ad8455863a0f5a20ecc570e0a316a20ac70518510ec662c870b18b90bce659870b196d01de24586a500ee2ddc60d83b1181901de3528325082a13540ac82f30cf60bbc0fe85bb00ed0bce5bd8b9f09f219e4179441593721e2a1d8c53d0be613542c7439d8396016c5ea870117a10cce353877a8617155c61042f383821cba145c32b064a2db2080c325115d02f622e93d280f7150420a91aa801b40e4179807b14ce0a2c4f980bd1546003443681010b710a2e03d80bd15460034179887d154a0cbc151899d060a0a2a05ec07b1546291c53389ff05e628dc5528a850d3a0f5c1fb80bc85e701ec4e842ef8cf60cac376858f108217149e842eba2560baa15ec3a922ee3d0a142c2af0cee07f636f946a8167056431e407ba0720034059807b03fa0c944e7830b127616e20fed42712aa0c2c2dc407b8166003403d94270b72305c3418307181e2ed45ff8b1f0e660fdc5fa407b80f616e449d807b0b72159c37f867318ee2d3c5ef82b1132607f2106c1130e7907f636f83ad193e262c98184130f821f148d5871d0b8a01da03dc0b3001a1a0c03d830719922d345ee84b5284a0bcc3e183b7234247d203dc0b3001a01ec080c683060e49e4182868527120edc349857d0d0608342f9839d1022214c0808ccb169e208c5ef4101857a07f414282eb020213ec4118bce850b2d1c1428c9683fb0ccc0fe42bd978a2ccc4118c6e83fb201442081fc841b2d145eb835d197507f62f986790e5e153c2678359133d01ee00680b30d060c1c03d8c77172a332c33d8bdf0d4a122c36f8b4f0496107430c82070f861f043d491a1041a4f2a0f0c65d03f901ee0599271001a26a434183070dbe07845e28b3318de2dfc63694250496081c2f9871b00f630c426792fb05dd07860f0800d13521a0c18383b1168a2e2c5eb8cbb04960f5c29f8207057a11543d443b183c2003434183070be60ec42ad88410dda135447d8b3d179e1ccc1fb88728ab7213c897841d02020bac5a3441da84a20b45b143b18be60784199880510821bb4267899f139a0d642a7857d076e25d44ac4333909e44bc915833327da055486091df162d0cce595942517790c2e18c88970f6a0c14151828b91b217d41db426f85622d8a059c00d0166305c66b8cd1064a482c5ef8b4f284a092c34187c322de46841458ccb0d4e473418540b384de482c00683b118ea2f740598b4d066610748b987b502aa47c43428cc90cbe1ccc9cd4333849602cc5ee8ccf139e482c3e1916f23420a2c66483330682)) (q (ReplayFast.packedGroup 6 0x7f678081fd205115ce7e68f37203a1b1c80a40c79e7e031c825418990c221d40c489f682f715cc0bd81691ef915ce7df8163205d15ae79f904b1fb2417c3639056858f038416345679fb64164830904d0d8e3d0209bc027228504a60db8137025204c47b2455b8ab63a840b28f7e8ab705dc0b18ebc8aaf155c74a81651ee5155e0bb81631d6915067428f1b02ee3cea081c1030e821502193d01302ca3b92179c2f3064e155a1f5c13b07d50da68348369204d14368c386ab28d20df4043895c858f0fa41634097812e14322a0d05d026a04e47c7450da9161d4c092816089ff167c2d044fb8b72139e5ca8b6306f22dba22ecdab1b9e05946894455a45e3732207c56b1f150dee039807106190da60b28efe86ab3f2479986c7201d07560ea825b1f310cae83081771df50c2e97b843708ed0b1e1ca840e835b0ac40d64285a1de114c7f641fd82d63ed20e0cfa51dda05ac80c40a1a34e4aa2036d039073a01b40508b810e062e0a050c06d058e0e740508bb316f213d430d854f0e122eac2868ba506da264c2ad83a9170d02861ce8703058e0e74036854f073a028426b870f175a27644c98b8918421c74425872f24e22e7a050c70316f501b61ce806d097201b41ce845d038201b41638cfb185a276434b8c5f050a02820e0c39d0e060cac163839d09ae01b40e084f30e1a30ac15781fd196e056427f8c2083fb0e743868b5d0e1a30ac157832b09ae25648cf815519ca4c0c8ce872e83831c3462e406d858e0e7428b81c100da07f44388c03063a300c59c83d70d3e2f2a0fec315038101b60e082c7073a1a7427a870313260c2c0fe835508aa01b430d84f5168251b447383a886ab186c27a8c0b09a60ea41b4836d0f0907f6185869d0a820d5418e91050e1232c466f867d03f90d563848c248617145c5fc8c4510e6159a0e0c2c7073a145c4ec81c11926301461d84d7055e264c2888c6b02b213fc95441c193b20b1c1ce85171326144425581c1185a32e415781ad882606b20e0c2c7073a264c25585170a22276433d835509ce07041bd927106161a840fe8ca70e5e210489784fa861732b41858cdc86f7303c606836d0c2e0ea20e0c9d90cf6139c28b81c10e1e32cc1bd87b08383309c6078c0d0c220702273cbfb188e314c1bdc6a103f90d56273806d87da0804036835506f5139e33d84ab13b2441426486ed10821fcc2b98c2109cd15ce5fd92db188d0dee34186a707da01b41bd45418c3613d42a0836d0e1232c44b483a88a83145c33843a9875215047a143838afa0e0a0fec4d303f9159e18e87fa897327c425c8c928a9f153c3818707175d156e26b84d3170d155e19289ae83fb104c157815903f911763818707191e30a434e84f508b9153e5d9870d17610b1e1fb82c7073a14fc1ce82c709ea1a7481c87030e122eac5ab8455184914fe81c8458818f0a2406342f3864e0bcc5ba4327864e0c741958ae089f332c43fd8c2488b31c243818c8a879f1c0c5d543158e060e72163c3f7058e40e41ce92c708b240e425584f9062a2ddc5d9853f159d0c5681c84f9079e12ac18a870f184e2c3429fd4c702b21c7496c4315985a2c4c157824902b20c548d392d8879f0f3ca81832b159d1166649870f1919113e22784591fd10b1e81c83f7073a0b1c1ce92c70a7d07f60fe92d88a7f12ac4ec848b0a7e1c3c6138cb316b22fb4a12815909da1c8229fc4ab185a32e40ac8c2d0c8232e227dcc0d09f62f5227fc7210e3a0c5442585bc858f0b1c64644f989ce32e225ecb43195a081c5ea44ab89ae134c65c4489891212ac0bf81691d6d12ae80e81651de112267fd905702e63b22220d3bf088205fc0b48eb8888311047fe416f82de12240bd81691eed12269e78fae82df3ff482f816f1f1511462288faf20be05dc77c4451a8fa05ec0bf8e98888305cc7654429a77a059c0be8eb6883b3bac80b816520a1105677a85b720b50e0e883838288234e3c1db41f18d061284271911706ce07c21e7cbb3064e2c4a1d8d2c924550e7681c805a87070f3c9e142f3863a0c8456642ef8cbe111a175c249289d016e02d83f500190af6251873c850f092c8cd8bd280b70034202805a82032c6c1bc8b5a816709fc19b407781161cf4283405b801a016c03b80b3191a324c6028c3b190e17bc192946518d605641d48bcd0562182459d40b380ee016c00681011872322c642889f28ca2e740598c691806516c63483a902b2215c429893522fe122425e84cf082218fc34184a108820d641b391ed18f9040603b805b001a4dac08085cb0e02319461a8c8109aa13f4175848882031c04600407780b60034080807719e6317c616828728ca32e2143c36d0c2e13e42a740778202016c006807718b233b41b6861728ca32cc27c83a90a82308203bc60f00ee2fec60781c128ca30320e0c36d0a7e17bc36c81c080ef17bc30786d900ee0ec4a3282870a7e0db438582f311e2135415e42878e1633c203bc60f0b960e0c03b8414838313541774077864a12840e08305076e15f441d881122fe444c03b84fb073907061b686a10a7e17bc36c848b03820a1c5c494fb05df13e415ecc21057a4e2c3fc428789421a0c350853f0bde1b6433d82ef083a20444038719050e464c20884cf08820d641b391ed194d1076a4e883b194e15f488341c197aa2dac20984d509f2) (ReplayFast.packedGroup 6 0x15e41fb85b5088e100c2e2403f8e062d7201bc05905fa01b402c8d99006e0d34313833704ae00fc5a8915d01320394062812502464bdc0d593b502de08a406383a12546047435d83c71f36101424985bf026a244c1cb86b7129e16e497581b8818f4574313853b1322040c477845f018d00fe1a683370bfe01b402c8d99007e0e8407d804f02464bdc0c2827504d6039404582430c560bec24781850b7e0154476924881f700fc02c8037036603140c2814b022a00941fb9392818b0fdca25403f869a0cdc12b806d00b2366401b86270a76264401f804f02464bdc0d593b502de040c0c2822911de09d407280c5072a1dcc063c5bf04ba13ea062c53b08c216fc46380c680b301641a69039066e0f2404cc5ff0611016681c805900da123c1a6833700b210dc1d0803700da20cc24a8099009e049423581ab0812022c1e481ec813310d424a841b0bfe0e8422681b3009a03843af83c900ee086426580f108fa19840828099047609fc12880c48133155c02481210256047c07d890301b21e9c35b8ed680b340e4036883300da00dc1a68337007e4bdc0d58125009e026420280588133095c313806d0f2a0ee41dd892928a600c411d8275268a0e8c0e8845b01a2132c090855711fa16cc114829b0ac61e6c3cf877f0ede082c1a28289042101660368037069a0cdc01f81ab25ee095c31383f70792034426581210aae23f4114829b03461e7c144876f068a084201fc1b308ea106c23b86ab01e100de1a6806d09d6143c2848513035e06c402c816308ca0bb424987cb01322d448ae82fd0c4e0cdc2df826704ae1fc40dc81b711ee00dc9da817b05361e6c09988ed078e3e6c01f93490c560e5a01bc0bf0872389c72f8e69006e0e1c97541b99bb2153c05f825c8133016417e806d069a14240b1849308ca01640d881af0a1e13ac2df82670ad606e404c8551030902660d8806d069a14240b184930a1e16fc02c81af0ad613ac13381b911ee06dc2b983370bfe144c1768465089a09d41e380e50fe200dc1df81d90c5602640008e39126e24ca0ecc2570f960d343138273136e175c4a780bf1b1e4ed20b1c059035e01b428981630712076422fd3810e450e262fd940d0ca2195c23c856f1c121f6a0ecc16322ba01640d881af00da142428784eb069a189c22683370b7e099c12b85ff03b20f1c184c60511860796283821683b31fc40f2803703b214ac866903121b63fc4a7293e10f21076682b87e91fb241fc8398f3f200603cc0ec838d01aa44d20b1c06d106601640d881af00da142428784eb02c60bf6344940c856f059478841638b7e099c2b5852b219a436c7f88f5b0d8e42d202cc06d0a261424287834d1066016423282ed08be058c5a8915d056e1b84377866f03ba4a5c10b42b787420cdc24a85ff08121aec9e281f5879209fa0b1d03902c606bc03685091066016421b812b0a1e144c1768465036213ac1a68319089a099c21a83c901a2132c0908557045203b4315857b127e254445b816503e9058e036883300b210dc0d881af089a0f2426581210aae04a6076811f823e25440b181770d6e3b0a08fc1290d6e1e9c08f81651ec504a64558f8481f700cc4819077103503b648186c70421016681c81b1079203440d7806d0a12143c275834d0632189c19b82570bfe099c02c84cb024208a414d879b0f6e04a42cb834d063206bc1e4833700da13ac287850904ce016409084cb0452095c31381b101a20a6c3cd87b70252229c3b884090bfe11342ab83c5077a100c31580ed00a601dc49f87a701f504a62658229025217fc036844d04e64f14310827f127e457417e855705d203ee48189510a563daa02cc06d069a13ac2878509099e099c19b85ff079206bc313843d087e0ef405a840300b218ac2cb80fa84cf16e427d893b055a259c184942681f701b420d834d066e06c40d780ed01f6094c2958db302ca346a129c5a11b8d03ee238846f01f6094a076c1af0362167c417834d066e095c036841b01a20c6422687bf08f2196c13391170c8616cc039821903da03b449f822701b6169414d879b0ea2046c7e581651d5d089e295921307120e34838405988060d3419b85ff00da106c28985090632189c13993c5220e089c2ec862104fe4574307805908e2218a02cc1af036220bc1a6833704ae034418c806d089a167c49f80590c22036c2d2829b1b1e1e6415b80af134e500c78346118a5641dc909405980b2280a307c5b912ce24f2185c41b061518263419284806f00e401b90a08c0b076c9fb460385ee16e22f8cf5f21a23fd42f6c6c72171112620d844889fb119444641a39056240459e84fd169d04d609a8139034504d682f81351f21178e2bc91d68b9b12540a9410196be040459245cba5ee191a2b9c573204916fe4c189fc882b3f6475881651f990a2e1458946881f10549db840e8b7716fc2dd8eca8b8b4bdc21b929922ea11d22dfc16702fa3ae22decf691f3a3c743638fa486570cac7d8440f881e416a2ddc1711ff916de2da8579088d16d621a8b4a8b5f088c114821d2111169e0a494c08b1741942c5906e87230e441c690e48b4b406c0b28eee8b4335e469a8dcb0d8e370a2cfc3eb036e036a2cbc2351185163e7718f9d02ee411a2c5d047207e003c76645879e1605dc7de457fa5ee050a2abc5571c5515e6328865708ed)))) (q (q (q (ReplayFast.packedGroup 6 0x25e32882ee810f021c35c85250b71021e0438ebd02fe4002043c16902e63b42036c64704260f2c1cc803a804b0e8404c8474801f003c1a08036801f40e4007806d09260092007c037004a01b419f848f001e06ac043800f03420742043c00f006e068497b81c0801f00dc012815103aa021c905800f261a0c3411c8097034a07b2043c00f018a031c01b8975010d07560078025086e03160d280c483a7148c4bd40c5806e031c19c8143010f0314905400f806e00940a880c7036625d419c830d28a2003c0e98890801f00dc19c8037004a054421a80c7061a08e4119930d036625d403681d5114a0f74412808705e63bf42c782891d0e003c7a241d5804a00dc0a880c7061a51440d981d383aa4dda04bd3c52821009601b802512ea025c0e983391121074e01281a1018e00dc012897500da15e41e28814804b025c01b81f9012e074403680c7006e4bdc8a78475004a07aa0e8c0c7006e06cc19c857e83830f240e84097812e01b40e081d8812f01b406381c1006e0dec1e4910b24aa025c0e8c339106d0706063803700da4bdc4ba914f0292106c2e5847508ee00b418686ab011240e41be80c507ea482a063c1a9018e01b424981c1018e07740e8806d0a2600dc81c8337028606640e481d2838301b406386a903ba074401b92f7229e052420d8021042611e412086e907321b8419b82f304c61172063c19f006e07040ee80c703f30ce40a140c783ba074403680c7086e07b619b81888383067c0e041e5807e27ec2dc41c183ba07040a18339006d070681c81d1006e453c01581f900da0774284850f09d60cdc179818906d210f490585a70382099c15f823d0a56162c9dd41dd833e40e40ee81d1066e0f520eec1d1006e453c01280e52285076620d860883a306a40368513006e07440cc81c903ba07640e9c51906a2074a0ecc1d1006e0d1c903806d006e07640e841dd806e01b40e4819908360774354849304260aa423c41dd80da00dc89181d98a120d1c0a6830d03ab4b4c90541d1a24606bc0e841d38d52106c99684930a0507460368509006e0cfc19c81d103a6050c41b83cd265a482a0e9c06d0a12074c249920a83a700dc8a7802b005a01b420d81490a26074c354821308f21ba41cc837d0ba21794428827c83a701b4284920a83a300dc19c806d25a612cc0e0c149061a084c10086e883731c143ee41a38a3a228a0bdc33b028502e64b48ccf09aa326201bd03900da00dc41981cb017105be2ad81d282c723246e24037a07200da063c6e1087610dc22584fc806f01b401b80c702bb123c078c4e30a7500de01b806d1066482a063c06d106601b428480b9806e482a04cc053072a098a043c03f169a2d3c37f848680ff17c486f4037a07200dc0d081a900da01fc04c808700a244f48b286ab06ea522c39e8423092a11da04cc037034206a40c880b900d9021e03f82a305e600dc9d1833b034206a40c8806d089a021c470840f0b1e01f426780c71066026427d85b9055a509c49d86b30161031e2918c6320de3f5435b87a6813306fc27d860315a5021e043803680ff00dc0d081a9032201b41a68337013201fc05cc3fd28d24a4c29d847509ba081428640998bfe026408583c919ee522a03fc06d006e06840c8834d066e021c2e685ff081201fc35583750c424f7c03b407f806e06440d081a500fe021c03688330352442c2df80f1040a10241fb85cd017216d41d0863b06fa086406340f190ee2264228896f0d8e21aa063c06d10660d3418c860f0256034449f80f1018e159a078c52312f6161c492858502b902e620d85b70bc5021e0d081a900da2574949841b010e11d423b86ab07ee442c102837c80ff00dc0c8834d066e02e401b8191069a016419b827504d617fc0d081a900da17348859241040a008403f837500ed01fe07d841b07ee265c044837d08fa196c31583c080b306a4885807e806f00dc02c82a307de01b40cd833b036206ac0c48143061610dc35580f108e9016601b8343006e0a9403680590a1210640d94059806e0a8c02c8b510bfa01b419d913d0b361aac01381dd253606240a1841b240a10fc179845d0cdd016681c8037067612cc01b833b05460a9403692f7036613ac02c843702960624248951080b34bdc01b82a305e60cec036927f054e113402c818906d220cc21e826718c61fd41c8852b127e416c8238fd50fca0ba43f74059a5ee0bcc036927f23a220cc2df862f079202d47279248806f00dc02c8135867a4fca099cbf317e21c345ef410b83ca083a07dc243132d016609a8037067a065c0cd819f00b201b40e5927f038e0fdc2fe813300a2042c4cb82f30a0e08d410b87db28a618e401581dd08ea242c99485d9022a10b43a486a901f6183a09ac037067a016403681c924fe071c1fb85fd080604cc028915d00ee237c10b4133867a065c0cd819f039601b432385bf0ae604cc3da89d905161c1c3818159185104ce87990af03450496a1d85b8807f049401f8b5a824b1c1c3868b5e823b2bf437f8afa818f1b5465b84ef18b901660638037039601b4419819b032e0cf402c8437079203ec2dc84fb0f6a24ec1f386ff05ee2f7a07dc0fb07ce07042a7811d021645740ea81be823b07042de835502d63ab474386c71dc503ee4ec80fb0e0e1c0c61440fb863a153a063c19f006d016620d84770d56) (ReplayFast.packedGroup 6 0x177c0b68511034a0fc20b6c23f0262049424985df0caa00340a284f509ee0134336897082870f240a14167886e4afa0abc2dd047650c20a1c1a9114d04de11d82dc826736fc6e68d070c92377a062c0c51ba904c632e8685001d04a627a84f712e1049625080af815e19742a185450caa1b2c367890f048205248b3840d268e1a1408a411d827a04ec6e440fba9de385a071c73d160d034e6ea81311aed031668c817d1c9102be00083590cd21b4a055c433262636740b68d5a8137088c10e8de0813348bc22a8d0702e23672014c5170a120e72011c1af001706a4005802300060f2400f402380160f24005802301c60a8c94d91d101364a3a011c1b10352002c011850f00060e4c2df83c7001e06a40118003106e1a448cb81ef22b6119415982d105964a5c3f881b50ae615ac0c5816711ee23ac2c290e280470fdc33a401f91ca37646cf81751b9d004e09280130e1a1c0c506401394261c1c503400b80160264001800f0352062400982a5054618d49c7843d23ee008c08981208027000c00786911e32026400581a903120cfc10282a50546189c15c82dd0622199c159843702e607e40d883f70d7220bc2dc81bf0a5600a49538211087a0bfc12a86430f72007c10687d9070a0e548c580ab1dae26f42c8400b800606a40c48099086e05cc21e800f0226082c3488f19069a0c0416b88270016265c0288125002614ac2c5401393e606fc29582588017000c0078099069a0b5c41382cb0352062421b8173087a1a4478c8431099e082c009862b0746002c1fb877d0abe1452005c6e323f219bc2b680af13e616e44b3942700160ac409940af837e12e4295890508a6096483340a78b7226fc2c089c48133000c0d48142810f04443a3405b8bae173ca848638808b01d403986e6804f009c6e4812f1aed009e09681391b09000e0eb800f000619ac2e785d7067618e4a148553004e044410c807316a2189c197833100020d642ef85e10a92144c035836127e202340d481b1014e16fc1e48e251c1a23346a6402787ee264c28a4003867a000a005c5b912ce509c57e893b0d6202c2001c233000606a400581af004e003c19882d5067606c41e486e3001e044c21b84cf0bb2174490581e50806102431c86bb04a60474019852b0089009e00782d50662482c0d786e30ba20cc42df8e3b1bb236dc09c81651a3e0fbc6a7833b01a6258c07281370215002e0d4800f00060b6416782d500160cc4119833b004e06bc0d8805b2416003c34884310cde10dc15c821f0c421ab4226846f087a0f243e5862101a2190c3158215010e107406281bf0a56245a043c1f901320bfc11387b30f7219948c580af1fde055c816402783ae0cec0d4800f00060b6416782d500160cc411983190d2217f41358087249203943159143004e007c085811301f5016e02d850f0ae9021e2208087025216e4a13896712762f7c57e86b3222e0ac4124891e82d718b43194129837e474c29582b72061048615289968007000c1e481d70466000c9d983f7001e1a441df83c726be112425b411f915a083a076c365088d000e007817f001e0cc40d881a906720cec26581e50bfa000c2ec863904e6155c1448cff1a6205ac69440038016099c0d781b103520ce419d8959001e0fdc28a844d0bfa132c090821f0bb6188400182b30216155c0768631023d000e22681210d220b848ad9141102a155c001812884e745742aa9194843f17f41de85e883af003c0bfc3312415002e2f285dd001608cc1f9400b8676002a0bbcf311e76059474240298c6e08b410f8225211d002e00584cf0bca003c19882330d220ae40d781b103520ce40688029059e0b6421884370cde05dc226850f08de1aac21e87cb24ee190c08e859f03ca00cc022852b038a217c35c8226823b16e449d9427023a27ec37f85f70ce60eb48514177801a482c06881db087a20bc2cf864303ca12e401980450a561204241885f22d20712022c0db138e05fc193816505123cd2019c1330e061c1c5f740298362034419c81a9035e002c2ee85e5001e0cc41198691241604ac09084cb0c4e076c11481e5105e155c07682890052144c1e28033102a456c2328463059a15ec02281bf0f4a161478f81771d11011611485b912ce23bc9508ccb189a0dac3d24029801e0cc490593c50746076c31385e70bba17942ea8691008a2304456842b086a075c33082b3059a09542b080290b664d042bd41d78bca1a44170874903ae27d4a5f400b867606a4244800f04ce0b5422082cf0bca0cc434881af0362034490581db04d607e404384150ae615ac0b28ee700163a32135d15b0e95099e0d4818484bb059477342519f66155412a41db8baa076c08541f9827207e20f6c46703d9090e3dc879d053108f63868c2a846b107c2224233865e003a108c3bd251d082e21493ba818b031481142058b7651520fcc12f027a3f5a0f6c3a11019026635c809883bb1c0c62d41d9a616341c6e681831ab50196314806483ab161472241d182de1ae486c416f8d6e1ad486a4103856e41fa022c0d1114e132c09085e90452040c0b786b90b7214ac16f8211008a07441448557046a521a0e8d14909022cda0e0c387071a39920bfc5a501b505ee1f583e3137641720b9c3690fee05f40b38ebc818f0d0c0bd40c5a0ba059477b40998d6e40cc78981652105)) (q (ReplayFast.packedGroup 6 0x138c071803700b6051c1e4801b09c600642f085430b9e151432a85ad028a10dc1fb8997270e144411d800d1c5237d4690827f04b606fa02dc05b09c6038a02dc54300b60064056405b806e050400c85450a8616b41e481430036138c000865500b603ec21b811d028a0fdc03593870a2216147354065803238a47088d510512079201bc0370b9e195405586f2806f019401b84e301620a9420180e701f900de2e7865501561bcc27180e3015619ac2f085cf07920a042a48543297e0b8c00c85450b5a138c02d803681570cf4032c5cf0caa041437983c9020a138c03281d9003219ac07e80ab01a5041619d806481bf0064988406589c6175c2e7865500ca1bcc06f80190a8615142d680b3aa12318a032c5cf0bae02cc31c84e3047e0064071920f2406003c553806481c7173c2eb80df8c7202c2062c00f00cb150c032870715362874523941d14cd019600c8543155628944628a4e809700042a182830266055c2958e771a3219246f8401b80360d0c032801b018a138c02580df086e00642a292e30b722acc4a18a3f2a32081c52e40658036019433585430a92003c06f82dd243a06a404c40df867e006a062c0650b9e195437984e30036019406280190cd6037c069d15504da4c7406940df803603f4055c0eb0155031633585430a92003c0ec921d05c502ae1d0848480cb0cec00d404b80ce006e00d80ab09c6173c32a80c50de600642eb85cf000618e4553804b067a377a025c0190b9e175c31c8aa71c5a1cd421b81951cee04c4737813b0a56012c03240c58156006c27193fd086e0f2419e823f028600642a285430b5a016c08e819502622b64213920f0a9252fc07d8003000200e4486918d29fd006e0cf801a813717842e7827d00020d642a1809a810f303c51083231569006e04380ab09c610dc2eb85e10a86173c06f8639018a0d34987827d079204cc434801b02cd037e00c8543015b15142d6805b0699021e27180ab0032000c0628141035202b41e483370362021a056c5e10b9e07d2055d0390156064c1e480ac806f4c7401b80d38a9e291a058c019241502ae06980b109c603140d480aa81a702c407e80190a8615141d28625069902c605884e30032000c062c0190bae173c3d7863923b102c600c80fd074a1b9c11d866b0aa6138c0f692d50cd206a408283370bc2173c2a480b704fd01e637f823e80cb000401c800511a5006e00c85450a8616b4062817d00ca349200cc0d3003214e400d4059864602c200dc01b00b221f481c80df1129006e00c81090a72053c07180e90cba177c32a80790036067c0cd942d106619b2084d4e901c7006407480e30742137a071c019029a03a426d88d081bf1c0c11f40d38cba19543678341003102b632e8663033a066446540219c4a38341448d4c8033006405685430a92034c335802105ba48742f08b0700c7503ca61402180c601c40108115015a31ec0698063003201642c4406380c6129c056865d0caa034c3668063074a038a069c33f015b00641a6830500c605440008359015a217407280190b9e19742f08663257209f445d8055015b00641a680190bc2173c1e4828100c614cc02c85d70cd6150c32a86c9027e1bcc31c886902ce10dc17180ad06510066031800106b2197433180d30032058c0a5885d01d6019c13880df117502be2a1854904ea049200cc063074202bc069865d0bae173c32a80190c721b343958055267200844ed401981a6173ca418063074202bc02c800106b2058c0a5885d012205b42d5950f003204220b6c0ad13a1058e0698054824b0b640ff405da5d2000401c88d3070e36347198daf00ba381a069c063086e197432a833902da197432a83390d9a02ce1bf8339207219ac17085e10b9e0f2405940b591e627bc2468944815f128403140ad847e23e490d4063a9d203f40a48063060a257204dcdbf2a3654141644063815e03f40a4890f253e5464024930f0cba19543658067108a026c02c8063067202b42a1854522ce189c0a185cf0de60a0c00080390ec60c1400d83fb25ee038403580d3026246340b19148815f018c05a80fd261e02bc02c865d0b9e195436586f300ce05ca056c001007239246d481251a2237a470c8e01071a096c02480ac82e70a0c50e89f329e902d605780fd084202d40064133850600042a1813282cf00042a18d111bd2153472b41578a5639220a1c0051b8a0364683413f80020d642e78549047247da098c1c1000104966e6813b1c9103ee07d94ef0446379a069c4d901a5047608e813f1ba90166092813100b2053c007866b02860c1416e911d01d219742ef86690bc2150c2e785490caa055c36685f50b561d7c03394bf19aa013c28c8281086e067c91f817503cd055e0a181310cba19ac2a185450caa055c3664143867a0166098814302e6059c32e865500b2019c1b740598262050c02c817311b2059a0b9c1310286016421b80c90cd6003c0b98583113905ce02c88d8819316c41d540598262050c00083590bbe173c21b83d3028601640a18131024a124c21b85450a8e524c32e866312a605cc06481758bae177c28883f1001e044400b4173828604c40928493086e254c18c85cf290605cc11f83f7001a1c24381845912d213e20b9c1250a2905b603386cc828701541e4814302f2229c2a285470262049424994930bae) (ReplayFast.packedGroup 6 0x30b205fc325064222fa056c305015902f634886a9060a1a14366849d0f91017602e89e08167125c24d873c816310441a640af86ae113c14240ad8546539a055ca8f14c22a041a48ab6814f161c83a4037842620cc12080368003000431840a3800205aa005c0010015008e0008022813700041f940998002210a048c00104f1023e00080be80f300049ea406d80024e42035c00107c9019e000928e80cb000433740638246044c181815280c30d8c0fd405d9356286c18f8a1680b705bc0e890f080ab528c679404b82b202f2024c0010292463c05140458a2e0e7201cc6590e6d00de0368832804f459408540218c1607c200dc7e7058100661fb81a6802f52240ed401189e60c4a003c8e1106d0016269801080030064000805b009619a432e88c11936067c0024001800e00042e785d700960e84002814f0e7a18e2003c01b0896016c058400180b600640258005029e02441d286bb0a861514a8685ad000e006c00083590bbe19a4225923f0b7e21741fb88ff01ba067c03240078036001c73e804b00b600142eb85cf0896005c31c83a1054a039a00bc0190a86151403040078036016c0258005029e0064048950d074a1aec2258005003600640f2819b0041001600d801900020d642a185450a92016c002807300a2014c02280071bae54946ef89c513ae4bbc0fd920f13de135c4414007800a00642a18545004e001c440888f0b02220a003c00500a20064022800106b2006c02d866303c223042268017004e15142a180a710ba023c027800700c6014c0c081b700060752013c005009e001c00c804500a6014400d800106b2366c737812d10ba023c2c24017803201140298941009e001c02880430036000401c8d931c1a399c73e812d04420d3c2b287df0e2d001600d800106b22174072804b0742016c00c85450a8e001401b8ddf071e01e40a5874b2562022c226801701922a9c1fb93851ba60d3c1ad87cd0faa0dcca92822f0462026a00bc04b003600041ac83a110ba039403c814b0116086400c805b000a4ac46ce89530e9600dc6ef838f009200e42a185450a8e02bc14b92ef06be1f44400858d002e2a9c549887f07ee12c49c28ddb1ba65494233834f0e72001c0139190802f00041ac8005006e377c03c801b10ba02bc97780190096016c3a582972562254c02a80490a8615142a384d319460fdc9c28017187d015600280371bbe00041ac801b10ba012c02d80190a8a151c29880df00aa0fdc3a592b1270a11340648dd3002e1f5a01bc00500020124025805b0032150c2a285472a1a16b403592d1047603ec1fb88ad270a374c01b851b1bb6119c00380270b0900de002800106b2006c42e805b0032012c0358055256222b422685450a8e150c2d683f7270a374c3eb844b0b7200dc3f580179ba6016c00d80190cba19a400188e908fa0f6c9808208800b006c00083590032005c02d885d00f24ac4024804b0e960e840a580e501160864294844d000a00041ac801b10ba006432e86690a8a151c29880df07ee019c2d8816900ba4e146d7847d0fae161410480f707b604e404a93391a7d017600d806725fd005e00b85290091005e00d800106b2217402d804b009201e495880190e96005c00d8953089a00143ad8dbd152231442588d9b08ce39fa00bc01900b616e400d800106b22174958804b074203940a5808b0092150c2a285470b5a1aec96883f708964e1402e8111002e1fac00d895300b6019c0b4887311d236bc1ed8d2e80bb086400292f7004e003c02e407980360152024c04b00b6006c00c800100720d646eb800500aa052c0248e7d071e21741d0874b01ca4ac4226808b1b6a086403c8d93008e04b489a879080f3113400d800108ce1db41048e791cce02543eb83db1a99012600d8dd7000a006400080390a861514a8685ad01220e940358e250c4e189435d8219047638e47068139009201e46c7914929e600841fb80dc80f3006c00083871cce03bc3b68d4d0d8e364a035c01929ed019e00d8019000616c202dc01b0032151402d804b0a5e112c11f8067080a01aa033c5d700a6177c02683f10cd2197464d8019008a013c6cd8d551cde0b9c73f405b8036112c02d85d700960e842e78067057a18e2033c3f50a5e08fc00c8545091e019c035d36b0705019e11f85df0cd2006c26280190e4e39fa02dc0190a8a150c20285ac8097006c08c4037803202ca00dc0190cba19a400d8075009600dc29a9251033e326a01bc0370036173c02d9203001d00de01b80190026006a025c4e9003600dc0258063803201140298051009e197433485430a8a326c46082d3132a26244c6898f0b021484a92404b806e018c1e4804a80c7006c00c8895111e1c3443e404b806e006c038806f00e601d400c80030096026202dc2c500320114029804f0a86151443c888f1102220c2c080ca809712fc31d403789ca006400d8053009e1974334852d193614cc169899500f2266a00dc05b068602b403380ab00b600dc00d84e3003217842e786550de60f2403592e30b72012c03180b080d703ac987943500960e5403540ad8676016a033c06700b501ae32e866908e6003202dc05b015601ac01b801b09c6006432e85d70b9e18e411f920325ee0c2c12282d30ffe16e43828c70815710dc01b406b80b608fc2be920f09c6173c90180c480b7))) (q (q (ReplayFast.packedGroup 6 0xc94589401f803e0c941908b0a803f2b7c1968c248033003c00c83ef065e066c0d881ab003e512c41b804707de182c04a80dd078e473c1d981110061011e0cd83ef065e20dc00f860b012a0e7428b804101ba01ac3a581eb239e09a4182816b016d006600c819b200602a4007818905aa409409c82d92012089475f80d70572011c17c87b70ed6070c0d885232069011e0cd8189001e0cbc1988019200602a416a902502720b648048ebf03560cec0d88fcd091240d4174825b0a4640544778629008e14ec81b814b01c20462023cafd0e022bea00cc19b03120ce4046819b0312011c00180cd00325252023c0cd0336110400c808d0152062402381ab08ea0e541f4844d020604f44be800f03560b640b68475101205bc079811b0ac61d543c1821b013e05ca066c019011a06ac0d880cd08ea1aac16383e91cda0d4c99440cd8336006404681b1008f26440064019811a066c22081ab02da04bc0cd80a9031210e40b8897d011e00640668387069e052c3af8219035605b402388030676252200cc3a108d2006416340cda0f20594786408d8a2e066c2208189015205d400781ab05b205b40b780f3025e03841ce844d02360334046833b0912252428b874f0cca269c3b3933103863b4a0bac1ab0362145c1ce83e908f505ce12e904a82e341cc0b28f0882df41040b28ede82db3ac40b28fd8820f1aa441840a9830a02a419e81fd07a205c475140a99f023afc08380a9030607f419e8184812708bc10c823704763fdc7ee8fe10c52066c0c88f2b1f9a024c46640dd87de182c132806b80d603720b5c2b505b903962b3852b216e3d747f990cf0d8e4372030c02f00c1015e81c89d1006f003402b86a909261a1452c80e5006e2a94006851314ee186c275869f0dae21543d5805702d2045c54e41698b32084a01bc00d12b616e435482010d06106c24383cb042600dc18391ef0b520ffc43141678d4e16646f141638a12072c078408394c21cbc420912f284a034a029c3050942525c19984e3136a0edc936811d0226020c11d805282af2a3c0ab8a8920722a3438184051509055e81c87011519054e62e870d18bd0546593815102a61c1c58f415382ae054c5158b2482af05443828b2082a7054437f8b2682a32c9c0a88b1f20721c0c59241518a2e05441ce80d282a3037c591414d8e222b020a4c517195e32cc2768c8c824b188c40940d99296416406c8ed4818303043dc40e78d4e039ca4b40498d52084c20d868310660124293400b8016049207dc00b01f503be00580ee81c7002c07140bd801602f2059c00b016504860058120828b002c11a4143801613fa0a0c00b04c50086005802080ef002c03b413f80160e6a09dc00b095102de00580b68083002c02041338016265a094c00b0f9d049e00581cc81fb002c2fa40e780161e2a05fc00b0df10266005818e8117002c3e440758016170a039c00b0f1901c6005877880df002c3ba405380164602028c00b0e85013e005854a809b002c39e4031801600c2021c00b0115004e26f800b8026002c04c81410019004e00985090265004e28c800b0276004c00180e7052e272455087071401004e00583932415002e00981cb0015004e02186e5002604ec026851907390136005833d00861b94009800b032204ec021804d064a2592026c0bf001601cc1a1851900a60144026804f015e01d44d088d700e201bc06140bf827601cc0218961064a256403ac00b068614640218051009a0fdc28880c3238d01ce0cf800a80e3014c0268623076a0fc2037c1290019002e005807100de01cc03a863b075e002c27080b5835244b204cc517027600a4099839c80170fdc09d804f009a06cc014800b013212bc0a2409987ee04ec0148099028a04ec021850f062902664ac89b8808704ec02981490d5e40e41f6886512d623cc4f7824b008622fc05f81510572251409f91bb016a284c9cc81430f520a4c14887c3025e0bfc8d087b90b26049c41a4043829240e44b5805307da04ec026804302aa05644d9800f015a067c93f80fd27420262021c2a304ae052481c88f300a60fb44f7896b10ca189c09d805100860134027800f060a02b40c88945027e50ac8088fc71e5e402c30a900c829305340a48a1282a3003c09d414d827651d40074149928a25ac1bc8a06828b146428a414392d612d44f7413f827e23ca0a0c5172072068a09fc9ef040e251209dc13b2072225209dc89b02761c04445413b9136101448d4133891e039a098c6a30b2504b600780d2824b1a443bb8064824730945d5831b161504262768108823b19444f2409f81c20b1c1f485fd013d04661d186ba818308b4093400582b2001410186450c9a1c7406085c90b8250ba085c69f04061c7406085c90b821f1c18b410982b2134c96b40f78d4603da082ca5f15862a3453f8733156903f64cd88f3142625fc4f78733128903ee1d2945f011503de30c82070f1d0176179805c81df128c24f873c81cf013c45840798d5201e2072c2ad04de2dba071c4230b861e52069ca4301a628dc38190391481034e93d80d31466037c9448a4281bf072c28480c881a7290c34e8a2f0dbe180451682b106f228fc06984eb0a0a142c51a8a310826516c42a87e323564f2c29e8a3b238a28e2069c1cb145e28b41bc8a3f0197138c88d40c9893203c2062cc290e0e) (ReplayFast.packedGroup 6 0xedc940811c814740e453f409fa0722b0a04cc14d0a4a1f4a044d0390a6e072c81c8627017614dc01480892072189c05d860d0a6e0e7424380f0811324440e58089012f14240ae40898e161c1481c8711073a2b0a040d4a119f1010e1d180e90085002e289928306ee108c88c815f001501f635480e2808f0c140f1403f873a0096012819124fd00960e5802520724a1c007805702a603f410940258396078c012833d03960d0c0e381c9026a04440da83750c421aeca394025867a065c0e58343007e0204023800f066a00cc2df83410322066c0cf802503e609ec1e48573008201f41d6403f867a072c01f808181020224383870327e61d8401980c5021632d2044c5b927e604f2040c1b915421c1c4af403f8322072c19e8047001e00fc939920a807f072c19e8047001e51d4a8a808128ea0cf41a1803f0112066c0cf80c2811351d40e5807c808f015c02393f30ec1021e2dc8ad306f22b6a012c197004a0502041c4cf19ee16fa040c5b9127619cc0199427027a49fc57e83ad0b7e0bac410407da4160fdc06e84f709de32e43868cb680e7022404085530086026409b406d86060c040214067810e13d459840638d6a4382030c083292d0136007803480833fd485c82e921bd00ee6468c8b0e0631c200ec1bf0a9e0c6c0624007867600ec00e82a3054a0d0c003814b017d00ee1a180cd007600a4011403b8676003c00e83430a76010420d82a5054e01ca00ec061003a01b41a180cd0126013428b803b07ee027c031403b80c2013428b801d00da0d0c066809307ee00ec031c511067601f201dc06d009a0d0c0668093078a025c201812101460a94153841b021a205423b86530076019a026c06d09c60034007841b00c6027c34880ed0099028e00e806d018d018600e806d018e0cec030409f892a12440264061867e1b8c007815f09861a4403682a3054a077c16d85eb0252028c0309412803b0a8c1e683c3054e4744036800f0d220cec19f801d22aa504c33380a280db003c089812080cf0d0c06680930c6a18bc03682a30676019c0ef800e8127138c0114067932202940334009a4fe108c2878008810f2d0c2768b3a810710342058012807b40e454b4035806a00f40418a50807b443401e408394a61c0c2028056806b29345298701006900f602b8a530e0600d681c8a50802b0ebc09f84a7227d002624986a9034211da002c005060a03341a681970322049c348903901fa07240cf819b28a60edc36684bb088602f4266847f07421a4c353926d086e00340a081b503e6002400a90af0126027c86f90d10bda3d7a00ac00d09ae12ac2698c0b002a0c84578400982ae19fc06180b7010e081c85c86eb07ee0412002c305000a248c18280cd000a0edca299287065e0c6481c800d006a002416c8437087200f402580830956029c5f98c2d192632e427681ac814f238c0538c1b0dee221c3de40a7814e19e46538be318fe23d40d640a7849652cc85182b10c0d020e81c8a7115862abc3408082801300d40668305067a001434883b7250e1b3435384430ab20cbc18c82b920721abc170812322ba085434983a107ee0e0405a83df07ee4fc428a851101b2029c4bc832b0342069439f80090b0a20fc8594123806a0334182833d000a1a4436686a70d26110ca299287065e0c6481c83c707ee10241e280b5030a06a426283f8816b29c45618a6114522adc54086df049650942fb9466806b0c140028691076e4a1c36686a708fe0c6481c8034809702d49af40358d26005630e800d07ee264c28886d710a6444c3818105006a3cb41434005a50e0c6481c8005002a101408c40158afa166402581572072048c60780150e66015c1fe8a6282471874a1287c32346468442d8817245613d43c9803787fa00da025ca7114c20d7455b4005860a16642d1857d250e0cbc18c820120720e74002816517d22f8c5dd8bf3179a17cc33c824b09ae1cbc350943d1092012c15589350cbe4e249cf808f0a01001681c9287073a0c6400287030b321a6c30e857d02d6208c0918c85284a13d43e3416b8c3a20448bd911310aa5094a558816800b16640b5861d250e40e4002917b10aa205c38184f5179505ae943839c800b1874943832f0e0605ac00290390b32227c2be8be717962b5c5e984f510761b5c5e0885322264fb40aa8b9082d740e45dc404b8b4615f481c816517762fcc5f48be3179a0e7426b88e30e5e186433c8849108246843f9912f0096428c2b4883b097a05548948bc282cb168c2be81651022208c0918cdd19e6092c158839d0be619e4a584165a2261c64a128c2d18360e7426b872e802b005453841238afa166463940cd854e0a9409c833f024502de05b80cc821f1b7c08741538a2e24b200fc01f13bd00162788004821713c40854063892a018a0a6c4ef075104f6383896682770cbc09d4139894a129c02141238c6e0eda08cca6114b21c0c52f4111801e040e3b0805681bb054c38381dc818b0314381823c81af0f3c5d6404780ae011c4c2403380662f744ce8bde819b295452f8323143102de05b8325293d02de568832d177100c600f89f30e1200c2054c8330375027e37e832113d5011e0238056812b34ec19487030e12048a046c08d19961c04664408d8e121c3c679405580aa33ba035c70f0e1240e4616404783720532018d51315c6)) (q (ReplayFast.packedGroup 6 0x3c01540b782d62fb4381809e80a7014c35b82c2815705ac5ec40a5861e0482051c0c5182d028600480838396020c1d09250813f05ac07640838392003c00d8341029e0cf407d84ba80f715641704069963a1c0c091401d803a05d2010c02103290166050831680a72bf4661941b182d00f628b927d073900de1ce8008806b4d340348cc68043035c3878709016d00260048156803f001c01b40098012007c05d4009880a002200fc0130013015c0048115013d004e0e584050012027c271801f157a17bc01e8a8109420084073840708022abc55b80130cf2527499080a4801300240a9805707ea00d201ec50b019500d6004815300ae02ec34e801f00821b7c0298035055e00f438092010cf6296c442888914f6049491585c7049e09341d88855021e01ec20b8413022d00f634e844d025e028c915885710aa468402c813105ca020c0f4841328ca00f202cd49d0042020a029c0d3003e002405d815300ae11340e5813b020a1c0452d8a7b0e662ac2004c40500ae06643818008803f007c04f8053158219cc0cc80570176010453082b1145209240ce91990f82072c158809f0bee092436f919900b21f0c26783fd150202ac282829f0a76174c1d383a1081a128c9eb8077156d02ae5408a9908261b740878ab70a7a51c455740538082007c53082b1145209240ce844d00a646643e191a10942072c07880d30a16039c05540538082007c04f80c300ad007e00f80570e06054c0048198803f01041fa8119023e014c3808a7b1446007c124812514b5014e08f8041027a028c1248137024a0c6402e83050942138ca4a805306ce0472092c64b2335047e09380cd08161034009834d28c600140694119880a02ea08bc7150eba056a030c0610232002604f81370d3e033402b804101a6001401a800902ae13d41eb921700ba215c2ff91a11c2604c408281251045002604f81370d3e0ac4004803d09e2485c42a81690f56045c098411980c2015c08ac041018700440694041826a010402b84050eca29aa05cc6a702861b32020ca710e0604d2016c5950c4217e43469413291e45743fa8576803707240e5801a8057054c02b401b867a0d0400d819f033606442178437098e1ca400d80d3001a065c1a18147033204640a980fd000a514c08a8167005a00ac10b9493018601044a686eb0209006e23f8147085e0cf41a181cb001a003c0cb84370682067c0cd8191098e006c05c83a1023e12b205cc15102ca02e42b981490e1201ac0ac80c08293052402080ec82cb1c0c3878011184d05460b780e30e062d6208fc00f001a00140b6815101fa00141b886a707ee14440b2832521e5006e8ae833d24da0b74159801b023d02e60c187090171068e06382b101d9020681c8080811b40e4046403ba07200ea081d0390205015681c8054803b40e400e4095a072025206bd03901ad00c681c8030833b40e440540c5a07203120ccd0390ec1046681c8118832b40e43c04153a072054a06ed03901b9041681c810480bf40e402f405da07201720c9d0392941063e81c8946817740e405d418ba0720792019d0390065061681c85be817340e405c4101a07204020c1d0390955060681c84b882ff40e40df417da0724ec20bcd0391275007e81c801e82eb40e41944173a072509a0b8d039122905be81c890882db40e4473416ba072233a0b2d0390fd9057681c9404829b40e48db414ba07233020a0d03919cd04fe81c8cce827b40e45134137a072297a09ad03914dd04c681c8ab4825f40e455d4129a0723322091d0391635048681c8c14823740e463a4111a0722d32086d039192503d681c8cf281e740e464540eda0722faa074d03919bd039681c8c5681c740e45ab40dba07233e206ad0391625031e81c8c24818340e465c40bfa07232c205ed03919d502de81c8bb2816b40e457d40a7a0722c2a041d039155901d681c808280a3128c24f805080d3130403a400b8d52002a017c0e50a46147c06d401584860bfa008c70d0e06145c372802f0066282400a8cf112ae2b0435182070e1a092c192800f284a12d424687a905721f0c114812f002245bc8d08068802b1b9428b802f00660ac400a870d0e06092ca388ce50be619e4053402f802a033401786210b3251ca017c015000a1c0c01780b50cf6003c24586d91bf61f0c3e0916f23421e8c1cf80b7017a298205bc703002a00140078ab6816b1c34381824b16d624745d394250c32081c3518011096a12343e187a9045645bc8d0812f00d30a3409882ff01aa0302017c0050dca37f200bc2011c420fb42cc8017004e15c41db83e1005e124c9aa40158e1e1c0c0348015196501a6381870f00d2145c37289c117da0ac48f4824b016e33b41ec8ce1099219e405a40b78e061c3c5f685170dca01a405b82b923d200442be83710d5200ec0848152816f1c0c38786e517da092c3fe91a3062e054a00ac0b717da0ac48f48abd064a37ec8d1884d0e5e005467040b78dca135c0a940698dca02da008c2b10e1a092c30c86c50f5a50ac07b8207104604bc11482ff01e6204440c87b322261c7c39d86650eb25094146811b064a0354912801100d102f63d582af0c32092c10386a3096a12348f5882302621ea414682f104520bd407a80d508ae0e2c9fd401589c2005205bc00f02a502d6a598152814f52cc56040a5a92a) (q (ReplayFast.packedGroup 6 0x5422840038076006c001800f002601c40194003801e00440099287060a000c041802c80072564009801100ae003c0209287001a001400c800300ce007200cc3c9001e004c0088003060a014c00c809b00a201ea00cc3bf078e004c029809100a206f41b8401180220cf400c40118042004400cc0230032003c0018025010626d401940238032003c01580328033000c02280250965000e00184e3001e006418280328033004c00184370032008c0078003086e044c0198013076e038402d40238046003c0c392870065008e00786910006004c218819f00ee1abc00383050056001416c82cf250e014c05481b100ca00343538113086e05ec1db872300b60f24067802300d210742ae852b1fbe0ba48534023801e0ae400985af002a0a643cb873b02ee16749938eb8803300b401940038006006400dc025010600e200cc1cb0007000c01480f10006145c247839c8007004c00d81bb000606cc4ac80570a29000e00183ef003606ec00c801300e2003a00cc013004606cc9a680188037006c0194019830a006200dc01300a60122001c03b001e006c0c482d50026015c01f803d269a447c01b8002807f003c3488107006500f628a82768077004c020401b80260104012801b0073004c0198341005b017c1db4021812e0112009c089001e00840268012804300b41a0803b028e003c012801b007200841db402d805a0c14005403b801e4a1c007803b014226d201dc02b001d00d602b85108067002c0198035060602241808062806b00440164033867a00940508033001602240cf803b004a060406281c9038e065c0278057007e01bc06e83810d5a02bc19281910202015401a803d0e660302008c04d00060c640c58047048e004401985b902f200340b986730bee01d41a540118316091c019801100fa0314044805900f101f6885818e80f3015c06e406b84be4142030c5411d9607140c6401584520052026c32f0015011e08c817f010d00de2179388803f1afc047400b801e00260878009003e002c04b81028017002c004401f812e241a005c6a90015004e0448013003e145c384804701aa4a1c0b7806b02d6041414a8247009a02840168319284a00243e2871d0212264c060401f81124a1c01b40138e021c3c0448305003e037c1ce8013151d0136313804c801701840054017802e002a023c627008d01de049800a80e7059c0054005800a002a038c0ad00150006000800a8047008c0054027804e002a037c0770015018e099800a80bf03f4005405da8a6002a02dc08b0015015e1fb800a80a7080400540518c56002a027c5fd0015010e204800a80831014005403f8806002a018c0d302da04440188b3c807b185c04c403b807e043a018c4d109aa015a005c00b0396145c04b8036801700c401d800a80630034018800a80270114009403b81861094023883280631c0c0b280fa805b001c1a6402b800e236200ec51511f9002e097801d027e002c05f80ed018e042c06d402180e6010a00ec01d091e058c00e400b825e002c00e800f01da036c0c9869f018e068c550807d02aa27b4071400b803a1b8c06d8021027e13dc072812f001e020455084930015008601e812e803b03cc06d80c70346264c05f868f025d00460c580110189001e19f833b003a0084152800701de01c427181130229001e0108007019a040a010c01d067e0084016808500be00ec05281e30d220a3c0158031091a03ac05c8040809b078c1db91f10afa0132016c01d005a47ec028402d809e138c0448aa100420cec19f802d271e016a028c517006d013e0448517091e0e743d0402180a6014402780891542014c010801d06760cfc271805b08da01bc0fb810c80b7016c37582bb00c6436a027c04f00a7007419f828f03c6017c02983b723e200ec2be804101ee092c0524053853a078c1508138807702dc05540218042027c0278021011203b2010c2a1053a0074348833f051e00b402780a500be092c010805d0076014c05e403b81b61a7c10380f7115215f427a815d0ab201e401d405d804200b402780a500be092c00e828f0e12017404680f70afa33a40be405d805a0a8414e801d00a704e48f84021805a013c19f801f9066003200ec01d003e00b4010804f0185013607b8041811a1ec2010c00f00820174026801d003e00b40078021026d00b60448081154100861478343067e007400f812d091a05346fd87c30f12092c010800f00a61a7c1eb84eb01920022010c021013e029404a802d00bf054408b402d83c65094125848d0f861e2402980a7005a0984073812880a7035407a826107b20502016c0a70e12098405a80bc803f003c00e80cd00bd007614780b101660334151818b01ae007405180330022014c246801f005a332a052c0a501d102ce06180b1801e0cec19f8343016602ec02780b109320022027c29d0542013a05dc00f017502ce00780b30a120022059c00f068603c40598008823305fc57e411782e22d22086c33b067e044c16d404f8686013c07884e3039e00a4004403b8076045c08d87090219045e380870f18ed02661b68098822b46248aa410f804a0022082c10d0a7e00140c040fb82a22d3a074cc1700d6309a052c0a50e121c0c06340e787b2052a05ac3d901d1029e05a8709014d035e37f874c80a700442dc805309cd032e943800c8187) (ReplayFast.packedGroup 4 0x48019009a004400580030042006c00b93b3000200cc3718013000e0ae400186af060a00140d081a501a2003400f805d00950036009886b02560032000c019009a000c9d98011002e057c371801b001600940118013000e0ae42618437001e1abc182800503420694128800106e2156435382e1042a4574068812b002601a400e801503a6157200ec01300d60cac2918060801f004400740178006522c00d800b0022008400c804d00264ecc1d0801d086e013c021806d004e03fc01a800b00220094009800701b20cac09580210572000c0d28033002e085c35780050ace00544bd401d80360044010801d0036000ca45800b0022008c01080ff006600940108013000e000c182800500e60694018821700ce01fa013c0110036008400ec4930065006e00586910006006ca45801d013a058407c8145078a48a200ec0190672000c00d948b002200940118013000e06840278027005d006e0058011004a008c0108019009a004c00186e3003a270c4c884c3003500960d48002803b000c01181a50039008e00880210016032c019401d80220064003800306720684017401b800249ac01940198022002c015800e8023004c00581cb004a020c01983050059003e0108032801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31236 : (runProg 6 (evenMask 217) (s31236,get4 s31236 0) p31236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h64 h78 h79 h95 h96 h102 h104 h106
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31236 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7302,(R u1 Z5 1)⟩,⟨Z916,(R Z4720 u127 127),Z916,Z916⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5555 u93 93),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u117 Z2784 117),Z6410,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4028 u78 78),Z7480,(R u68 Z169 68)⟩,⟨Z1126,(R (R Z4858 u78 78) u127 127),Z1126,Z1126⟩,⟨Z2247,Z5807,Z2247,Z2247⟩,⟨(R u121 Z2974 121),Z6716,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4258 u93 93),Z7843,(R u65 Z430 65)⟩,⟨(R u96 Z1431 96),Z5180,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2428,Z5958,Z2428,Z2428⟩,⟨(R u64 Z3266 64),Z6844,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z668,(R Z4549 u127 127),Z668,Z668⟩,⟨Z1816,Z5388,Z1816,Z1816⟩,⟨Z2668,Z6186,Z2668,Z2668⟩,⟨Z3503,Z7064,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,Z7343,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4763 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5580 u93 93) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2833 117),Z6468,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4127,Z7542,(R u65 Z214 65)⟩,⟨(R u96 Z1222 96),(R Z4886 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2280 106),Z5823,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3013 57),Z6743,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,(R (R Z4313 u91 91) u93 93),Z523,Z523⟩,⟨Z1508,(R (R Z5231 u87 87) u93 93),Z1508,Z1508⟩,⟨Z2461,Z6018,Z2461,Z2461⟩,⟨Z3341,Z6897,Z3341,Z3341⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4620 u127 127),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5408,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2701,Z6238,Z2701,Z2701⟩,⟨Z3563,Z7104,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,Z7407,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4782 u78 78) u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2183 106),Z5728,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2918 57),Z6526,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4185 u127 127),Z7648,(R Z302 u15 15)⟩,⟨Z1305,(R (R Z4902 u78 78) u127 127),Z1305,Z1305⟩,⟨Z2326,Z5841,Z2326,Z2326⟩,⟨Z3087,Z6776,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z577 68),(R Z4361 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5290 u87 87),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6062,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,Z6943,Z3386,Z3386⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4653,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u102 Z1957 102),(R Z5462 u91 91),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2728 53),Z6298,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3593,Z7167,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3914 u91 91),Z7441,(R u4 Z153 4)⟩,⟨Z1098,(R (R (R Z4812 u78 78) u91 91) u127 127),Z1098,Z1098⟩,⟨Z2219,Z5789,Z2219,Z2219⟩,⟨(R u121 Z2938 121),Z6618,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4232 u87 87),Z7728,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1338,(R Z5113 u93 93),Z1338,Z1338⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z5859 u127 127),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6803,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4408 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5313 u91 91) u93 93),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2611,Z6122,Z2611,Z2611⟩,⟨Z3454,Z7032,Z3454,Z3454⟩⟩,⟨⟨Z859,(R Z4689 u127 127),Z859,Z859⟩,⟨(R u104 Z2004 104),(R Z5494 u91 91),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2748 117),Z6350,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3684,Z7234,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3778,Z7316,(R u1 Z11 1)⟩,⟨Z938,(R Z4725 u127 127),Z938,Z938⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5562 u93 93),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u117 Z2788 117),Z6424,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4035 u78 78),Z7490,(R u68 Z173 68)⟩,⟨Z1135,(R Z4872 u78 78),Z1135,Z1135⟩,⟨(R Z2265 u42 42),Z5811,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6723,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z461,Z4286,Z461,Z461⟩,⟨(R u96 Z1438 96),Z5187,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u79 Z2434 79),Z5974,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u64 Z3272 64),Z6859,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z672,Z4596,Z672,Z672⟩,⟨(R u4 Z1827 4),(R Z5396 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,Z6196,Z2675,Z2675⟩,⟨Z3531,Z7070,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,Z7358,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R (R Z4767 u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2126 121),(R Z5584 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z2877 64),Z6482,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z228,(R Z4134 u93 93),Z7576,Z228⟩,⟨(R Z1231 u87 87),(R Z4890 u78 78),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2285,Z5828,Z2285,Z2285⟩,⟨(R u121 Z3028 121),Z6748,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z546,(R Z4336 u91 91),Z546,Z546⟩,⟨Z1518,(R Z5260 u87 87),Z1518,Z1518⟩,⟨(R u64 Z2470 64),Z6032,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3355,Z6910,Z3355,Z3355⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z4628,(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R u53 Z1885 53),Z5412,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2709,Z6254,Z2709,Z2709⟩,⟨Z3574,Z7115,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,Z7418,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4793 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2187 106),Z5735,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2926 57),Z6550,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4193 u87 87) u91 91),Z7665,(R u79 Z316 79)⟩,⟨Z1313,(R Z5074 u93 93),Z1313,Z1313⟩,⟨Z2345,Z5845,Z2345,Z2345⟩,⟨Z3098,Z6781,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4366 u91 91) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1646 96),(R Z5294 u87 87),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6076,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,Z6975,Z3417,Z3417⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4660,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5478 u91 91),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u53 Z2735 53),Z6306,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3613,Z7178,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3978 u78 78),Z7448,(R u4 Z157 4)⟩,⟨Z1108,(R (R Z4820 u78 78) u93 93),Z1108,Z1108⟩,⟨Z2223,Z5794,Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z6640,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4238 u87 87),Z7750,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1349,Z5158,Z1349,Z1349⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5863,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u64 Z3170 64),Z6815,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z656,(R Z4414 u93 93),Z656,Z656⟩,⟨Z1765,(R Z5325 u91 91),Z1765,Z1765⟩,⟨Z2635,Z6142,Z2635,Z2635⟩,⟨Z3470,Z7043,Z3470,Z3470⟩⟩,⟨⟨Z887,Z4697,Z887,Z887⟩,⟨(R u104 Z2010 104),(R (R Z5502 u91 91) u127 127),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2752 117),Z6362,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3726,Z7252,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z7325,(R u1 Z15 1)⟩,⟨(R Z966 u87 87),(R Z4730 u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2083,(R Z5568 u93 93),Z2083,Z2083⟩,⟨(R u53 Z2809 53),Z6438,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4041 u78 78),Z7501,(R u1 Z180 1)⟩,⟨Z1183,(R Z4876 u78 78),Z1183,Z1183⟩,⟨(R u106 Z2270 106),(R Z5815 u127 127),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6732,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4294,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1470 u31 31),(R Z5191 u127 127),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u79 Z2442 79),Z5990,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u64 Z3281 64),Z6874,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),Z4605,(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u4 Z1838 4),Z5400,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2691,Z6214,Z2691,Z2691⟩,⟨Z3540,Z7078,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7388,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R (R Z4773 u78 78) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2169 106),Z5718,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u104 Z2897 104),Z6502,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z251 u38 38),Z4162,Z7594,(R Z251 u38 38)⟩,⟨(R u57 Z1248 57),(R Z4894 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,Z5833,Z2299,Z2299⟩,⟨(R u64 Z3064 64),Z6760,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4345 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1539 96),(R Z5277 u87 87),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u104 Z2489 104),Z6040,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3373,Z6921,Z3373,Z3373⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),Z4642,(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5416 u127 127),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2715,Z6274,Z2715,Z2715⟩,⟨Z3579,Z7125,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,Z7423,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4797 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2196,(R Z5742 u127 127),Z2196,Z2196⟩,⟨(R u121 Z2930 121),Z6557,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4198 u87 87) u93 93),Z7682,(R u4 Z335 4)⟩,⟨Z1322,(R (R Z5088 u91 91) u93 93),Z1322,Z1322⟩,⟨Z2351,(R Z5849 u127 127),Z2351,Z2351⟩,⟨Z3102,Z6788,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z592 68),(R Z4393 u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R (R Z5302 u87 87) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6090,Z2582,Z2582⟩,⟨Z3425,Z6998,Z3425,Z3425⟩⟩,⟨⟨Z811,(R Z4670 u127 127),Z811,Z811⟩,⟨(R u102 Z1970 102),(R Z5484 u91 91),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2739 117),Z6318,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3639,Z7190,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3990 u78 78) u91 91),Z7461,(R u68 Z161 68)⟩,⟨Z1116,(R (R (R Z4825 u78 78) u93 93) u127 127),Z1116,Z1116⟩,⟨Z2232,Z5798,Z2232,Z2232⟩,⟨Z2946,Z6674,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),(R Z4246 u87 87),Z7761,(R u1 Z392 1)⟩,⟨(R Z1367 u31 31),Z5170,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2404,(R Z5867 u127 127),Z2404,Z2404⟩,⟨(R Z3205 u128 128),Z6825,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z660,Z4520,Z660,Z660⟩,⟨Z1788,(R Z5334 u93 93),Z1788,Z1788⟩,⟨Z2658,Z6158,Z2658,Z2658⟩,⟨Z3475,Z7053,Z3475,Z3475⟩⟩,⟨⟨Z897,(R Z4705 u127 127),Z897,Z897⟩,⟨Z2029,(R (R Z5507 u91 91) u127 127),Z2029,Z2029⟩,⟨(R u53 Z2757 53),Z6382,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3732,Z7283,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,Z7333,(R u65 Z21 65)⟩,⟨Z970,(R (R Z4753 u78 78) u91 91),Z970,Z970⟩,⟨(R u57 Z2100 57),(R Z5575 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2819 53),Z6454,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4046 u78 78) u127 127),Z7512,(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),(R (R Z4882 u78 78) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2274,Z5819,Z2274,Z2274⟩,⟨(R u57 Z3003 57),Z6737,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4306,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1500,(R (R Z5218 u87 87) u91 91),Z1500,Z1500⟩,⟨Z2455,Z6010,Z2455,Z2455⟩,⟨Z3331,Z6886,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z738 79),Z4614,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u68 Z1854 68),Z5404,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2697,Z6224,Z2697,Z2697⟩,⟨Z3546,Z7085,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,Z7398,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4778 u78 78) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2177 106),Z5723,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2907 u128 128),Z6518,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u102 Z270 102),Z4178,Z7627,(R u102 Z270 102)⟩,⟨Z1288,(R Z4898 u78 78),Z1288,Z1288⟩,⟨Z2319,(R Z5837 u127 127),Z2319,Z2319⟩,⟨(R u64 Z3071 64),Z6768,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4352 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5283 u87 87),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u104 Z2498 104),Z6050,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩,⟨⟨Z773,(R Z4648 u127 127),Z773,Z773⟩,⟨(R u117 Z1914 117),(R (R Z5429 u91 91) u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),Z6282,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3585,Z7135,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3885,Z7431,(R u4 Z149 4)⟩,⟨Z1087,(R (R Z4806 u78 78) u91 91),Z1087,Z1087⟩,⟨Z2207,(R Z5749 u127 127),Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z6602,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4221 u87 87),Z7695,(R u4 Z346 4)⟩,⟨Z1331,(R (R Z5101 u91 91) u127 127),Z1331,Z1331⟩,⟨(R (R Z2370 u38 38) u42 42),Z5854,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6793,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z609,(R Z4398 u93 93),Z609,Z609⟩,⟨Z1712,(R (R Z5309 u87 87) u127 127),Z1712,Z1712⟩,⟨Z2602,Z6106,Z2602,Z2602⟩,⟨Z3441,Z7020,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),Z4681,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1990,(R Z5490 u91 91),Z1990,Z1990⟩,⟨(R u117 Z2743 117),Z6336,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3647,Z7198,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4016 u78 78),Z7470,(R u68 Z165 68)⟩,⟨Z1121,(R Z4854 u78 78),Z1121,Z1121⟩,⟨Z2239,Z5802,Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z6690,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4252 u87 87) u127 127),Z7812,(R u65 Z418 65)⟩,⟨(R Z1415 u32 32),Z5175,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2412,(R Z5871 u127 127),Z2412,Z2412⟩,⟨Z3209,Z6835,Z3209,Z3209⟩⟩,⟨⟨Z664,Z4541,Z664,Z664⟩,⟨Z1808,Z5371,Z1808,Z1808⟩,⟨Z2663,Z6176,Z2663,Z2663⟩,⟨Z3495,Z7058,Z3495,Z3495⟩⟩,⟨⟨Z911,Z4714,Z911,Z911⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5540 u93 93),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u117 Z2780 117),Z6402,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3738,Z7294,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7303,(R u1 Z7 1)⟩,⟨Z917,Z4721,Z917,Z917⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5557 u93 93),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6412,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4032 u78 78),Z7481,(R u68 Z170 68)⟩,⟨Z1127,(R Z4868 u78 78),Z1127,Z1127⟩,⟨Z2248,Z5808,Z2248,Z2248⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6719,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u93 93),Z7844,(R u65 Z431 65)⟩,⟨(R u96 Z1432 96),Z5181,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2429,Z5962,Z2429,Z2429⟩,⟨(R u64 Z3267 64),Z6845,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z669,(R Z4550 u127 127),Z669,Z669⟩,⟨Z1817,(R Z5389 u127 127),Z1817,Z1817⟩,⟨Z2669,Z6188,Z2669,Z2669⟩,⟨Z3505,Z7065,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,Z7348,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z4764 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2121 121),(R Z5581 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2835 117),Z6474,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4128,Z7561,(R u65 Z218 65)⟩,⟨(R u96 Z1223 96),(R Z4887 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2281 106),Z5824,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3014 57),Z6744,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4314 u91 91) u93 93),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1509,(R (R Z5232 u87 87) u93 93),Z1509,Z1509⟩,⟨(R u64 Z2464 64),Z6020,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3351,Z6898,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),Z4624,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5409,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2703,Z6242,Z2703,Z2703⟩,⟨Z3566,Z7107,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z7411,Z88⟩,⟨Z1018,(R (R (R Z4783 u78 78) u87 87) u127 127),Z1018,Z1018⟩,⟨(R u106 Z2184 106),Z5729,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2920 57),Z6538,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4186 u127 127),Z7649,(R Z303 u15 15)⟩,⟨Z1310,(R (R Z4903 u78 78) u127 127),Z1310,Z1310⟩,⟨Z2330,(R Z5842 u127 127),Z2330,Z2330⟩,⟨Z3088,Z6777,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z580 68),(R Z4362 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5291 u87 87) u127 127),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6064,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3388,Z6946,Z3388,Z3388⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4654,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u102 Z1959 102),(R (R Z5463 u91 91) u127 127),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2729 53),Z6300,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3594,Z7168,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3938,Z7442,(R u4 Z154 4)⟩,⟨Z1101,(R (R Z4815 u78 78) u93 93),Z1101,Z1101⟩,⟨Z2220,Z5790,Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z6622,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4234 u87 87),Z7744,(R u68 Z372 68)⟩,⟨Z1339,(R (R Z5114 u93 93) u127 127),Z1339,Z1339⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5860,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6808,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z653,(R Z4409 u93 93),Z653,Z653⟩,⟨(R u106 Z1746 106),(R Z5320 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,Z6126,Z2613,Z2613⟩,⟨Z3455,Z7037,Z3455,Z3455⟩⟩,⟨⟨Z864,(R Z4690 u127 127),Z864,Z864⟩,⟨(R u104 Z2005 104),(R (R Z5498 u91 91) u127 127),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u117 Z2749 117),Z6351,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3719,Z7243,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z7320,(R u1 Z12 1)⟩,⟨Z940,(R Z4726 u127 127),Z940,Z940⟩,⟨(R u104 Z2073 104),(R Z5564 u93 93),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6430,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4036 u78 78),Z7491,(R u68 Z174 68)⟩,⟨(R Z1151 u31 31),(R Z4873 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2266 u42 42),Z5812,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2979 121),Z6724,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4289,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1439 96),Z5188,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u79 Z2436 79),Z5978,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u64 Z3275 64),Z6860,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z677,Z4597,Z677,Z677⟩,⟨(R u4 Z1828 4),Z5397,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,Z6202,Z2677,Z2677⟩,⟨Z3534,Z7071,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7359,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R (R Z4768 u78 78) u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2163 106),(R (R Z5585 u93 93) u127 127),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u104 Z2891 104),Z6484,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z242,(R Z4136 u93 93),Z7578,Z242⟩,⟨Z1235,(R Z4891 u78 78),Z1235,Z1235⟩,⟨Z2287,Z5830,Z2287,Z2287⟩,⟨(R u121 Z3039 121),Z6749,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4337 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1519,(R Z5261 u87 87),Z1519,Z1519⟩,⟨(R u64 Z2473 64),Z6034,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3357,Z6913,Z3357,Z3357⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),Z4632,(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5413,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2710,Z6256,Z2710,Z2710⟩,⟨Z3575,Z7118,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,Z7419,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4794 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2188 106),Z5736,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2927 57),Z6552,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4194 u87 87) u91 91),Z7671,(R u79 Z322 79)⟩,⟨Z1317,Z5081,Z1317,Z1317⟩,⟨Z2346,(R Z5846 u127 127),Z2346,Z2346⟩,⟨(R Z3099 u128 128),Z6782,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4368 u91 91) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1649 96),(R Z5295 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2560,Z6082,Z2560,Z2560⟩,⟨Z3418,Z6977,Z3418,Z3418⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4665,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5479 u91 91),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u53 Z2736 53),Z6308,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3620,Z7183,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3980 u78 78),Z7449,(R u4 Z158 4)⟩,⟨Z1110,(R (R Z4822 u78 78) u93 93),Z1110,Z1110⟩,⟨Z2224,(R Z5795 u127 127),Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z6642,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4241 u87 87),Z7751,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1355,(R Z5164 u127 127),Z1355,Z1355⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,⟨(R u64 Z3174 64),Z6818,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z657,(R Z4416 u93 93),Z657,Z657⟩,⟨Z1771,(R (R Z5326 u91 91) u127 127),Z1771,Z1771⟩,⟨Z2639,Z6150,Z2639,Z2639⟩,⟨Z3471,Z7048,Z3471,Z3471⟩⟩,⟨⟨Z888,Z4701,Z888,Z888⟩,⟨(R u104 Z2011 104),(R Z5504 u91 91),(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨Z2753,Z6364,Z2753,Z2753⟩,⟨Z3727,Z7253,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,Z7327,(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R Z4732 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2095 57),(R Z5569 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2810 53),Z6440,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4042 u78 78),Z7508,(R u1 Z186 1)⟩,⟨Z1185,(R Z4877 u78 78),Z1185,Z1185⟩,⟨(R u106 Z2271 106),(R Z5816 u127 127),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2999,Z6733,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z482 106),Z4297,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1471 u31 31),(R Z5192 u127 127),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u79 Z2445 79),Z5992,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3319,Z6876,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z735 79),Z4609,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u68 Z1848 68),Z5401,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2692,Z6218,Z2692,Z2692⟩,⟨Z3542,Z7079,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,Z7390,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4775 u78 78) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2171 106),Z5719,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2898,Z6506,Z2898,Z2898⟩⟩,⟨⟨(R Z253 u38 38),Z4166,Z7615,(R Z253 u38 38)⟩,⟨(R u121 Z1270 121),(R Z4895 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2306,(R Z5834 u127 127),Z2306,Z2306⟩,⟨(R u64 Z3065 64),Z6764,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4346 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1541 96),(R Z5278 u87 87),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u104 Z2491 104),Z6042,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3375,Z6922,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),Z4644,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u117 Z1909 117),(R Z5417 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2716,Z6276,Z2716,Z2716⟩,⟨Z3581,Z7129,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,Z7424,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4798 u78 78) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2198,(R Z5746 u127 127),Z2198,Z2198⟩,⟨(R u121 Z2931 121),Z6558,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4212 u87 87),Z7683,(R u4 Z339 4)⟩,⟨Z1325,(R Z5095 u91 91),Z1325,Z1325⟩,⟨Z2352,Z5850,Z2352,Z2352⟩,⟨(R Z3103 u128 128),Z6789,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z595,(R Z4394 u93 93),Z595,Z595⟩,⟨(R u65 Z1698 65),(R Z5305 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2583,Z6092,Z2583,Z2583⟩,⟨Z3427,Z7009,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R Z4672 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1975 102),(R Z5486 u91 91),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2740 117),Z6322,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3641,Z7191,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3992 u78 78) u91 91),Z7464,(R u68 Z162 68)⟩,⟨Z1118,(R Z4850 u78 78),Z1118,Z1118⟩,⟨Z2236,Z5799,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z6676,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4248 u87 87),Z7763,(R u1 Z398 1)⟩,⟨Z1394,(R Z5171 u127 127),Z1394,Z1394⟩,⟨Z2406,(R Z5868 u127 127),Z2406,Z2406⟩,⟨(R Z3206 u128 128),Z6826,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z661,Z4528,Z661,Z661⟩,⟨Z1789,(R Z5336 u93 93),Z1789,Z1789⟩,⟨Z2660,Z6162,Z2660,Z2660⟩,⟨Z3489,Z7055,Z3489,Z3489⟩⟩,⟨⟨Z901,(R Z4706 u127 127),Z901,Z901⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5508 u91 91) u127 127),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u53 Z2758 53),Z6386,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3733,Z7284,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,Z7338,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R (R Z4754 u78 78) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5576 u93 93) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2820 53),Z6456,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4048 u78 78) u127 127),Z7518,(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),(R Z4883 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2275,Z5820,Z2275,Z2275⟩,⟨(R u57 Z3010 57),Z6738,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4308,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1505,(R (R Z5220 u87 87) u91 91),Z1505,Z1505⟩,⟨(R u64 Z2457 64),Z6012,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3335,Z6890,Z3335,Z3335⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z4616,(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5405,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2698,Z6226,Z2698,Z2698⟩,⟨Z3547,Z7087,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,Z7399,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4779 u78 78) u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2178 106),(R Z5724 u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2914 57),Z6520,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4181,Z7628,(R Z275 u78 78)⟩,⟨Z1299,(R Z4899 u78 78),Z1299,Z1299⟩,⟨Z2320,Z5838,Z2320,Z2320⟩,⟨Z3072,Z6769,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),(R Z4353 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5284 u87 87) u127 127),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R Z2503 u128 128),Z6052,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3382,Z6935,Z3382,Z3382⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4649,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u117 Z1917 117),(R (R (R Z5430 u91 91) u93 93) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z6284,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3586,Z7148,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3886,Z7434,(R u4 Z150 4)⟩,⟨Z1088,(R (R Z4809 u78 78) u91 91),Z1088,Z1088⟩,⟨Z2210,Z5750,Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z6610,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4226 u87 87),Z7723,(R u4 Z351 4)⟩,⟨Z1335,(R Z5108 u93 93),Z1335,Z1335⟩,⟨(R (R Z2374 u38 38) u42 42),Z5855,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6796,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4400 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5310 u87 87),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2607,Z6110,Z2607,Z2607⟩,⟨Z3445,Z7027,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z4685,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1995,(R Z5491 u91 91),Z1995,Z1995⟩,⟨(R u117 Z2744 117),Z6338,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3651,Z7199,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4021 u78 78),Z7471,(R u68 Z166 68)⟩,⟨Z1123,(R Z4855 u78 78),Z1123,Z1123⟩,⟨Z2240,Z5804,Z2240,Z2240⟩,⟨(R u57 Z2953 57),Z6692,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4253 u91 91),Z7825,(R u65 Z421 65)⟩,⟨Z1418,Z5176,Z1418,Z1418⟩,⟨Z2413,(R Z5872 u127 127),Z2413,Z2413⟩,⟨(R u64 Z3216 64),Z6836,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z665,Z4545,Z665,Z665⟩,⟨Z1813,(R Z5372 u127 127),Z1813,Z1813⟩,⟨Z2665,Z6178,Z2665,Z2665⟩,⟨Z3496,Z7060,Z3496,Z3496⟩⟩,⟨⟨Z913,Z4716,Z913,Z913⟩,⟨(R u104 Z2062 104),(R (R Z5541 u93 93) u127 127),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2781 117),Z6404,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3739,Z7295,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3775,Z7304,(R u1 Z8 1)⟩,⟨Z926,Z4722,Z926,Z926⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5558 u93 93) u127 127),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u117 Z2786 117),Z6418,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4033 u78 78),Z7483,(R u68 Z171 68)⟩,⟨Z1128,(R Z4869 u78 78),Z1128,Z1128⟩,⟨(R Z2263 u42 42),Z5809,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2976 121),Z6720,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z436,Z4270,Z7849,Z436⟩,⟨(R u96 Z1433 96),(R Z5182 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u79 Z2431 79),Z5966,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u64 Z3269 64),Z6846,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z670,(R Z4552 u127 127),Z670,Z670⟩,⟨Z1818,Z5390,Z1818,Z1818⟩,⟨Z2670,Z6190,Z2670,Z2670⟩,⟨Z3527,Z7066,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,Z7349,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z4765 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),(R Z5582 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2844 117),Z6478,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4129 u91 91),Z7567,(R u65 Z219 65)⟩,⟨(R u96 Z1226 96),(R (R Z4888 u78 78) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2282 106),Z5826,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3015 57),Z6745,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4328 u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1510,(R (R Z5233 u87 87) u93 93),Z1510,Z1510⟩,⟨(R u64 Z2466 64),Z6022,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3352,Z6902,Z3352,Z3352⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z4625,(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R u68 Z1864 68),Z5410,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2706,Z6246,Z2706,Z2706⟩,⟨Z3568,Z7108,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,Z7412,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R Z4785 u78 78) u93 93),Z1023,Z1023⟩,⟨(R u106 Z2185 106),Z5730,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2921 57),Z6542,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z304,(R Z4189 u87 87),Z7650,Z304⟩,⟨Z1311,(R Z5066 u87 87),Z1311,Z1311⟩,⟨Z2342,Z5843,Z2342,Z2342⟩,⟨Z3092,Z6779,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z581 68),(R Z4364 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1643 96),(R Z5292 u87 87),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6070,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,Z6949,Z3413,Z3413⟩⟩,⟨⟨(R Z784 u32 32),Z4656,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5474 u91 91),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u53 Z2731 53),Z6302,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3595,Z7173,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3966,Z7445,(R u4 Z155 4)⟩,⟨Z1105,(R (R Z4818 u78 78) u93 93),Z1105,Z1105⟩,⟨Z2221,Z5792,Z2221,Z2221⟩,⟨(R u121 Z2940 121),Z6634,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4236 u87 87),Z7746,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1340,Z5142,Z1340,Z1340⟩,⟨(R u106 Z2386 106),(R Z5861 u127 127),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3158,Z6813,Z3158,Z3158⟩⟩,⟨⟨Z654,(R Z4412 u93 93),Z654,Z654⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5322 u91 91),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2623,Z6130,Z2623,Z2623⟩,⟨Z3456,Z7038,Z3456,Z3456⟩⟩,⟨⟨Z882,(R Z4692 u127 127),Z882,Z882⟩,⟨(R u104 Z2007 104),(R Z5500 u91 91),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2750 117),Z6354,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3722,Z7244,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,Z7321,(R u1 Z13 1)⟩,⟨Z941,(R Z4728 u127 127),Z941,Z941⟩,⟨(R u104 Z2076 104),(R (R Z5565 u93 93) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u53 Z2807 53),Z6434,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z175,(R Z4037 u78 78),Z7494,Z175⟩,⟨(R Z1155 u31 31),(R Z4874 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2268 u42 42),(R Z5813 u127 127),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6727,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4290,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1444 u91 91),(R Z5189 u127 127),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2438,Z5982,Z2438,Z2438⟩,⟨(R u64 Z3276 64),Z6865,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4600,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1833 4),Z5398,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2689,Z6206,Z2689,Z2689⟩,⟨Z3538,Z7072,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7372,(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2164 106),(R (R Z5586 u93 93) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2892,Z6486,Z2892,Z2892⟩⟩,⟨⟨Z249,Z4153,Z7586,Z249⟩,⟨(R u57 Z1239 57),(R Z4892 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2293,(R Z5831 u127 127),Z2293,Z2293⟩,⟨(R (R Z3050 u91 91) u127 127),Z6754,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4342 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1520,(R Z5266 u87 87),Z1520,Z1520⟩,⟨(R u104 Z2482 104),Z6036,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3359,Z6917,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),Z4637,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5414 u127 127),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2713,Z6262,Z2713,Z2713⟩,⟨Z3577,Z7123,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,Z7420,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4795 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2189,(R Z5737 u127 127),Z2189,Z2189⟩,⟨(R u57 Z2928 57),Z6554,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4196 u87 87) u91 91),Z7678,(R Z330 u87 87)⟩,⟨Z1319,Z5086,Z1319,Z1319⟩,⟨Z2347,Z5847,Z2347,Z2347⟩,⟨(R Z3100 u128 128),Z6783,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4385 u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5296 u87 87),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2576,Z6086,Z2576,Z2576⟩,⟨Z3422,Z6978,Z3422,Z3422⟩⟩,⟨⟨(R u96 Z803 96),Z4666,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u102 Z1968 102),(R (R Z5480 u91 91) u127 127),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2737 117),Z6310,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3632,Z7184,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3984 u78 78) u87 87),Z7450,(R u68 Z159 68)⟩,⟨Z1113,(R (R Z4823 u78 78) u93 93),Z1113,Z1113⟩,⟨Z2225,Z5796,Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z6644,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4242 u87 87),Z7759,Z387⟩,⟨(R Z1363 u31 31),Z5165,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2402,(R Z5865 u127 127),Z2402,Z2402⟩,⟨Z3183,Z6819,Z3183,Z3183⟩⟩,⟨⟨Z658,(R (R Z4418 u93 93) u127 127),Z658,Z658⟩,⟨Z1782,(R Z5332 u93 93),Z1782,Z1782⟩,⟨Z2647,Z6154,Z2647,Z2647⟩,⟨Z3472,Z7049,Z3472,Z3472⟩⟩,⟨⟨Z891,Z4702,Z891,Z891⟩,⟨(R u104 Z2012 104),(R (R Z5505 u91 91) u127 127),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2754 53),Z6370,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3729,Z7254,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,Z7328,(R u1 Z18 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4751 u78 78) u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u57 Z2097 57),(R Z5570 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2817 53),Z6442,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4044 u78 78),Z7509,(R u65 Z202 65)⟩,⟨Z1186,(R Z4880 u78 78),Z1186,Z1186⟩,⟨(R u106 Z2272 106),Z5817,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3000 57),Z6735,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4301,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1472,(R (R Z5207 u87 87) u127 127),Z1472,Z1472⟩,⟨(R Z2448 u127 127),Z5998,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3323,Z6878,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z736 79),Z4612,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5402 u127 127),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2693,Z6220,Z2693,Z2693⟩,⟨Z3543,Z7080,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3840,Z7392,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4776 u78 78) u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2173 106),Z5721,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u104 Z2901 104),Z6508,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z254 u38 38),Z4170,Z7623,(R Z254 u38 38)⟩,⟨(R u121 Z1271 121),(R Z4896 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2316,Z5835,Z2316,Z2316⟩,⟨(R u64 Z3069 64),Z6766,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4348 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1544,(R Z5281 u87 87),Z1544,Z1544⟩,⟨Z2493,Z6044,Z2493,Z2493⟩,⟨Z3376,Z6927,Z3376,Z3376⟩⟩,⟨⟨Z758,(R Z4645 u127 127),Z758,Z758⟩,⟨(R u117 Z1911 117),(R (R Z5424 u91 91) u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2717,Z6278,Z2717,Z2717⟩,⟨Z3582,Z7133,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3883,Z7429,(R u4 Z144 4)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z4799 u78 78) u91 91) u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2202,Z5747,Z2202,Z2202⟩,⟨(R u121 Z2932 121),Z6560,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4217 u87 87),Z7692,(R u4 Z340 4)⟩,⟨Z1326,(R Z5096 u91 91),Z1326,Z1326⟩,⟨Z2358,(R Z5851 u127 127),Z2358,Z2358⟩,⟨(R Z3104 u128 128),Z6790,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z599,(R Z4396 u93 93),Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5306 u87 87) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6094,Z2585,Z2585⟩,⟨Z3428,Z7014,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),Z4674,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R (R Z5487 u91 91) u127 127),Z1977,Z1977⟩,⟨(R u117 Z2741 117),Z6330,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3642,Z7192,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3993 u78 78) u93 93),Z7465,(R u68 Z163 68)⟩,⟨Z1119,(R Z4851 u78 78),Z1119,Z1119⟩,⟨Z2237,Z5800,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z6678,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4249 u87 87) u127 127),Z7766,(R u1 Z402 1)⟩,⟨Z1397,Z5172,Z1397,Z1397⟩,⟨Z2407,Z5869,Z2407,Z2407⟩,⟨(R Z3207 u128 128),Z6829,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z662,Z4530,Z662,Z662⟩,⟨Z1799,(R Z5338 u93 93),Z1799,Z1799⟩,⟨Z2661,Z6170,Z2661,Z2661⟩,⟨Z3491,Z7056,Z3491,Z3491⟩⟩,⟨⟨Z903,(R Z4708 u127 127),Z903,Z903⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5535 u93 93),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u53 Z2760 53),Z6390,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3735,Z7287,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,Z7339,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4761 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5577 u93 93),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2821 53),Z6462,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4122 u87 87),Z7520,(R u65 Z212 65)⟩,⟨(R u96 Z1219 96),(R Z4884 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2278,Z5821,Z2278,Z2278⟩,⟨(R u57 Z3011 57),Z6740,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z517,(R Z4309 u127 127),Z517,Z517⟩,⟨Z1506,(R (R (R Z5221 u87 87) u91 91) u127 127),Z1506,Z1506⟩,⟨Z2458,Z6014,Z2458,Z2458⟩,⟨Z3337,Z6891,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z740 79),(R Z4617 u127 127),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1859 68),Z5406,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,Z6234,Z2699,Z2699⟩,⟨Z3548,Z7097,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,Z7400,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4780 u78 78) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2180 106),Z5725,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2916 57),Z6522,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,Z4182,Z7639,Z281⟩,⟨Z1300,(R (R Z4900 u78 78) u127 127),Z1300,Z1300⟩,⟨Z2321,Z5839,Z2321,Z2321⟩,⟨Z3076,Z6774,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z566 4),(R Z4354 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5285 u87 87),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6054,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,Z6941,Z3384,Z3384⟩⟩,⟨⟨(R Z780 u15 15),Z4650,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5457 u91 91),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u53 Z2725 53),Z6286,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3589,Z7149,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3906 u87 87),Z7439,(R u4 Z151 4)⟩,⟨Z1090,(R (R Z4810 u78 78) u91 91),Z1090,Z1090⟩,⟨Z2215,(R Z5751 u127 127),Z2215,Z2215⟩,⟨(R u121 Z2936 121),Z6614,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4228 u87 87),Z7724,(R u68 Z361 68)⟩,⟨Z1336,(R Z5109 u93 93),Z1336,Z1336⟩,⟨(R u106 Z2375 106),(R Z5856 u127 127),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6798,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4402 u93 93),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1736 u42 42),(R (R Z5311 u87 87) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2608,Z6114,Z2608,Z2608⟩,⟨Z3446,Z7028,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z4686,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1998 u40 40),(R Z5492 u91 91),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2745 117),Z6340,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3682,Z7223,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4024 u78 78),Z7472,(R u68 Z167 68)⟩,⟨Z1124,(R Z4856 u78 78),Z1124,Z1124⟩,⟨Z2241,Z5805,Z2241,Z2241⟩,⟨(R u57 Z2955 57),Z6694,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4254 u91 91),Z7827,(R u65 Z422 65)⟩,⟨(R Z1419 u32 32),(R Z5177 u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2415,Z5954,Z2415,Z2415⟩,⟨(R Z3237 u31 31),Z6840,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z666,Z4546,Z666,Z666⟩,⟨Z1814,Z5382,Z1814,Z1814⟩,⟨Z2666,Z6182,Z2666,Z2666⟩,⟨Z3500,Z7061,Z3500,Z3500⟩⟩,⟨⟨Z914,(R Z4717 u127 127),Z914,Z914⟩,⟨(R u104 Z2064 104),(R Z5551 u93 93),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6406,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3741,Z7296,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,Z7310,(R u1 Z9 1)⟩,⟨Z935,Z4724,Z935,Z935⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5559 u93 93),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6422,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4034 u78 78),Z7484,(R u68 Z172 68)⟩,⟨Z1132,(R Z4871 u78 78),Z1132,Z1132⟩,⟨(R Z2264 u42 42),(R Z5810 u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2977 121),Z6721,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z440,Z4281,Z440,Z440⟩,⟨Z1435,(R Z5186 u127 127),Z1435,Z1435⟩,⟨Z2432,Z5970,Z2432,Z2432⟩,⟨(R u64 Z3270 64),Z6858,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨(R u4 Z1822 4),Z5395,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z6194,Z2671,Z2671⟩,⟨Z3530,Z7069,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,Z7357,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z4766 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),(R (R Z5583 u93 93) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,Z6480,Z2859,Z2859⟩⟩,⟨⟨Z225,(R Z4130 u91 91),Z7573,Z225⟩,⟨(R u96 Z1228 96),(R Z4889 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2284 106),(R Z5827 u127 127),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3027 121),Z6746,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4333 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1517,(R (R (R Z5234 u87 87) u93 93) u127 127),Z1517,Z1517⟩,⟨Z2467,Z6030,Z2467,Z2467⟩,⟨Z3353,Z6904,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),Z4626,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z5411 u127 127),Z1871,Z1871⟩,⟨Z2707,Z6250,Z2707,Z2707⟩,⟨Z3570,Z7114,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,Z7413,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4792 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2186 106),(R Z5731 u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2922 57),Z6544,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4190 u87 87),Z7660,(R Z306 u15 15)⟩,⟨Z1312,(R (R Z5072 u87 87) u127 127),Z1312,Z1312⟩,⟨Z2344,Z5844,Z2344,Z2344⟩,⟨Z3093,Z6780,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4365 u91 91) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1644 96),(R Z5293 u87 87),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6074,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,Z6952,Z3415,Z3415⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4658,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5476 u91 91),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u53 Z2732 53),Z6304,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3596,Z7175,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3970 u127 127),Z7446,(R u4 Z156 4)⟩,⟨Z1107,(R (R Z4819 u78 78) u93 93),Z1107,Z1107⟩,⟨Z2222,Z5793,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z6638,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4237 u87 87),Z7749,(R u68 Z377 68)⟩,⟨Z1344,Z5157,Z1344,Z1344⟩,⟨(R u102 Z2388 102),(R Z5862 u127 127),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u64 Z3169 64),Z6814,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z655,(R Z4413 u93 93),Z655,Z655⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5323 u91 91),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2634,Z6138,Z2634,Z2634⟩,⟨Z3469,Z7042,Z3469,Z3469⟩⟩,⟨⟨Z885,Z4693,Z885,Z885⟩,⟨(R u104 Z2008 104),(R Z5501 u91 91),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u117 Z2751 117),Z6358,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3725,Z7250,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,Z7322,(R u1 Z14 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4729 u127 127),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u104 Z2081 104),(R Z5567 u93 93),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u53 Z2808 53),Z6436,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4040 u78 78),Z7499,(R u1 Z176 1)⟩,⟨Z1182,(R (R Z4875 u78 78) u127 127),Z1182,Z1182⟩,⟨(R u106 Z2269 106),Z5814,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2981 121),Z6731,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4292,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1469 u31 31),Z5190,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u79 Z2440 79),Z5986,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u64 Z3278 64),Z6866,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4604,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1834 4),Z5399,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2690,Z6208,Z2690,Z2690⟩,⟨Z3539,Z7077,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z7379,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2166 106),Z5717,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u104 Z2895 104),Z6494,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z250 u38 38),Z4161,Z7593,(R Z250 u38 38)⟩,⟨(R u57 Z1242 57),(R (R Z4893 u78 78) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z5832,Z2295,Z2295⟩,⟨Z3052,Z6759,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z554 4),(R Z4344 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1537 96),(R (R Z5267 u87 87) u127 127),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u104 Z2485 104),Z6038,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3372,Z6919,Z3372,Z3372⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),Z4641,(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5415,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2714,Z6266,Z2714,Z2714⟩,⟨Z3578,Z7124,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,Z7421,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4796 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2194,Z5741,Z2194,Z2194⟩,⟨(R u57 Z2929 57),Z6556,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R (R Z4197 u87 87) u93 93),Z7679,Z334⟩,⟨Z1320,(R Z5087 u127 127),Z1320,Z1320⟩,⟨Z2348,Z5848,Z2348,Z2348⟩,⟨(R Z3101 u128 128),Z6786,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4388 u93 93),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R (R Z5297 u87 87) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6088,Z2581,Z2581⟩,⟨Z3424,Z6997,Z3424,Z3424⟩⟩,⟨⟨(R u96 Z804 96),Z4668,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u102 Z1969 102),(R Z5481 u91 91),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2738 117),Z6312,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3633,Z7188,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3988 u78 78),Z7451,(R u68 Z160 68)⟩,⟨Z1114,(R (R Z4824 u78 78) u93 93),Z1114,Z1114⟩,⟨Z2226,Z5797,Z2226,Z2226⟩,⟨(R u121 Z2945 121),Z6646,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4245 u87 87),Z7760,(R u1 Z389 1)⟩,⟨(R Z1364 u31 31),Z5166,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2403,Z5866,Z2403,Z2403⟩,⟨Z3203,Z6824,Z3203,Z3203⟩⟩,⟨⟨Z659,(R (R Z4420 u93 93) u127 127),Z659,Z659⟩,⟨Z1787,(R Z5333 u93 93),Z1787,Z1787⟩,⟨Z2649,Z6156,Z2649,Z2649⟩,⟨Z3473,Z7050,Z3473,Z3473⟩⟩,⟨⟨Z895,Z4704,Z895,Z895⟩,⟨(R u104 Z2013 104),(R Z5506 u91 91),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2755 53),Z6374,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3730,Z7267,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3791,Z7332,(R u65 Z20 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4752 u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u57 Z2099 57),(R (R Z5571 u93 93) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2818 53),Z6450,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4045 u78 78) u127 127),Z7510,(R u65 Z206 65)⟩,⟨(R Z1203 u32 32),(R Z4881 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2273,Z5818,Z2273,Z2273⟩,⟨(R u57 Z3002 57),Z6736,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,Z4305,Z493,Z493⟩,⟨(R Z1473 u31 31),(R (R Z5215 u87 87) u91 91),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2454,Z6002,Z2454,Z2454⟩,⟨Z3327,Z6879,Z3327,Z3327⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),Z4613,(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u68 Z1853 68),Z5403,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2694,Z6222,Z2694,Z2694⟩,⟨Z3545,Z7082,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,Z7393,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4777 u78 78) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2175 106),Z5722,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 Z2904 104),Z6514,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u102 Z264 102),Z4177,Z7624,(R u102 Z264 102)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z4897 u78 78) u127 127),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2318,(R Z5836 u127 127),Z2318,Z2318⟩,⟨(R u64 Z3070 64),Z6767,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4350 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5282 u87 87),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R u104 Z2495 104),Z6046,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3378,Z6928,Z3378,Z3378⟩⟩,⟨⟨Z771,(R Z4646 u127 127),Z771,Z771⟩,⟨(R u117 Z1913 117),(R (R Z5427 u91 91) u93 93),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2718,Z6280,Z2718,Z2718⟩,⟨Z3583,Z7134,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3884,Z7430,(R u4 Z148 4)⟩,⟨Z1076,(R (R Z4805 u78 78) u91 91),Z1076,Z1076⟩,⟨Z2204,Z5748,Z2204,Z2204⟩,⟨(R u121 Z2933 121),Z6562,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4220 u87 87),Z7694,(R u4 Z345 4)⟩,⟨Z1328,(R Z5100 u91 91),Z1328,Z1328⟩,⟨Z2364,(R Z5852 u127 127),Z2364,Z2364⟩,⟨Z3105,Z6791,Z3105,Z3105⟩⟩,⟨⟨Z606,(R Z4397 u93 93),Z606,Z606⟩,⟨Z1706,(R Z5308 u87 87),Z1706,Z1706⟩,⟨Z2601,Z6102,Z2601,Z2601⟩,⟨Z3430,Z7018,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),Z4676,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1988,(R Z5488 u91 91),Z1988,Z1988⟩,⟨(R u117 Z2742 117),Z6334,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3644,Z7197,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3996 u78 78) u93 93),Z7466,(R u68 Z164 68)⟩,⟨Z1120,(R Z4852 u78 78),Z1120,Z1120⟩,⟨Z2238,(R Z5801 u127 127),Z2238,Z2238⟩,⟨(R u57 Z2950 57),Z6682,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4250 u87 87) u127 127),Z7799,(R u65 Z415 65)⟩,⟨Z1398,Z5174,Z1398,Z1398⟩,⟨Z2409,(R Z5870 u127 127),Z2409,Z2409⟩,⟨(R Z3208 u128 128),Z6834,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z663,Z4537,Z663,Z663⟩,⟨Z1802,(R (R Z5339 u93 93) u127 127),Z1802,Z1802⟩,⟨Z2662,Z6174,Z2662,Z2662⟩,⟨Z3493,Z7057,Z3493,Z3493⟩⟩,⟨⟨Z908,Z4713,Z908,Z908⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5538 u93 93),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u53 Z2762 53),Z6394,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3737,Z7288,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,Z7341,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4762 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5579 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2822 53),Z6466,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4126,Z7528,(R u65 Z213 65)⟩,⟨Z1221,(R Z4885 u78 78),Z1221,Z1221⟩,⟨(R u106 Z2279 106),(R Z5822 u127 127),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3012 57),Z6741,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4310 u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1507,(R (R Z5228 u87 87) u93 93),Z1507,Z1507⟩,⟨(R u64 Z2460 64),Z6016,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R Z4618 u127 127),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨(R u68 Z1860 68),(R Z5407 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2700,Z6236,Z2700,Z2700⟩,⟨Z3550,Z7103,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,Z7401,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4781 u78 78) u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2181 106),Z5726,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2917 57),Z6524,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z291,Z4184,Z7641,Z291⟩,⟨Z1302,(R Z4901 u78 78),Z1302,Z1302⟩,⟨Z2325,Z5840,Z2325,Z2325⟩,⟨Z3086,Z6775,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z574 68),(R Z4358 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5288 u87 87),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6058,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,Z6942,Z3385,Z3385⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4652,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5460 u91 91),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u53 Z2726 53),Z6294,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3591,Z7154,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3910,Z7440,(R u4 Z152 4)⟩,⟨Z1093,(R (R Z4811 u78 78) u91 91),Z1093,Z1093⟩,⟨Z2216,(R Z5752 u127 127),Z2216,Z2216⟩,⟨(R u121 Z2937 121),Z6616,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4230 u87 87),Z7727,(R u68 Z366 68)⟩,⟨Z1337,(R Z5111 u93 93),Z1337,Z1337⟩,⟨(R u102 Z2376 102),Z5858,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6802,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4405 u93 93),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5312 u87 87) u127 127),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2609,Z6118,Z2609,Z2609⟩,⟨Z3451,Z7031,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),Z4688,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2003,(R (R Z5493 u91 91) u127 127),Z2003,Z2003⟩,⟨(R u117 Z2747 117),Z6342,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3683,Z7233,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4027 u78 78),Z7479,(R u68 Z168 68)⟩,⟨Z1125,(R Z4857 u78 78),Z1125,Z1125⟩,⟨Z2242,(R Z5806 u127 127),Z2242,Z2242⟩,⟨(R u121 Z2973 121),Z6702,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4257 u93 93),Z7830,(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),Z5179,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2418,Z5956,Z2418,Z2418⟩,⟨(R u64 Z3265 64),Z6843,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z667,Z4548,Z667,Z667⟩,⟨Z1815,Z5383,Z1815,Z1815⟩,⟨Z2667,Z6184,Z2667,Z2667⟩,⟨Z3501,Z7063,Z3501,Z3501⟩⟩,⟨⟨Z915,(R Z4718 u127 127),Z915,Z915⟩,⟨(R u104 Z2066 104),(R Z5552 u93 93),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2783 117),Z6408,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3749,Z7297,Z3749,Z3749⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31236 ok31236)
