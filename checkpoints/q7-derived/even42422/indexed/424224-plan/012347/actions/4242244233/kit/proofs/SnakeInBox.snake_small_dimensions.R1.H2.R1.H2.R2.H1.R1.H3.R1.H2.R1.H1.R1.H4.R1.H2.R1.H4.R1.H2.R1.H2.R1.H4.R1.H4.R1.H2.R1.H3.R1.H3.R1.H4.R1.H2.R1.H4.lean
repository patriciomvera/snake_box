import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28432 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218445) (lf 3589) (lf 3589)) (node (lf 23397745798) (lf 7895887229528080) (lf 23397745798) (lf 23397745798)) (node (lf 8177644761352328) (lf 7472854154121262) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248651) (lf 8314939138657300) (lf 62248651) (lf 62248651))) (node (node (lf 4758337232222555140) (lf 21915258896) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8468059663) (lf 33855400984) (lf 8468059663) (lf 8468059663)) (node (lf 25469457) (lf 7262026287585352) (lf 25469457) (lf 25469457)) (node (lf 15733664309) (lf 8390120394250276) (lf 15733664309) (lf 15733664309))) (node (node (lf 7259959083474570) (lf 23396637736) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15719492117) (lf 28476205084) (lf 15719492117) (lf 15719492117)) (node (lf 111305) (lf 7328125834763272) (lf 111305) (lf 111305)) (node (lf 6886012574026480702) (lf 8597929704060976) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 41758343) (lf 17336668008464) (lf 41758343) (lf 41758343)) (node (lf 50159263) (lf 7472852006637598) (lf 50159263) (lf 50159263)) (node (lf 124645) (lf 6203875723856908) (lf 124645) (lf 124645)) (lf 210207))) (node (node (node (lf 83591) (lf 212315) (lf 83591) (lf 83591)) (node (lf 10488934797427722) (lf 30089951256) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 5984022775292528652) (lf 8952247060316206) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 29150799) (lf 8315763772384276) (lf 29150799) (lf 29150799))) (node (node (lf 19682827) (lf 51145752) (lf 19682827) (lf 19682827)) (node (lf 32128197295) (lf 14596199980056) (lf 32128197295) (lf 32128197295)) (node (lf 58963) (lf 8881882610581582) (lf 58963) (lf 58963)) (node (lf 126695) (lf 8315766188303398) (lf 126695) (lf 126695))) (node (node (lf 12853773) (lf 30115938356) (lf 12853773) (lf 12853773)) (node (lf 5658706694147429402) (lf 15418152481820) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 128715) (lf 7330049980126216) (lf 128715) (lf 128715)) (node (lf 33881697) (lf 8597929972496434) (lf 33881697) (lf 33881697))) (node (node (lf 7612941) (lf 6132957760207888) (lf 7612941) (lf 7612941)) (node (lf 38467) (lf 23368064040) (lf 38467) (lf 38467)) (node (lf 30726757) (lf 8175712404011020) (lf 30726757) (lf 30726757)) (lf 199979))) (node (node (node (lf 18098693) (lf 209261) (lf 18098693) (lf 18098693)) (node (lf 62225067) (lf 24979722264) (lf 62225067) (lf 62225067)) (node (lf 8318658068973708) (lf 17482429013044) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 8953285932850350) (lf 9023162071175188) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 9434638161548292) (lf 23396637724) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 8386960926002318) (lf 14039999593500) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8600133718083732) (lf 15349715073044) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17625267687640) (lf 8390120662685734) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 12114126772360) (lf 17480968371258) (lf 12114126772360) (lf 12114126772360)) (node (lf 8809175004832922) (lf 17344989535260) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 59095757) (lf 8386955540200456) (lf 59095757) (lf 59095757)) (node (lf 206083) (lf 9020693538703420) (lf 206083) (lf 206083))) (node (node (lf 8141329) (lf 17336668016656) (lf 8141329) (lf 8141329)) (node (lf 8036632797480068) (lf 15418152481832) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 118375) (lf 6203875992292366) (lf 118375) (lf 118375)) (lf 220469))) (node (node (node (lf 18632199) (lf 215421) (lf 18632199) (lf 18632199)) (node (lf 16243074091148) (lf 17340694551576) (lf 16243074091148) (lf 16243074091148)) (node (lf 8389164117101710) (lf 17345794844726) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 28615217) (lf 9019315927932964) (lf 28615217) (lf 28615217))) (node (node (lf 4866634042318787590) (lf 30107549724) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 5516420680164066322) (lf 34124353564) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 114375) (lf 15349993995324) (lf 114375) (lf 114375)) (node (lf 17346910781) (lf 9020141366966314) (lf 17346910781) (lf 17346910781))) (node (node (lf 11416121877) (lf 17347415701600) (lf 11416121877) (lf 11416121877)) (node (lf 97855) (lf 7893277768440862) (lf 97855) (lf 97855)) (node (lf 6345578553394901072) (lf 5850795049756684) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 203023) (lf 9023167708319806) (lf 203023) (lf 203023))) (node (node (lf 87715) (lf 17474107500560) (lf 87715) (lf 87715)) (node (lf 5912387943877872648) (lf 14042147088430) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 119401) (lf 9020137608869902) (lf 119401) (lf 119401)) (lf 205119)))) (node (node (node (node (lf 5639) (lf 216399) (lf 5639) (lf 5639)) (node (lf 15828877395078) (lf 8952243033784336) (lf 15828877395078) (lf 15828877395078)) (node (lf 28088907) (lf 7473129032030254) (lf 28088907) (lf 28088907)) (node (lf 62772907) (lf 6626364143719444) (lf 62772907) (lf 62772907))) (node (node (lf 19363335300) (lf 17343518406672) (lf 19363335300) (lf 19363335300)) (node (lf 14914706983) (lf 14181197181976) (lf 14914706983) (lf 14914706983)) (node (lf 30253883081) (lf 8951425916250184) (lf 30253883081) (lf 30253883081)) (node (lf 13096641922902068) (lf 6626366559638566) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 2285640201) (lf 33874049064) (lf 2285640201) (lf 2285640201)) (node (lf 8470160935) (lf 24979729436) (lf 8470160935) (lf 8470160935)) (node (lf 63003) (lf 5851894024521736) (lf 63003) (lf 63003)) (node (lf 34560931519) (lf 9020279611227184) (lf 34560931519) (lf 34560931519))) (node (node (lf 79387) (lf 11976528377872) (lf 79387) (lf 79387)) (node (lf 34275686063) (lf 8880501778585630) (lf 34275686063) (lf 34275686063)) (node (lf 124647) (lf 9018625511934988) (lf 124647) (lf 124647)) (lf 198949))) (node (node (node (lf 99979) (lf 221531) (lf 99979) (lf 99979)) (node (lf 5372024291182003210) (lf 11978407427096) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28105348805) (lf 30089964596) (lf 28105348805) (lf 28105348805)) (node (lf 17074802255) (lf 6909076073117716) (lf 17074802255) (lf 17074802255))) (node (node (lf 44899979) (lf 27431573528) (lf 44899979) (lf 44899979)) (node (lf 32123999911) (lf 15421642156056) (lf 32123999911) (lf 32123999911)) (node (lf 124627) (lf 8952252160589908) (lf 124627) (lf 124627)) (node (lf 126709) (lf 6909078489036838) (lf 126709) (lf 126709))) (node (node (lf 21242377) (lf 27700010038) (lf 21242377) (lf 21242377)) (node (lf 5660817756472759322) (lf 14183076237340) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 113245) (lf 9019312169836552) (lf 113245) (lf 113245)) (node (lf 67501793) (lf 9020279879662642) (lf 67501793) (lf 67501793))) (node (node (lf 5119330265992800268) (lf 7188488930737168) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 100933) (lf 17340694551592) (lf 100933) (lf 100933)) (node (lf 30722597) (lf 8386956077071372) (lf 30722597) (lf 30722597)) (lf 208171))) (node (node (node (lf 43324037) (lf 216433) (lf 43324037) (lf 43324037)) (node (lf 62218917) (lf 28476198936) (lf 62218917) (lf 62218917)) (node (lf 6020685853485732878) (lf 17347405463604) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29153841) (lf 9023574388038676) (lf 29153841) (lf 29153841))) (node (node (lf 27552717445) (lf 51144732) (lf 27552717445) (lf 27552717445)) (node (lf 12866065) (lf 17338547059740) (lf 12866065) (lf 12866065)) (node (lf 42567) (lf 15349719267364) (lf 42567) (lf 42567)) (node (lf 33355323) (lf 6697148158074922) (lf 33355323) (lf 33355323))) (node (node (lf 14317311564936) (lf 17481641819208) (lf 14317311564936) (lf 14317311564936)) (node (lf 8202775069) (lf 17483234322460) (lf 8202775069) (lf 8202775069)) (node (lf 66435789) (lf 8317823746088968) (lf 66435789) (lf 66435789)) (node (lf 198921) (lf 9021518172430396) (lf 198921) (lf 198921))) (node (node (lf 25443857) (lf 6556269740055568) (lf 25443857) (lf 25443857)) (node (lf 54366919) (lf 15420568410152) (lf 54366919) (lf 54366919)) (node (lf 31247911) (lf 6626363338413070) (lf 31247911) (lf 31247911)) (lf 217399))) (node (node (node (lf 52236935) (lf 210303) (lf 52236935) (lf 52236935)) (node (lf 8468586027) (lf 26862446616) (lf 8468586027) (lf 8468586027)) (node (lf 21274189) (lf 7472855764734010) (lf 21274189) (lf 21274189)) (node (lf 33858097) (lf 9019453366887460) (lf 33858097) (lf 33858097))) (node (node (lf 21378702983) (lf 34134096924) (lf 21378702983) (lf 21378702983)) (node (lf 32529540770) (lf 13767268129820) (lf 32529540770) (lf 32529540770)) (node (lf 8670640303869078) (lf 16795921606716) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6849983639568037948) (lf 6626917657633840) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 4974933053048890372) (lf 17488621141116) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8471207455) (lf 14039999604766) (lf 8471207455) (lf 8471207455)) (node (lf 17622443342032) (lf 6695219986180108) (lf 17622443342032) (lf 17622443342032)) (node (lf 202005) (lf 9023582441102416) (lf 202005) (lf 202005))) (node (node (lf 10280715587439138) (lf 17474107501584) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 31325523593) (lf 12805191789614) (lf 31325523593) (lf 31325523593)) (node (lf 61198025) (lf 6274108103346196) (lf 61198025) (lf 61198025)) (lf 202053)))) (node (node (node (node (lf 4650039322884967428) (lf 214357) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587436553) (lf 23365957656) (lf 6587436553) (lf 6587436553)) (node (lf 54367883) (lf 7473266470984750) (lf 54367883) (lf 54367883)) (node (lf 32823885) (lf 6697145205284884) (lf 32823885) (lf 32823885))) (node (node (lf 26881364614) (lf 21918923800) (lf 26881364614) (lf 26881364614)) (node (lf 23802500775) (lf 17479744648216) (lf 23802500775) (lf 23802500775)) (node (lf 30253882001) (lf 8951014136257612) (lf 30253882001) (lf 30253882001)) (node (lf 34021435093) (lf 6697147621204006) (lf 34021435093) (lf 34021435093))) (node (node (lf 4464137) (lf 15416559452206) (lf 4464137) (lf 4464137)) (node (lf 10915272581735462) (lf 28476206108) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 113355) (lf 8174062599686152) (lf 113355) (lf 113355)) (node (lf 9024756340350174) (lf 8390122004863024) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 41760403) (lf 13763241588752) (lf 41760403) (lf 41760403)) (node (lf 97969) (lf 8951007962242078) (lf 97969) (lf 97969)) (node (lf 120515) (lf 8315625259687948) (lf 120515) (lf 120515)) (lf 207141))) (node (node (node (lf 68101) (lf 217441) (lf 68101) (lf 68101)) (node (lf 46487205) (lf 14039999593496) (lf 46487205) (lf 46487205)) (node (lf 28105345677) (lf 15418152481844) (lf 28105345677) (lf 28105345677)) (node (lf 34288291535) (lf 8597925945964564) (lf 34288291535) (lf 34288291535))) (node (node (lf 72205) (lf 30107549720) (lf 72205) (lf 72205)) (node (lf 25681546895) (lf 17484844941336) (lf 25681546895) (lf 25681546895)) (node (lf 6128983214411523140) (lf 15348101308424) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 131829) (lf 8386822127777830) (lf 131829) (lf 131829))) (node (node (lf 28089589389) (lf 30115938358) (lf 28089589389) (lf 28089589389)) (node (lf 25416263323) (lf 17481623703580) (lf 25416263323) (lf 25416263323)) (node (lf 25475613) (lf 6909074462504968) (lf 25475613) (lf 25475613)) (node (lf 131837) (lf 9023990731434034) (lf 131837) (lf 131837))) (node (node (lf 25677346447) (lf 8947707548285968) (lf 25677346447) (lf 25677346447)) (node (lf 5840189336398889988) (lf 30089963560) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196997) (lf 9023573314296844) (lf 61196997) (lf 61196997)) (lf 203057))) (node (node (node (lf 51714693) (lf 205173) (lf 51714693) (lf 51714693)) (node (lf 49629837) (lf 23367539736) (lf 49629837) (lf 49629837)) (node (lf 28105870991) (lf 17344184225846) (lf 28105870991) (lf 28105870991)) (node (lf 33873489) (lf 8174203796737060) (lf 33873489) (lf 33873489))) (node (node (lf 73231) (lf 26221245468) (lf 73231) (lf 73231)) (node (lf 46489233) (lf 14176284) (lf 46489233) (lf 46489233)) (node (lf 60951) (lf 15349719791654) (lf 60951) (lf 60951)) (node (lf 66451131) (lf 8315766725174314) (lf 66451131) (lf 66451131))) (node (node (lf 39660179) (lf 17482178690124) (lf 39660179) (lf 39660179)) (node (lf 21723557160988) (lf 11978407432222) (lf 21723557160988) (lf 21723557160988)) (node (lf 65119) (lf 8389841758244872) (lf 65119) (lf 65119)) (node (lf 208137) (lf 9023167439884348) (lf 208137) (lf 208137))) (node (node (lf 25440785) (lf 8878438315219984) (lf 25440785) (lf 25440785)) (node (lf 8106588688450694) (lf 15421642156072) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61198023) (lf 8315625528123406) (lf 61198023) (lf 61198023)) (lf 212283))) (node (node (node (lf 52252295) (lf 217471) (lf 52252295) (lf 52252295)) (node (lf 6589009423) (lf 30089963544) (lf 6589009423) (lf 6589009423)) (node (lf 21274129) (lf 8880505536682042) (lf 21274129) (lf 21274129)) (node (lf 124531) (lf 8175715625236516) (lf 124531) (lf 124531))) (node (node (lf 27829019279) (lf 13425303909406) (lf 27829019279) (lf 27829019279)) (node (lf 8201201189) (lf 15416541862940) (lf 8201201189) (lf 8201201189)) (node (lf 25473609) (lf 17617452580412) (lf 25473609) (lf 25473609)) (node (lf 9024618900871356) (lf 8386136275182640) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 28493292676) (lf 11976528375824) (lf 28493292676) (lf 28493292676)) (node (lf 17062194735) (lf 17475986548766) (lf 17062194735) (lf 17062194735)) (node (lf 58981) (lf 6203738284902412) (lf 58981) (lf 58981)) (lf 213273)) (node (node (lf 60115589) (lf 8949631693648912) (lf 60115589) (lf 60115589)) (node (lf 31325522569) (lf 14591905000494) (lf 31325522569) (lf 31325522569)) (node (lf 29153899) (lf 8314801699702804) (lf 29153899) (lf 29153899)) (lf 213321)))) (node (node (node (node (lf 83589) (lf 210263) (lf 83589) (lf 83589)) (node (lf 14105727525) (lf 26862434328) (lf 14105727525) (lf 14105727525)) (node (lf 10891856397) (lf 7895891256059950) (lf 10891856397) (lf 10891856397)) (node (lf 66443981) (lf 8597101312237588) (lf 66443981) (lf 66443981))) (node (node (lf 11278859) (lf 26218093592) (lf 11278859) (lf 11278859)) (node (lf 25682075303) (lf 14595931543576) (lf 25682075303) (lf 25682075303)) (node (lf 15421268400272) (lf 8881882342146124) (lf 15421268400272) (lf 15421268400272)) (node (lf 17350255036628) (lf 8597103728156710) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 10884489743) (lf 51145780) (lf 10884489743) (lf 10884489743)) (node (lf 8471737907) (lf 13768878748700) (lf 8471737907) (lf 8471737907)) (node (lf 114331) (lf 7329775102217224) (lf 114331) (lf 114331)) (node (lf 8989227831901374) (lf 6697973865543730) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 49100427) (lf 15412515321872) (lf 49100427) (lf 49100427)) (node (lf 131761) (lf 8881876168130590) (lf 131761) (lf 131761)) (node (lf 8530729332999330) (lf 6697281570497548) (lf 8530729332999330) (lf 8530729332999330)) (lf 202023))) (node (node (node (lf 5511685) (lf 202083) (lf 5511685) (lf 5511685)) (node (lf 49632933) (lf 17475986537496) (lf 49632933) (lf 49632933)) (node (lf 7754883078391948) (lf 17481623703604) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 17486886587566) (lf 8598063384919060) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 9431338016052228) (lf 21918923804) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 6697148857535630) (lf 21220047900) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 8600134121530564) (lf 14525079255052) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 67490521) (lf 8386959566732326) (lf 67490521) (lf 67490521))) (node (node (lf 23794621065) (lf 14594750326842) (lf 23794621065) (lf 23794621065)) (node (lf 33738815147) (lf 17344721098780) (lf 33738815147) (lf 33738815147)) (node (lf 32815693) (lf 8386818101245960) (lf 32815693) (lf 32815693)) (node (lf 199939) (lf 9020281221839932) (lf 199939) (lf 199939))) (node (node (lf 15281266963598) (lf 12801165250576) (lf 15281266963598) (lf 15281266963598)) (node (lf 8036632798268098) (lf 34124360744) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245541) (lf 6625951021549582) (lf 62245541) (lf 62245541)) (lf 202035))) (node (node (node (lf 69127) (lf 201607) (lf 69127) (lf 69127)) (node (lf 12942928595084) (lf 14042147085336) (lf 12942928595084) (lf 12942928595084)) (node (lf 8389164252632262) (lf 17344721098806) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 28627537) (lf 6626778608066596) (lf 28627537) (lf 28627537))) (node (node (lf 10611334667) (lf 28496930844) (lf 10611334667) (lf 10611334667)) (node (lf 7932765715) (lf 27669319708) (lf 7932765715) (lf 7932765715)) (node (lf 111255) (lf 15972895346736) (lf 111255) (lf 111255)) (node (lf 65922747) (lf 8175716430542890) (lf 65922747) (lf 65922747))) (node (node (lf 76309) (lf 15421659725908) (lf 76309) (lf 76309)) (node (lf 96955) (lf 15414394376222) (lf 96955) (lf 96955)) (node (lf 130783) (lf 6272595201104908) (lf 130783) (lf 130783)) (node (lf 204045) (lf 9023579756747836) (lf 204045) (lf 204045))) (node (node (lf 22051) (lf 14038120556560) (lf 22051) (lf 22051)) (node (lf 14112033289) (lf 17488603052072) (lf 14112033289) (lf 14112033289)) (node (lf 62770855) (lf 6697969033705486) (lf 62770855) (lf 62770855)) (lf 198973))) (node (node (node (lf 9808650761) (lf 26210218000) (lf 9808650761) (lf 9808650761)) (node (lf 14911036943) (lf 26862447640) (lf 14911036943) (lf 14911036943)) (node (lf 13040392721) (lf 8881055292500026) (lf 13040392721) (lf 13040392721)) (node (lf 65922739) (lf 9020140561659940) (lf 65922739) (lf 65922739))) (node (node (lf 27824823943) (lf 15419376713758) (lf 27824823943) (lf 27824823943)) (node (lf 15717393957) (lf 24979728412) (lf 15717393957) (lf 15717393957)) (node (lf 56994505) (lf 6202088480577544) (lf 56994505) (lf 56994505)) (node (lf 130687) (lf 7331292299425840) (lf 130687) (lf 130687))) (node (node (lf 8139287) (lf 13763241586704) (lf 8139287) (lf 8139287)) (node (lf 11197297449262110) (lf 7471889933956126) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 58987) (lf 8174063136557068) (lf 58987) (lf 58987)) (lf 212253)) (node (node (lf 5298136284355380230) (lf 7262018771392528) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 31329718921) (lf 7471892081439790) (lf 31329718921) (lf 31329718921)) (node (lf 29152811) (lf 6274245542300692) (lf 29152811) (lf 29152811)) (lf 211277))))) (node (node (node (node (node (lf 5637) (lf 221517) (lf 5637) (lf 5637)) (node (lf 30915776162) (lf 8881049655355408) (lf 30915776162) (lf 30915776162)) (node (lf 8177645701663880) (lf 8880229048160302) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248619) (lf 8385307883359252) (lf 62248619) (lf 62248619))) (node (node (lf 4758337233296296964) (lf 26210226192) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14914706987) (lf 34124360728) (lf 14914706987) (lf 14914706987)) (node (lf 28105874121) (lf 8950876160432200) (lf 28105874121) (lf 28105874121)) (node (lf 16807938645) (lf 9023439096567844) (lf 16807938645) (lf 16807938645))) (node (node (lf 7259959083474566) (lf 51144744) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 15717386773) (lf 30089963548) (lf 15717386773) (lf 15717386773)) (node (lf 47691) (lf 6624850704607240) (lf 47691) (lf 47691)) (node (lf 6886012573489609790) (lf 9020142172272688) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 21246059654) (lf 17474107486224) (lf 21246059654) (lf 21246059654)) (node (lf 66944687) (lf 8880226900676638) (lf 66944687) (lf 66944687)) (node (lf 117443) (lf 6626088192068620) (lf 117443) (lf 117443)) (lf 217375))) (node (node (node (lf 99975) (lf 215387) (lf 99975) (lf 99975)) (node (lf 10492234943714850) (lf 33855387672) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 5984585725245949964) (lf 8954171205679150) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 33349199) (lf 8597238751192084) (lf 33349199) (lf 33349199))) (node (node (lf 37558923) (lf 25007256600) (lf 37558923) (lf 37558923)) (node (lf 32124526223) (lf 15420836846616) (lf 32124526223) (lf 32124526223)) (node (lf 42515) (lf 8952251355283534) (lf 42515) (lf 42515)) (node (lf 66973427) (lf 8386134933005350) (lf 66973427) (lf 66973427))) (node (node (lf 21242381) (lf 34142485556) (lf 21242381) (lf 21242381)) (node (lf 5660817894048293930) (lf 17342305170460) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 104091) (lf 6626774849970184) (lf 104091) (lf 104091)) (node (lf 33880673) (lf 9020142440708146) (lf 33880673) (lf 33880673))) (node (node (lf 16005653) (lf 10877018323984) (lf 16005653) (lf 16005653)) (node (lf 101059) (lf 12805191785512) (lf 101059) (lf 101059)) (node (lf 28625477) (lf 8316449893414924) (lf 28625477) (lf 28625477)) (lf 203051))) (node (node (node (lf 18106885) (lf 205711) (lf 18106885) (lf 18106885)) (node (lf 62215821) (lf 26862440472) (lf 62215821) (lf 62215821)) (node (lf 106063) (lf 15421642156084) (lf 106063) (lf 106063)) (node (lf 29153897) (lf 8390118246766612) (lf 29153897) (lf 29153897))) (node (node (lf 9434638162336260) (lf 26218093596) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 6589010449) (lf 14177439071260) (lf 6589010449) (lf 6589010449)) (node (lf 45639) (lf 15346766466084) (lf 45639) (lf 45639)) (node (lf 128635) (lf 8601226896791590) (lf 128635) (lf 128635))) (node (node (lf 14313150027912) (lf 14045667956808) (lf 14313150027912) (lf 14313150027912)) (node (lf 8809175004828826) (lf 17482429013020) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 66437853) (lf 9020274242518024) (lf 66437853) (lf 66437853)) (node (lf 209815) (lf 8177093236006972) (lf 209815) (lf 209815))) (node (node (lf 25443869) (lf 17474107494416) (lf 25443869) (lf 25443869)) (node (lf 20746823) (lf 17479744648232) (lf 20746823) (lf 20746823)) (node (lf 29151847) (lf 6626088460504078) (lf 29151847) (lf 29151847)) (lf 210231))) (node (node (node (lf 37556871) (lf 217469) (lf 37556871) (lf 37556871)) (node (lf 16243075664012) (lf 17478134029336) (lf 16243075664012) (lf 16243075664012)) (node (lf 107089) (lf 17483234322486) (lf 107089) (lf 107089)) (node (lf 33870417) (lf 6626916047021092) (lf 33870417) (lf 33870417))) (node (node (lf 4866635141830415366) (lf 30089971228) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5516420955041973266) (lf 23367539740) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 126687) (lf 14526165583932) (lf 126687) (lf 126687)) (node (lf 16807942717) (lf 8175853869497386) (lf 16807942717) (lf 16807942717))) (node (node (lf 11415071237) (lf 17347424090208) (lf 11415071237) (lf 11415071237)) (node (lf 8471211567) (lf 8878440194268190) (lf 8471211567) (lf 8471211567)) (node (lf 9022690991124688) (lf 6202638773266444) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 204047) (lf 8390123883911230) (lf 204047) (lf 204047))) (node (node (lf 91811) (lf 14587878468624) (lf 91811) (lf 91811)) (node (lf 5912387943877871624) (lf 14179586566190) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27577929) (lf 8386956345506830) (lf 27577929) (lf 27577929)) (lf 209815)))) (node (node (node (node (lf 9735) (lf 218447) (lf 9735) (lf 9735)) (node (lf 6587436581) (lf 8954167179147280) (lf 6587436581) (lf 6587436581)) (node (lf 20223499) (lf 7895341500241966) (lf 20223499) (lf 20223499)) (node (lf 61707947) (lf 8596688995374100) (lf 61707947) (lf 61707947))) (node (node (lf 13763258682500) (lf 17480957361168) (lf 13763258682500) (lf 13763258682500)) (node (lf 14910508559) (lf 14593515615256) (lf 14910508559) (lf 14910508559)) (node (lf 28105872017) (lf 8881881805275208) (lf 28105872017) (lf 28105872017)) (node (lf 6705727163172169780) (lf 9018903879504934) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 4464141) (lf 26218097710) (lf 4464141) (lf 4464141)) (node (lf 7395364375) (lf 26862447644) (lf 7395364375) (lf 7395364375)) (node (lf 6237280849675981850) (lf 6203737748031496) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34560925375) (lf 9020691928090672) (lf 34560925375) (lf 34560925375))) (node (node (lf 8141339) (lf 19340998672) (lf 8141339) (lf 8141339)) (node (lf 34275686047) (lf 8950870523287582) (lf 34275686047) (lf 34275686047)) (node (lf 118467) (lf 6274931663331340) (lf 118467) (lf 118467)) (lf 199973))) (node (node (node (lf 83603) (lf 207763) (lf 83603) (lf 83603)) (node (lf 49110699) (lf 21220047896) (lf 49110699) (lf 49110699)) (node (lf 31863445189) (lf 33855401012) (lf 31863445189) (lf 31863445189)) (node (lf 17074789935) (lf 8175713477752852) (lf 17074789935) (lf 17074789935))) (node (node (lf 53288587) (lf 27700010008) (lf 53288587) (lf 53288587)) (node (lf 25681548943) (lf 17345794844696) (lf 25681548943) (lf 25681548943)) (node (lf 108179) (lf 8954176305952852) (lf 108179) (lf 108179)) (node (lf 67497705) (lf 7331290957248550) (lf 67497705) (lf 67497705))) (node (node (lf 10884489737) (lf 28496930870) (lf 10884489737) (lf 10884489737)) (node (lf 5660817893911712794) (lf 14595394670620) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 25475669) (lf 6697281033626632) (lf 25475669) (lf 25475669)) (node (lf 131839) (lf 8177091893829682) (lf 131839) (lf 131839))) (node (node (lf 81439) (lf 7469963909544976) (lf 81439) (lf 81439)) (node (lf 11428729413) (lf 17478134029352) (lf 11428729413) (lf 11428729413)) (node (lf 26511909) (lf 9020274779388940) (lf 26511909) (lf 26511909)) (lf 216367))) (node (node (node (lf 51712645) (lf 218023) (lf 51712645) (lf 51712645)) (node (lf 49635981) (lf 30089957400) (lf 49635981) (lf 49635981)) (node (lf 6020685853485730830) (lf 17484844941364) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33873513) (lf 9023986704902164) (lf 33873513) (lf 33873513))) (node (node (lf 53813901) (lf 42757148) (lf 53813901) (lf 53813901)) (node (lf 20897309675536) (lf 17475986537500) (lf 20897309675536) (lf 20897309675536)) (node (lf 61011) (lf 15972892200996) (lf 61011) (lf 61011)) (node (lf 66976507) (lf 9019316733239338) (lf 66976507) (lf 66976507))) (node (node (lf 14317311563912) (lf 14595952257100) (lf 14317311563912) (lf 14317311563912)) (node (lf 16793237045) (lf 17347405463580) (lf 16793237045) (lf 16793237045)) (node (lf 17347430951116) (lf 8388192490790920) (lf 17347430951116) (lf 17347430951116)) (node (lf 200969) (lf 8319479992864828) (lf 200969) (lf 200969))) (node (node (lf 7614993) (lf 7189588442373136) (lf 7614993) (lf 7614993)) (node (lf 60658375) (lf 17344721098792) (lf 60658375) (lf 60658375)) (node (lf 27037223) (lf 6274931931766798) (lf 27037223) (lf 27037223)) (lf 219447))) (node (node (node (lf 39657095) (lf 211867) (lf 39657095) (lf 39657095)) (node (lf 6589011471) (lf 27400366104) (lf 6589011471) (lf 6589011471)) (node (lf 13040393801) (lf 8880230658773050) (lf 13040393801) (lf 13040393801)) (node (lf 12956659814027344) (lf 6697971986495524) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 27821153927) (lf 34142485532) (lf 27821153927) (lf 27821153927)) (node (lf 32527697042) (lf 14042147085340) (lf 32527697042) (lf 32527697042)) (node (lf 25473621) (lf 16797532219452) (lf 25473621) (lf 25473621)) (node (lf 6849877879488034876) (lf 6697286402335792) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 39134340) (lf 19334705168) (lf 39134340) (lf 39134340)) (node (lf 17062196783) (lf 14177439082526) (lf 17062196783) (lf 17062196783)) (node (lf 17622443339984) (lf 8172963624921100) (lf 17622443339984) (lf 17622443339984)) (node (lf 205077) (lf 8601373730987116) (lf 205077) (lf 205077))) (node (node (lf 10280713976038404) (lf 7471888054907920) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 31327621829) (lf 13767268133934) (lf 31327621829) (lf 31327621829)) (node (lf 61197001) (lf 6625951826855956) (lf 61197001) (lf 61197001)) (lf 206149)))) (node (node (node (node (lf 69253) (lf 217429) (lf 69253) (lf 69253)) (node (lf 14105727527) (lf 13645848) (lf 14105727527) (lf 14105727527)) (node (lf 8247326714725514) (lf 7895478939196462) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12815647313021004) (lf 8174888844025876) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 26881364612) (lf 26213891096) (lf 26881364612) (lf 26881364612)) (node (lf 25682075307) (lf 14595394670616) (lf 25682075307) (lf 25682075307)) (node (lf 30253879953) (lf 7895895282591820) (lf 30253879953) (lf 30253879953)) (node (lf 66448101) (lf 8174891259944998) (lf 66448101) (lf 66448101))) (node (node (lf 6581132809) (lf 15419380908078) (lf 6581132809) (lf 6581132809)) (node (lf 10915272581735446) (lf 30089964572) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 128733) (lf 8385168833792008) (lf 128733) (lf 128733)) (node (lf 9024756340341950) (lf 8601365677923376) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 41760395) (lf 14038120544272) (lf 41760395) (lf 41760395)) (node (lf 131775) (lf 7895889108576286) (lf 131775) (lf 131775)) (node (lf 120483) (lf 8385994004389900) (lf 120483) (lf 120483)) (lf 208165))) (node (node (node (lf 3412485) (lf 218465) (lf 3412485) (lf 3412485)) (node (lf 49636011) (lf 14589757504536) (lf 49636011) (lf 49636011)) (node (lf 31864494733) (lf 17342305170484) (lf 31864494733) (lf 31864494733)) (node (lf 34288291503) (lf 9020138414176276) (lf 34288291503) (lf 34288291503))) (node (node (lf 10339228171) (lf 30115938328) (lf 10339228171) (lf 10339228171)) (node (lf 32128196263) (lf 17488603052056) (lf 32128196263) (lf 32128196263)) (node (lf 6128138514200037396) (lf 14527762571272) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64344793) (lf 8597928361883686) (lf 64344793) (lf 64344793))) (node (node (lf 23794622089) (lf 33874049078) (lf 23794622089) (lf 23794622089)) (node (lf 25684698795) (lf 14183613110300) (lf 25684698795) (lf 25684698795)) (node (lf 24422989) (lf 7331286930716680) (lf 24422989) (lf 24422989)) (node (lf 67500769) (lf 8175856285416508) (lf 67500769) (lf 67500769))) (node (node (lf 25677344399) (lf 11976528384016) (lf 25677344399) (lf 25677344399)) (node (lf 5840189336935760900) (lf 33855399976) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196965) (lf 6202639041701902) (lf 61196965) (lf 61196965)) (lf 207153))) (node (node (node (lf 43330181) (lf 203659) (lf 43330181) (lf 43330181)) (node (lf 62225061) (lf 23368064024) (lf 62225061) (lf 62225061)) (node (lf 32132931215) (lf 17481623703606) (lf 32132931215) (lf 32132931215)) (node (lf 33873457) (lf 8314941286140964) (lf 33873457) (lf 33873457))) (node (node (lf 6316368399) (lf 27431573532) (lf 6316368399) (lf 6316368399)) (node (lf 90769) (lf 24979722268) (lf 90769) (lf 90769)) (node (lf 6165082517612825622) (lf 15972892725286) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66975475) (lf 6697972791801898) (lf 66975475) (lf 66975475))) (node (node (lf 47000211) (lf 14596229081166) (lf 47000211) (lf 47000211)) (node (lf 21732013667380) (lf 21220053022) (lf 21732013667380) (lf 21732013667380)) (node (lf 48671) (lf 5217064030575628) (lf 48671) (lf 48671)) (node (lf 198925) (lf 8390123615475772) (lf 198925) (lf 198925))) (node (node (lf 19795243184144) (lf 8948807059921936) (lf 19795243184144) (lf 19795243184144)) (node (lf 102985) (lf 17345794844712) (lf 102985) (lf 102985)) (node (lf 61197991) (lf 9019312975142926) (lf 61197991) (lf 61197991)) (lf 215355))) (node (node (node (lf 70153) (lf 219519) (lf 70153) (lf 70153)) (node (lf 14911036967) (lf 33855399960) (lf 14911036967) (lf 14911036967)) (node (lf 13040392777) (lf 7473268081597498) (lf 13040392777) (lf 13040392777)) (node (lf 30729779) (lf 8316453114640420) (lf 30729779) (lf 30729779))) (node (node (lf 23529856651) (lf 13770109259806) (lf 23529856651) (lf 23529856651)) (node (lf 8201201173) (lf 17340694551580) (lf 8201201173) (lf 8201201173)) (node (lf 25473561) (lf 17622165946428) (lf 25473561) (lf 25473561)) (node (lf 9024618900863164) (lf 9019454977500208) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 28493292676) (lf 19340996624) (lf 28493292676) (lf 28493292676)) (node (lf 17062194719) (lf 14589757516830) (lf 17062194719) (lf 17062194719)) (node (lf 51779) (lf 6274107029604364) (lf 51779) (lf 51779)) (lf 217369)) (node (node (lf 30644978820) (lf 7191375148781584) (lf 30644978820) (lf 30644978820)) (node (lf 31329723081) (lf 15416541867054) (lf 31329723081) (lf 31329723081)) (node (lf 32299627) (lf 8596276678510612) (lf 32299627) (lf 32299627)) (lf 214345)))) (node (node (node (node (lf 99973) (lf 213335) (lf 99973) (lf 99973)) (node (lf 14103628297) (lf 27400353816) (lf 14103628297) (lf 14103628297)) (node (lf 14651005453) (lf 8881053681887278) (lf 14651005453) (lf 14651005453)) (node (lf 17349179197644) (lf 9019313780449300) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 7085579) (lf 42756120) (lf 7085579) (lf 7085579)) (node (lf 23802498703) (lf 15420568410136) (lf 23802498703) (lf 23802498703)) (node (lf 15421268398224) (lf 8954175232211020) (lf 15421268398224) (lf 15421268398224)) (node (lf 33353271) (lf 9019316196368422) (lf 33353271) (lf 33353271))) (node (node (lf 4463113) (lf 26221245492) (lf 4463113) (lf 4463113)) (node (lf 8471737899) (lf 14043757704220) (lf 8471737899) (lf 8471737899)) (node (lf 108235) (lf 8174200038640648) (lf 108235) (lf 108235)) (node (lf 131713) (lf 8175717504284722) (lf 131713) (lf 131713))) (node (node (lf 12803069781130) (lf 17336668010512) (lf 12803069781130) (lf 12803069781130)) (node (lf 34409642160) (lf 8952244912832542) (lf 34409642160) (lf 34409642160)) (node (lf 28627557) (lf 8315762698642444) (lf 28627557) (lf 28627557)) (lf 204071))) (node (node (node (lf 9705989) (lf 207203) (lf 9705989) (lf 9705989)) (node (lf 44911245) (lf 23365963800) (lf 44911245) (lf 44911245)) (node (lf 8317833031813260) (lf 17344721098804) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 16455422287022) (lf 9020275853130772) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 4830534739116168196) (lf 26213891100) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 8386960926004390) (lf 21220572188) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 7755433910044820) (lf 14525079779342) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 131817) (lf 9020278269049894) (lf 131817) (lf 131817))) (node (node (lf 28089588361) (lf 15418170064954) (lf 28089588361) (lf 28089588361)) (node (lf 25145726619) (lf 17482160576540) (lf 25145726619) (lf 25145726619)) (node (lf 24418845) (lf 8597924335351816) (lf 24418845) (lf 24418845)) (node (lf 201987) (lf 7331843665856572) (lf 201987) (lf 201987))) (node (node (lf 15281266961550) (lf 14038120550416) (lf 15281266961550) (lf 15281266961550)) (node (lf 7473132551373956) (lf 13768878748712) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342725) (lf 6696319766251534) (lf 64342725) (lf 64342725)) (lf 205107))) (node (node (node (lf 3936775) (lf 211325) (lf 3936775) (lf 3936775)) (node (lf 16243075667108) (lf 14179586563096) (lf 16243075667108) (lf 16243075667108)) (node (lf 7825252091006094) (lf 17482160576566) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 28627505) (lf 8174890991509540) (lf 28627505) (lf 28627505))) (node (node (lf 10611334663) (lf 28476212764) (lf 10611334663) (lf 10611334663)) (node (lf 15450533427) (lf 28476198940) (lf 15450533427) (lf 15450533427)) (node (lf 108231) (lf 17620552187952) (lf 108231) (lf 108231)) (node (lf 65918651) (lf 8316453919946794) (lf 65918651) (lf 65918651))) (node (node (lf 11415071251) (lf 15421668114516) (lf 11415071251) (lf 11415071251)) (node (lf 66419387) (lf 17338547064862) (lf 66419387) (lf 66419387)) (node (lf 114335) (lf 6624438924614668) (lf 114335) (lf 114335)) (node (lf 206093) (lf 9023992073611324) (lf 206093) (lf 206093))) (node (node (lf 26147) (lf 14587878467600) (lf 26147) (lf 26147)) (node (lf 14114132489) (lf 23368067118) (lf 14114132489) (lf 14114132489)) (node (lf 64868007) (lf 7331287736023054) (lf 64868007) (lf 64868007)) (lf 203069))) (node (node (node (lf 9808654857) (lf 21915252752) (lf 9808654857) (lf 9808654857)) (node (lf 8468059687) (lf 27400367128) (lf 8468059687) (lf 8468059687)) (node (lf 21273105) (lf 8951424037201978) (lf 21273105) (lf 21273105)) (node (lf 8813030826419378) (lf 8386959298296868) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 27829026447) (lf 17339227109406) (lf 27829026447) (lf 27829026447)) (node (lf 15717393941) (lf 26862446620) (lf 15717393941) (lf 15717393941)) (node (lf 111317) (lf 6624300948789256) (lf 111317) (lf 111317)) (node (lf 17347436095) (lf 8175717235849264) (lf 17347436095) (lf 17347436095))) (node (node (lf 14430743) (lf 14038120542224) (lf 14430743) (lf 14430743)) (node (lf 50165423) (lf 7894102402167838) (lf 50165423) (lf 50165423)) (node (lf 6381115388755739682) (lf 8314800625960972) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 215325)) (node (node (lf 5299825684777029154) (lf 7895337473710096) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8177645701663940) (lf 7894104549651502) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28087851) (lf 6626089265810452) (lf 28087851) (lf 28087851)) (lf 212301))))) (node (node (node (node (node (lf 9733) (lf 210255) (lf 9733) (lf 9733)) (node (lf 15828877395078) (lf 8951418400057360) (lf 15828877395078) (lf 15828877395078)) (node (lf 8177645701662856) (lf 8950597792862254) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65920747) (lf 8596414117465108) (lf 65920747) (lf 65920747))) (node (node (lf 27015844487) (lf 14044983498768) (lf 27015844487) (lf 27015844487)) (node (lf 14910510607) (lf 13768878748696) (lf 14910510607) (lf 14910510607)) (node (lf 30253883085) (lf 8951013599386696) (lf 30253883085) (lf 30253883085)) (node (lf 16807930421) (lf 9023576535522340) (lf 16807930421) (lf 16807930421))) (node (node (lf 7259959083209862) (lf 27700010024) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10844766129644564) (lf 33855399964) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 63069) (lf 6695219449309192) (lf 63069) (lf 63069)) (node (lf 6885977045520137278) (lf 8316592164207664) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 6564361) (lf 10877012555792) (lf 6564361) (lf 6564361)) (node (lf 66944671) (lf 8950595645378590) (lf 66944671) (lf 66944671)) (node (lf 117411) (lf 8314938064915468) (lf 117411) (lf 117411)) (lf 218399))) (node (node (node (lf 75403) (lf 217435) (lf 75403) (lf 75403)) (node (lf 10492233332311050) (lf 34124347416) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5984586550283113484) (lf 24979729460) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33349167) (lf 9019451219403796) (lf 33349167) (lf 33349167))) (node (node (lf 40704651) (lf 26221245464) (lf 40704651) (lf 40704651)) (node (lf 25681548967) (lf 17344989535256) (lf 25681548967) (lf 25681548967)) (node (lf 109267) (lf 8954175500646478) (lf 109267) (lf 109267)) (node (lf 66973415) (lf 9019453635322918) (lf 66973415) (lf 66973415))) (node (node (lf 10884489741) (lf 26894700598) (lf 10884489741) (lf 10884489741)) (node (lf 5660817894048293914) (lf 17479744648220) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128667) (lf 7330462296989704) (lf 128667) (lf 128667)) (node (lf 67501821) (lf 7331430006815794) (lf 67501821) (lf 67501821))) (node (node (lf 16005645) (lf 10877018848272) (lf 16005645) (lf 16005645)) (node (lf 102083) (lf 13767268129832) (lf 102083) (lf 102083)) (node (lf 28625445) (lf 9020137340434444) (lf 28625445) (lf 28625445)) (lf 204075))) (node (node (node (lf 37032581) (lf 211313) (lf 37032581) (lf 37032581)) (node (lf 49636005) (lf 27400359960) (lf 49636005) (lf 49636005)) (node (lf 6020685853485732934) (lf 17345794844724) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33873517) (lf 8601224480872468) (lf 33873517) (lf 33873517))) (node (node (lf 38083211) (lf 42756124) (lf 38083211) (lf 38083211)) (node (lf 12869161) (lf 14589757504540) (lf 12869161) (lf 12869161)) (node (lf 61017) (lf 15348108648484) (lf 61017) (lf 61017)) (node (lf 33356411) (lf 9023439365003302) (lf 33356411) (lf 33356411))) (node (node (lf 7330463521249416) (lf 14595423774792) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8809037429298330) (lf 15421642156060) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 58043085) (lf 7331836686534664) (lf 58043085) (lf 58043085)) (node (lf 220075) (lf 8317830725410876) (lf 220075) (lf 220075))) (node (node (lf 8139281) (lf 11976529959952) (lf 8139281) (lf 8139281)) (node (lf 27038279) (lf 14595394670632) (lf 27038279) (lf 27038279)) (node (lf 27577895) (lf 8314938333350926) (lf 27577895) (lf 27577895)) (lf 213303))) (node (node (node (lf 39654023) (lf 219517) (lf 39654023) (lf 39654023)) (node (lf 89647) (lf 14182424) (lf 89647) (lf 89647)) (node (lf 10892384841) (lf 17347405463606) (lf 10892384841) (lf 10892384841)) (node (lf 33870385) (lf 6697284791723044) (lf 33870385) (lf 33870385))) (node (node (lf 21378702987) (lf 30115938332) (lf 21378702987) (lf 21378702987)) (node (lf 32664020627) (lf 23368064028) (lf 32664020627) (lf 32664020627)) (node (lf 102039) (lf 15350799304764) (lf 102039) (lf 102039)) (node (lf 6849983639570143324) (lf 8316591358901290) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 11422413333) (lf 17484854656096) (lf 11422413333) (lf 11422413333)) (node (lf 8471211551) (lf 12803044304926) (lf 8471211551) (lf 8471211551)) (node (lf 15491736383696) (lf 6273007517968396) (lf 15491736383696) (lf 15491736383696)) (node (lf 206095) (lf 9023580025183294) (lf 206095) (lf 206095))) (node (node (lf 13569905189) (lf 15412515335184) (lf 13569905189) (lf 13569905189)) (node (lf 31325523653) (lf 14591904999470) (lf 31325523653) (lf 31325523653)) (node (lf 27577897) (lf 9023573582732302) (lf 27577897) (lf 27577897)) (lf 222127)))) (node (node (node (node (lf 9739) (lf 211285) (lf 9739) (lf 9739)) (node (lf 5513169417) (lf 21214279704) (lf 5513169417) (lf 5513169417)) (node (lf 5948486421909898250) (lf 8880503926069294) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 121453) (lf 6274932737073172) (lf 121453) (lf 121453))) (node (node (lf 13763258682500) (lf 42743832) (lf 13763258682500) (lf 13763258682500)) (node (lf 5444222897855681574) (lf 15418152481816) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 30253883025) (lf 8954174695340104) (lf 30253883025) (lf 30253883025)) (node (lf 66448115) (lf 6274935152992294) (lf 66448115) (lf 66448115))) (node (node (lf 6581132813) (lf 14044991363118) (lf 6581132813) (lf 6581132813)) (node (lf 8470154775) (lf 27400367132) (lf 8470154775) (lf 8470154775)) (node (lf 114397) (lf 6625950216243208) (lf 114397) (lf 114397)) (node (lf 34291445487) (lf 8177091625394224) (lf 34291445487) (lf 34291445487))) (node (node (lf 15481371) (lf 19341522960) (lf 15481371) (lf 15481371)) (node (lf 17480431525022) (lf 7473264323501086) (lf 17480431525022) (lf 17480431525022)) (node (lf 118435) (lf 6626775386841100) (lf 118435) (lf 118435)) (lf 202021))) (node (node (node (lf 99987) (lf 211297) (lf 99987) (lf 99987)) (node (lf 49108619) (lf 21220572184) (lf 49108619) (lf 49108619)) (node (lf 29717011141) (lf 13768878748724) (lf 29717011141) (lf 29717011141)) (node (lf 34288293583) (lf 8316450967156756) (lf 34288293583) (lf 34288293583))) (node (node (lf 44906123) (lf 28496930840) (lf 44906123) (lf 44906123)) (node (lf 32128196267) (lf 17483234322456) (lf 32128196267) (lf 32128196267)) (node (lf 109141) (lf 8954177916565600) (lf 109141) (lf 109141)) (node (lf 126697) (lf 8175715893671974) (lf 126697) (lf 126697))) (node (node (lf 19499129481) (lf 28505319478) (lf 19499129481) (lf 19499129481)) (node (lf 25685227187) (lf 15420031537180) (lf 25685227187) (lf 25685227187)) (node (lf 25475661) (lf 7330599735944200) (lf 25475661) (lf 25475661)) (node (lf 67501793) (lf 9023166097707058) (lf 67501793) (lf 67501793))) (node (node (lf 16530959) (lf 7892176377756688) (lf 16530959) (lf 16530959)) (node (lf 13576213061) (lf 14182440) (lf 13576213061) (lf 13576213061)) (node (lf 62247653) (lf 8390117173024780) (lf 62247653) (lf 62247653)) (lf 198961))) (node (node (node (lf 39131781) (lf 219505) (lf 39131781) (lf 39131781)) (node (lf 62225073) (lf 33855393816) (lf 62225073) (lf 62225073)) (node (lf 32132931275) (lf 17488603052084) (lf 32132931275) (lf 32132931275)) (node (lf 29151825) (lf 6203878945082404) (lf 29151825) (lf 29151825))) (node (node (lf 53811845) (lf 51145756) (lf 53811845) (lf 53811845)) (node (lf 90799) (lf 23365963804) (lf 90799) (lf 90799)) (node (lf 60999) (lf 15348109172774) (lf 60999) (lf 60999)) (node (lf 66451187) (lf 6626916852327466) (lf 66451187) (lf 66451187))) (node (node (lf 75283) (lf 14595960645708) (lf 75283) (lf 75283)) (node (lf 16793237021) (lf 17484844941340) (lf 16793237021) (lf 16793237021)) (node (lf 49759) (lf 8599298724896776) (lf 49759) (lf 49759)) (node (lf 201993) (lf 8389848737566780) (lf 201993) (lf 201993))) (node (node (lf 25442841) (lf 7471063421180944) (lf 25442841) (lf 25442841)) (node (lf 60661447) (lf 17482160576552) (lf 60661447) (lf 60661447)) (node (lf 62771943) (lf 6626775655276558) (lf 62771943) (lf 62771943)) (lf 220471))) (node (node (node (lf 43851399) (lf 213375) (lf 43851399) (lf 43851399)) (node (lf 14911036971) (lf 27669325848) (lf 14911036971) (lf 14911036971)) (node (lf 21274185) (lf 8950599403475002) (lf 21274185) (lf 21274185)) (node (lf 12956659814015024) (lf 6909078220601380) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 23529857679) (lf 11979107884062) (lf 23529857679) (lf 23529857679)) (node (lf 16655124874386) (lf 14179586563100) (lf 16655124874386) (lf 16655124874386)) (node (lf 23374409) (lf 17617452574268) (lf 23374409) (lf 23374409)) (node (lf 34021432029) (lf 8175030041076784) (lf 34021432029) (lf 34021432029))) (node (node (lf 28493292676) (lf 10877012553744) (lf 28493292676) (lf 28493292676)) (node (lf 17062196767) (lf 15414394382366) (lf 17062196767) (lf 17062196767)) (node (lf 52837) (lf 8313701114325004) (lf 52837) (lf 52837)) (node (lf 206101) (lf 9023586199198828) (lf 206101) (lf 206101))) (node (node (lf 5263726380768838660) (lf 7894100523119632) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 28104297097) (lf 14042147089454) (lf 28104297097) (lf 28104297097)) (node (lf 31333140680) (lf 7329639273875476) (lf 31333140680) (lf 31333140680)) (lf 209221)))) (node (node (node (node (lf 71301) (lf 218453) (lf 71301) (lf 71301)) (node (lf 14103629321) (lf 14170136) (lf 14103629321) (lf 14103629321)) (node (lf 105037) (lf 8880641365023790) (lf 105037) (lf 105037)) (node (lf 66444011) (lf 8315626333429780) (lf 66444011) (lf 66444011))) (node (node (lf 71179) (lf 51138584) (lf 71179) (lf 71179)) (node (lf 23802500751) (lf 17344184225816) (lf 23802500751) (lf 23802500751)) (node (lf 15421268400328) (lf 8881057708419148) (lf 15421268400328) (lf 15421268400328)) (node (lf 66448085) (lf 8315628749348902) (lf 66448085) (lf 66448085))) (node (node (lf 10876100105) (lf 17343526271022) (lf 10876100105) (lf 10876100105)) (node (lf 10915272581729302) (lf 33855400988) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 113307) (lf 6203875186985992) (lf 113307) (lf 113307)) (node (lf 9024756338244798) (lf 9023578146135088) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 49102491) (lf 14175560022032) (lf 49102491) (lf 49102491)) (node (lf 96945) (lf 8881051534403614) (lf 96945) (lf 96945)) (node (lf 124611) (lf 9019312706707468) (lf 124611) (lf 124611)) (lf 197927))) (node (node (node (lf 9703941) (lf 220075) (lf 9703941) (lf 9703941)) (node (lf 46487181) (lf 15414394371096) (lf 46487181) (lf 46487181)) (node (lf 31867640517) (lf 17479744648244) (lf 31867640517) (lf 31867640517)) (node (lf 34288279215) (lf 8316588406111252) (lf 34288279215) (lf 34288279215))) (node (node (lf 10339228165) (lf 33874049048) (lf 10339228165) (lf 10339228165)) (node (lf 32123997839) (lf 21216902172) (lf 32123997839) (lf 32123997839)) (node (lf 6128983214411523092) (lf 15352396292104) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 125673) (lf 9020140830095398) (lf 125673) (lf 125673))) (node (node (lf 28089589385) (lf 34142485558) (lf 28089589385) (lf 28089589385)) (node (lf 25684698779) (lf 14595931543580) (lf 25684698779) (lf 25684698779)) (node (lf 32815701) (lf 8175711867140104) (lf 32815701) (lf 32815701)) (node (lf 131809) (lf 8316593774820412) (lf 131809) (lf 131809))) (node (node (lf 15277104901262) (lf 19341004816) (lf 15277104901262) (lf 15277104901262)) (node (lf 28642218693) (lf 24979729448) (lf 28642218693) (lf 28642218693)) (node (lf 64346853) (lf 6203738553337870) (lf 64346853) (lf 64346853)) (lf 197939))) (node (node (node (lf 51718789) (lf 215971) (lf 51718789) (lf 51718789)) (node (lf 62212749) (lf 12805191785496) (lf 62212749) (lf 62212749)) (node (lf 32132404879) (lf 14595931543606) (lf 32132404879) (lf 32132404879)) (node (lf 29139505) (lf 8385310030842916) (lf 29139505) (lf 29139505))) (node (node (lf 10611335695) (lf 27700010012) (lf 10611335695) (lf 10611335695)) (node (lf 91699) (lf 26862440476) (lf 91699) (lf 91699)) (node (lf 111303) (lf 14525088692272) (lf 111303) (lf 111303)) (node (lf 66975467) (lf 6909079025907754) (lf 66975467) (lf 66975467))) (node (node (lf 47001235) (lf 15420862808142) (lf 47001235) (lf 47001235)) (node (lf 11126790997698588) (lf 21220577310) (lf 11126790997698588) (lf 11126790997698588)) (node (lf 115423) (lf 5780013988191244) (lf 115423) (lf 115423)) (node (lf 199949) (lf 9023442317793340) (lf 199949) (lf 199949))) (node (node (lf 18979) (lf 19341535248) (lf 18979) (lf 18979)) (node (lf 14114132549) (lf 17347405463592) (lf 14114132549) (lf 14114132549)) (node (lf 64872167) (lf 6626913094231054) (lf 64872167) (lf 64872167)) (lf 219451))) (node (node (node (lf 5509489161) (lf 221567) (lf 5509489161) (lf 5509489161)) (node (lf 8468585999) (lf 34124359704) (lf 8468585999) (lf 8468585999)) (node (lf 21273161) (lf 8951011720338490) (lf 21273161) (lf 21273161)) (node (lf 64349875) (lf 8386821859342372) (lf 64349875) (lf 64349875))) (node (node (lf 27824823947) (lf 14044987168798) (lf 27824823947) (lf 27824823947)) (node (lf 15719492147) (lf 17478134029340) (lf 15719492147) (lf 15719492147)) (node (lf 23368217) (lf 17623895038035) (lf 23368217) (lf 23368217)) (node (lf 9024618898766012) (lf 6697973597108272) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 55650948) (lf 19341520912) (lf 55650948) (lf 55650948)) (node (lf 17062190623) (lf 15414394383390) (lf 17062190623) (lf 17062190623)) (node (lf 54887) (lf 6625950753114124) (lf 54887) (lf 54887)) (lf 218393)) (node (node (lf 85543) (lf 7261743893483536) (lf 85543) (lf 85543)) (node (lf 29180138121) (lf 17340694555694) (lf 29180138121) (lf 29180138121)) (node (lf 28628555) (lf 9018489146722324) (lf 28628555) (lf 28628555)) (lf 216393)))) (node (node (node (node (lf 71303) (lf 214359) (lf 71303) (lf 71303)) (node (lf 14105727497) (lf 27669313560) (lf 14105727497) (lf 14105727497)) (node (lf 14649952781) (lf 8951422426589230) (lf 14649952781) (lf 14649952781)) (node (lf 122479) (lf 6626913899537428) (lf 122479) (lf 122479))) (node (node (lf 11279883) (lf 51144728) (lf 11279883) (lf 11279883)) (node (lf 32124526247) (lf 17344721098776) (lf 32124526247) (lf 32124526247)) (node (lf 15421267873936) (lf 8881057976854606) (lf 15421267873936) (lf 15421267873936)) (node (lf 126707) (lf 6626916315456550) (lf 126707) (lf 126707))) (node (node (lf 6581131785) (lf 27700010036) (lf 6581131785) (lf 6581131785)) (node (lf 8202774059) (lf 14181197181980) (lf 8202774059) (lf 8202774059)) (node (lf 128723) (lf 8385306272746504) (lf 128723) (lf 128723)) (node (lf 33881725) (lf 8316454993688626) (lf 33881725) (lf 33881725))) (node (node (lf 3899402765) (lf 17474107488272) (lf 3899402765) (lf 3899402765)) (node (lf 35395) (lf 8954169058195486) (lf 35395) (lf 35395)) (node (lf 27576901) (lf 6909074999375884) (lf 27576901) (lf 27576901)) (lf 207143))) (node (node (node (lf 18094597) (lf 199021) (lf 18094597) (lf 18094597)) (node (lf 62215845) (lf 13651992) (lf 62215845) (lf 62215845)) (node (lf 8318658068976780) (lf 17482160576564) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17486886575278) (lf 9020688169994260) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 9434636550935556) (lf 51138588) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8385998717799566) (lf 12803044293660) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8600134121530516) (lf 14521860114452) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 131801) (lf 9021515219640358) (lf 131801) (lf 131801))) (node (node (lf 28097979021) (lf 15419384053818) (lf 28097979021) (lf 28097979021)) (node (lf 6697975103968410) (lf 14596199980060) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 32815645) (lf 9020136803563528) (lf 32815645) (lf 32815645)) (node (lf 203659) (lf 8317006091683900) (lf 203659) (lf 203659))) (node (node (lf 7824008685366414) (lf 14587878461456) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8036082504795268) (lf 14043757704232) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342693) (lf 8174063404992526) (lf 64342693) (lf 64342693)) (lf 214325))) (node (node (node (lf 10228231) (lf 212349) (lf 10228231) (lf 10228231)) (node (lf 16241463478412) (lf 14591904996376) (lf 16241463478412) (lf 16241463478412)) (node (lf 8389164252632206) (lf 17482429013046) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 33872465) (lf 8315628480913444) (lf 33872465) (lf 33872465))) (node (node (lf 10615537167) (lf 28505319452) (lf 10615537167) (lf 10615537167)) (node (lf 5514450355327091730) (lf 30089957404) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 126675) (lf 14525357653042) (lf 126675) (lf 126675)) (node (lf 129661) (lf 8386822664648746) (lf 129661) (lf 129661))) (node (node (lf 11422411283) (lf 17345813477460) (lf 11422411283) (lf 11422411283)) (node (lf 66419387) (lf 17475986542622) (lf 66419387) (lf 66419387)) (node (lf 115297) (lf 6694807669316620) (lf 115297) (lf 115297)) (node (lf 208141) (lf 8387375104821310) (lf 208141) (lf 208141))) (node (node (lf 84643) (lf 15412515334160) (lf 84643) (lf 84643)) (node (lf 5912387943877872708) (lf 12805191788590) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60657319) (lf 8175712672446478) (lf 60657319) (lf 60657319)) (lf 205117))) (node (node (node (lf 4757210232804084740) (lf 26210220048) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6319525391) (lf 28476206104) (lf 6319525391) (lf 6319525391)) (node (lf 25469513) (lf 8881879926227002) (lf 25469513) (lf 25469513)) (node (lf 125557) (lf 9020278000614436) (lf 125557) (lf 125557))) (node (node (lf 6132957785691270) (lf 17343522076702) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8201194005) (lf 27400366108) (lf 8201194005) (lf 8201194005)) (node (lf 59093705) (lf 7327988395808776) (lf 59093705) (lf 59093705)) (node (lf 6886012574028586078) (lf 8316454725253168) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14433815) (lf 14587878453264) (lf 14433815) (lf 14433815)) (node (lf 50165407) (lf 8879264827995166) (lf 50165407) (lf 50165407)) (node (lf 118501) (lf 8596275604768780) (lf 118501) (lf 118501)) (lf 218397)) (node (node (lf 5299825134215644166) (lf 8950868644239376) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 7614145052117128) (lf 8879266975478830) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62773995) (lf 6696458010512404) (lf 62773995) (lf 62773995)) (lf 215373))))) (node (node (node (node (node (lf 34309) (lf 213327) (lf 34309) (lf 34309)) (node (lf 30913938566) (lf 8881874289082384) (lf 30913938566) (lf 30913938566)) (node (lf 20748875) (lf 7262022797924398) (lf 20748875) (lf 20748875)) (node (lf 62772939) (lf 9018626585676820) (lf 62772939) (lf 62772939))) (node (node (lf 27015844485) (lf 15419373043728) (lf 27015844485) (lf 27015844485)) (node (lf 8468057615) (lf 14043757704216) (lf 8468057615) (lf 8468057615)) (node (lf 28105874065) (lf 8881057171548232) (lf 28105874065) (lf 28105874065)) (node (lf 13097123365570612) (lf 9023988852385828) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 74257) (lf 30115938344) (lf 74257) (lf 74257)) (node (lf 10844766129637396) (lf 34124359708) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 63051) (lf 7328538151626760) (lf 63051) (lf 63051)) (node (lf 34560931567) (lf 8386960908909616) (lf 34560931567) (lf 34560931567))) (node (node (lf 9857674860046344) (lf 19337852944) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25684696735) (lf 7473126884546590) (lf 25684696735) (lf 25684696735)) (node (lf 120551) (lf 8385306809617420) (lf 120551) (lf 120551)) (lf 205089))) (node (node (node (lf 83595) (lf 218459) (lf 83595) (lf 83595)) (node (lf 10492234942923786) (lf 21216902168) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5984586550283110412) (lf 28476206132) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 29138479) (lf 6697969839011860) (lf 29138479) (lf 29138479))) (node (node (lf 44898955) (lf 26894700568) (lf 44898955) (lf 44898955)) (node (lf 23533014671) (lf 17482429013016) (lf 23533014671) (lf 23533014671)) (node (lf 108227) (lf 8881883415887956) (lf 108227) (lf 108227)) (node (lf 64875241) (lf 6697972254930982) (lf 64875241) (lf 64875241))) (node (node (lf 12853769) (lf 27431573558) (lf 12853769) (lf 12853769)) (node (lf 5660817894048289818) (lf 14045636759580) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8811378329097370) (lf 8174887233413128) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 67501821) (lf 8316592432643122) (lf 67501821) (lf 67501821))) (node (node (lf 8194894349) (lf 6555170228419600) (lf 8194894349) (lf 8194894349)) (node (lf 104131) (lf 15416541862952) (lf 104131) (lf 104131)) (node (lf 30722629) (lf 8316587332369420) (lf 30722629) (lf 30722629)) (lf 207147))) (node (node (node (lf 39129733) (lf 213361) (lf 39129733) (lf 39129733)) (node (lf 46484109) (lf 27669319704) (lf 46484109) (lf 46484109)) (node (lf 6020121941324106766) (lf 17483234322484) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 29153873) (lf 9023436949084180) (lf 29153873) (lf 29153873))) (node (node (lf 38083205) (lf 17590300) (lf 38083205) (lf 38083205)) (node (lf 12869137) (lf 15414394371100) (lf 12869137) (lf 12869137)) (node (lf 45591) (lf 14525085546532) (lf 45591) (lf 45591)) (node (lf 32831035) (lf 6626779413372970) (lf 32831035) (lf 32831035))) (node (node (lf 14317311564940) (lf 17344202864712) (lf 14317311564940) (lf 14317311564940)) (node (lf 96829) (lf 17345794844700) (lf 96829) (lf 96829)) (node (lf 66435797) (lf 8177086256685064) (lf 66435797) (lf 66435797)) (node (lf 222127) (lf 8388199470112828) (lf 222127) (lf 222127))) (node (node (lf 25443865) (lf 11976530484240) (lf 25443865) (lf 25443865)) (node (lf 19172871) (lf 14595931543592) (lf 19172871) (lf 19172871)) (node (lf 29150759) (lf 9018625780370446) (lf 29150759) (lf 29150759)) (lf 214327))) (node (node (node (lf 43848327) (lf 221565) (lf 43848327) (lf 43848327)) (node (lf 6589011495) (lf 24979728408) (lf 6589011495) (lf 6589011495)) (node (lf 13040393805) (lf 17484844941366) (lf 13040393805) (lf 13040393805)) (node (lf 27566641) (lf 8597240898675748) (lf 27566641) (lf 27566641))) (node (node (lf 27821153931) (lf 33874049052) (lf 27821153931) (lf 27821153931)) (node (lf 25011504274) (lf 12805191785500) (lf 25011504274) (lf 25011504274)) (node (lf 126615) (lf 15971287879740) (lf 126615) (lf 126615)) (node (lf 6849983639570135100) (lf 9020278805920810) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 11422415381) (lf 17484863044704) (lf 11422415381) (lf 11422415381)) (node (lf 17062196791) (lf 13765120649246) (lf 17062196791) (lf 17062196791)) (node (lf 17622443342040) (lf 6624851241478156) (lf 17622443342040) (lf 17622443342040)) (node (lf 198933) (lf 8390124689217604) (lf 198933) (lf 198933))) (node (node (lf 10277415441155076) (lf 17336668023824) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 31327621831) (lf 15416541866030) (lf 31327621831) (lf 31327621831)) (node (lf 27562537) (lf 6203739358644244) (lf 27562537) (lf 27562537)) (lf 198981)))) (node (node (node (node (lf 34323) (lf 212309) (lf 34323) (lf 34323)) (node (lf 14103629349) (lf 10500120) (lf 14103629349) (lf 14103629349)) (node (lf 54368971) (lf 8950872670771246) (lf 54368971) (lf 54368971)) (node (lf 32823915) (lf 6626776460582932) (lf 32823915) (lf 32823915))) (node (node (lf 26879528068) (lf 51132440) (lf 26879528068) (lf 26879528068)) (node (lf 5444222897855679502) (lf 17342305170456) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 28105347729) (lf 7895482965728332) (lf 28105347729) (lf 28105347729)) (node (lf 64349909) (lf 6626778876502054) (lf 64349909) (lf 64349909))) (node (node (lf 10876100109) (lf 14594747181102) (lf 10876100109) (lf 10876100109)) (node (lf 10911423350197270) (lf 27669326876) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 113363) (lf 7329637663262728) (lf 113363) (lf 113363)) (node (lf 34291441343) (lf 8389847126954032) (lf 34291441343) (lf 34291441343))) (node (node (lf 15482395) (lf 12801165244432) (lf 15482395) (lf 15482395)) (node (lf 97981) (lf 8880639217540126) (lf 97981) (lf 97981)) (node (lf 124651) (lf 6697144131543052) (lf 124651) (lf 124651)) (lf 204069))) (node (node (node (lf 6836920372497540) (lf 213345) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8245948290253962) (lf 12803044293656) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31864494789) (lf 14043757704244) (lf 31864494789) (lf 31864494789)) (node (lf 34288293551) (lf 8386819711858708) (lf 34288293551) (lf 34288293551))) (node (node (lf 53302923) (lf 28505319448) (lf 53302923) (lf 53302923)) (node (lf 32123999887) (lf 17347405463576) (lf 32123999887) (lf 32123999887)) (node (lf 15725791765) (lf 15346490689544) (lf 15725791765) (lf 15725791765)) (node (lf 67496681) (lf 8316453383075878) (lf 67496681) (lf 67496681))) (node (node (lf 23794622093) (lf 30107549750) (lf 23794622093) (lf 23794622093)) (node (lf 25416263339) (lf 17344184225820) (lf 25416263339) (lf 25416263339)) (node (lf 32817757) (lf 6697968228399112) (lf 32817757) (lf 32817757)) (node (lf 67500769) (lf 8390122273298482) (lf 67500769) (lf 67500769))) (node (node (lf 5155429569463331854) (lf 8877338803584016) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5840188786643076100) (lf 24979728424) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64344805) (lf 8601223407130636) (lf 64344805) (lf 64344805)) (lf 201009))) (node (node (node (lf 43326085) (lf 202101) (lf 43326085) (lf 43326085)) (node (lf 62218893) (lf 34124353560) (lf 62218893) (lf 62218893)) (node (lf 32132931271) (lf 15418152481846) (lf 32132931271) (lf 32132931271)) (node (lf 29151793) (lf 6626091413294116) (lf 29151793) (lf 29151793))) (node (node (lf 14038137640068) (lf 25007256604) (lf 14038137640068) (lf 14038137640068)) (node (lf 46489233) (lf 13651996) (lf 46489233) (lf 46489233)) (node (lf 36375) (lf 14525086070822) (lf 36375) (lf 36375)) (node (lf 66451179) (lf 6697285597029418) (lf 66451179) (lf 66451179))) (node (node (lf 13380115) (lf 17344739735628) (lf 13380115) (lf 13380115)) (node (lf 16793233949) (lf 17488603052060) (lf 16793233949) (lf 16793233949)) (node (lf 48719) (lf 9021511193108488) (lf 48719) (lf 48719)) (node (lf 206089) (lf 8600954971672636) (lf 206089) (lf 206089))) (node (node (lf 25442833) (lf 7893275889392656) (lf 25442833) (lf 25442833)) (node (lf 54365831) (lf 17344989535272) (lf 54365831) (lf 54365831)) (node (lf 64869095) (lf 6697144399978510) (lf 64869095) (lf 64869095)) (lf 210235))) (node (node (node (lf 43855495) (lf 215423) (lf 43855495) (lf 43855495)) (node (lf 8468586023) (lf 28476205080) (lf 8468586023) (lf 8468586023)) (node (lf 25469519) (lf 7473130642643002) (lf 25469519) (lf 25469519)) (node (lf 12956659812966448) (lf 7331290688813092) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 27824824975) (lf 21918935070) (lf 27824824975) (lf 27824824975)) (node (lf 16655124874386) (lf 14591904996380) (lf 16655124874386) (lf 16655124874386)) (node (lf 23374361) (lf 17620555333692) (lf 23374361) (lf 23374361)) (node (lf 9024618900871388) (lf 8315767530480688) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 55650962) (lf 19337850896) (lf 55650962) (lf 55650962)) (node (lf 8470158879) (lf 17338547071006) (lf 8470158879) (lf 8470158879)) (node (lf 54885) (lf 9017388561344524) (lf 54885) (lf 54885)) (lf 211225)) (node (node (lf 10280715586651140) (lf 8879262948946960) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 31329718981) (lf 14179586567214) (lf 31329718981) (lf 31329718981)) (node (lf 120427) (lf 8174064210298900) (lf 120427) (lf 120427)) (lf 211273)))) (node (node (node (node (lf 75397) (lf 221525) (lf 75397) (lf 75397)) (node (lf 6587435529) (lf 24979716120) (lf 6587435529) (lf 6587435529)) (node (lf 14651005509) (lf 8951010109725742) (lf 14651005509) (lf 14651005509)) (node (lf 66444005) (lf 8385995078131732) (lf 66444005) (lf 66444005))) (node (node (lf 3938827) (lf 23396637720) (lf 3938827) (lf 3938827)) (node (lf 32124526251) (lf 17481623703576) (lf 32124526251) (lf 32124526251)) (node (lf 14390073069712) (lf 8951426453121100) (lf 14390073069712) (lf 14390073069712)) (node (lf 64342741) (lf 8385997494050854) (lf 64342741) (lf 64342741))) (node (node (lf 12853775) (lf 17480965225518) (lf 12853775) (lf 12853775)) (node (lf 95803) (lf 34124360732) (lf 95803) (lf 95803)) (node (lf 128735) (lf 6626087655197704) (lf 128735) (lf 128735)) (node (lf 9024755801373886) (lf 9023990462998576) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 49100435) (lf 14587878455312) (lf 49100435) (lf 49100435)) (node (lf 131773) (lf 8951420279105566) (lf 131773) (lf 131773)) (node (lf 100003) (lf 6626912825795596) (lf 100003) (lf 100003)) (lf 200999))) (node (node (node (lf 18092549) (lf 197987) (lf 18092549) (lf 18092549)) (node (lf 62218923) (lf 17338547059736) (lf 62218923) (lf 62218923)) (node (lf 31863442061) (lf 17344184225844) (lf 31863442061) (lf 31863442061)) (node (lf 17486886587598) (lf 8386957150813204) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10342375949) (lf 34142485528) (lf 10342375949) (lf 10342375949)) (node (lf 32128196239) (lf 11978407427100) (lf 32128196239) (lf 32128196239)) (node (lf 32939281045) (lf 15972884860936) (lf 32939281045) (lf 32939281045)) (node (lf 125657) (lf 8316590822030374) (lf 125657) (lf 125657))) (node (node (lf 28097979023) (lf 14044994508858) (lf 28097979023) (lf 28097979023)) (node (lf 25684694683) (lf 15420568410140) (lf 25684694683) (lf 25684694683)) (node (lf 24422941) (lf 8316449356544008) (lf 24422941) (lf 24422941)) (node (lf 199555) (lf 8386962519522364) (lf 199555) (lf 199555))) (node (node (lf 15281266963606) (lf 19341529104) (lf 15281266963606) (lf 15281266963606)) (node (lf 30791799493) (lf 30089964584) (lf 30791799493) (lf 30791799493)) (node (lf 62245573) (lf 6274107298039822) (lf 62245573) (lf 62245573)) (lf 199987))) (node (node (node (lf 51726981) (lf 199555) (lf 51726981) (lf 51726981)) (node (lf 62225037) (lf 13767268129816) (lf 62225037) (lf 62225037)) (node (lf 32132402831) (lf 15420568410166) (lf 32132402831) (lf 32132402831)) (node (lf 33872489) (lf 9018628733160484) (lf 33872489) (lf 33872489))) (node (node (lf 10615529999) (lf 28476196380) (lf 10615529999) (lf 10615529999)) (node (lf 7933291059) (lf 27400359964) (lf 7933291059) (lf 7933291059)) (node (lf 126681) (lf 15349722413104) (lf 126681) (lf 126681)) (node (lf 66975419) (lf 7331291494119466) (lf 66975419) (lf 66975419))) (node (node (lf 47003283) (lf 17345008171086) (lf 47003283) (lf 47003283)) (node (lf 21732013664284) (lf 12803044298782) (lf 21732013664284) (lf 21732013664284)) (node (lf 114383) (lf 6202226456402956) (lf 114383) (lf 114383)) (node (lf 203021) (lf 8601367288536124) (lf 203021) (lf 203021))) (node (node (lf 20003) (lf 12801165256720) (lf 20003) (lf 20003)) (node (lf 10890807817) (lf 17484844941352) (lf 10890807817) (lf 10890807817)) (node (lf 62770887) (lf 8315762967077902) (lf 62770887) (lf 62770887)) (lf 220475))) (node (node (node (lf 9804456457) (lf 21915250704) (lf 9804456457) (lf 9804456457)) (node (lf 14914708015) (lf 24979729432) (lf 14914708015) (lf 14914708015)) (node (lf 25469517) (lf 7895892866672698) (lf 25469517) (lf 25469517)) (node (lf 64874163) (lf 8597928093448228) (lf 64874163) (lf 64874163))) (node (node (lf 23529856647) (lf 14594742986782) (lf 23529856647) (lf 23529856647)) (node (lf 7126927893) (lf 14182428) (lf 7126927893) (lf 7126927893)) (node (lf 59093717) (lf 5216926054750216) (lf 59093717) (lf 59093717)) (node (lf 9024618093459644) (lf 6909079831214128) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 77335) (lf 12801165242384) (lf 77335) (lf 77335)) (node (lf 11192967450090526) (lf 7190414955148318) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 52803) (lf 6696319497816076) (lf 52803) (lf 52803)) (lf 220441)) (node (node (lf 7394316839) (lf 7472850127589392) (lf 7394316839) (lf 7394316839)) (node (lf 31327621769) (lf 17478134033454) (lf 31327621769) (lf 31327621769)) (node (lf 28628523) (lf 6203876797598740) (lf 28628523) (lf 28628523)) (lf 206155)))) (node (node (node (node (lf 75399) (lf 210267) (lf 75399) (lf 75399)) (node (lf 87595) (lf 28476192792) (lf 87595) (lf 87595)) (node (lf 5984586550283113540) (lf 8881878315614254) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29152847) (lf 6697282644239380) (lf 29152847) (lf 29152847))) (node (node (lf 19668491) (lf 42757144) (lf 19668491) (lf 19668491)) (node (lf 25682075279) (lf 17482160576536) (lf 25682075279) (lf 25682075279)) (node (lf 43603) (lf 8951426721556558) (lf 43603) (lf 43603)) (node (lf 130807) (lf 6697285060158502) (lf 130807) (lf 130807))) (node (node (lf 10876099081) (lf 30107549748) (lf 10876099081) (lf 10876099081)) (node (lf 8471209515) (lf 14593515615260) (lf 8471209515) (lf 8471209515)) (node (lf 108187) (lf 6626362533106696) (lf 108187) (lf 108187)) (node (lf 17347443297) (lf 8386823738390578) (lf 17347443297) (lf 17347443297))) (node (node (lf 8194897421) (lf 10877015178256) (lf 8194897421) (lf 8194897421)) (node (lf 36419) (lf 23367539752) (lf 36419) (lf 36419)) (node (lf 27576869) (lf 7331287467587596) (lf 27576869) (lf 27576869)) (lf 197931))) (node (node (node (lf 9710085) (lf 203117) (lf 9710085) (lf 9710085)) (node (lf 49632909) (lf 14176280) (lf 49632909) (lf 49632909)) (node (lf 8318657665534092) (lf 17344989535284) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 17486885526702) (lf 8600949602963476) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 9434638162336266) (lf 23365961244) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 8386960926004366) (lf 13765120637980) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8599858840176788) (lf 14525081352212) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 119513) (lf 8389845784776742) (lf 119513) (lf 119513))) (node (node (lf 28097979017) (lf 17343529416762) (lf 28097979017) (lf 28097979017)) (node (lf 8809175004832938) (lf 15420836846620) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 59095765) (lf 7331424369671176) (lf 59095765) (lf 59095765)) (node (lf 205711) (lf 8387374836385852) (lf 205711) (lf 205711))) (node (node (lf 8141337) (lf 15412515328016) (lf 8141337) (lf 8141337)) (node (lf 8036632260609156) (lf 14181197181992) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60132005) (lf 8596275873204238) (lf 60132005) (lf 60132005)) (lf 219445))) (node (node (node (lf 10231303) (lf 213919) (lf 10231303) (lf 10231303)) (node (lf 16243075667084) (lf 15416541862936) (lf 16243075667084) (lf 16243075667084)) (node (lf 8389164252630158) (lf 15421642156086) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33872433) (lf 8385997225615396) (lf 33872433) (lf 33872433))) (node (node (lf 4865508142411944966) (lf 30089954844) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 5516420955310679586) (lf 33855393820) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 108183) (lf 14525360274492) (lf 108183) (lf 108183)) (node (lf 17346914925) (lf 8597928898754602) (lf 17346914925) (lf 17346914925))) (node (node (lf 7121154581) (lf 17483252431956) (lf 7121154581) (lf 7121154581)) (node (lf 129725) (lf 11978409008158) (lf 129725) (lf 129725)) (node (lf 33866321) (lf 5780426305054732) (lf 33866321) (lf 33866321)) (node (lf 197903) (lf 8388199738548286) (lf 197903) (lf 197903))) (node (node (lf 85667) (lf 17336668022800) (lf 85667) (lf 85667)) (node (lf 5911824443228325896) (lf 13767268132910) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8671741968485542) (lf 8386818906552334) (lf 8671741968485542) (lf 8671741968485542)) (lf 197951))) (node (node (node (lf 4758336132710927364) (lf 13421542128656) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14910510631) (lf 30089964568) (lf 14910510631) (lf 14910510631)) (node (lf 21271057) (lf 8952248670928954) (lf 21271057) (lf 21271057)) (node (lf 16807945813) (lf 8389845516341284) (lf 16807945813) (lf 16807945813))) (node (node (lf 7259957204161670) (lf 17480961031198) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 15719492133) (lf 27669325852) (lf 15719492133) (lf 15719492133)) (node (lf 115417) (lf 6624438387743752) (lf 115417) (lf 115417)) (node (lf 6886012574028577854) (lf 8386823469955120) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 41758355) (lf 15412515319824) (lf 41758355) (lf 41758355)) (node (lf 66944699) (lf 8949633572697118) (lf 66944699) (lf 66944699)) (node (lf 120549) (lf 9018488072980492) (lf 120549) (lf 120549)) (lf 220445)) (node (node (lf 5299825684776764422) (lf 7895474912664592) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8177095005538440) (lf 8949635720180782) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65919723) (lf 7329776712829972) (lf 65919723) (lf 65919723)) (lf 216397))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32f975f35d9a9d307c62e0a79a1e683807e0ea8446690865e69993f20f38f1a4298fb60d186a11abc29e68782a6683807e3cf8f2a68c83aa2b78aea0fd83fa00480be68086ae18b973e690865e69993f20f68f1a4298fb61a886a60d399fa30784866a4573f0ea84411abcade2f7829e68782a6683807e0aa82ae01283c60ea996a1748b0233a9a9a18183da3c690a63ab8fb67d99a925cf975e1ab9a422fc9a9615b9a7e1b2836e5a95f672f78bee7f4845e69046af0a79a1e01f848612099fa699834e1ab818236e9f657f4cbee2f89a421579a957f3cb527f2cb3e7d19a997f1cb3e7d15fc327c89d17efccee7eecd7e2745fb70a79a1e17c9fb335a9a997e8c0e21035f8b2ee89d13eec3be0a79a1e69993f217885fe6969a9a33a9ee10ccc3320cb805d3bbc3b23ca8f3e0fe80121124ecf09099f93aad0b23aa4eb33d19f823c04e7f2fc9a9539ecb1e31c4e6f0868595378cf2a42b8f5a1654d5f33a9a990d9c36607e4b430eb84ca0fd83fa18480be69f8556680486b08b9a01215c95a2579a8a176c746128c86e1e0448b21a8856293429f3579a9a1289a66378806202780ae02999fa6a29a0e1228dc66a48b721289a663579a9a378802e018809e67e80ae6a280a6683848a3719a9236e834e2d083ba0a78ce23399a5a176862e11e86a26909fa239b429f1289a663579a9a378806202799fa02b9a8a0299a0e1228dc66a4895e0d38b4211e9a420ec8e7a696829e18e82d21718ece42b8f6939ecd5e6a684a26998de200b806202799fa02b9a8a0299a0e1228dc66a4847a7e89a420ee85ce18b9f89122c34e2d0848a69286ae2578fb63ee8e7a39f8ed23ac82d20069f913a3ce8e3bb5f9f0ee8b720f94fb3345882a3ec4def35d9a8d378c3ba7e783e535ccde22898ded355cba610380de0388d7235589d17e4c24205c4fb3256895e1e09a8939bc1320ec8fb23ee8e6e39f8f3e3ac844a0608bde7d9c82a30d4b4f1d18781129cb9a2f644a31229a4a1288b662dc9f91128cd5e6a69f5e6a28b4e1ce83ba0f9847212884a601880a66909fa267e9a9268383b204c8bee20e895e11287663f3cf3e42b8fcd357cd5e7d984726995faf03684097ead0b23d75fa7100840600e8b0e1175f6735784762de847a0ee83e667e9a922d080ae0299a8a21d9a0e20e834e57e4d5f3579a422de83ba1299a667d9862e18e9a5a7d5802e0f95fa3690848a6929f361359fa20369a017d9c4aa67e84a66999a420ec8b7a2d083ba0f980260299a0e7d99fa3690848a69283ba1329f36136840a2ec9a957e2c4aa67e84a669980a668383b27d98b430ee9f8a2d0862e7e783e600b9fa26a68d5e7d5847a1299a5a690863a6995fa30ee9f9e0f980a6683802e7e28b4218b85f61739a597e7cb727e75f936a3908332d9a913a1ce864205f8f42b8f297e2c3b2690847a3579f8e6a64b430ee8b422dc83e6129802e0299a6668386021799f8a6a65f4735a9a8d2d0df5e6a2873a0ee9a923579a9a2d09f927e39a427e783e6018809e02999fa683813220e9f4641e844d7e7da921229a4a2d99f9b32d9a8d7e5dee26835f5f0ee80ae7d75f933579a9a6a48bee6909f8f0ee847269985ea1809a5a68380a60f98b027b84d5f1229a926928cb632f9a8e3579a9d7e2da5a7e1ccea1755f8339e8f313c3d0863c35f7f2fb84457decf2a42b8f597ddc04a11685d97dcc1321105f6f3cb9f6b42c8f417d9c34e04c86a2110907a3ec5f6341e8ea57d6c74602b8b7e1de507b42b8f3d220cf2e42c8f6d21dc8822888875122c3ba124848a12384626a49a6667e9a427d6907a6a29f5f2df83e53add0563ad5f4b3ab8fd34298fd141ec48e67e807a1249a9220e8b461ce848a69984626909f5a04c8bee0ec83ba0f98b022de9a9a3718c2641e907e39b8e7a3cf8fd2113876618b863a2579a5a7d29a0d7d6c1322fb83b20ee802e01880ae0299a8a683873a2d1883a0d381823a98eae39b8e7a3cf8fd2113876618b863a2579a5a6a69f5733a85d97d4d0a63c65f4f2d2807e0f75f4b0a985d97d1cea63f381820b387657d0ce7a41c8af53c0c3b202f84fa0fe42074358f01080c20200e82054fcda1e69985fa68353eb4fa88fe23a93f14fadf424fc88d24fa5f4323d88e264053f34fc88da4f95bdf7d09bde1809ce17d0c5fe1819c557cfc0ba2e283f97cec152301845d3fad0963fa5f3768c9a4a1339a417cccaaa27e89262b25a2310984166885f0b2ab9f097cbc5527c95f2b1f787ca2745f273048c757c8cdb636c8b31202c32601747ff20289aa1ff5f1f1d1896e2dd8781302cc0e3028a4d7c6d05e7c5d0be4074e8b3a290157c4caae1e4881e24188b57c3cda211586ba1a15f0b1e488bd7c1c7922aa891222d5f0336b8e2931fcc121174c7b31f8b0e31e467f0c68692192467b19f8a4a19e5eff15a84117becc2a30b8b317bdc32a0db5ef316b86257bbc2f60b2830d7bada966a48c926925ee70ec850618d84457b8c2a61755edf0ea83d5) (ReplayFast.packedGroup 6 0xb4c006696829e68785e20039a7e18c84ca0ea83de3c490ae3ca8f3e11182d26909a3214a86123459a010f4c3fe0048451003c3d20039a410f4c4120a79a1e149854a692841668c400f104829e68783aa00390a63d18dc6692841668c85661588d0d003c4120019a5a0a79a1e3c6907221583d214c854268c9a961078bf22e39a8e7ec83aa17c8ce600383dd0f4c8563dc8f1a104829e6879a4a10c9a8e0019a5a0a79a1e0ea8d6a6a685f233983de00285c618e83d1104c006696829e68783aa1049a3214c854a15985626909a966808ce23d190a63c6806217c9a9a7f18006696829e687806217c9a9a0ea83d61289ee92d0c3aa3c68f320f580020fc46632e29f45104c3d20019a5a0a79a1e1788b42690829e68780621988f1268090ae15b84126a5400f0038af52d0c006696855a6a58b8e2d08f2a42b8f120019a5a0a79a1e01885e20f4c71e69940630a79a1e0ea83ce0f48062021807e01d8b4a2d49a8a68399fa6a49a9a21b9f1d3b6c09a0174ed31659faa3c54dc71508e7e0a79a1e0ea84ca14f844a04e9a010b4c4ca14882d269044132fc8411355cbfa1304d0f6a59a02338cbf2142813a1124c1f14d8ba67eb466302f84fa0ea8c1e0fe8ada2ba83d21988495307c3aa3ca8f2e42b90b23c48f420f48ade1254783525839e50746ab4c386a70e6937d19dd37e391938119acb9a31c449704e84fa112441313f8b8e3bb434f29f89790b4c29e68783aa30784426a5813a1519a010abcaea0ff40071048d560a79a1e00199fa01d82d26a482ae3ec9a9a2d4834e18b83aa1e08dc60f78f1a4298fb634340070b49a920a79a1e0ab8fb26a68b520d3862e10483aa125846a6999a421e08dc62fb80060f78f123c690ae4298f3e41f8fb61138c261aa812a04e882a680825e067809a0d19a0d001c2d26a4841211a9a422fb82ae3ec9a9a1259a6637187820a79a1e2d4834e18b83c60ea800601f844e6838f467b890a633886a5198d07a3c442d30a79a1e0ab8fb26a68b520d3862e10483c60ea8ed20b4866219d866a6999a4269f87823b68fd60f78f1242b8f3e11081323ee4fd70a79a1e01d8fbb12799f93ecc3c67e14edb14084f63ec9a020369a313b4c2ae370c3c633c85d5357d0563f542d30d38412126846e0b44d0f0d286a91e0c3c60a79a1e17f8d5e17546a74278d0d1a8df8e3c442d31c886850abc29e68782a6683807e0d385ca0ab829a016802e18b83aa659996a3ee9a664fc86a66a483461a89a9a2da8dc236e8da21aa8fb64298f1a3b483de0b48b562568781370c29e687807e0ea8d3235a895a6a382d22cf8eda0f790563c846a30a79a1e01f83aa2d483de3c690a63ed86a11a9c2a60a78fba4fc9a66683834e18b9a1e0ea9f4e3c690a63ed86a66a68dc60d186a91a9c2a60a78fba4fc9a1e0ea9a0e7d38f1a4298fb6699834e18b8d626a78dc21a94fbb1ca84113ecc4ca13d840268c434f1048d56104829e68783c61748cea6a685ce0a99a0e181834d3b3c38e5814d571ca9a65345c0be0ff4d132fb8c250d3cce22c78b020a79a1e0ea8b5201f83de3c790864288f1a4298eae3438d1236e8dc62579a926a28c3620a886e11b99fa690834e12bc1320604413692829e68784121059a320f184326a38ba610380de038803e659996a7ef85d5104da4a0f184ae345862e1049a42355840e0a79a1e2c48bb22e99a966a38b3e3ec4d5718b802600f80da3b59a0233a8ece6a6441369284ae34584120f1996665a85526a58c9e3299a8e3559a9d104c3c61048ed61004fb30f1829e68783aa1368bf21118f464298f1a0f5807e7e54ed70f1803e175465f04e973d104c62e0f1996a2c485ca33a84126a6802603780da6808ece690865e19986763ee9a7e0de84ea0d696bd3b3c29e6878b520ea84d604e84423d190a63c683d218182d66834d170f18ece345803e1734ecf0f18b121744d1712b83c61034c1f2fc9ee512bda4a0f19a3212b84ca1389f3613984de6809a9669f8152304866611744af0a79a1e0ea84ae42b8f1221583d6018807e683896f0a982d5215c29e7f39a1d128cb6a0a79a1e018808601f80766a29a0e67e874625b84a11abc12e086817112bda3269283c612b85ce1758cea6a6829e6878b5218b8f3e0ea8856690865e69985fe0f48f163c690b24298f5e3ed85961ab9a921218ecd215cf3e3ca84461108aea00483f91abc62e0a79a1e0ea9f7e690865e6998dc61a944af3cf9a3269283c60a79a1e0ea802e016829a0ab82aa0a99a0e01f86ae30785d22c08ce233c8cee33a9a9a2d486060f68f1a3c790a6421907e3b590a212b885669984826a48fb23458dbe1cb9a9d3ecd96665a895a2579a8a1df9f2a7e648570a79a1e1818b522159a923718fb230948570a79a1e181807e659996a12199fa0d382d2256895e1e0da8a122878112bc29e687807e0ea86062d483da3c790864288ed63cf9a4a6908eee111844a2e281326a399fa12b9a6612d8856345869a0b444af12b9a92)) (q (ReplayFast.packedGroup 6 0x1e187c125ec9f625e5a1f3cc86293a0c0224158e81683cb5a2cc4ee73fa8ee5680d06a40a59fb6a89a261079a39402d0d6402596b1b8975d25ec94a25e498f263898a18a49732528971424d09642459672ac8e4a34f8e2525ecd2a25e50172ad9ef53e3caa23e58f8e41a90aa40590de2248a0e382575f0fb86293d5d0963d556bf2078a4d3becefa41a90c94fcc6963734fb72ac8e4e3ed50bb2898a2a1a050a32298201427c31e420c62641fc64a41ccf8a419d0be3e8503324f8756258501f3628ae13e1d0d63e14c5f3178fd5404d0d640c89a53f5cd463528b313efd0e23eed0964044fb73658e2519fc5ae19f4f9b2ad87167bd4bbb2a886ea2ee4f7727888fa2b04f732548a4d3dbcba62f64f2b1ad8f293dacab63da49c727189ce3dac6fa7bd497b2a389793d6c1e27c4434f252834d3d2ca822488ac93d0ca4a3794f3f17f9cd13cdc6263ccd0aa3e34f2f3508d3a2cc4f2b3688de53c6cab21c28e26292836d3c2cdaa3698b313bcc9523698cf53bbc50a77f4eeb2ac8dae1c58e313b8c1de22d4e7f252897925cc76a25c4e73252897137dd06a41941270a985cd048c122009812537bcb9a371cb5a2f64d173178c662cc4d0f1b285d21a585ae78c4bbb3128e012e1cfca3e64b8343590d12d0c6fa2bcc32a2ad9ef61a082fe1754ae735887352b8caa234d86e637f465f2aa89f629f865d220c6c679444532aa845121ac792201485742f90b91f1d0c216e89691bcd02237390aa430466316b8609197ce6a2b345c71f185c340785bf42f8fe116ed0aa408452b42e852742f90d9128d01e42f8ee1126cdae34f8ab239586fe389445327f82ad111cb9a38844132528d2e3028b310f5cd1a3498b310f4d06a3c242d342f8ef10abca863978acd018cd8a373401f02183d5006c1023ca90ae3a440173048c71003c3be2ee9fa1002cd427e240070ab801e69284ca0019a5a0a79a1e0ea800a003801668c82d26a384320188f1242b8f3e3da8412171801a5cf83d1104c00e0079a4a0a79a1e0b49a8e10c80623c490ae3cf801668c82ae13283aa2bc844669085523279a950f4da4215388690f2d06a3ba42d3003801668c8ba6002801e69283be0f2400f002801e692800e68c83be0b48ba60f2c40e03688690b4c01e6929a8e0b48cca6a742d30a79a1e0018412696400f0019a5a0a79a1e17c9a9a0079a4a0039a7e13283aa18484160b49a8e2cf8b8a0fd8f2a42b8f120f584a242042d30019fb669640170079a4a0a79a1e1058006696800e69f86120ab84ca0ea80623c490ae3ca8f6a0fc801616e400b0ab801e692800e69f84ca0019a5a0a79a1e0ea800a68082d268c856a1539a966908bf21118f4242c8f5e1658432329975e6a342d318484161658f6242983ca2d0400b0079a4a0039a7e1328006696829e68783aa0029a32184841602f85967de83f1002c006696829e687800a6a782d242983d2104c5f23589a990b4c00a6a7801e69284ca0a79a1e3d882d216543d30079a4a0a79a1e3c680620b4c43237b400b0ab800e69f84ca0019a5a0a79a1e00285f26a682d23d690ae3cf8fbe1979a421549a9637d835a1bc400b0ab801e69284ca0019a5a0a79a1e0ea8ca66a58552690813a5cf8f463d090a642c8f1a3dc8f5e0b49a9a2d48ce60f7800a17142d30079a4a132829e687859610c9f450abc01e0039a7e0019a5a18f9a420ab85527ba9a7e0019a5a18f9a4218c848269942af0039a7e0019a5a18f9a4218c9a660079a4a132829e68783aa68c861210582ae680855e6a58b8e0fd8f2a42b8f120b4847e67e42d30a79a1e105800669683aa01d80620f585f27f242af0079a4a0a79a1e68c84160019a5a0039a7e1848632699863e69084ca0ea80be0fc8f2a3cb90ae42c8f1239c806216c847e67e807604b83d62b98021007c00e69f84ca0019a5a0a79a1e0ea82d26a685f22d48ce6007863e690852a148852e6809a326a580be1848b8e0ff8f2a3cb90ae42c8f123db85c200283dd007c00669682d26a68ce60a79a1e2d485f213283aa659996a1269a420ab9a320ef853a14d84126a59a0204e84523d190a63dc9072171801e2bd8b822e1840e6a380e20378d5a7ee42af1269a420019a5a0b49a9a339829e68785f20039a7e13283aa18485be3dd90863cd8f4a0ab9a021519a962fc8b8e0f442af04e80be0ab8451126c00669682d26a68ce60a79a1e17c800e69f84ca0ea852a148852e6809a326a5861202f8b8e16f88820ff43cb2b88ada0ea8f323dc83f60f285bd0b4c29e687849a7f182d1126c00e69f84ca0019a5a0a79a1e0ea8aea1049a32184849a6a5852e1519a42680863e02f813a0ff8f2e42c8f42110449b2fc8be2690846e6a44413148853a39f9a410b4c2d21049a9614e866268c44132e19f450b4c2d26a4849a1049a95126c00e69f84ca0019a5a0a79a1e0ea852e14e85466909a32680849a18480be3d19f820ff449b0ea863e7df44130b49a923588c8a6a742d312882d21269a65) (ReplayFast.packedGroup 6 0x20381d232b9f7182bcf324378fa11f9c7e61f389d182acba22e789d1829cc6e15e60a382888b5171c8ea17160a315b88b1798c5ae4f25d0f0ec801d3cfdd0e7988f3e7915e6317a85f273c5d0f7439e627ad609f34d82eb0ba8a99826cab62ac8719822d4e682296dd825c75668e5a8b6a28061824ccea659608f3688dea1218689822c38a4ef60874308dd5820c13a1358441798c5e2798607f1bda07b115868543ac72e68c4b872e190e93dfda023df46631a5866181dc9b20db60730b29c4581bd0b681acb823e860673e886ce0bd85ae3cdcd363cd90dd818c2f641cc5ae1b38d3669090721895f6b7da8f5d434cd8a1b69eee14a8dfd0bad0d241642df0ba802e0b7605f00a8115816c9da7dc60571c28ef1814cd8a1f14f073c18895813ca222b1604b1d38a4d811cd0a4fc60431c18c6a38b603f2e68f090dec9ce0de5fa71b59fa580ecbfa2cc60371c18e254fccd8e4fc456b15a8c7580cc53a31d602f7d2875d80acfc63c95e17785895e70d4c5b3188c5a2cc60272db87791e8c7a227460230b39c65807c962426884d806d00243960173638fd9804cd0a0b3869e718600f0be901e802cd3626990dd801cb761dc600319290cf3eb90cd7ffc79222c5ffb28388497fdc55e7c95ff3028877507bc78665a41e707981ee0174ac30368ac1204c8162048e817fbce4a3659feb34f8e21337c8960898cdd7f9cd367d54b7f2df8b4d7f8cfba4185fdf1e489317f6cb824028d8a3118dfa26688957f5cfba4388e05171c75629985c668e5fd30bd830d7f3c0a21de5fcb33c99657f1da8a3725fbf2228fbe37e5fbb273836d7edca6a0b28d0a25a487f290887d7ecc7167ea5faf00f82d57eacdae3894f073ee8f057e9cc4a3805fa32838df9421c9ee4215f9b0ca8379302c04a0b545c317089611efc99e1ef48ab30288aa2095f971e488b57e2da5a379488f1e1888d7e1c0961dd5f7f27f8f49397c9fe3978ac57ddcfbe2225f731d59a3a20f909b3ff9025074ca661d581d268e4e8b3a2909916fc7ba16f883d7d9c2fe0175f573628dfd7d3cc223365f472dd87797cfc5c21ef50472ec84093a0ce824115f3b2d887797bfcc862225eef29e8d8e1a68dcd688cd96388596b2038889435c0aa1de50bf31286e238150b331188892eecd8a2ee50af3c88eb606150ab1e487f5429c08e0258975425c0d2274508729f8ac5347c8d2308883e222900a3fc44133478411343c62e343507734d996941bc9de7bb401f2d5801d41ac3c27e944970eb8495415c42268850530139f75413c42a7cf504b0ec9f7140ec3b27df4fcb0ea9f4d0fcc3ae0fc4ac30ef9efd0fec3ae0fe43ff0eb83fd0fdc3ae0fd444b0ec8449110c3b2110444f0ec844d1d7c73a1d747631ce87611d9c73a1d943df0ea83dd223ca9e223496b24f8969258c93e2584a9b2a68ac137fcaa237f435f2a9835d380caa23804dfb2a88df9382caa238248972a78895222ca9e22248932a788910f6c3aa0f643cf0ea83cd3ebcfca3eb4f833f28f8140dd06a40e402342980213a6d0a63a64f1742c8f153ffd0963ff49a742a89a53ded0aa3de4fef42f8fed3fdd0be3fd4fdb43590353e7d0d63e74fc73f18fd9206d0562064ecb4158ec93a7d0563a74fc34218fc12bdd0ae2bd4ebf42b8ebd2bdd06e2bd504741d8af5285d05228550434128a1540fd046285503b4138a1540dd03e2854fef4108a15269d03a2694e7740d89a5206cfee206402339d80213ddca9a3dd5f3733a9f2f0aa85d525cc9f22a28971381caa238144472ac84453d2caaa3d241270f181250abcaaa0ab4ce30ec8ce17c7c3be7eb5f030f09f397bdc3c67d55eeb2ec9f2d7b8cab27c04c7f0f08c7d0f9c3ba0f947731d187711dfc7461df4cf72548cf5103c3be1034ad32aa8ad12b2caaa2b24ac72aa8ac5102c3be10244070ef8405100c3be1004983252898125dc94a25d497f252897d209c74e20947771d187751dec7461de48b72ab88b52b5caaa2b547a31d287a1117c3c211748bb2ab88b922ccaae22c48bf2ab88bd230caae2304e332ac8e31388cab23884e2b2ac8e29177c3c617745d70f185d5173c3c617345d30f185d1659c3c67b843772ad83750dacab60da436f2ad836d389cab23894e2f2ac8e2d3bccd966594d473518ef1307c3be3074acf2aa89fa2b35ee72aa89fe2b3437b2ad83796a7c7962745a9b20788796a5c1da6a4c32a1c383732ad83716a3c08a044502b039830d111cd4a11150232ab87922744ffb1f489d11f1cd0a1f14967276893e29e8c221d59a8e259902a408906a42a90ca3fe8dd20d2884d6a3ca7a0d18342374884e432900341a90011f1c93e29e869e1f15a8b68090c916fc5be3fd5a7f2d98bd91f1cdce0b387c5074c5c21ee41cb07281d20175a5b3678d9a2cc4fe742a8fe5692cb320f58d3a3604eff3f28efd434d0d62a890d237f4fa33648aa21b38d3637f45271498fa1690cd921b3867d3b8cab61e489163b85a3b24f896568ccaaa2b35a27))) (q (q (ReplayFast.packedGroup 6 0x311922d6a8daa275f841a73f5a4f693911e0e290f9693c37e0e090f168dd1d60df916d684d1aa0df9155415da126939056728842e68d627b114a197865838e0e1911d86fd166749c396472466f19b8a4d72de1be12d5a4f6849a4e72d841a7494b432d0a0722cc627727d897581cce4681c91ce0e6916981ce0723bc870a89d91760e3911d89dcef21c2838689cc39a449607339091d6732c39a45b5bf30b282be46e4b432cc92426fc8b322d0872a01685de49e872200d83e638d8746011840e483926216b9cca4b38ef234f92c681c8e261a589f62899d3a7318e721078d6a78d5ccb16b874600d805a38e86ce4b19e32732a1d217e82e270f4b4312692ce38e92c636886b62d091f347ca197459837e4725bf32cc8036016804617592420f9920e10392626fc92260fb858a7469c9a16b85e249e86b27475bf34908e3600d805a01480466fc92c638e92ce34f849a1c1927a38985ae289a07227da19581cd2c6459924200d805a4ad8d320b88d0a81c5bf345992421d18036016a1d24ad82e20b2929216b927a1ad86f61cd52937069bd21059bf1208d2a24a487564af41cf073882222d626f8768c362ff8e217bfc78629d89ea1d582c268e81d2406900a7bf5fc72758a997d3ca6a7f18969675c8f67d359cb29f8975191c7127ea46431918a1219045db0288b6e176598366099d625799c9771caae2aa9dc589acaae2ad820b009802a08261374b6839e50659630e1838e84d504f0eb904d657d95e65862672e98405898ce9a3d159973a78f2165bcebe0714a3328c8a2e81e595f657996e10b9995657c432657625f588963e1b39691896c39a51b62570e1955d894cbb2103624f0df955d892c7ee04659b37d88ce1662e22e0f75963662996210d99b1891cba610362432e980ce103623f2fb8449657c43a657623b311982988dcbb210159af0368401668d4220e3956d664d99266b841666859a70338409666c0ce1005987666a236661843266962371098416665599b66299b2107999988cc21605c46eb1ba96ba1b797711bac6ea1b896a988be0c205c622b3ad8171889c0ba8846223140813a11243930e4933d887c866844621b2fc84495a8d7425a886e65d562172e68aae2ac8bfa31b62132e383f9880c15231f5f6b8809f6a56e620f0e496b251383a24cf4393883838e0e492dd883d4960e2937d880c37e880620b0e6944d881d41e880c38652561ff55a9f6b0e3941d5abd6ae0e195a5268c13a1359f6a165462301d83cd187c622268861d87eca0204761f701e875e7d2817587cc06a7b740e303880da22d456b2fe8bb2229856987bc0767b761eb1f69f597dadf6a11261e73f18ea1878c132133844983dc70283d61df3158e014a6cc4e23788914a5d29a4a5805d80dcb2285ba03631b617f022825a85f590323b88de23e9901876cbfa30d61d709a8939874c9f62a38d2a39c61cf1f88b62025877d807c9da80761cb2d68b6a36049e327888d62a65fa73649fa5871c8de311898637e898a2668a9a7f88889261d0e24398fba37d888a2618a997f5cc4642c8d367f561c327888fa0ba61bf117814e131477b0258b621f8877986ed596869c39a51c5a2b1668735685ca8e2a48b4d2ddcb6e2dd8d71684da1610c842610e9a11685da1610d841e68a5a178699a1586dc41e1099cb1771c86624c5db3771863e18c9db1771de6618e9dc586cc55210161af572839e4e361ab84094fd869c42a72661a3572839a5294ac32ec8ac1867ca7e27b9a31866c39a46661970b5805e1d18975864c39e509618f2968a99862c70a072618729688ee2a66183028a17f051819d85eccfa25c6177029898185cc0a602b897585bcb162c88c75806c80e311884a8068df9859ce728598e7d33bc5d233c8cee389616b39f8e720a9a16702a82d5858ca2628a8685857c45612d615b272830222d882201761571b89f75854c09a02889757ddcc561e1880e7dd8e09072c3220725f677d983697f2c6867f28679072c1ca202c3220dd83720c088093f5cfd638b614f05181fd317cf0a3898c5e38a614b2c085d1851c8de0ba61431be873584fc32a0dc613b0e3957184dc3924b543230c882fe0db613338d873584bc5ea189612b80a875d849c2fe3da61232a48c3237a611f54085ae547611b36b89c6389611769085263e861132298931843c08a067610b2038891841c5d61a061030e5839a4f260ff0e694f97dcc2ce7185f670c09f6542cc8ea203878642c5eff23a880e7bf9f7183ec6fa1ac873583dc1da0dc60cf2a0a0cd259c8ea25960e7396a0e53edcd963ed60f30bd82f255d60ef313983983ac7020768375839dfba68ca0e326b89b23c660df1cd870631d5fbb28a8a261c29fba836c70a38960d70df9729834c9fa2498ad53edcde61c78fb5833c9222b460cb3638c2237460c707d83713c1cf060d7601f2998756807503740d90c93dfc96a3df8609830df523ab60bf3df866182ec9b268c60b73129ec9012c02a01282e182cca66) (ReplayFast.packedGroup 6 0x6c184166c645e71799abe0d29bd5179c5e60d29c1e1059bf5179dac61059ac1178c5e617e85f217f85e271145eb0d083466ba45e717a85e673b85f673145e7179860273345eb6f49bd617a9be517cc5fa70e85f271845fb18185fa17b9e418ebc03a00a8111736dcda01f80867145cdb6f5808273643db2d4860601f83d9665c06e66581018eac13a33881c63b28f4d831c3fa00484497efe18285f87f942cc70283149973fb90da382433f308880e29e8c463628aa21e190b27ef900e2658ff62158fee212833e37461b3246a1b13efc8d23ef63a7106842e74d5db78e69db624e5e634f69e624ee63a38e8a3a66fa85e673463a717e85e271263a373c9c6617b9e458e7da7a1ec9e811e5c796200639b28089fe24e639700aa3957dccd0a7dc6397054a3258e4c2fa41c56ab0e196a9665d99600741d724581d58e3e2aa1018ba6657638b3129d718e1df5e0f98b662006383054845d8dfdf9e12f637b6a1872a79c63770fb9d757b0c1de57f5cfb4328df67f14f1b3958d3e3c65a877849d7610984221059ec26a19cfa8dcc0928dbcb660f9636b0fb97618d9ccea17463630c782fa1b2835d8c8c0b60198212040437b055837922ec3ba8c883e5224d00a2e0889122cce5a867451f0fb851d1e7c8b222e879e07e635f89d8d318d6c43287b635702f84e20fe6353033811d8d3cd3618a50ab24190a9377ca8e3658ddd805e01654f4897252895234c489322588922669fa186cc1de86c8a2228a88b6272836975cc6e20fb9d7174cc5fa17f85e26fb9d328249d198d2c02e00985d62c4840d8d1c7b21d7634304e84418cfc66631f633b2a38d2a3ca633727f8e5268c4bd72f58bd23c26097276a0958a3c25a8a34cdf2388cdd82cc8da82c61c3390a1c17ddc8ca7dd615734da155856c2fe856600f2a8a00d2bcda022bc5eff2349efd8ccccea34c632f39095658cacbb231d632712f9f9e12c632300d8b315e2d37a03b97898c7c45616784bd8c6cd8a3744957255895217541cf24581cd812c94e81256bf2ab96bd8c5c58e675631320789067ff4f732cc9f223dc630f30e8579857c59e857630b1e689d1863ca5a86363070b089698c0c03201582d58bfcb6e2d362fb0659fcd7dedf7a0fc62df2a4819630ca2dd8b9c59e8b962f716782810d3ccfa0d362f3108a2258bbd60e0b29691680c3c60f086795d7ca2638946df0be86de5d74ee70c38ee668946d3236878606e86d11bcca6a1bc4f076809fb51b4c6d23138f058b1ca6a8b14873247876a21c5f4f3069f4d8bac2f20be95018b9c45612c62e35a3965e1d596717c1ca227c162df207890e21e5a132cf83dd3a0c83e6848dc907bc8ca07b41b306c8e818b6df828844acb2428ac98b5cf7a18262d32db87718b3c792245a291305c9fa2448ac5209cc162095e7779d883a6cf434f27b834d3a2c8f61638e897d1c9ee8549f458b2ceaa3a55a131d48cfa68462c70b286f18b0c80e46c401b41380ba0064e333528e317c2c9167c24dff23481ba37f62bf203900a3f6899326499698aec09e7ea53f380093f18adc00a1034b0f2be8b0d71fdc327228cb671f46370ef863580dcb161d28b221d3a0358acd49203c92f92dfc0ae2df62af02983e50edc3b20ed86558aac40210180de0025f4727b834e7d199c9213c3ba0f084b1211c846281884d7cec7d67ce62a711ba1612c3cb0e30d62a30318111805d55a1d5952d2c7cb022c78c352a9caa6805618f20388ce315a0a72618e057fec3ee75e5fdf233a18d075c1d60a45fab2de83e579ac45615d5e4f1bf9ee178ec6c21cd5dcb1bf9fa976dc8027f787fd073c7920735da322e88c21e48939423c7063bc4e8b3138dfe3a28cd937fcc4e8424b27009802a07e4b1b422908e2e08ff637f8a0a7fe46372c683c22c9a0a518cc6327729e4e18e9e6918cc63676d8632768463718f863678e629f1d2894e274629b062818e017629777b9e022579c1d8a4c8061fe8b622d3628f031808a04653ff23d88ee23493fd46ed0da419864946cc93e2998fed465d1b246e805d1eed19a465805d170c5c21ee4fbf3118e063efa109805c31e80551f747d91fa01760bb0dc837628aa0b98a2c9167e561c70b281d186cc91a2b289aa26c88b62918369825ca66825611b390a1c5832ca728324fb73938fb5171c9da1715fdb38e9fd9074c9da07450bf34d90bd81fc716846601b1aca07d2eece3a2ee481b1d088197f1ca567f15fc32eca1b17edc9de7ed401f0ea801d672c9ee6724e5f2a18e5d235c94a7f048ab23587862224157293815622a4d1f2038a723475d7f0ca8ab63688a922935cff0ca83696a8ce668675a4f27989de4ad46f334286f225a5a37234a019684c9ee29f8e7167ece6a27f9a322898ad600d8b222c58b060119a4e834891a6849d7e31b9a363119cfe0478bda10383e66a899fa10a843672a628739a89fe8a0ca8268c5d7f2c58d3e3959d7d89fcd92362927d80dcc722305d7f80d8e2173fd12a0df9179728cc4e)) (q (ReplayFast.packedGroup 6 0x7ea8d815fed7fa4d964a3691a49f08b99fd8e5c8c68f861a3051a3957dfd5d2575875657757fb51d8396566574b5fe947603b9749603d5e60e594c15fec0ea03c94ad5fcd7e692998415efe1a25ef57d30e893115efc70252f86fa1c097f65f997ce1c2a49e6104e771be87021c2a1a292c8e765f997f6928984139dce7692c86fa1c0870a5ef97d25fb8d9238e865e5f895ca5ed89de1f157bf86c8e7692c86fa1c0870a1b097fa5ef8e3638ea0ce60ba4ba6039efe60757bf5fc980e7f990da7c58e6a5ef9fb692b57bf39aa0d25ef580f91398095fcc2f627a97f20b0980e60b9efe39aa0ce607580f24f8aa234d9fe643690de7c589a682587867df980d5fce4ba19797f281897c992ec65e60e646b1c9a19d5fed5ea5738e3a91a95c539de4b286887021c28e76610984686c82ae399982e27e89ee833980a60e981e7bf95e939de4b286886fa1c08e765f9a4a25fd4e775fe8e362a8a4b21c0a1b2867a0d283384525fa982a60d980660682f634d893e2778a661e1875639d9f1668e95e55fee1a21be870292e97f611497f992ee4b286887021b0a4ba86c865e39a845260d95e6834a0ce60a98067bf981992ed7e691a97cd92ce1a21c094be92ca4b711494c192cc70a1c094c61be94aa52986c238e94a29209421868e1a21be87021c286c292c94aa53194a292d8e4292064b71c0942292cc7020e695c61c287020e695ea1c086fa868a4b20e686c291a95cd92cc39a1c0870a39095e9868c70286864af867a0d260064ab6108452611614b85283e5929d4be928d7ce927e062578649b6868422727649727582e9924dc660c29a79923c58a74b648b0778ee22918371921c3c20ef81da1c085a215c463b0fb86c67529d1675d863a1c79d698dec6e28de5ad70d283466b55b5779c834a6d564830c68d921a491b991fc9e60ba647b3119355733c8de3119ccd91dc6fa84f646b34da46a3e864731b8a18d91bc2ae26c8f69227c89e31e646b2e19ef30bd9ef1919cc46918d35642d645f3628a7230888f62038c464229356090a45b3fc884940dd03683246a31a8a1f1915c9128f864530868fbd913ce6a8345f3f29b89ea7cf9a397ddcd361b89f75170c9da1d588ca1e185c1912c7ee24e452734d8d92690852638250830be9081911c2f641d60c701ba0c58a7c04601683068a760bf342a0bd80fcd3e6f4a03e3896443289a33590fdd1e6e684fa763643b2aca2368aaa43728e9fe9907c3ee90764230fba42190cc56688d642f1c88ef14f5c0aa1dd468336886fa0ca86b61a186823da87367cd93d5688c3221739d3d420c5ae0c78696420507f41f861d352c40688d8d4a688642b0dd83722738a4a836642710199ae1008b160098809908c5ae907c6c674f641b0e592f9905c3824be64130bba0e9128c4a20c3509f16b909d903cc568fb60bf0b2a0be7ed640b1f58bd97cec8627ce64072d89fcd411c53a41140cb0328111900c09680963ff3608d3a17563fb33ea169813ccfa27d8e7d7ffc9fa244a04e7ff63f72d5876280ae02a00763ef8fba09585dc0ae85d609f0e594e1733dcce7f15fa3295a09d622ca562979889278cd9261948ab2788c56416900a2e09fa222a63f32a48c321ae5a3b0b09a398fbd01a40281ed8fac1da072a15242982818f9c32a293630729ba305045c08a045803a06763e327f8e6a2b54efb3be83518f7c67a1a1832f0cb8fb18f6cb6236063d731da3d32be8b9a34c8d81790ca5a2339e418f3c6d63158d92382480728088058f2c8a631e63c72dea2ad8f0d38638e8e424e084524df575f34f975e8cd63bf4d9974e0e795998d1ce4238e97a9831cb3a8d149c30ca8dae1c5868526dcb8e2fc84fe83149ab7e3907a3c08aea12547d327089aa27289b682a87d22f64e33101a23638c63bb2d68c358edc9fe2b563b37ac9dc213f9d69659ce3e4ce454f255996633c8a4d036c0da1538401052c14a06762b37d28181888c7b287d598b04b82166625ee720ea1f5662cb4a6625bd718f84f618497d12e7ce6a7b9477f2e7a0aa7ca89f61df59d70e0939d502e2aa75a540738e983d500d6c20df94bd4f5c46e1cc8d714f1c6fe3bc53b72d2a1ed422cc462388d8a675908a4d5d00a2e0996a2668df92b2ca822b252fb4d592f94e6c08e0b95357500932f4ed932e27f8e6a4f5849a502845268c94062898a2a1a79bd64d586fa4f192fa0b782be4f586b28069c4e1b893996f5dbd64cb61df14aa0c96f5c37e4be5403500839a4cb53d74be9bd64f192fa4ed93d64cb839a8189402839940946ec5ae46e8fa1817cd8e1a6831a1925e131c7872e1ca9e11800c72279c5e43315880e261a1dd73bcd8e8008dcd4fccd8e16b86964fc5ccf22490591aecda21ae8de96f5d3560df932d3acceb21255bd334f8e2d5e2c54e2e99f1d4fbdbd25e280f603a93ed6f4e2b25495ac32fba2216afc82e1eb875d180c7d61dc45ff26c85f117ecbee11345f3003840e03789d117ac03a81745e717985ea0d08346) (ReplayFast.packedGroup 6 0x2f39a252f1c49a81c8aba0b8803601680520118bc643e916a23791d61ee86e634d917e36290f145fe27a473516b0e190fb43ea27245d51570b39c91453ca8a89d464734f864543ec2e21d38b222538b1675f9a964228c8243e912a0e6916a38f916d44ad1ce38f91d543fd26638f926943eda961d3894e75f90fa43f839a45050ff1d3894e75f9a9643e9cca43f839a44c50ff34d8aba2f186e231588aa0e6914e1be88de2479ebd43ecaba2f18036016805201191ce23791d61ee918634d8d8a1b890f391f911d422cd3e85b8ee925dca8e1d1803601682d625d503f0e792f940dd2c64a79e424b44e7776c9e55285cd8e2a7880e40d4823833a19e20846d30c786d1177ca16177a1be1778e763f9c39e4474e770e885df2858fe6177916e4b3839a47545df1778e76464500300d805a0b5900139dc5de44e8a16177839a49045df2858bc618b80362ca805a17782d6400903e6fc9a4e39d92624ad91ca16b86923df9c3a1c78d0a3bc92c540fc05a18b8b2a17780360b590023958b222cb8b162c19142457911e16b82ce2d09c4939dc05a00d82d64008a1639d9bf20e6805a18b8b2a17780360148b162c180461ee85ae103917a0f985a64a4500334f8e562ac874627d8976289a0da8a74fe740f90028668fe540fcfe640086ce34d89e63648a160b88b222ca8b2e2c58b062f18b4285150033f98a16472926281892413f9cfe643c9132400a0ea0bb911e450907244e4fe737c82e22c88b161328c823f98c56132862e2ca805a2c580461779142102908a40f9d45422c3ee44a503f16b9139400ca1686591253f9c2e22858fe60bda19a4984fe700d805a01480463f992620e687b93f9c6d634da3ce4378f327bc90764814e774438e0343c839a43e4d073959bd1337c74600d805a014804647ba1d247d4bc72f191ca29e8a6e3374cff1a6a0c92f1ca5e33f4a1727f82e200d805a014804667e8e6a2f18e0239d8a1647b91968f8a0e60ab88c634192be2e7925a28a83964bea0d283d928a855921d285ce02299893e0b899fa39d880e39a89fe2a78036016805201182ae8ed8a1645d91f60c682c2363903e16e839682590fe24991e5285c2e267e8e6a27f82ae3808e7600d8bc601682da8398a1647591ce20a82e22c88b162c18c6e30d8faf3088e3a3119ed9285c9fe0aba0e63418a6624f880e20a8e6a2a78b222c1831a46c8a1640f90da3bf85ba30d8fae4b4926631186ce34d8e093ebc2c229989de68e831a1a69fb60d4883a7238e3a4914e772038bc627f8a9e457911e449893e299831a83982ae341916e4508a161b38fae19f9139380ce028a19151380c2e267e8bc6380a28646983964424e0339a89fe2a78036016805201182ae3d2a0d24a791ea4a59286839893e277878649392a238e8ce5347cc461e24d073648d8e4b44cff2988a563144ce70bda00a3e84cdf1d192c687492b5314c74600d805a0148046465a1d24734beb24d80052f1c74600d805a0b599c9269cda2265cab60caa0490b8d25248e89a64a980362ca805a2c58b0601191560b882ca27789964ab8d323429fb640b8e8e482840e0f99fd2702841a6f94997455845226592a9269c65e4aa9156265c39a46a48ff28e8a2e27448472868a1e82a481b36890ba37a48132a18ac5000ceb63b2817a00081bd1e3c9fe3948d811e2c7861d58d1d1d0cb7a8cc473f2979cfa81142c705097bd0adc3a24be41438a1814292c8e761c0870a0b18d920ad873e1978e6a2e7a3b64cb97e2600981293195de294891234d8c2205b9a36608473f197a4c10adc70a1c08e7692c81420b186c224f873e0ad8d363648aa239a8b9e114a3b65798a52601981a244831a60a8c4620389951cfc93e29a870a1c08e7692c81420b186c238e873e5f6874292097c11cfe4b2364814239d87021b0873e3088e3a57293125748d3639aa3b624495da422a45268d473f38e8d922a8831a1a6a0ca42d8b823f68fa2380880e5f58c3a5f78e6a7ff42c72ae93a692e980a92a981e24f8e6a8ed8d8e29a88f630895ea244831a05b982e2a7880e3f6a459050ce761c0870a05093a657a839653141430508e761c08e3a2f142b711497e9050e46a92c8e761c081424e388fe11497ea2e795ca2a0869a5f6a0ca308875605b90ca4008845050e4b23e890de43688567c58ff634d8d922a8a46a276893e39d87021b0881a0bd89a61cf878e1e28bea29a8e6a2e7a3b62a088c6050a0ca3088756825869a372883e0b182b645f8cfe3418811050d39605087412face761c08bc7114980e4e8481b1c0a4b692c8fa239d87024b8a46a92c87021b0814250847438a195d50edc07a060414323f90da2158a6a43890923ee90de3f990663648aa2276893e0c6869a8179eee0ed8fee8328dd21938ce634187422fa81421128f463d39f42206878a3148bc63379a2591ae46a39d87024bea4be52e64c738ea4c3114983592fc39657764b31be870239d939252a839657344a327684a282564af8dba4a7)))) (q (q (q (ReplayFast.packedGroup 6 0x11c847e0f39c9a6c09d2a6e0807e0d0998a1c785ee0c885ce74643cf0f39ca61cb8cbe72b43cf0fd871e0c885ce0f385ee181872e32f9d490f3c37626c837228a872e43aa42a0f383da0d08cbe6c243db582960638f960d0f3c07e7629b126e3834266243af0e9846612086b211c847e0eb83ce6fb43af1c783ae0fd83560c883720c98c7e17384ca0f69ac66f39c2a6d99c2270680762d2821604b80be18481be3b08ec67d49f823f083de0ff86ee16c8aee00843db0f69be232f8b150f6c4160f69ad26b29aa613bc61208b80be7de85950f6c41609080761658f627d49ede4ed8ada0f643f7157a2010f3c482700872e32f9c0d0e9c46612083a60f383f67018c9270043f711c848211983a60f383f67298c9272a43f711f83f66c3847e1208c926c243f711984821ac82420d083f676086064c584ee1c282c658384f23159ec26e244ef7609d6e13b8581181c5ee1819d427619ef61c783210fdc71e11986b20c88a5a17b85ce0fd4a5b0d08242160858a56743f73249d450f3dd2a1cb9d2e3229d350e9c71e0f383a611984821af847e0c883f67889b2670b83421cb9e2a29685ee1819de23ec9e25296d60a5678dbe1079e2635a9e1d16dc61217b95ed0fdc3ce0e9846612086b211f872e0fd9c363229c290fdc32217385b60fd85ee57b83426c88c8a6ca45b72e383ae2969b1e0d09e0a7758be22d285ee3f295f24638f1216d8af5296c6120fddde63229ddd0f3c3a6119848211c9cba72f872e3229cc10e9c46612086b211c847e0f384e213784e60e9871e73d43a712086be11f8356105871e6d49c6e6f19ec609080764ed83423c78f223c38eb60e98186330830a3089ebe6a0826a4cd43cf0b183222c183ce0fd9b5a72182420d0858217b86067978fb27b543f710583f60908ed24ed43f732f872e6d843cf10583222e38b220f38c920f6c41671a9ada090a1ee1658b523d89c8a7e09ef60fd861271043cf105807e0f683ce7b785ee2d28b2a09085963d88f5e7e08eaa88480122964b2b6cd8fb26d74b232e38f123c59f8e3d783f6165824232485ce6cd86126d34b072c18b21160d5c64c581da1604b237408cbe1cb9d092c5c72e6fa4b073248ca61cb9d05296c3427e44a0b56783ee57b49a71be81de84f498720e9e81210c9d61f145df1bd833b16887350b9d05a2a642e33ba89ce3e642db07b900e3fd8a762038a9e1d5a3ee46c833a21041b726182da06d85de478849a47f82e22c88b1631b8c468a1849a47f8e6a2c88b0611491fa30d8fe60b9499b17590b9261d9fa06d48232898b9d06dc1b647c82db0b682e22c88b162c1898627fa0e639a82ae2e78c6e2a08c36208910a4458fae44448238398822475839645b48232e78a8227f82ae17782e2208926e49f899738ea45d208cb220148b168398c6e011a4761be882207f49870b681b64599d2644348232c58046166840e79a42db06d85de0b88b222c580460b6927a0ca86fa126a0f64b392624898c821028c5675c920d0b6c9fe3d282da26184522c18b2227f8f4a30d85de0b887462c5a0e639a928231b92d283488226a59ca23089ecd261e0e64a842db27f8f4a11485de0b88b222c58df231b82da4a7926e49386fa39a8c4638e9a967b286e248642db1148b062c889fe3d28c360b69a9649f8c4626142db8e584522c18b2227f8f4a30d8c4626582da261927d265d22a261ce6a30882e738e9ed90b6c4522c18b2227f8f4a30da44e0b69266466924a38e833d0b6c7461b882da8558d86362899629f86fa4ae87567ae42db4a386fa3089ec506dcbc638081b60b682e6261832a0b8880e2ae8b222ca8b2e2c58b062668b421bea0f60dc916e48b81a2279929a7f8a185266da96422498717792821c28e566f4a42a076a16d0b9cbc638081b60b6899a0b885de81c8df2233874600d8b220168b16311898689fa1d2398927248d91a20b98c6e45545ff27385fd266cdf22f18e0206d82da0b8899a38d89a6282868243f49a738f8e360ca8c5683d89a5282ce3e2c88b1638d8df20119a96320840a26986fa1a09d7248449a71a09229266c8ce296880e269899a34d8c46829499b2669a9648549a71b0899a2338a5a6a5a13e44c81a22798a9a4168c46224499b2338c56266a18e1b086e284f81a2224905a7f789e6450499b2338a5a262899a2a69fe265a42db17782e249b89a66a5924e422921a4a88c561b88d3628282da38190e637d8a9a2799151282ce3638f86824a749a723782e10b6caba2948a0a29789a640d41b72f182da06d838646941b72f182da1778cde37e41b306d81b1337cbc612682da33783864754cdf0b890fa89e838647342db2ae85de0b8874600d8b222ca805a2cb8b162c191ea4788b421268c6e47f90fa31191fa337a1d2398912645d82da0b09c9137ec3864684987296880e261935637e905a2628a993f9d1ea30891f9380cfe638050fb296880e362a1192f1cfe62f18e013f9c3a23f94bc71778bc646885de2f1839a45250f3) (ReplayFast.packedGroup 6 0x36b95de562870a1749622220c5ae2204f833958d3e28e8a262ac900227d8e7e39c8d8285980aa2f589220a8877e2f642b72928f8283d91fe0ad83a243d42b747f8a4a3e0a0f636b82b6482c3a24c742b73958d3e81087066f4876e47f8a4a3e0a0f628287a236186960ad89e6391a2c547fcf828398e5634fa04206d87066f48a0a1e88da636b8d864709642345876e1a582de5a28a6a34282ca7ed89de8b185ba4308dd632b8cbe1669c322d79c253e0ce5634fa0421c19bd228991fe3e0920a1dba3365a2520b47f8a268cd91c13e0ca0a1e89fb640b8f820b28d0a47f9206289a3361989625481cdae289a33659051ff36b91fe0e3957947fca0a1e886962798e5634fa0421c19bd23618e468b18ece1db838e45c476f27d8c6606d8d3e3698a4a2898ab234584121db8e7d3b3c38e5624a0b910960639587a23b395721c29bd24818e4647f95c688d8a0a75d520736b95f247f95c61b195ed47fe4423b3957229291fb83d85b13b3e4423b351f30e2933147bc38e56447a347c8d961e8944636b91ee36985d23658dae591962a16b95be3959bd2365962a36b96462928a268cd96961aa838e5648eaa83d8ac290795e547dd5920e2933547ccd961e894461c295920e3a4425a551a778f9dd213684f246949232d88b5e39c47a3248839a1e88922365a4423dfc37e5cc47a31e88f7d248c7a2365892251b8f7f1c28d05248cd96910a25521cc38651b47a347b8d961e88dae54788725578a4a3619502526838651b89221b194c283d8e0f0e79301248d51e540a11e0e1946e19f8fa63cc861e0e783ee4c0a0f653048732898d863658c3a38387a2839946e0e08ad28678ace4c088c6248891a555952a54e82da55247a33658dae0e687a263ea0e60df96f91e8c39a3838e1e47b8da63658dae292887291086aa0df973283d8eaa60f85d263283f62b085ae1b19d9e6889e4a133826e775476f2be8a3a289a16639c803e0a8876e1e84e1b0e5837e4d7487347c888606d88c647b86920e682be3868e0e3658a422898ad24b088da23888d2645940e64c88726538a6e2778bd628098ca36085ae33e8f7d21cc19621c51f30e68e0e36591f26508d961aa837e5cc81de3aa51f32318a262b451ef365960a47b96de83994e60e6989147bcd96582837e53951eb533839a61851e75db85ae5e051874619d59478ddb278d4efb29e831a3be9eed016c05a00d87460b5a275473c39a54551b32b09d692dedf5e2dea35d46add1e1459dfd469dbaa8e09d99465c2ca713518f691842a77d518710d9c9d45fdd4e77a841610984227359e668dc9a5d45ac31a28551570b7a021454c23a06146032d8860144ccd6a37951270908185253c3c2254894e3019a0d445c552669508b1099089444c03a31f407301d807265e456315899ad443cbb21598409442c4da88650ff024a37d422cb8a8d55047025a2fd40dc59a899503313885953f9c4e68bc4fcb2e689522538b5a80e4fc308881013ebcbfa31d4f9b02d82260404f1f13886213c3cafa2bf8c713badefa1ae4ee72769031355cc720058d5519ccbf213fa2267db844919bc67219b4ec7019823e04047ab1ea8aed1dcc772801a3d93b0c50a8ea4b2f1e18b2d2bbc0862bb45c329985c1149c6ce1494eab1c2a4293a2c0868fd4e532d19abd075c10a0754d132d28d111d9cb561d9478f34f878d381ce525d74e03277a30537ec0928d44cdf156a33d320ce628ce4c5780d81b5209c0927ea415f05788252f8c9ea3b94bc72a7a2bd2cbc9da82c4b2b06b8e892c8ca668164b1729aa04521cca8a21c4b0729f9f451d9c0861d94af753a82c25834aef2d5a12a0074adb0339045296c2c61c647832d29edd1bbc4d604ea23d05ec07620d821e05e46ab1aa83a20e596951aad40e0e6933516dc3a64b745b316d93ba16c92e516dc5b6827960516de19216cc3a20e69315160d2de4c393864e0936a4dea3c2277a05113bde1678b448324ba28224d447f1078416786447328aa075119d4f650d950e845953d0f3cb4a87c43af526839656f43570d583a71e083960e895b90d5c6aa4b7407f13984e26f240530f086b20e983f60eb83ce01f835631f802a014871e202435711984821ac86be11c847e0d584ca1c0832217384ee1609aee6b89af66b986121099af21cb9afe35a9afa17d8dbe615458301c834216c85826da9b6e10985f66de8d6a6df44ef17384ee01c83421609b766db861256844ef6bb9ae26b984ee6aa45b301c834216095ee6dd86126db407f0f383ae1ac83a6119848211f807d0c9d762567839a51e407f1c7807e0fd83c20d583220dc837628a832626c8c7e17384ca16c85b61889b1e6c5861217b94ca48c95ee0c282c220299f2429984d188c41608b85963d89f527e086077b78ada8d545b76ab9aba6ac841618485ee5d645b301f834216085b210582421658f627d493b618885ee6eb45b36e785b66e54583085812e02f817206f83ff3af8ea50f3c3ae1ac83a60fd846612086be)) (q (ReplayFast.packedGroup 6 0x45686c60d393f1104c31a29e8d86289839a18c912e44f915a39186c681393f1016c76a01387a23698dae3618d0e01684120e185d20e68632519a0fe52e870a3918e5622046333918841104c05a343876a01387a228984120df86328cd955118cca2618c8b9e53f46330b38d0a3618649104c05a0b78d0e18c804e1e8876a104a442194972682f96e9194c2be36b8da6174869a0c68daa3658a4a361870a19485ae62f89de8b1a10238d83728388d3e34181de8f5465370f9c1a2de98be5f99fb6134901a3e786512dec6c682f9831104cdae36985d2910946a52f94fe554870a16b86c60b39c3d016c05a1048b7a39d88b251a4e7736b8da61748b7a1048d0e18c804e1e8876a1a6831a29e8e7616b86ca0bea05e3ea8f9e22c83d242d916652f835e3e081ba5518cfa34f8da63618a2673b8e3637587ba32f8c8a3169de139dc8b253f4b7b104805a343804e1e8876a1a6831a29e8f8233e8386516945216b8e461b19ced104c04e0e6804e343805a1e8876a3618a263e08cfa8cd82be1a6831a10485ae192922d104c37e5ba405b343863201387a21da8da63658dae3618a261c2a0e610485d20e68d060168f8227d8cfa35a8b7a88d8ef65db83964158e764f24ef70af869a29e85ae1828f7a4309eee3758cbe32b9dd9104ce568398d0e01387a21da869a0c6841252fa0e6361922a53f44131e88e4636b8da61da8d0e17486323658a2610494a616b9de63e08d6a2de9476796843273444131c2804e1da8da63658dae2928a262ac85d222091423418f8227d841235a8b7a0e78bb251f92ea4158e77429a189343c632013876a483870a8398d0e3958d0688d8ef60e694a25328e7651e4ef75f398525d88e771b19a85343d20e83985b238d920e839870a18c87a23698daa3658a4a289836e0dca0e227381de90e8d0606d8c760728b9a8f490a685c9056391976123fd182481945522ed4d225994d518cc72a1c88631198d1a651a463322e85a618c846e3958c1a01387a21da869a29e8da636b8d86289866291088fe1748cfa45c8dd639190b686a8f9e343867e1b196c118cc5a618c8a26198e33616c463316988ba18c873219888ff01387a21da869a0c68d863e082de7dca41a48d466301387a21da869a0c68da636a8d9636b8d862898b7a91084c21179052302923a8838e4686a8d0e16b907e5b04633169846a1238732058804e1e8876a1a6831a29e88fe33ea44218c82b20d48efa3bd8f7a391866286a4633910804e1e8876a1a68da636b8d6a174923a18c8cae47848ff3698dae3e082de17485e122ec7321ca88fe36b8da617482de839870a1da8daa3658a4a289a0e20db8372273a38238ba3d231d81de22985b222e8d6a34c8b7a872923a18c8cba32b8e7522ec5e23608b6622e48ff1caa0e61c2804e1e8876a3698daa3658dae2928d862898d3e34187ba01689f63e08b323168cfa2eb85d223f8b7a0dc83028e0869a29e85a607fa14e30284c23068dd64308f7a48e85b2391a1aa16b86620d09b2d48ee3a216c517379c9172791523752e94fa484949148cc39a48f522f5b0907e5ac52170df921548ad212525520f0138a2648394560e1a336538520f013837e289920d489c71e70f521f485839a82f9726486c9fe43a52170e6a3365ba521316b907d483c39a8cd96d9481c39a5b651df0df91dd18fdc72705863e71151ff0099fad47ac37e469c3860e092fd461c38655451830df8386538517318f9dc141fc6c60fb907d192c69a0c685ae1b2864a8b58fa52dee3c62de50f74619a2d42ac2de34c9c61400c2fe8594c0b00a8c091eec9f61ee4a0b0e593d91dac04e36b876a28296ca83991e9282ca268cd804e36b876a0e198611daca268cd876a01383861da804e36b89230df95191dac04e34f8da636a8d9636b8a4a289876a8cd927649e96f63958eaa1c2a0e2341951a2b083964f6a18a83d81de31d97822be8b9a3608d32429a17216990551eec92234b8d811dac7a2013869e1e88e460138dae0e7839a5178e5636b870a3aa8d064bb94ee0768ac252a948216283ee75a872a74d42b75b2837e533404f36b804e50b8dae36985d21e882b61a5a442013911a510942a16b8d3e3958e46791876a3878882508a04250e876e237873e50f476b1c78d050add426013ca0a1e88da636b82b601392061a585d21da8e1e36a8dae28987221c7a336578962616b91a51dacdae36985d228282b601392063958a266f4a336578962616ba23690795b9013c2b639587a236b8a4a01395ce0e8838e4c7957a584870a0dc9bd22b081de391963a56988de0fb858a75e826e74d463b0e89319015c38e55d404f0ad8e5628287a2391838e18e80420f1804e00c805646091721ee870a220463b2828e560ad87a23918d861a589e68b1838e43d89f64008a5e3698dae3e085d233e8d2e37390ca37d8f762a6a186237863a55f95865608bd61da90a918ece563698daa36b8a4a1c283726f48ac28e08c5a576961e18e95b143dcda6) (ReplayFast.packedGroup 6 0x7f68e13126969137cc39a064c2de1c5943e54594fa064849a55641935458df2457915a44b839e0ca86fa4be81ca83d89a606494ba31e86e23128e1271b48933b387150b9cc4623788920b94ecf4978ece448c6b61be8da22a48e624998f293b3d12244b8ecd448d12250f525b496926a49b927249752771c28d1549cce3681f955a0e6969149bce3e5a3839a555526b2a4925a38da05639098f63688f2a1ad86fa499cd1a2bc525b3909259498ce46655525b49690ed497d1ce58f525b126963e495d6f20df9515494d55a4f195151c5c71654c524f1b6831e36492510cbc4561bda16219e8da23988de60cb9f0d1c5d66a1c5839a649471739a87150decdae0de47178f887165c3953249598120b1a0ba076924d495c45264a87165c3a0e664b8e3a54c925a91d9256637525b1c5970e839992e31284ca114992a38ea3ca49698de1be98aa1b89ec9496c7165c3845264aa0e664b8e3a54c92577e990de3cc98aa911978d493d24e4be52531a591b91c5c71654c524f0e596691c5c37e59a437b0ca8ab61c59fb20de9ee1492c3960df92fa86c972d372c37e5cb46eb1ba95c12b8cd8a34d82fa1b98ae243690de2158f32372a12e3744e833118d8a29c8c2220393563fc90b63a050f327a80f643c524748f994a313984548fcc4a88e523b80a87650f1c3c20f186f619e4cf32ad85d6173895633ca3e548dc0927e75233027a36d48bda7a73c84367a8522b1079d690a1c09a0238285489c292022828d488cda23ca8a2a1a249cb22c96ae16b89c9487d9ae6668281485c37e56e520f76e84f26e444d34839d761349d15483c4ce1379dcd481c1c63b28f6547ecd6a35c51e78189735478c2ca1284ee70e6838e55a4a672998ee5366c37e5c94d232a38d9a3488de5477c37e53851db2a7a2c1469c4e2744518756e94960df96b1460d43e562838e5a2517344b91375c9837e554512f0e691230e19465441c0920a050ef86e838643b510350095e1248c9225bd50ef0e3944943ac39650450ab0e6945d202c2ce0af9515079c1e620250a70e5936941fd7ca57182c2528505305683693f5c2ce0af955919acbfa19a4fb33ec97ba1b397b53ecc6d61b898493eac2c25334f8302382d53c6ce425784efb2038b213bdc37e5ad4edb53096c60df95e539ec0c68eb81fd39dce468cb4e7338e8b79384c3426d4473f391873d370cc4a1494dab56f8e3a5704d872c48e79160c67a37086850ebc90223b937507cd6a651e837e56741eb16685a61ca87321c883ae07a8e062e781f21608a2a0db830282e832228989fe8eda16242e8af21da8fb28ff8b022c489122f646eb5ae837e527458316097425d186ce5d5458316086d61b19771160d76a1b897850ebc7221cc872a16685a61ba81ea867a0e682ea3b6114a3ca0b797fa16083ae3618e3a57083965274d8779c9c767b2834631295c107ac6ea1c887321ca859a16981ea345cd3e0138e2507ac1ea317c3a68f041eb8ef83a607a85b51bac6ea1698c5d343ce465ec46eb16986e9319c6ea317cc6651346eb1ba8c664b746eb0e28c5d07cc6ea5a841eb0c8910244193864c3936e31286e20e69b567b29e724df8c7a0d1a0ba07a81f23b69c75319cc660e2837e4c34c674cf839655a4c5f0e0941d2faca8a27d8e712decfa22d7c69a8774b0b38e8965292df6a5aca20a55a4a3b42d8dd5272d6aa56849bb27f8ac922cd1e65d8437b26e83791e8c55e03188a609a87691dbcb4601e875d1dac15207f46732cf84367b7464b5088c4e50e463f02e841a040401b10a84fe006463304c841a19c447f2ac8aae31e44133468cf50f8cc32411401b01980190d9c25e85343572a29a99035c0d60d9434f28087f9066c1b631d8c5e31b405b85f9a79013c05a1c18a4a18c837201687060d38e5634fa04206d84121e8804e1da864a9108d061db82de18c8a4a83d8dae36985d23c689b28728c6628e8ab217f82fe27285460fd81e60f884ba028819a02289321fe93ea2fa93ee34282ce18f9bfe6f683562d7847d18cc05a1c1834e3958d3e8108d061db82de910864a01387a21da8e561a68da636b8a2617488b218c85ae7129c3e70e86ca4878e4651a46333618a2648594fa18c94fd22cc2be0b386534619465192ca268cd804e0168a4a47e88fd104cda636a8d163f5434f0d39136104804d0d3c05a0138a4a0d3839a0e1912283d839e43b434f289834e8cd91610d3c7a21daa302013834e28989f639f8cfa3958d8635a9a320af83c61a6925e16b8ef61ca9c390d3ca268cd925e458a0be4ac405b016804e0d39136104d23244da0e6477434f016a3020f08b0a0f1804e1e8876a1a68da636584120d3895a34282ce34c90aa1c7863d0d3c69a0d38e36192916222c9159192c3c60af864a1949256867925d194c5ae1b1922670e464b488837e83991d90d3c3c60c68a7a289834e0af865216b864a7128e5a48846530ee83c6495925e39689ee43aa3a1192c5ae1b19c4a3849c3d0d3d12e44f9162))) (q (q (ReplayFast.packedGroup 6 0x5a48e3a0cf815639a81921c581ee4be8156020a0e65a48e3a07da45e59e433f07b8156020a0e65a481921c5a1b283d967a28a96228979f327f59655020c15611481ee56280824a441b32908a46806408307b808258f958a07b968e07b8156126969206487160cf95de2ee90e23ee8dfe06c433f2648155020c1ee562929205581ee562a44e07b96565a3815602081b32859679020c786064871620388ea07b943e27a8c220c78d8e29c82f246d91ae56d80f643c8bce3f78be216f900a2a98bc6020875a22389422518c3e31081b107bc1921c58c3a4be816e05581ee0cfa46e0caa0e629d88f63729556194955a53e8c223628d3668d954242c94ba1638c4a1b88b1a3364dcb30ea419208c32a208a01930ec1ee055833e39a86fa40589b291d8ad609ba0f90cfc15611481ee05581920cf946690594662648c3a52e4653555849a1944c3b1c59556126955a2ee90e23ee8dfe5508a17246a3e1264c5a21bd86b239a87351e3c9122b5433f906833e055837e91397010cfc1ee0cf837e5ca8e3a126972d0cfc15639a815607b81921c5849a0df972a5cb82e25c6891a8ed42e3234833d07dc70207da0b907bc2e207b46d343690e23fb8fba26442e3114815507bc15628582e207b955663ca0e649a8e3606487162e78a2a90698c2839995686ca0d283d993a6439f7660d41ef05582e228581921c5a0e619481ee38e98f5194ce3a55641ef9068d8e8398b9e28a8e3686ca0d283d928638e98c6644983a1b18c4e07b900e419867e62342e34a58a1638e92560b88a1649e8e36055a0d28ed891a194946655695265508e061c194fa1b494b9194ce368ed891a363869a06487161948dca2038e368ed88c62e78a2629d9fea30e8bc63fc90b63088e061c18b9e2898e367faa3b624688c68348a76375884a33e81621e3871e1c8844637b9f2612f4a170558a1683981921c590fa54595565568b7a53e50fb0558a1683981921c58e6a2e78a2a43e98f263099563e890e23eea41a839995686ca0d283d923e64e81ee64350fb2e78a2a8f888c61c590fa9068b9e28aa3e22318e6a839a1b2834a0f644898e60cf98d1448c69a2dea0ca14a915943ee0e629d98f60c6869a363924a832839664f90b64be8bc683da0ed285ca1654595565198d8e1a681921c5a0ca42d8f9e53e86ca19f94dd285e0d6906815627f8e6a0b881921c58a768ed891a0df96f25b9971a1a68c222de8a165cb99ea40fcd3e384e1ca89b46530df97190b8c3160c696f1055d122055968a19493c65a48e42055912219493c65a4943e5a2903e0b84653055968a448968e1948e3e384503f5888d361be832a06487160e8a13e4bea0f607795de91c9679194c1565a3943e5a289e60648716448a1864168b820b8832a588849a5a490fa42f967a42c95dd0b8d182055d12205582e255492664f192590b8c15638d912219486820b84653194849a49846534a7994d055c156448862e40f925255481921c5865245794f9194d03e194513734da47144bdda224c503f44881560b88d9b39886810b8d12e366415706491222a5917244d9552555903e1be832a2ad871684f836e26989be55090fa5568dae05582e1457cd3645794ba91c95420e789a64be515f0caa0f640f51370e69122554994e62f913660c849a65486e234d92827d551374489172554832a83da419448d1225a2915e473968e44da0563909691473d15e4488e465a2515f448968a50f89e658f81921c59136588a18649f905a81a969144dd182448d122473912244d915e497912e8159259497d25e49f912d457d12244b927e45751370e6912355498ee448929a44d52772888a42379512363b955262f912238d837e5c998868189276654512362f994e55481921c58b7a4a39951064e2860644143050a0b9064d12238d882a064968a554928a4a8994e0df86825c952a320a81924a291224a7c49a38e99514a2c82a06495525a2928a6538d9a63b929b81598be654a062621528b20a81925a2912238d8e3a4a299514a1d93a38e993d448e28644852834378f3291197a1448c82a06495525a2928663b92821be98be0b798860af86b21269122654994e1a79c4e1b8839660c9a964be528320a81924a0527b49e92f94a5d72a0df955549ed27a0e594654a1e2864a1529349e92f94a1c82a06495525a292864a3ce564a2c37e49d97254a1d886554995281998bd4a0d552366968949ec38a0e0943d1b4c2fa1b4515b6319fa65f84193064915a2ae918249e927f1c28ecd49ed43e5a48e42588a06658052731c18ecd49bc7021cd526b3648d8e65552673919555456c19249a9266395915949ad15e499d2660e68e46555a05644b52670e69259498ce42498525b3909559457d15e496525f5558e3e556525b0e69559456d15a457c39a53ea116537515b0e6912e49d95593b3ce563454df339090bd224c8c206d41932248716496819237c968e58f8a5e2798aba46083a20ca86fa4be837226981a259e88de2a6905a) (ReplayFast.packedGroup 6 0x13884ce1399bc277083f67ac40533fb85a63628dde02089f62528ab60af872e1c7832217380520b5809a023828207689668aa84d27949a8622c44d31b586e2627405327d894a70d899a2ad89668aa8052134499b83d8a2a223874689d40db0ca86fa1ac89f684fa12616084560368a320b580aa029809a2da8ae6131a1662fa8b1e2664b6b16981ea1cc93ca8de939d28cc9f67199c4e6fd87323588d76707897e71584de7d7a1b65d349675fc97f5255c39650485a625598fe3638dde02089f625998ce363831a48497ad259d2ce0b1984283d8a2a223495716992ce4b286b26a589a63daa12661099460c0a29a31e921e4058c4e75846f3169a0f9183c9fe39a860e1bc96de5b88d8a0e59346197a0d23d2896602047c702082de0b09c651bcc60e39a89fe1bc83964d7865e8348f4a8f880825c197122469efe5c746f318386f23628dde46b46f339a865e0208f8637786b236396fd183ce6a8a1865e02082de0b09c660e5860e1bc989a4ef98561aca1b23bb98651bcce6a7198b9e28a86f21f1a1b283d8c7a7248c4a31197c51f1e2864ea93b21ac8b7a4eb46f3197808224f8b9e294a28661e93c21aca1b261a916a620460f39a865e02082c20e59c662e78a2a1bc86b21f1860e86ca0f631e924672447c719780828a18e6a64d876b505a1b2834994a7bf99191bcce6a19780820b0839671989de2e78a2a81486f2363874286ca0f631e9c921ac91591d0c6b24f8470f1158769183d3ce84593dd153c8d23a0400b0028452119451f162851d119d4e239886be3e18c822d7400b119860e0028b5d0f1cd8e1f1400b119860e51a84561bd86b219e89568588a320f181b2166832a1c38cf2153916655794e236d8db20bf800a0209f721d08d322da84b5002c9f685a8d2e3dc8f2e00289d22eb9e692cacd62719460f400859a2ca87020c88e6a8a1865e17381f602082de4579052362860e53294ce53594da0c68dfe3e8460f34282ce4039c9670d90c235a8f7a720860e10c947e8459481457c2de541952253a8fd616b9c49414d51e540a116539500f29e8061400c4561bd86b28588b9d2c5e12633c4acb8148b16262905242d44671198aca2d7d56253f91725464acb11986b2459956253f955e538916251a94be34d8a7a3628ab61be832a1b89f5666f90da21580623748cfa342808227d8c4a3089e6e54d8c7a3c38a8a400915d119caca1194b2b5169472515a116517446746d8b2a53b94a653295028a19fa62d784652cad1b68f8a28619780822ca94ce5398b7a5354b2b845900e119951e52a89262448c224bb8b2a544500f845951e403950946dd566531950654894ea29e831a1b193f234291af1978081455e37269e4acb1ac8aca5158e6a1978f8745580812b2c6b21be832a91d8f6a84985822b285a630fce6a8504acb0c089b21da8aca3e1a3e239a865e8f29eb202082de7198c4a30f4f8755994c64c1953e1638e6a308816e6d29e061279ea9315deb2302d1b26f043eb0fa9a1d2c1c1b60778c5529dda460849b9929bca6e29d871527bc9ee29fa1520678c0a2c146cb1b28f85232cd9223251ab09ba11126fcb6290245ff26f85fd19cc06a19c476f20e876d104cd3a1044e5301b8e51460cb3e8d6509f0289f39420c54609b90a141fc6ca427477f2be877d3e1cd8e42048cb1b391b90b6c8ca0b6417b04b8179392c3be9094ddf277a2c50b8ce3a0b84b333e1a34d223c1da41fa3e912ee15285c84b91eec80e223462b34d8d923e18f9e2e0862a19387ba38248931d2874e22447bb0fa843e8c3465b0779cfe489a159000c0023d34447874874625e8d2a2a389f634f8ef27fb8d963928dde1ee8d823798bfa111865a104a3022cc465b1968125223c8ca223517384594e1381ce0663e515f5af8db67c88f2e8c2515b5ff8c4e63a512360698b20fb979543ed81662b83ee5e450f322d81b542ccd9e25e8d2a27d894a859a3020a89a5a3cba0aa360507f0ef83c215c50532e09f55405d8ce5eb83ee610500f276a05130fc95a30f4fef4ee93ca84593d93efdf063054f0b31e9e6d1c3c32a1c3a0792bdc2ce2bd4eef364831a3e8a1164369876476987d259d6d225996cd381e1166244dff47690d9372cb622f645c75c496b61719705336d7165ae85c65c24c432d68f6d171cbce17141d31e188ca0744c3f0b3907d30edb9a3bb9d8d2f8d1aa6e64bc70d09c1d2c6cc7e0fd9051285c4b627ad23212f499312da2ba12f494732e9df1250c2ce2cb48db0fb9bed208cf0a7fa460b0b38d0a182475b28f83691b4dd5a32b9d5d194e36a61445bf2808d810cfc8da43c41ef20388d229d8c4a2a8831a7e98d921b441931059cdd055cc222b8408307b815602084525a3408307b8156020a0e65a481921c58e3a0cfa476068962234d86525778c4a42f86e24388fbe424967a86c85bd194c15602088220cfc1ee0558082839969238e81921c5963e0cf95de7e990da215a0ca1a5960116fe3164be433f07b8156020a0e6)) (q (ReplayFast.packedGroup 4 0x8148d0a1ac898a27690d2542a0d24bb41273628e6a27f92e63d2a0d222e40db53a800a39a89fe55983824c1865e3d2a0d202082de3f5a0163429c968019c79014cbce34285c1002c00a014812603696da1af8ab64908e621f18a8e8748d2a2dd90b237948b30e59359036c00a0368051183c58a3139dfd036c6be0af8e623e19c66320a1d234a80d90faddc21359bc1049ce661af9aa21f140db04980aa2dd83e63cf4053002860e01498925b698965d898520bd8d360fa88b2255986216c86ce3e885a6036917d255d8520bd83ea5d8832a16c85a683d8e4a5f386e245f48b31b082c67f98b8691143eb34d97621ac872e1ca871e61886ce3e89a86036c3ea4374053002860e01497326568ab66328e061ac86fa0ca80da134c4568498581036d7aa632983e1b883ee66f9e727538d7a8aa405300282be18380525cd8d8a377808225289f60e5935a16996ea5ac82f684596f61ac80da1348456858867a85aa0922ca44d35ac96ea5b086e2670a2aa45f40db1b086f67f996c2023d0de3cc9075014c9563628dde02082be0e580da3628dde02089f62528fee169805202383222b9a16628aa0f60dc896607784d23128f09023cab60b187021c9a2aa7819d6a) (ReplayFast.packedGroup 2 0x1ac831611994fe55782fa1b98d3629e901e2b891ea43690de4398c1a16982d22158f320f4900e0d781260688352058a31e0a394be06e9546308890e54d45f71629de9170cd3642f8b861b7412717d8625036c45200280da39a865e04994e63e186b241441270208e6a0e081260208f86))))) (q (ReplayFast.packedGroup 1 0x19846df3628ddd119c37e22c43173119825049d456814946d036c2ae559400b002837e04980da2d742d33129e6d049c0da538800a0369562) (ReplayFast.packedGroup 0 0x119c466)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,2759158953851150408202),(1,14317174956040),(2,17471952156701),(3,102055),(5,17486885510315),(6,1025688344169342310921),(7,39209685029),(8,7154040715702963204),(18,55650955),(19,130811),(20,2254795924505389609),(21,10870710614041),(22,2364864803238553090056),(24,6849983777411741756),(28,14521860102661),(31,4620069674342964775),(32,108628),(35,13484349277884950),(50,20304695940),(53,6732192562617994),(54,8952321416951832),(56,14321487269511),(69,14045654620809),(72,52502665),(73,1191495956782456847743512),(80,17622426786862),(82,14039614823044),(85,1182883853707167689247),(87,27702433451),(94,9436913024114189),(100,1921853866328222618151),(102,2365496931657792978082),(108,53311151),(109,105667),(114,6838846670840452),(115,27835835019),(116,3665026476184084),(117,14251955659399),(121,3501490389229839492),(122,90664),(123,2310316863657893405),(124,41445416),(125,17622439386783),(128,14179607584911),(129,211743),(130,14179607584389),(161,14313687686277),(167,14315832778760),(171,66437848),(173,12803044304925),(177,50150958),(180,4294124812277151791),(182,2201632750865519133),(183,108693),(184,4477015813296669),(185,2310318102629359118),(186,605636479971047367548990),(197,4042485221038014510),(200,49888915),(201,58746920),(203,34006464175),(204,6838640511356036),(206,17617736785553),(207,22550610727449),(211,14320680929416),(213,8318177033165452),(215,10066995192540174),(217,7260167389125254),(218,21381065870),(219,25543128214),(220,25543128206),(221,25543126158),(222,9024752302782111),(228,15414406959120),(233,58740753),(235,14038126076456),(237,9434643668408842),(241,2310247114462751261),(242,219929),(243,20080727443977),(244,219935),(245,8918513877615778),(246,8954177917315100),(247,20079522630148),(248,17417892891273),(249,59853444),(250,2364575939473221640751),(252,10347922430381574),(253,32126883471),(254,10351220965264902),(255,139021),(256,45698694),(257,60382375),(258,30915776134),(259,60378758),(260,34022745778),(272,20486200776202),(273,66976469),(274,20492643227146),(275,20492646372874),(276,129761),(279,16105367754378),(281,15414406987805),(284,29719100575),(287,62766766),(288,9022070767325328),(290,4511953607518947994),(293,20492642438671),(294,130747),(296,1533938089839831048),(297,32139233480),(299,9434640178747908),(302,4259153482138866821),(308,6697975103176346),(315,2365585662922591349296),(327,5444222898795205134),(329,4475982331013661),(330,196477),(339,4060742749059849805),(344,50155151),(346,16455819415183),(352,6697975101863058),(364,58794036),(365,30102540312),(366,215893),(367,17625267687625),(368,4512334395232799),(369,1191921530026034286045192),(371,48850578),(372,63534259),(373,63530642),(374,31865277069),(375,17617468087953),(376,8597929985124405),(377,1737170328962028556829),(378,26881365641),(380,8671190866568359),(381,3429362481719434793),(382,20493049026058),(383,30928359063),(384,16040147130565),(385,2716933309988328447492),(386,5552838636654060573),(387,4294053612456271401),(391,21311373730854),(392,1727200572481028),(394,511695605839509748597001040918),(396,3908425483557385),(397,8951010391049870),(398,9908637939737),(399,4758337166323487236),(400,11052161512006698),(401,34426681007),(402,14179595204632),(404,15406061346343),(406,1922197202799648390801),(407,115413),(410,17486887375534),(411,4006951489216804523),(412,39219120649),(413,8881874290364432),(414,13081982624938),(415,5660817893913029149),(416,34426156703),(424,20285677914633),(425,7891200328872464),(426,17347410720793),(427,9432782736202244),(430,17626205108411),(434,4406163342649887),(436,4259573764137973798),(439,2310320025827830297),(442,34132786216),(443,20493046666767),(444,34408840849),(451,7260854181502598),(453,28507678796),(463,4404723729856053),(464,8949837852079120),(470,28361698446),(471,11406618723912196),(472,11406619797654020),(473,22276404709925),(474,162574323961806184736962353836560),(475,22279759104525),(476,4620356245875953861),(477,14595962014340),(478,31326309001),(479,4205497726623100036),(480,20080727443972),(482,4405617082800713),(483,17622441762505),(485,8178677567555720),(487,2198916836731160961162),(488,16452051345033),(490,3699935565598757),(494,22962928652814),(495,5911824443227778568),(500,31332601481),(505,4439755275993715350),(511,15970888681608),(513,15970888682632),(514,7471876504042005),(516,17626202222800),(518,4620603907913119410),(520,4620674419475448994),(521,64309897),(528,2310249452542388765),(529,16042700419222),(531,25279153804),(533,213885),(538,8177645703238280),(540,8877336112151064),(541,16245767637132),(543,8847524772546700),(544,2364612248773882309167),(546,11759150178276422),(547,1040916718497013652340369),(548,62490254),(549,33887209683),(551,17486880018094),(554,1182883607762180018735),(557,14321487285390),(559,16383207115918),(560,16383071587470),(562,2310315555570870810),(565,8670639898856598),(566,1626309079712109711892),(575,30106216477),(584,7894102402167837),(592,2326853518543317533),(593,3753621663895550000),(595,16317849118379),(600,11970670340647492),(602,11970670340647444),(603,47000196),(604,32805067465),(605,34013817539),(606,66431636),(607,16796599290004),(608,16797136160916),(609,2364720687015376746509),(611,21314999447078),(612,16867996557482),(613,8744171510289),(616,3732916477632527),(617,27832172177),(618,26737658318351),(621,10505161318092839),(622,59088589),(623,31333130949),(624,17548748608671),(625,64845471),(626,7894102390892072),(632,8879260667278900),(634,8319548730201253),(635,7931148401451149),(642,4041779467837258265),(645,16249118613674),(654,7426338631791458364),(658,58801192),(662,17480431524910),(665,23380213668425),(667,28507683357),(669,1737169482601117786637),(678,12393708111573072),(681,7444350964144305695),(688,62738063),(689,17622442815696),(690,1182883853224119134749),(691,34418833609),(692,34418833616),(693,34418831568),(694,32124522121),(696,1182883854808692582943),(697,32933247152),(699,5232362016805),(700,8812748686325407),(701,17471680821781),(705,17480965242513),(706,2292235052420207133),(707,33885114060),(709,15145445975711),(710,8421870150696598),(711,33886689996),(712,1948551218563944980),(713,11978433175173),(715,4544635778404884),(716,14539881382169622),(720,4367733418503521409),(723,15696548432516),(733,17626203261628),(735,28507736741),(736,211839),(737,196407),(743,115420),(750,26267918556703),(753,3392909547818465805),(757,8989294796833954),(760,2198555455567214698543),(762,32805067460),(770,4620108019813862414),(773,17622442811081),(775,31319215759),(782,2198555455842092605487),(783,15487164309663),(784,31870783655),(788,26205005852),(789,4618309491252808718),(790,4602202692574348450),(791,17484849676840),(793,41492520),(798,34154060974),(799,16448965138058),(800,66431675),(822,1201366262991911015426056),(823,16449637537418),(824,40026002959),(825,605635974511324186832409),(827,17626461467827),(829,17212950832818),(831,13378874284209693),(833,66968766),(835,8954165165867560),(836,12815647305127461),(837,67239614),(839,4477016619129417),(840,17626206939836),(849,34289608370),(850,17626477976743),(853,4584082117095934092),(855,207685),(860,17626207213756),(865,34155126446),(870,66418335),(874,17488603795484),(880,4472477100301853),(881,31870799048),(882,31333126341),(887,2310249450925222425),(888,20278834384912),(891,32140284616),(892,26267911220783),(893,220001),(894,26887408265),(896,23380213643801),(898,13449173917031486),(899,8876374039476760),(900,4620675383697977548),(902,8877338803583513),(904,17626477227246),(905,17626477227198),(906,17626477223102),(907,17626476174526),(908,17557070896295),(914,25547067039),(916,22279761463817),(919,66437840),(923,10699422553873933),(924,4477015540133405),(925,17488603824664),(926,14179603914377),(927,16797136956052),(929,208749),(930,5782117830693),(931,221977),(934,203529),(935,207625),(938,34426666638),(940,3736558609911311),(941,207629),(943,199439),(944,3910831196610054),(945,4758656093816885766),(946,207631),(947,130750),(948,20141395431440),(949,63530631),(950,17340703504430),(952,14252096437905),(953,21231849497),(954,2365749414710825547426),(956,66976446),(957,8877336097208857),(958,1948551218833166868),(959,221981),(960,10351220562611727),(961,29497455045145),(963,34154072750),(965,201509),(966,7893273884253212),(967,3372498558468),(970,17626207205563),(971,17005177570466),(972,215863),(973,13484350219510806),(975,4620283948412502069),(976,9024618089248923),(981,217903),(982,14252499099281),(986,49102486),(987,31332602023),(989,24206461155401),(990,215861),(991,4547520598082861593),(992,39134345),(993,4619158041767471645),(995,2870760691398346570766),(998,4758337853920645636),(999,211771),(1000,26268053304887),(1002,6550142162319893),(1003,16455824940206),(1004,12805209882164),(1005,17557488265436),(1006,217935),(1007,17622439400078),(1008,4758337232088337412),(1009,208709),(1010,16455825729186),(1011,166699),(1012,203589),(1014,7444245549811274778),(1017,20218437193225),(1018,217929),(1021,213837),(1022,2273154701721233337481),(1023,217933),(1026,211791),(1027,6849983777411725341),(1028,7444104811786046486),(1029,8952247060316199),(1031,13449243309403679),(1032,8670227180917398),(1034,9861050570910740),(1036,10699421748305935),(1037,61170343),(1038,20493049027627),(1039,9024756606415052),(1040,7642403933415576602),(1041,16315023723145),(1042,20486200776205),(1043,20217631100425),(1045,8174891275718697),(1049,213819),(1050,25010198183),(1051,9857472736277000),(1052,4472477100292630),(1054,199467),(1055,1127379202644571864598),(1056,16452052925583),(1057,34418830032),(1058,20217631886863),(1059,66976431),(1060,217969),(1061,4439367835568378503),(1062,174925),(1063,31327619725),(1064,8423450695245967),(1065,9902594472473),(1066,6555163920186397),(1067,10314247464557060),(1070,15212555105970),(1071,26268053302831),(1075,195387),(1077,15695473642133),(1082,4583548433297586713),(1083,34132786273),(1084,14320815146638),(1085,2143214871364120891942),(1086,7895341500241959),(1087,6626779440945289),(1088,15416558141486),(1089,6203807700162693),(1090,20493315102218),(1091,32128192134),(1092,16448965138055),(1093,16454869929609),(1096,8880503926069287),(1097,9434640984054276),(1098,8954174025024028),(1099,4295322534408691854),(1100,9024618897979580),(1101,2310318100881632815),(1107,28642216084),(1108,4830536183835791876),(1109,4619896918565222408),(1119,3429362495678609449),(1120,20080192932365),(1121,30106239016),(1123,2143215221273492738599),(1125,1755832607058751941145),(1129,1737062235410834150415),(1130,8424486197093007),(1131,115284),(1132,4620108021844965414),(1143,15406061338141),(1144,1533938093598714888),(1145,615193585480638165889333785),(1146,30102535709),(1147,8877336112150553),(1148,7891207845591065),(1149,8877338803583001),(1150,17626205115068),(1151,76423),(1153,5497139089662284806),(1154,6554201847511065),(1155,2198555242800705986090),(1156,1126334332071501910554),(1157,15406058192409),(1158,59095229),(1159,12118025642636),(1160,4620604457400231082),(1161,14317311564933),(1162,2364575797770573599269),(1163,2365369207839256508457),(1164,61164173),(1165,62212745),(1166,5782654701605),(1169,8954175513229423),(1171,2310320022336858655),(1179,17617465204383),(1180,130735),(1181,17626207196860),(1183,130719),(1214,28491950096),(1254,28493292681),(1261,20080727443981),(1265,66976443),(1269,14595962014357),(1274,14183645126737),(1276,605617924223379307260442),(1279,15420849431117),(1280,7893277768440861),(1281,4547521698273738798),(1282,1210977306718549770795046),(1487,10488934797429258),(1490,13767261299209),(1506,31317642895),(1524,6131989379299353),(1532,8952247052432942),(1570,17345787771444),(1600,14183645102673),(1623,8178122433302569),(1624,37798431),(1625,4580732652604373008),(1627,7010348564458771462),(1632,4403372845578627644),(1633,8178122433841193),(1636,4023837646518253609),(1637,1299467168106156550),(1638,45698697),(1640,11978420804636),(1641,30915776137),(1643,45698703),(1644,36133688847),(1653,4041357255369047581),(1664,25550747299),(1668,20080193718788),(1669,17416687291012),(1672,3429291438800135206),(1674,34409642159),(1676,34418833624),(1680,11056628142729757),(1682,1211263556287815114392738),(1686,8918925657080994),(1695,31333126309),(1697,4618383166065900585),(1698,6147422235541944380),(1699,19364385414),(1700,25144671886),(1701,25144671889),(1703,4439684908055106198),(1712,20493050336783),(1717,8172963624942109),(1780,34426707134),(1781,6556258866583079),(1783,4185966406041653301),(1823,4403832714706348052),(1837,4259644135578885284),(1843,4512340042358286),(1846,6909078241572869),(1859,20075359522853),(1868,3176378942449798181),(1884,2198591129836156902953),(1896,4295322396969738382),(1901,4187236143350227080),(1905,16316501401741),(1906,34426711227),(1924,25400736816),(1934,34409111615),(1939,34426707131),(1944,7894100523116048),(1949,1921998830070982023740),(1975,20079519484420),(1977,1007151529888315349514),(1978,32132126375),(1979,13378874294433309),(1980,5588619562386745881),(1982,8918308121838754),(1983,2996110820129305),(1984,16311526184591),(1986,16383071298190),(1988,27836912270),(1989,213845),(1990,181077),(1991,30915776143),(1992,8847113526539938),(1993,16454879108267),(1994,4439755275991616150),(1995,63530647),(1997,64317079),(1999,785430348292074779144),(2000,7155734524663464994),(2002,166669),(2003,2188249422189675194900),(2004,203557),(2006,27432946341),(2007,101029),(2008,153357),(2009,3500504126221522052),(2012,2253894699800775911965),(2013,2292126543291641391),(2015,3826243863183645724),(2016,203559),(2017,14595962014345),(2018,1211263736361292946569378),(2019,199463),(2021,14321487286926),(2022,13081841052814),(2023,62212740),(2024,605636479231556136762423),(2025,26268053304879),(2026,64309892),(2028,17626476148383),(2029,23381421615641),(2030,34426698399),(2031,1996002546301737705101),(2032,62740135),(2033,24206461151824),(2034,6697975101863061),(2035,15695473642125),(2038,14539889844461070),(2041,13449243309407287),(2042,34426713326),(2043,66976494),(2044,14595962014349),(2045,16454879106703),(2046,2364936085737406488105),(2048,9020142306491452),(2051,1182883853432964804127),(2052,4402138085548386845),(2053,4583130353941121560),(2055,2093475991198667276),(2057,16313948932740),(2059,9471478259026436),(2060,8425176210956967),(2063,4620674075600714914),(2068,2310320026237037085),(2069,66976415),(2072,4472477100292633),(2073,4512334934207001),(2075,26199333828151),(2079,34426680991),(2080,20486201562639),(2081,7570453819867314236),(2082,17338552350772),(2083,2365748637763988173965),(2085,23376050819604),(2086,29980718254),(2088,7332601490144943),(2091,21388970456631),(2093,4620072972898303023),(2094,17622434922126),(2095,4403895599917593),(2096,150285),(2097,22279223282185),(2098,13378874284210235),(2100,34418823825),(2102,17626477227167),(2103,2365785338230951475376),(2105,66962079),(2106,23529860241),(2108,21213753879),(2109,23529862289),(2113,4512127327398605970),(2114,11759150178277902),(2115,14038137640073),(2116,8424486197076111),(2117,4512334934207005),(2120,17626208770748),(2121,49102483),(2124,25550741633),(2125,10877030120472),(2126,10870710089753),(2127,25550470798),(2130,25011505796),(2135,8316456219265169),(2136,15212555105962),(2137,16797136956050),(2138,16797136956083),(2141,16797136145029),(2142,28642218613),(2143,27417975433),(2144,14045251968653),(2151,67224277),(2152,25279143563),(2153,8947705124764701),(2154,15412515335197),(2155,11976541760558),(2156,30253334161),(2157,3392910653373043239),(2160,2292129226040578622),(2161,960764735757185739289),(2162,17625265851096),(2163,31328406153),(2164,66431684),(2165,7895689151454857),(2166,17349448419532),(2168,10492233734966797),(2169,166665),(2170,14389802781321),(2171,20079519484429),(2172,20079519484425),(2173,923708835992394799626),(2174,29161229444),(2175,21231849500),(2177,30075272728),(2178,10870706945053),(2179,30106263592),(2181,32140284639),(2183,4313795361203363469),(2184,496772189428932916024329),(2185,10351839440555529),(2186,14251596992222212),(2187,10310947318273028),(2188,9431337881834500),(2189,62741671),(2191,20493045880330),(2192,61165193),(2193,61165190),(2194,8212340430670980),(2195,8881871597354525),(2196,62738054),(2198,8877336112151581),(2200,153353),(2201,61168807),(2202,29976239749),(2209,115405),(2210,14252096430734),(2211,26881104521),(2212,1996074744839839223940),(2213,2254040225876890908720),(2214,6836920374336134),(2215,16934844335774),(2216,19364909700),(2217,8353908740159153),(2218,15284770004135),(2219,59853461),(2220,11440147370611716),(2221,7825802240273542),(2222,64309901),(2226,137993),(2227,1996074709655453241476),(2228,16315023724741),(2230,13975829765705222),(2231,34011454097),(2232,4547101556921633308),(2233,6627536026018444),(2234,33855389207),(2235,8951415958417941),(2237,12045407295624),(2238,15694935958157),(2240,83605),(2244,31998188233),(2246,6849983777409644604),(2248,9293627406424585),(2249,12942928582788),(2250,16455415979175),(2256,20486200776207),(2257,17347406790184),(2258,47009413),(2261,10351221367918095),(2264,19661703626254),(2265,64320691),(2267,61164164),(2268,61164169),(2269,2364611826561819893289),(2271,6626779440945284),(2273,7613663604445316),(2274,4294123300446821929),(2275,1996037588076756799529),(2276,4472477100293661),(2278,29180139664),(2279,2364720687567690043964),(2280,4618312934497517621),(2281,4617889892538796553),(2283,37820041),(2284,2365477294646656792623),(2285,67224272),(2286,17349179200204),(2287,15416554445864),(2290,17486880005263),(2292,2365731541876997992660),(2295,8812954844755626),(2296,115408),(2299,3876132708717076),(2300,34426165947),(2302,15147331839605),(2304,16313948932745),(2305,16039071025805),(2307,2290824721524350484),(2308,23529857559),(2312,1755653094604706962985),(2315,66976433),(2316,62750375),(2317,34426707155),(2318,17626468277415),(2319,1737170469836129591343),(2321,10915890115400217),(2322,8213379964543113),(2325,59088585),(2328,3516415065864699682381),(2329,6867998175509126733),(2333,49102478),(2334,7444458927812550221),(2337,23530913425),(2338,14251959336593),(2339,4293630716953776678),(2340,4618310869149841433),(2341,605636479971047366762558),(2342,1736990112672209195556),(2343,3391712454533980680),(2344,3392909145705292296),(2345,9024135441238660),(2347,17625260313220)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28432,get4 s28432 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28432 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27e9e922b188d2288a1624ca87928284a7f69e898603c868a7814a3334b80f27818146067809e73c842e07f498703c824e78148f703c9e0669e823a0818066110868b33c9311110c62e132845677081321109f6205c43eb4c4868a22985d60fa48e31359dc11a2deb27938a31175c8a66f084e213a9d6a79c8bb21bf801514fc1627aa84c620e8b9514cc2166f043b309193250dec83620e9e9205ac7da7a041678999d6903cc20618b99de03c91be59b91c64cc88e223d9e9224e87a656e837a1f687ee1fa9e827a88b3a2f283b211b849e1249dc26d29cf2059816a1079d6a2b69eb22fc844e3d19f523f49f426848762340895a7ad8d524089f360b7a3a10ecd5ba59b9eaa22c883a3218d726d29eb28ae8ada48a9cf10ded5ba59b88f67a49a7a0de849e1249b4a73c922e084841a6f08c1e75a437b56e966e0819eaa22c8d721ae8a8e0de83b26d2848e35a922d0ecdeaa058883a1308b7e7a0437b118846a48b9b4a1f5898503cc20618b80f211b849e1249dc26d29cf20ec813201d8fee0de9a7a2b38a2628a8a8629fa1621a28b1e4118fd614c853e7a084ca75a9bc21ce844202f8f46008829a1754acf2b38fed0decfee03c849273c849e6d2846e77082060dea1623f5854214c8f710decfee27e80f21279b4a1249cf201d846e7708132081862e0de8ac613284423d18f4e7d48eb619c8e127a89bc21f58c1e7a09d6a106801d3fbc0f2124812269e8f0a07f4f737ac863275a4f0b69e9cf248b841a0edcb5a3db9d6907fd30e50780ee56a40f3081862e7aa81fe77080f20ed9a7a3c2848e73c8f728588fd6132854214c903a7ac9d6a3d180ba106a2d93f5c6fa1e3835d3dcc20607f80f20ed9a7a3c2848e73c89fa7709eaa18b99de679837a2b184ca40e8f467d483ce48b841a1f39d6a2e985fe3d2cd5a2744f0b7709eaa18b9b4a04c806617e8f4e305ceb608d81710edc7a6081862e0ed8603022a3ae06743b77709eaa6d284c204c85fa3d18fd21db9e822dfa1ea42140f307f820618b83b66d2811669e80f2305445b35685f103cdeaa03c872285843b77709eaa058813213085fa7d68f4e7a08eb620e83b507fdeaa0818456118845a11a9cf26d2860207f9a7a3819e92244835e8398ad107fc1fe7a087da1de9e923bbccb27a841ff1e9807620e876e3f18eba060812e6f080c691581fd180c46a6d282061189eaa0489a7a3819e92305883a7a080f229f86023a0d22e07a40f31ae8c224cd95be03c965d305d32656b80f25934aff4218afe7a4437b0818c160d7837a2b44e0720d8e05399de8220e82364c94e1304b821205c4e0708f932536dd1b27ac4b977d69e81030cb9603083f92bfc83620c8afd36cc8a67fd4d2f8679bc236c93264b593224be87567a09f8636d422f08b9bc1315c08a8a84473444910d081c206315847286ca0e60ce8ad111ccd2e11c4dff23d88ea4c8478f27e878d36dd3d69244db3088821669e8d7b0459b4911ce0e62b4847278187360b1858e33cc58a4c34ad331e9eb222e8c4631295d911ce0e61c89e7282e99ae75a8cf22b584722b44cf324488a60489eb269e8a321449749315c20633c8c560cec7020ce4c57578964258986c63154d6378187721934cf30818cf234bc70268a4cf359b933223d9e9259082065788cf28449eb2312969a1c29e721b1962533cd5e25908eaa5a686d6315431731e9eb233c8c4a0c54cf36518c4e61048e324c9e924ff88e12d7d8fe63386c6610405b092823209580590d7cb5e0d74c5779c962657895ba0fb9d6a90c99ae41a9eb26f0850a7704b6b10984161089ea24559cf12d7c2026f08b5e4ca81ba4c44b5f06981aa5764b2b1c187350d7d56e561930a080835d262d58255f8756562435f06b9bc1081c206114835d22ed5ea31396850d7c35e510969a590962681996051f1cada75a435f08184520d7477313384d61368c550d7c20642395e23bc8722781858a56e42f32df9e8201e883a1f19ea9081c8ba0818b6a563420722e87725a5966e59094420c78d8e832838a0bc90b64cc82063e785a678187361b087060d7864e13595e11dce19e33c898a8348d3e27f8b2a1dc9eaa7a08c228b8498b2628b5d33cc95656b85a6781873616287065754b7b34fa39a38448e34fd893264788e27a44b6b56095923088b5f2ca9ea924bd3ea24b9e912cacd3e27f8e112bfdeaa8b49e81266ca728c648bb22e899a83485a67818afe7aa8b0e2ca9eb237b8bfa7a88c6e333891a7a44b2b3278dc67a84aff1699e068348a7b32d8c923309ea27ac9e922e68bda2468afe31b499b22e898a7aaa19e2669e06259808229e822e090824e016dbc20169b4929ed2d64c78d8e3779315266cb0e12784921668d567ac899a28c838a5658c4a55b4a334ce8c4a4c4499b5088c4a512498b2558c22259d336564838a511495750d95820e2932522ed69659b96425a6958e83290b62e0901e58948b35a58c2259b47c711e8b72770a1da04c9eb205c86637d89109) (ReplayFast.packedGroup 6 0x1987a673c88e2781823a10b83ce3c88eb6261ce9e05c801204048e373c9a7a019805e2ae88e27a487d67a886723c88eb63849bc21f9d1aa1f948e373c8b4a69e806667799e608f883632381867ac8eae7d49ede48b841a2e69d6a17f8d5a7ca47ff1e9837a2d1864623888120869e9204c9bc21ff9dc124bcb460178aba2048c8604b9eb246a9bc123dc46277048eb4608f223ad86ae3279bc27ac826a84448e301e824a20ca02e06148d303188d21079d6a14d8401234cbf20078f127e3907a26d844a75a84ca66b48b346a8ada6f09d6a10789aa3c4801d204c07a8ac875d091c2467a447ff1fb87a27a887e73219eb11ddc43a3a68c9e0408f9a7ac80ba6f0856a75a47531e99a7a08e86467aa807a1d49e921ff88320618eae3a98fd241e87731d78ade1a2871311e9dc11a2c132878844a75a84ca1358ba67c79bc1191c07a20e876e7d2818518bdb4a781823a01e9cf210b801e6658f22004a22917ec23606145d709785d67a886723058f21175c25e0178aba67799e611b9dc217581723ab9f5287c841a75a8ba617f8d5a1f945d7083821224c9bc22298c1e3dc45cb08f883287d459f73c9a7a01e883a1db8aee3f1922e1068eba75a8e123079bc1150c26a0464443770813244241e373c801e46081e10eddb4a01e9e060178aba73c83b63c88eb61ab9bc2110a1d67a44443092844e06143b7007918210583b67a844132e69a7d0fade92019823a0178aba20e81863ab8ea63f48ebe8318c927a89eb224a88862299bc202d812e071835f13284e205943170048ec50bcc27e24e428b2cd883a888425f04c846e770422f04b9a7a02d820e01981763a98ebe070835a80042072ae893a7a4823e20d88fa4f941e31059ea206ee24275a410b2db9fcd03cc7b61eb9ea29019e81017c1e278181ba08b91c259b91ca03c82060bc825e7a48cc233388d232a83167aa9ea259f9eb2042810e2d68b9a073a1da0179f227be85ca104425f7818916098828a0979bc10c5da7a08b81e278181ba3309eaa12a86890bcc22e0789e0606e966e03c820659688ea7a4826224a9bc20fa825f6a4958e0d686f679c41e306e80f209e9e92097822e59b88ea234965a59fa28a2888a42127822e7aa8dea22c41bb08b80f208182f206e810e0789e0656e858a57884568c941e306e9b4a08b966e03c827e7a488327a0877a7a882f20de9eaa2db835e0818c9a7ac8c8287641bb06e9e066d29a7a01982f208b80f208382060788916110828b59f95e20c58c4e7ac87727729dc22ea9f25078c22e06e9e066d2966e03c82067a4828a20d883233388d232a9eaa7a09ea259f9eb22db81e287693c619a41bb0bc822e03c8206167891609b967e6f081ba6a4958e0d69e7219185425a68c467ac41bb59f95e20c581ba81f958d167c22e59b9b4a7a488367aa88327a082f203c820669e806608399de679844212495ba73c922e10687de502444f20d88327aaa4027a042f30bc822e5969b4a59b80f2083820623a9e9209f826a24a9e066f08a7e0fad5e213584f277085d67ac42f308b9a7a59695ba03d944108bc0f283482f203c822e6d282768ed422f0bc822e78180f208382060fa891a09a8a7e6f0a19e7e19e827df844e23842f303ca0d269e82f26d280f208b9e060faa19e7fc9e820989bc2246820618b844e77084d68209f7e3d19a967d4898a0d6859e7aa84aa73c842e743459f7df820679c871208b9e0629e80f1113c2061159f7e13884f275a9eea7ac43eb7a48cce32a8cc27a89eb27aa8b5a2fe8e5e30d42f369e806608b9e0603c820e081862e0bc9dc204c81723a9907a1dc90490bcc20669e806603c820e110822e781a19e0bc853e11ea2d273c9e8210b801e3c88eb605c8012665875602042f3575858a56b422f03c822e09fa3b508bc0f28349a7a03c820618b822e6d2827a097818e11a849e8679e926f087767709eaa7a0813a3948fce17e422f03c859e69e820618b806608b891a09b9bc204b8e123a9907a0bc9dc28d08ce211384fa7ac8bde8ca9d690bcda7a0198e123ab9f5267799e611b84627aa9cf22d29ede1069d6a27fa2a908bcafe593943603d95ad03cc0f278182f24cc83ea6d2822e0fa9b4a03c9e060bc933269e82266f08146067809e1a2dcf210b95b90fac0f278182f209093310d7c37a20c9eaa4119e810bcc9864c988f603c9e06081862e2b383ea1a29dc20bc9b4a85f84aa6f09cf282084d63d193127d48ac61f687ee7a08a327a842f31a288f626182064c983ea27e80f2781816212c82f22448a7e0d789c22b442f342188120bc468b261820603c9e0611586890fad32603c9e06081892e37f9e920fa8d7a29fc456058844212c807a87a9e8128cc432007498703c9e0623d89866d2822f85f822d261c0f20909e0523dda7a23d9b4a28c87a603c9e06081862e261932629f84ca1159dc22b384aa73c842e01a8b1e6f0a1827a0801e6658f12004907a5cf4b1f3e6a2628204acf7aa8c224cd8a861ae4ac7)) (q (ReplayFast.packedGroup 6 0x2dc83ba11e837a1d49dc23a99e8204c907a1d18b7e4429eb22e6a1da3489ef90ecdf5a7a088321eb964d0c5da7a78181666d2823a019801202783161e985320ec9ea114cc7a62319b4a0279e06306805e2f087d611e9e82770813205c8eae3a98fd241e868a4428ade1d89fc64189092335431769e9e060599b4a08e806602780127d683167a8a39e0ecc7763ab837b11e817204c9dc10c5db4a781809e11e9dc204c81723a9907a442822f37b9eb1059c01203cc4aa02740137819a7a73c842e03c820e05987a608b9e920049b4a0c58f22460a1ee0c2c30a7a8401369e80f2059822e7a49e06004835f3339ea1004de0602787a673c842e01a8486770801287c830b2d4828b35a9eb5004c20e3c48f2241e8e9e3e681026f0801202e910a36d422f1e9820e7819cf210b806a027822e6d2862e7a087d67a891821dd8f223ab898508bde0673c842e01a82626f08f9a3a58f1608b86727a8422f7819cf210b909e0079e81059da7a0599e927819cf210b95aa10b805e23995ad059c0f20839a7a7819cf210b806a027805e2ae81666d2822e7a891823c88eb63a7817200480fa040a39e0c28b6e4359c6508bc05e2ae809e03c81666d29a7a7819cf210b806a24a822e87b801e2d49e827ada2d212c8c0634aa3b908bc20e0178f223ad8e9e38481726f080120778ee603e41670839a7a0989bc202d810a7a09e0673c842e24a8486221801e7708f1204e84d665b40f369e9e0673c842e03c9b4a08e930d03cde0669e809e01780f21e981667a4805a23b9325059dcf27818aba2059ea229f867103cde0669e805e0599e9201680f24c841672ae8939027c35e169809e7aa9b4a0599e9220d83b1081c11a0318531059c05e2ae835e0598a7a7a8809e6d29eaa08187a60de87da24b9e81081c27e04841670d7809e6d29eaa69e8166081820e09b9bc204b822e7a8828a0fa422f0279b4a0d7820609b9bc204b820e7aa822e1e987d67a08b467b9422f0d7820609b9bc2059809e6d29eaa0178aba7d6892a7a0888620e822d14dc7d67d64207059809e6d29a7a7aa82066f082124c9883a0fadf5e7a043af14d99ad081deaa0819ea20d7805e2ae87e5081da7a0279b4a7aa805e08187d639941670279b4a69e80660d79eaa0178aba73c83ae081892a083826e2219bc202d812e3848eae3a99f523af93b6071922e10684ca05943af0d7809e6d29eaa1e988e21679e810d7deaa78187de0eb809e6d29eaa781835e69e826a6f083ea87a9e8201e87fe1ab8eae7e08c927ac84127a8908a37e9d690fac09e131435f23183ae083809e6d29eaa78184c60fa87a6191835d0fac09e6d29eaa0fa8b950ebde060279b4a7aa83ae7a4805a20d93250ebc3ae69e9e060279b4a7aa805e2ae84c687a9e821ff89390ebc09e6d29eaa781823a38193267a4883a14f835f7a087d628c409f7aa805e027835e09e82727a4848e1f2435f0279eaa01786021239cf22ae9a7a1f2806a7a485fe0f38f223a7835e6f080b624e87a63f0435f1239cf20f38f1241e9f8e11a9dc246a9eb226d9d6a30780a33219ea1027deaa781809e02882761f740a30279e067aa805e2ae83ae27e87dd027de067aa9a7a02884760279dc20d787de0838bee0989bc202d86ee04e84d63d38eca06f835a79c89a210e84223249ea275a9eb2159a2650d7c05e2ae819e04a81466f0822602d86ee13593263d38eca071888623389327a440a369e9e067aa9cf210b83ce3c58f5e02888d628c820e0989bc20d78595028da7a7aa9e0673c842e0f38f223a78d5e01a805e2ae84b6053819e0289e823949e923249eb2844893a6f087a63e641bb10581b9058dcf27818aba09da44a7a884322318c1a05884867708ace7aca11224e9bc21e987da135813a7a09d0e3a28aee3c48a567f1907a417844a3fd8bf62124acf9128ac73279ea129fc42e01a8f223a78f9a3279bc28449eb1205dcf2781909e7a08b562ae893a1e988c610b806a306816287c8e8a2bb8f123c88a567f1907a3a7905e3e68ff66f0884a84488167ac910a1219dc129ec7ee0bc49fb02299de679827627e9ea21099d6a03380ca04687ea8ad49fb09da4490ebcaba27e83ae7a449fb7819eaa27e87ee28cccb67a849fb09d8939270c08a09da249235de067aa87df3309e9117fdcf269e99de679922e1069d6a24c893a2e98d7e17f87923d247cb73c9a7a67988c62709e8202889fa48b841a90187de1f29d6a8a48ba617f8d5a23549fb2319a7a01a83ce3c88e9e24089fa2d88eed27ec0a269e9fce2d387a627c810202c80b602e9bc275a8c1e14d886a0d949c373c9a7a1eb882e2bb922e1069d6a3239eb214ea26523cc17223c81810c5c0663ad8e9e0c58171262c066384a2ca3e6463f73c9b4a69e80662db87461e9863e08f9e9217587d62cf9ea118fdb4a0979cf201981723ab8ea67d48e9a41e86727a8898a6f08c1e18f9d69262c46e7709cf26d2a322338841a7ac9d6a2e683be14ea43280f8d55238da7a) (ReplayFast.packedGroup 6 0x88d40c301680c21248161017dea2004882a69e922e084805e1eda39e2179e91059c01220a86723c88eb635780f28319e8221b9b49058c16273c40233f49f520ea873a2d5876600883de256829a0ae939a71941630309eb2016801220a849e11b9b4a770825e2fc80f23a9907a112850680040c37ac9eaa03080a103cc07612b40c37aa80c2455805a1239b4a7ac801220a80661189dc204c81823a9907a338a23e6f08c1e8ec40c30169eb27aa80c269e8c8e7a4827e1fb8121030dcf22d29eb2016806a03c9b4a0589d6a30780c26f09dc266c8e11058c06a004882a106a1f23c88eb617e40f32d29eb2016801203c9dc20469d6a8ec80ba1068b8e1a883f9046c06a2d2882a3079bc23388f463d49f523f48e860f78c8e3449e922189e821d98d0a0a240f311a8059030c05a148a265016de060469e920d7817273c9e060169ea210c811a7a480c2004882a03c405b73c9e06004805a030816206e9d6a105811a7a4882a0599dc20709b4a01d824a0618eae3a99f5241e9ede2b7a1e1070de0606e9d6a105882a21b9e822bb87a637b41bb2e68b5a2fe83be37b99a62b09f1204d4167058811a7a480c20169e06004882a1219b4a01d824a0618eae7d49f820599bc206e9d6a105860506ecb9a44541670f099de67980c615783f65e2866a75a8dae105801e7a08746025833212240f303c9b4a21b87aa7a041630469e920599e05046c0c206e8b72016809200488666d2885e7a0807a781882a0709eb22fe813e7a88b3a0719dc204c81822048eae1e99f820469d6a42281626f0411b02483ba0338bb2669811a159890e06641c706e847a03041c303081ba00488666d2885e7a0807a781882a1c48132198818106ec0c200488666d2885e7a0807a0169e0620a81e23c88eb644940c37819eaa28c80c205ce3720164163031854104fc7ee10440f3092807642b9181030deaa78187de1319eaa781805a004882a2189e8228c80b373c80867aa9e062f0809e75a84161e08aee48e8f122769f8e3249eb212d88c603999da678814e1e89bc213880be8d580c20fc8b921f08fde404861a1859e723379e45027c0ce270405f019812e8c8a2ca05d405b017805a69e9e06004882a0279e9209584aa6d280660618eae3a98e9a41e80b203c9ea210e87b63b1898a02e8c0903cc012016805e7819a7a02784aa6d2806620a9e9209581863ab9f823a9907a02c80f2770868a2ba813e75a80ba10884ce0fe413f2e68bfa2dc83ba2b08dee7c48c7604dc56606640f3017847a01640b36d29e067ac847a110409f004882a21788667a09b4a01b823a0618eae3a98eb67e08fd241e8f668319ea202c9d6a02e84223f99eb20279dc21a284ce2ba83f902cc8666d2885e7a0882a2e98dc61e98771017c05a69e9e06004882a7aa805e6d2806608e81863a98eb641e8f6603c9dc202c87dd03ccbee1a28a3102ccc927ac8a32027c23a2e68db26f0809e75a842240c409f2e68b667ba9f122f6405f7aa9e0628c9232016da7a781801220a9cf201a842e016805e6d2823a0618eae7d491820c2a1f1017de0673c842e20a886621b9e927a087ae2bb405b69e9e0673c842e01a801220a9eaa1e08f223ad805a4549b49016c0127819cf269e842e0169e9209581964c3405b69e801220a9e067aa9cf22d2806a10b87823249eb23c88d5e2189e828319ea22e6875e1e987663c58f5e3a784b60658c1236c9bc208980b603e805a4cc890a31d84ca165405b004882a3c98e8623199da6788aba2959fc624d905a41788867c5805a04f81363f68be63099fb64c5405b3c48ebe0e381c1004c09e016849202c9e9203c87a673c809e004805a1279b4a01d825e01788f23ab9f520589e821de9ea22cfa1ee1079d6a2b68c9a7ac41632d5883220440f30278012016849e6d2805e11388fa59340b373c80120178aba016809e0bc87da7a08a7a7a8849e6d28076097846e77088b27ac88d26f08ce23d38eb688c405b01680b2004809e024847a8c940b303c805b78180120589e9202c9b4a0169e821de835d016dcf201d805a00488320618eae7d481e102cde060589e920d79e0673c81627a4801201780b21de87a67a088ee06e8aed059ccaa7ac40b3004805e0279e060589e9285f9bc20169902221822e02284867708ec202c811d058dcf27818012027805e2ae81626d2807605987ee23a9ea1059c05e004809e058a4020ed9e81004c09e00484920049a7a0279cf20599e920719b4a09781727a8826e1e9863e7a08b56172417369e81667a481c66d2823e004809e097817273c426f2d68f6e11b9d6a770863208b41c7004849e027416769e9cf201a8012027849e6d2816618f9e822d585d5059c012027849e6d2825e69e9cf201a805e2ae893a083826e6f080b60599ea205cc06a88b8671059c09e0178aba24e826e6f0892a221820e1279b4a0978b5a3db846e75a9dc213e81c60ff8171004de060c59e920d79a7a00481666d283167a483b2781823a019809e))) (q (q (ReplayFast.packedGroup 6 0x2e68b662f687d677b8b461e99f2611d8db22419b1a6e6825204b881108cc01601e849a0fa40170269dfa00483fe01e8b9a005809a77e801232e9df208c8b662f68a021f59dee35aa2ae7809c1e10cc97e10c40170269dfa00483fe01e8b9a0058a15110cd6a35fa2ae7d79e0225f9c1e77b8433257808110bc3ee58a440b1069a450ffccae77d43b329d9b190eac22a6e643a717b9c1d026c012026829d0d8c99235c435f0e9930d026d1fa02642bb0ee83c212d41ff3048b41067cc127c981ce117409b004829e026816a01e83f2026c0120a7819e026807a0048b9a08c8b6612982ba2458c6e3048a15067c0120ec858a36a409b0ea809a05ac706345409b004829e00483620ea807a2e6809a2d984a627a8c121578fbe31b409b01e8b9a00483620ea84b61318c12157814e31b89ba3ef8d6a0d7a406067811607f89ee02681690d8c22e16483610eac0120a7807a0ea83f312683ea27a849a304845e00aa36d0fac4b63049cb50edd5e639195e10eac07a0048c7a0ea89fe26e829e3c38c7a2e684a60058fbe24487927ef84bd0ecd5e638e95e90eac22e16383550decb9a005436700e802a047436356f95ba38f95c10d7c4b61318552053a10e030435757995ea38f95e105cc172020418309b81810c5c316105842673843177278432756430b2c4a3d10bcc6fe0fd42bb32f8cd27a2429f32f8cca7a5429b4c1930238f92fd08cc23212d427309c9b921339b850a2c56e1cd427313591a509bc25608e9b3d08cc55a1cd405b0169a6608c99fd094c83a20d9dee14d9df1091df5e2a48d7237aa2ba21f422f4cc99664cd421b0be907d081c7066f441fb0139fe9078c06604041c7510944638f9449070dc5a6b3883a714405f0179d621389bbd054c15215580d5061dd66754895e6fd418367d824a0a7417f05f99f608699fd05fc22608e9ab505dc43a1089d5905ada0605a9a76698895e5e9417367499c6257997d05ada6e36f9a75059c24e927412b2e98d7e11640f348384da1359bbd021c08677e40e30389a1a10e9ce1038c43210b9a69031c02689140c3926842e1059a2d01ec07a77e8012021cc8a77f407b0088011017c4e613c9b85016c2560899bb5008ccbe3299ea5007c54a1cd4013016802212480c20168022004882a67799e673c801e0179a7a2b69d6a1079ea22d687d237b87a61fc87e23569e82274807a0218b561d79dc23f18eba02f80f26d240bf0228272032405f73c8bfa039841a48b8f0a75a8b9a3079f1280c401f73c8022030805a004882a0179a7a01e9dc21279b4a01d80f23ab9f527b7801e2cf9e827a887e237b405f73c80c2008801220a805e75a80ba02f9e9201e9dc20319b4a03c81663ab9ea23a68b5a2e68ec61e98bd9031c0ba01a882a21b9e822d587ae1d78fc63a8825204040bf73c8022004882a21788667a09b4a2d5807a77080f2830a1f101ec02211b8059017c0e60308022016801214e8bb23eb881e01780e2102405f01680220308bb214e8fae004886615a89066d29bc2310805d008deaa0089ea207080c2016812a69e8ada75a80c602480127aa80227a880be6d2882a09f81721189bc2770812e13ea23e3d38eb612b817e01e816a081412b04a80c6004805a0309eaa0089ea202f9b4a20a806610a9d6a2b0846290c9bc27709e7212b9f626b0412b031805a0309eaa0089ea204a9a7a2b69d6a2e281c22b69d6a05c9bc21189dc22fb8eb105cc27e15188a639e412b7aa80227a881c20089ea205c9d6a2e2801201680c27aa80be6d28066031882a04a9bc204b821205d8eae7e08f0223d412b01680c20049eaa0089ea202f9b4a01980c620a99de6798546420a3ca1189dc212b8eae7e08fd2413a0c613d9e8279c885221683623878a4d031c0227a880c20169cf2031922e10787c5031c01201680c27aa80227a880be6d2807620a93b63c88eb603c81820619dc204a812e14b8c7e6f0824614b908236ca3ca2ea9fb102fc0be1239cf102fc0be69e8ada75a841e2b69d6a2e2846a7708bee3ac9bc215180c60d988a6070ccb27a440bf20a86723c88d5e8319e8232c88627a440237aa80c201680122e6817275a81ba6d2802269f81e201680c21189dc22e69a7e1e9801220a806612b8eae3f4876e0fa4023004805a030817275a81ba130817275a81c273c841a69e801201680c206e9b4a01d8b9a20a852e7c981c66f09f1202f812e2f681822d88eae0089e81071c52e7c9881e00582660318db205481fa7ee8879070c01201680c205c9d6a06e9b4a2e69eaa0709cf269f846277081c6078da7a04f87e221d41c7004882a02e80660718eae12b41c71e98fd23a6876e3b19e821f59e91070c01201680c205c9d6a06e9b4a2e69eaa20a80764ed8f223ad80f20618182770812e14b9f266f088a60d59e9221d823e8739a7906ecb9a7aa882a1239cf211a9dc22fb81ea1069a7a0709bc202f813a1258f4606e80230218021070c27231541bb7a087e23724173030805a058c53a) (ReplayFast.packedGroup 6 0x7a89e92027827a17f811a69e42870589eb109cc54a11c40c7031a36d087e23603cc0f230e4023005802288d8016087802309c802109fd99a038c0e272c9a4610d9df5087c2721598735059ddee1ec9df5016c05a0599a4501dc0760874273005816209c412f87ea4a5039c0e604b427315b822b40d8015088cabe125417f05f83b107fc0822a59982293415b293866e0568c7d02cc0b292841670ea9df1045ddd20e99cb102cc1660889b99026d39e39093a501dc0766cf82126ed407708f822a6ad401701d80167aa9e0628c80760059d6a0269a7a8dc809a69e9eaa78184c63309e921fb827642781167a0882a02c409b7818b6a7aa81fe3309e923249eb210487a61f59e8248c9b4a08e809a879876d07fdeaa7818b6a73c84b607f83ce1e98f123c88f167e38d5e3d78fe67ac8b9a1298b627a08e527a48db26f0822640c41ff02e9e067aa9cf212d806a0f38f123c89f8e3a78fe60408f9a7ac82566f08b9a36c9e9105ac27290f405f0178be1005c07609f801601d82862e681fe175816a0fc41ff0ae8d723468d2607f83610a1d1fa1758a4a1c29bd1021c70a29240230088085005c0760059d5e32f9d1d005c076005827f0a783fe77e4017005a37209f417b3538d6605e427f0058076664827e1058cbe739427f131808a66a9dfa06e827625141bb3568d7e032817b3fe8121005c076005817a7479a2e03081762d9a2ae06e9bf5078d18e109842269a41bb48c827d05ec07600580be07881ba01d817a02f427f0d09b05099c266109842269a8b6635f8d6a8ab9f5e69d9a0610c9a61099da4610a9df62d9844105ec1e205e8015078c1e2109842248c9a69078da4610a923277d41bb109842267d9a6a2d9a2ae06e417b6919b1a10a9df62d9a2ae2f140bf030840a72c407701d81e9026c0ba078407702f809a75a80761699b4a0919a7a024837a0d59c6501dc09a7aa9d6a02f9b4a0919a7a0049cf201d8b4a1079ea235a83b6099827e6f09e920d0817a7198eae0a19f520f7896e3cf43b76d2801216c83423cf9c660a98f810dec342004435747f8111091c012106842a73c9ea22d9a2ae0d09c65026c48a026412f04b9ab608899f5070e3ae31f40a70248d3e172a4a5026c0be026824602981c209f82370d5859d070c5d6070859e08d856e0d585a22438c790d5c6aa38e8e4643a969908ddf5e1c88b6635aa2ae2fa85a6166846202081860d586aa7dc85b1070c5d60ed8379029c24602680be16780a609f8a7a1b4859a1aa8e3a3919015029c5d61678722169859a24e89328e6837a1e49f5e118a38620080a635a897e020818608d835616c82be070437b13083ea0de85210edc4c214b8521091c3b6091847d12bcf1a57a447f0ed8d727d785a6026882635a9db50edcd7202680be13085a6166847e848a3f236783b611784ae18b81e912bc7da17a447f16685a602f84c235c809a24e89321e48aae1c881ea18f87ee1fa856e3558baa8eb8c7e1ae881a2879f36274409b02f84ae14084fa02f847e12b859a7d7809a08d44fb7578cba755435708b835603a84f9140df5e21d44af166850e1408b9a355447f35c8d6a143445b12b9b0508dc23644890fa38f979a0fb98b50edca2621f40af02b85362df9f5a27ca4a506ec34268140bf11a85a60ed9d6a770848e1669cf21c89e7213d80be8ef841a1079a7a7a88e7a8a3a17e06ea31102fdd6a79c84f6166848e07a9bc279c9cf275a80121069a7a02f835a0dd85fa5b043b7116808a8a8847e0ed848b1c88d150edc59a1c8844e17b83b511fc1ea90b8d72116859a12391fa143856e02f8d5235b889e11f89d2122998d116c59a1238722180864634585d6148a3ca11646471238645180c722166844e19183b618085ef17b86630e5859d191c1ea18fcd7218bcd6a0fa461b0b09bf6717851271346171c8a105181c95e71746033aa85fa67596c117ec39e0e1934117bd3a238e93a5175e34634397ad172ca02048459f39d955e38e956115bc56e7a58c8a7a6456f3258cae7a942531c8825115ac8be4fa9dae7a3850a6ed45435d38e425d545335d38e465d4445b1168cba14c453f2e68c7a31c8f0e3039f96129445b1169a6514edd5676b84fe7a345231488c8a14cdce6757841a69b45237589cea1069a71143c50e7a28cae7a1450f32e8cc67a545031409e8e3229e89140cca232e9ea513eda3e13d9a5d116dcde1069d55087da6667d821e67f444f116844d13cdbba1079b7112bdaea1079b41125de867378436699448b667841e67344776f79e9d116c45a6e184f66e4445b1438502744444f6ec9d4e13e9da508dd81a6078e3e605412f085823667f409b0269e8a04b9b450fad0f60fa841e10a9a1910bda3e69c850a67f43eb7389a6a1069d5908cc3ea08c9d6213d9db90fadda679b84fe753425390d8ab238b89ae8aa42331448506744412f20c9e79026de7620d882e6ce407b56f842e57940170269dfa00483fe005816a08c807a0269dfa0048cba77c89ea)) (q (ReplayFast.packedGroup 6 0xa040a328080ae2098795026c01605e80020018bfa22989160268c362dc80a23aa8a49026c0060058c6212680020668c2e00580fe02881be81580020018bfa02689f635ba2d202082de8a58cca11d81f1066cc622fe8b7206642174be93924e392e24e8a0be4e2417b005849a03f80020018bfa2d68b9a31d88a605e8dc61fb9f1230da056066809e02c839106fc3c205a9201066c3ba0f9802e00d85ce31683d6351417b00180022fe80fe2e68c762458ded03fc59a03f410b34f85bd03fcb2a00540d32fe83ba2dc819900cc2aa1734017000810a2dc80d20008006005803204280fe12a81661759f5e30c82660a5828a8f2410b00c8016001800203f810a12c855e8f28145045c08a096a2a1042c10a0988145042c002887814503fc28a19a4033005800200c80fe12a91067e740ff06f8032005800604280fe12c828e1cd855a31e889a8a2836631f86f24618e421ba40ff03f80320058276051410b06f85d60008c2e00c80160a081be175800230c80fe00c8016001848605a82921cd82c615086f605e889a8a2810a87482de0209cda07c89ca045a36611d8cca8a54117731811674e86226ea417b2fe8c6e18d892a05e8bae2808802080cd2a17641470518cd23319df506fc0fe00580020288b7204741b76968cf67be417b06d892a3cb85bd051ddf23329e8503fc03200080062fe8b5a19a8b9a37b8c6e3d6a28a07e8c3500cc016000814612a803203f923605f403300081462dc8032005811d051c03200580a2317409b08c8d823468b4100cc01600080062fe8b5a19aa2162e68dee31b8a021e49f1230d8032026809e35683ba11ea36e3f28572009802e40887020c1409b00080062fe80168858b9a31b8dee1e49f122d68c3600c809702c80fd00ccb5a912803a22d8a2228d8a420088de600c80ca05e401716980060008bfa005854631c8c7a1e6a3ca051849202583ea07a4097048a2a228080961fd40171698002051849231780161c8849e116821611b859a113809904fc22a04f414700080061668669047c0a205980d302483e5017c1226a38a0203487f500ec74a1d390f1001c0020018146793803a0819f0100ec1be00681be017889200180023018146793847a0f09fea0818bd6117827a00e802a047809d051c14606f8019078cc4a22e415300b85cd051c002051847a0014147000800606f84860548c3217581462178d6a2fa80820b7859e07885e60b283d9051c1be0514153000800605481be2d68c0630d823605187ee24a826a0808dc508dc15206fa44a05142032e888c207eca222909131054c1be027800200185d612181fa0548d6a027800600087360a085567c086f232086660b785e207c415300085d61218b5a30183c203f817e30c893a24ca39a2f487ce2ab894e08c89d2054873507ec1760a580fd078dc5e3299c1d06fc00211b800505dc17606f9df209b9a6506fc23e0929a4505ddb1a09b99f5006c17606f40070018002006849202484aa8df401b07e801a078820205985d5078c20200680020018b72175a2ae35a8d7e7d7897e0788081006c00600084aa08d9f5e1248c32059826608381760069b19099ddb606080fd08dc0020018b72080a2ae35a9f5e25e80828a58ca679f86067ab423334e8b41080c0021248005078c266061412f024812d059c1e20599d1d06fddfe3259df505dcca63329e99059c1e205d9a2d006dd1e7639dfe6919df60598019060c1826919b1a08f9df1051c23677c8ca67a340c30308e4250140c36108e4661140bf300912d001c0be06f84b2051800609e816a03082623348539001c14608381be12c80be132857a098825a08085963d89f8233480067558fe67a3420377c8ca277f414706f84b202f80020a1827a05a823203081460a79fee7fa870a29082021e782bb2198b790a7c58e03fc0fe4df428702f81be15d84ca0b1a20d09ed74e14c8e427fb975506fc0be07a40ff390938502fc1be12c809e03f827602f82373288cd277f40ff06f84b2027808a028999203f81ba667841666341bf16981be1c88d0608d422b1678e4639083a250541bf7fb872208c81be16694be026839612b41bf1c88232390859a57a839e026419355883965a6413f5048e3a5034133127800103fc0a2027999266a81b9030dd1e76384fe77f40bf77c819275540a30c59d1e86d9df5027c0be0309d1d008c3d67e2401713c9b85000c0227aa809e00080167819fc23249eb1027c0160009fc20089eaa7ac822a028400300880127aa801677080020279e063308cb63249e927a89eb204f84128998ac269e87a61f584ca6f080b67a0813a1bb822601b8f463d38e9a3b280fe046c37e06f409f00080227709eaa00582862fb8c863239ea27a48ba6307848e69fa2666f09b4a1e987d6132813a7a0844a3f3876d000c4b607a802200582860089dc27aa80163218c8e0279ea27a49b4a1c88ba630789be04c9e726f09e820d682161419ac220e8001027c0227709eaa73c80163218c8e) (ReplayFast.packedGroup 6 0x7c0066f0801e7ac850a004859a1699365007c012058800d005c212007401300380160019e0669e801a7a8800e6f080123279eb1004c006781822602d843a0008bfa2ec9fc290c8012770813a0088006781800212a80d26d2888600f40132ec84ca13a84d631c801279c403f4818e6d008dcf23b48671006c00600399e66778129004ddc21bf8271003c00675a800e004801a7a8401f1279b49006c00669e842a07a4013003800669e9d6a000801211b9dc20069eb204c9b4a18c801d006c006000846e7708b5a69e854600f866a00888a602b874601085461c8920280f4013003800675a9a7a6f0801a7ac8006000849e6d282460018002004849e6d28066084825e14580ba8898f3a3a78eca04680f9006c0066f0800e75a9a7a008801900fcb9a1668fad006c00237b87a6001849e0069b49008c006000841a007c49273c401b8c880060008e9211b89aa770400f0019d6a69e9e060039eb21398b8e3f98caa3ce9e923a78ac60019e0610880ba000801e083823a6d28866008400f0019d6a0039a7a781801a7a88b8a00f8cce7a4403f10880ba001800200f801e083823a8879b4900fc00600084ca13784ce00fa3c9007cde20fe401b0019e0610880ba000801e37b9e921e982560068e9e3d9859613284ce19a9dc21269f01006c0060008ec60409b4a01a84aa73c400f0019a7a78184226f08226138801a7a8800e7ac8de23f9401b0019e061389a7a08984223789089003c0022fe80066f09e0669e8b5a37b8b9a003801a00e8a022fe9f121e488b687687fa49d804a34a85da213400f138822610880060038e9e3d98595010c4f6800403f79c9dc21bf9f01008c006004893a1e987d67a0806e0418396040401f2fe88a62e6801b8378c6d003c7a61f58f9a01b9e81001c00600683ae003401b001800e005c5621cd400f001800e0079999003c01a00f800e00780160018002127846e09480c204f80e610b401b00f8892003801e005800600080227fa80720064023030802204f403f007809d008c17e12180f1003c002003849e0008006005801e003a26605188667719db68e685da252a2a9003c01e0058006000a2660088076051846e1248c3207a8222003a2364e7880615a40230008006005801e89983be30c8c2e30a9db68e689321d18aae6928bb27688a368aa401f166800600f80ce00880161038bb604b9a8e007403f00f8022006403f0008022005804212a80e2011803e0254047005800217586760ae8059010c00615480022fe801605f84b22dc805e010813d008c59a00080062e98b5a2f680160ef800e891a24200980460218822008805a0d3813e6859a5a0268202379402300183be0008b5a2e9a2460118086208a242005802204f817e21980be30d40238918046008409b89180462d6809a03184b1021e2460118ba62d68bda28083be2fe8fca8858f2e17c401700080161278085012c3d649d4017000808612a800600584860128016027e236001404b03c827a899827d005c016012820501cc3be2e98b5a2f58bd9012c072001403f0129fed005c00202184aa0018196121809e1758b0e103803e03380de038a0ea2d68bda005a3ba15f8c022ff86f60a4818a0cd8a0206381961f58d6a0b5897e05c81fd027c002001809e224801a008cc2a30b83be2e98bda7be80222808f2e2548a1a17c409f0018002010cbb230a8c2e0efa2520cb803e01185ce010401f00784b1021c5a6021921e0014087001801e021409b30183be2e9894e0088a1a04a408712c90fe0a040731598d15017cbb20ef8c6a04d404b00185663bc40433cb83d606d40172fe81968ee4007001848a005400703f80162ac8006000804a02180a20268072029886e0279a8e022805e0108fca06e409f0278676016814602bcbfa2e68dee31d88ae0d340a7001804a028807202680fe00584b2029849a07040a7027817619d407302680a2021804a03f80160008b7212a847a8ab8d3e12683e67d7809245381824be821605a80722c98d32369a0d9026c086012801600180a6065809a12c40a701280022dc84aa0f980920a540a30218c32000409b1cd82f20a3408701280fe005800600080860518d3e2fe8b9a8ee8dee31d8ef21e48a0235a8fb649d8a1e22d902286880d5021c01601280fe000800602181461268bfa2e6a3ba37b8c76280819e12c818e111a2ce09681fa8a240872fe8b7230d81461268bfa2e6819a31d40738a581861339daa704895e76f404b03f801600080062fe849a05e804a01c885e219808631d89362808796029a3ae31f84b1021c8662299f12048816605f937e3918c324e0407334f8ab20008bfa24c8b7a8e6a112318a056360a1ca8a7811e06f83d5012c01605e80fe00080062fe804a2438c762be8d160478085012c01605e849a34f80fe2ac80020018bfa0268c7624a8bae2c3810a2808d963bc8dda34a80a201282620fd84b1012c0ae09d84b20578c7e056804a667998e65d99aa65c80723c740af20085da)))) (q (q (q (ReplayFast.packedGroup 6 0x2ae868e0e5800a38e946d016ce3a5c44023003801e026872e1a380228eda19e11480820178062019806a01640672319322597891a3628e3a005a46659440631cb809a007800e008805e86780828ed868e018806601c891a029807734795fd01cc0a64c54067018872e026801e0038022017a19e020a3b611493362469682311a3ee0b29609018c72e003a19e02084521a38062597405f867808224fa3b6114964e56096724c989da38e891a59987868039619008c00e1cb868e8678082008805e033806501ac0a650940670088059017c0220269435016c45251140231cba19e020a3b6231800e007868e008805a0e2805d018d5f638e86dd017d57e55c8e3a01a405b114820e0078965008c20e008400f2ae868e01780d61cb8452003805a8349301017c00e016872e83492d5003caba1a3800e035800e0e0801e114805a51b400f016872e1a3805e362800e8ed878e231801638e90b691e9439003c05e007809a1cb868e560a19e38e8082003a3b61e388c659981aa7f690b60188d0a57e405f0168aa2007809a1cb94368eda19e2e784521e388c60208a52564968224f880e06a8c468428fba1ac80ae591831e410405b2ae868e01680d61cb8452016a0d20078e19016c05a1cba0d21a3a3b6114878e231805e4ca93363118d8a019405f1cba3b6231878e114805a834801e1a391f63628e3a00590b691e8075016c09a007872e834805a0e5837e4d4405b1cba0d2008c01e0268955007c9fe1cb82ae8678b9e0208a2a016801e0178072834a1b283d956654b954e00894c501cc072017801e016872e86780828f888c602e80c64c1952e53a816e3428c2280740c727f801e01680d902ec072017801e016872e867808224f8b9e294a3e223189fe0ab891255395664c18c222a7880e05b884a3fc80ba1ac952102ecd8e02e4073007805a512405f007805a026953d007c05a2e78a2a1cba19e020a3e2231805e01c80c6834a1b283d80e20b080f21ac801e7bf98ea82f9881007cc2200740f3629987282f86b263640e3598968622e8789031c72e8678082031805a01780720e593d24f0a0be1d040c71cb805a017807258ba19e020960e82f86b25924073867808227f82ae5a783961da405f1cba19e02089de0168b9e28aa3e223189fe0ab809a59d99360b0805e834a1b283d9906648981e1e18c4e61e8d0a01c833e5e6405f016809a59d83964fe405b2e78a2a1cba19e02089fe0ab8aba1a3805a834a1b283d80e201780c60028e3a03bd4e654a954a53082ce90340c70319445017c0e201689fe0ab86b22e78a2a83da1b21cba0d286780822ae868e017800a38e80e21cba19e020868e27f82ae2e78a2a016a0d286ca0f61ac805e0b080ee825901a402871e82e836e06882ee1ee84a203d979d03bc0ee601405f02b805e597962a5a09f7657940e327f82ae0268aba1a380e250d80e600240e3016a1b21cba0d2867808227f82ae0268aba1a386b2034805e035ce3a002405f38e805d034d67262c987681898e1031d43a50c864a1e2405b27f82ae2ae868e01680c600280d238e9301034c05a1a38aba0028e3a01680c627f82ae4f380d64ef40c70168aba1a3800a38e805a27f82ae1cb80d28f8848207d80e203140ef61b98a237098d5031d4c254094e631280c5039ce3a54e40e30e58059034c05a2ae868e0028e3a034805a27f82ae4f393be4c080d781886b24f740d30168aba1a3800a38ea3e2244805a27f82ae0e5950255294e631180c714986b254740bb0c68fd9016c72e867808227f82ae1a380c601680ba4c59336029932102ec05a031872e867808227f82ae1a380ba51180cf5099432029ce3a02940bb1cba19e01680c602089fe0ab868e03386b238e86de02e801681b95f1033d65e58a960a03b82f6478405f24f80ba27786de57d95fe01795f1016c0c627f82ae8f8868e24480ce4c593364ca92d638e8059033c72e867a3e224480c602088c627f82ae1a386b20338e3a5a080d206881ae05040d3511964658a96825828d361b38c463e39ef1033c0ce0058996432943a3c195fd033d446591962a8199609031c9fe0ab809a59c8d8a57e872e86780821a38e3a3779435019ce3a01940c33628b09005ce3a00540bf0ac897a8bb40a729c80a502ed5ee58a86de588405f1e1805d02bcd8a3649645029c7562768d0a6a28961028cfea1ef409f2848dd501ccfde3f8900a7c58072222409b2a09219025d36238e935d021d70638e970901dc38a56140732818969003ca6a003401b54f8a72805955a20f909a006406b30882ca01a406f364864d01aca728258b2216e8a0e4308dd1019e462005405f2a88ce5016c6de15392f9012c0f6128404714aa319010c322079403f4c5933a2b89319008cc4e1e2401f62998c63be98b9006cd0a7ed8a6654b40173088999004c1da8bd400f29c8715000c0120038006000801630784923a04017004800669e80026f080160018002004846e770801e0048006000801a124922d) (ReplayFast.packedGroup 6 0xca80461ad8c823988da202082de1a1811e3e182ce0d2873611a9add011c0460058e0d011c39e04780164c18d8a21080821a7813284980164ba930604c86fa0ca80464b886b21158581011cd363628a621b890be011a1c24368c224bc88564bda17a403413349f801601c81322ae811e1a480f200586be2ae839e0a64133005807204780160e780ba84592e9047c0162ae85b103ec5ae1b08e164fca3fa791401749f801501bdf1a7f140170e6801601b80e739886be0ce406f0058d9a2ae806e390952253a807f1a486be03c406f0058e62005806e03e952253a869254185ae03986c601f8d861749e521c79e4501fc1de1a485ae1b18a627c2807e04c8f764168f9e190850a13685a66e940fb54894ea1a4950603986c631e954e3138e6201fdeca1c79eb101bc06e07780e62c180162988e6201f80fa45194ee37c90e637d8f7604c89162808ee20739f0a14f886a291810e7d940fb0c680a67e98d921a490da16986be4198d6101fce620398a6253294ce3ec8d36364a1c216981328b7891607594d6100947a23b9ff901bc01631e80e63128a62398811e0299fa603e90de43994ca536806e1698f3237d88de0689e2a2a6807e263411f3128a6254494ee237913634d9ed254388aa247813103ecc4a1a486be7ac406f39894ce04794da02081ee34a94d61af8c3235c401701b86f200540671b8a0b5005c39a2ae859e0058702076a4861688159005caba16780e60059566548950653a815e0c68d8e484949d005caba16780e6298806603e8d36845814637c951e4368d8a1a78856210a1c20058dce020813285e950d03ec0e653b80a605040e704e94a5019caba1678a6253294a253394e63ec8d363128df239c8d9287090e216994d604c8f56065891e0a3806651e406f0e685a601b832a1ac86fa2699a960dc8c7a35d80fe05880fa03994c6553860e52740fb04d869e49180f9039c0e609a81661b882d1059d4b651d8c4677f9e9a10e9a71058d50254194ca529947e312869e1629dfd01bc5a638d806e1c081da921815b00e88c60588166559952253a916e05641672988166845951e4528d8a0188842020416734da4861c081da00e88c644e94ce01886ce364a49602041639218702076803a231950253b9142532815b1cf8062020406f1c9806d050ca6254094ee54194ca7e98aca43690e6020885637d8cfe7bb8f7653d8cfa25c94f101bc5a638d8322173872e392806e04e8146050815a057d5661a794e9056c13a3928a623128df24398df63dd813292280fb31e81361a780f9051c6e21b19521050d17e78c948216b947901bd502532869e01b413b52894c684594a901bcb061698e36298950253b913e54194ca5298d8e0c681ca7e988424368082419885627d806e33fa31a10f94f63068a8a12e411f53a811e536413731e947a528a38a53a4133534952e53ca116542412f28a8f41011c04637c412b0878169018c70283a806283d41231af832d047ce42733411b003926d042c6ce18a41071a78609040c6b6488403b00e922607240ff66b84020c09f99001c00678140fb530949a75c9565039c0e652da38a52340f338d8005039cc462379e8d01bc6d601b409b3648099036ca0a54640d755e838e50b407301c839e0e692ed033d44a0e39595031c6ce1b5a1ad02ec0ba0e683a24ce40bb51280af0e79305029c6ce1b594a5027d6ea0df94fd026c8c60ba409750d942250c8f5a50e40870e190a901cd20a50b40570159429019c1a2147406328a89b2223405b84d83a20e69309008c01a21c9445006c39a47b400f003872e006401f069858e6e8401b1c78d15003c09a1cb8aba1a3801e114800e008a3b686788c60208a6e006800a018805a246806601a98820b38d0a308a0962c885ba283a08501acaf62cb40676268942652405b008800e01a868e1cb809a007845200380220068062867808229b973a5b882ce342a09616e90c21ac805a5bf40635c5837e54f401b1cba19e8ed88c6008800e114801e0268aba1a3800a018a0d22468086641991a61c990a308880e0df8019018c09a008872e8678a6e020a3b60038452007868e018806601ac3820df9305019c8c64d8973a5c296e205b878e0b38d0a5c88c22203884a4018ffe3bf90c60278351018d7160e093f9008c72e867808200384525a7960e342809a59d80225988a6616e90c229c868e1ac964a016cd8e3088dd5008c00e114969e1cba19e020960e342893e026967629c801e565868e1e39686308880e1ac964a3638aa628e400f2ae868e008800a38e868e008805a1cba19e0208066003837e8ed8aba0028062114930224686b25528c462cb82da0b389e1003c0221a38aba0028e3a114800e00880660df9529019c72e86780828ed80221a38aba002805a00384520078086019891a38e96de250971d019c01e1148062008868e2ae8096002405b00884520268aba1a3805a002837e039405b0088452007809a2ae868e0168009018c0220e08022114801e)) (q (ReplayFast.packedGroup 6 0xf80221ac8c3d007cc22007403f00886b200f85a6197808206d805e8f88b9e8a1892629480ee0308ef652640c303089de0df96a65ae815738ea051030d49e52280c252140ef570956a56f959e5688daa05595ad017c6b2008803e16981b619780820838aaa03ba3e239a89fe8a1891a24982de06c805e0b0837e05781465c180f6171415f5b596ce7bf96d1051c69e8049c1e6fd8d6a1099c55038d70a03d8cd9017e286017959258a95e65a7960a59c968259782ca2cb85c1017e0f28a18e6a27780e2017815e0b29fb6406902e3a3830e03d95d2051957d057c07657d41472e08bb9038c0e259d40ef1ac802200f85a606d865e0208aaa065a3e22e78e6a27fa286246892628782de06c8c7a0598162057814603b9539051c14652b94b20b894b5057d4c60578af60fb9bf506dc6fe396873506cc406899a2aa2be8d422258d8106bc1a666da2a9069da528e99cc100fc0221ac8b9e1268e6a27f8a1e00f81aa0e581a60e0944d06ac19631989660e2959655d818655b4197507942a511941a5088146512403f00f808e065403f2e78a528a1803d069c382059d47251b8e3a059408f023837e38693624d081864d2419f38e8065023d3064c092ea38e808d00fd3264c293364ce8c2238e803d065d2de0df933d049c1264c6411374c9c9903fc4061008b123b540cb05b905666180ca425811103ec3a204f408f4b8808e4b640231ac80221be80fa115867a85881b22c540fb06780fa00886fa0ca849a1ac819605680fe06681a65ea983e62498ca91186e20fb82be3e49bfa3d59fca10f858a3128519069c19a1a797625f38186614419706780fa12686b20658159067c0221be832a1ac84d203e9442126969a5a595ba5789626061ce3a06240fb00886fa0ca86b2134802200580fa06795e656f94460619629067c6fa03f801638f819e1cc85a607a81a218e8e3e06297d1068d42a50886e28dd419f38f8d8a29786fa03f80161ac9a0205089e6067959a45e95a21b88d360ba83a2231930e19688de56c419f1be801603f81422798e3e29780161be83a284f81a2067931a26982e6587419f1bea13e06883a22798e3e297801604989a606282e657641270499311050d41e50a9422049c3ee1b8858a74840fb008849a00595c258b86fa03f80fa16980b903ec01657a83ee00595ea02e89a631e81e2923402312686b20508456166802204980f9056c0f200240fb1bd867a16a958e5a5969a589a13205640231ac81421bd845619ea162166802201f89f62b9a169008c022050849a43b8e3e362819e506917655c89e616686f61ac805a1cd8ae635d80fa02082de34282ca7d39c7d067ce3e1ac86f6115867a16a81a6056c2fa1b98f36407414312686b2050819e049c12603c819a0568f7d067c14212695ba56395e25a5969a589814738e808d050c19e051819e01f89f605086b206a802205680f106ac07e25280220e1839a059d45a51594520fb8165067c49a05de1fe05d819e5658e3e564419f0e381c505dc176565941a55b819e564417705d90ee06a838e50841ab02381a70e39429067d576062e4461b88b867f941671a799e6502408f0be808e407414312681420628e36049c00a0598126002419b557869e5384197656869e625418b38d95ba05fd58e578817e5a641431cc872612686b2050818a051c146882418b0e1a1a6008815a0e6945a51486e217d4143126a1fe0509596506956e55d81879118b8637c414338da1fe43b838e05085c250a418305d959105fc5c258941770e3944505bd99a8e3414b4ee869e503405b0528059059d6da1a79731056c69e23f414b65891ea47c9441049c12623f41478818ee6485405b0168466563414352f838650841271a7a24d03ec45619ea16268080fa7f291fe0a9812503ec45685889827d780f9049c3328a6a1768b940fb2608e7e8b9a15e2db89f28be408705980fa3958d160218aba052869a04983863958d161b08d8e0058aba0e688fe516946219f90ce33f41271c780f103ec14a0e1816e0e1814238f801686940870e1816e391815a00580860e1807e2a2816e1a6831a01f8ece395804e7fa89f60058a622ae839a23f945a1c780f901fc39e0e18146049807e05d83864f18016390a1a505dc07e126812600583863918e425ce41270e181760b78126398807e1ad80820b385de005839a514944e169817b1629c3505dc01605d412701f849a02089d6005839a04990ed05cd3464d8a0624d2413b38f90ed01fc14a04e8e4605980162ae807e23f4167005802104ec14a04e83863958082005816605b86be05c869205dc39a5154173005839a3e1945505bc016896416727580160e683c6515413b0568e4204e415b050814b0058085051c0160e692d9050c38604e80162ae839a23fa116516413b00590ed04dc702010413312aa2ba35c411f66b906a0da84b212d8c3205240af2ad99ae1d6a2a9011cd426a740170e6804604c86fa0058ece39080ad011c1321be8ece04c86fa) (ReplayFast.packedGroup 6 0xb185867079d1e0b383ee532410751594725169a4216b8fa63de810646b41230088016007807a02c8d8e1a6831a27f8e6a0038aaa048837e05c811a197873629681b202082de0b09bf605183ee4ea41234b992ea4c18d36484821a4b8811a4b640b302c839627f8e6a0038aaa5338382517811a19781b202082de03140b327f8e6a0038aaa4bb93ae0af837e4d3811a19781b202082de051407b00589fe39a801e0038022839927234f804e90e8e22197a2868f890a202082de00a807a03e869a02ca3ae843903e12f40fb0ad80c7202814501ec07a085869a04a402b31f802a053a4ae179408b0e5951d01ed34e0df92ed019d3de0e096f9007c0162aa802239a89fe00787221668ece197a3e206c80820b78066591960a511807a01c82ca6fe4067003813606aa0ba8f2808a01c80fa01995ee0319195019e0be571960e05f806503ec176048408b03e95cd007c01639a80220078126046865e020896604d808a0528117512941a509811650a415f38ea065022c08a50b412700780160088aaa27f8e6a06c800e197873602082de0498a5904dd31e04d92d5049c1260578186582944601e82ca6fb418703e817605f82ca1a59c1d05fce3a583417738e9449057dd3678183ee03140fb50b964a0619611007c01627f8e6a008a0e649c8d3e0138e22197a2868f8808242880fa259903e0078136052c38a55ca0be55d41374c6a0be4c5401f4b59422506801e50d413357a83ee58b41230689449045cd361b241031b686ce55d40ff00d86d657240fb50b931e022c38a55e407300d95ca1b5962d00cd5ce5848036052401700880161c8872a166803201c8ece03b40733b381220404033005859a1ca87321c880220218ece01c80fa05d815e0c885ce0228ece00c85b1022d5e658a88825824017008808a005927203f80ee1c7802e002813204d805a86a85b2064832216b86ce41c85ce77582ee09382420dd9a560459b3104dc29a50493ba81893c904cc022036408b03f91c2008964247293325a580165899272581810e5a6944216b86ce34d80ea81986ca03c958e1c781360c885ce6959dd602282426cc40ff0088016021817e1cb871e49c80720578132057819616c80fe16b80ba49386ce819941a6a19e52446911e8d2804105fc08649c807205781320218072057817e065d69e58a960a819944505fc5b200c816f1c0805900cc0fe1a585ae02e924e1b3a066232941a78c831200c836d057c22e4ce931a4c5a0664b5414b0fb813d030c0c274d41430fb813e1b88b5d04fdd2241aa23666b9d92783850a6e741330e881c5031d62a584869657b40c341aa23666b80c2765403700d86c61b8964900dd5ce1b395e9005c022005871e00d81960318ece04f8662048d69638e9699031c71e1cb868e78480c6002804e33b8e3238a8e267799d362739e621849bd60e096ea2c69d95031d62657886c659040371c7808604980363b380f900dc71e7848ece01c80c602e4017008801603c8036043819a0e58149043d69659086965814037021a13200d80fb03e81c5024d62657896429089605005c022024801603b81035a6969658995e2062944103bc02e05640170168092008801604980ee1c98a5a02e8c4a78aa23674d83ee4c680ff0e8942903bc092016801639280ee02e83a205040c378a850a6e940933b380371c2805900bc02e63e8692624402f1a7869a6184023008802e39886821148a4900bc10233e80c216980221ac8d6a35b812200b845203f402f00881220308e621a081023548d6e3468d6a16993c60eea2ba7ea8092009802e00d830610082820a5820a89a88a28f289d22ef8a1e3ba40ff32082de0208e621a093c603f807e056940278e81620b3810e55881f21628c4a88d9c2d043c37e38096ea5cd901a0fb82f62cc40ff04381e248780fe05b8a1e28fa08d043c10e65781d606b410f073817e66681d60e39d3655d83ee55b410300880c216993c61ac81b61bd86fa1c98f2a35c8a862a38c2e02081c20b78a4a0579f5e04c847a7e78092040810e00081be06982de07881d613b415f0208d7205780f2078807e07c837e5b696ea07b96c107cd4fe52f94e207bc3ee1628111078c2de07781e207ad60657896260b281e716288d9078ce4243b41df5108e42512415f0b7808205781d601f858a44041d7073817e0e3858a55b41cf50a942250685c251241c31ac8d72169921e03f848604041bf35f8bda2c49f2e21141bb84e9425043c10e0a08296245820906dc02203085a61ac803d069c34a0d19ad66b1843a67b419716285924e7416347796d9057c1a60f884ed049c58a1649311030c02236886b204987221cc815e8f7846e2068cea2bc80c1057c6b23caa2a635c412700886b203086fa00f40ef0499339030c022017c452016403f3988735008c6b200f86f6115a1622e7802100fc03e0088f6a0c089b291da12627186fa0ca86b201787321699a322b58a2642ea1627cd870e244873236086162c08b122f6405f))) (q (q (ReplayFast.packedGroup 6 0x1c012008800656995c2568959e390a0665074007004801600086be169800657b962e390805650a8e62016804603982ca0b7817a5724007000801600180e600184ca0048016000801e01680ba2758a560408d363648e4287082ea23788ee025a06684e401f00880d5001c01200580021af85a60088006296803d001c02200585a6000801200a86be00b8e6201182de00c858a007800500cc40266b80de0da80ae35b812d007c58a0fb9d366fb801e39080bd00ad5ce592802a0fb8e421628726030402f00d871a00a802e57a95c655b8d3616b82fa390a0ae189402f1c680360fb858a04f402b573858a00c401300580021af85a60088e4e4238d4a00a95ba58995e216283ee7479626590960616b801100ac002815a1fe0008e4e4238d4a81580161af85a600880d6016804600699a201582de00781e60b2a139009c58a6fb401f0fb942616b858a004c112746815285240030088002021801e00497825eb97625dba06252540130078002004802202198fa6569892632a06255740130088002007802600a808603b871e00b800a0048e3a6334013363831a0058322169802200e82f6010a48683a81da0c0804e4909896018a29a04280820048ede27782c240a404f82fa06202092ce01840435fc858a050403b0c694e2558921241ca4125fc402b0088002021801e00b800a38e98fd009c026021809e00a837e47996d900ad4e251aa39255840270218921007c01e49f8a49007d2720088002021802e00585a6006c04e3958ece7fa871e88d806d000c01e00585a6008801a49f80020099696390969d009d27e00083da0718ab61a580f21c78322173802656e91ca589969a82f85ae1b3808266e89f6018a2aa024402744a8e3e570962e474a0be16b81ca0208026018840201c813274f400349f8196000832650995ee464918a583818a1b38d3657182c601080620769226581988a2798099000d27e0658d8e2ad869600a8dde020894a27d803a81995a2466806201ca2aa0009a861cb917d00ec94a2ad95c258b91d616b806201ca2aa04c9a22000c7261c7800100ad41e512942a1b38fa216b88ca43783123cca0f618783ee508401b007802200e802a07183da006969604396265a6958e3638d36086401b04e801900ac196045807a581802a589407b045838e55d9596819957100ec022292801e00585a60138e563b392727fa871e88d803a043806f03c800100ecece1c78e5600585a601b803a03c406f000803b060869606e4003001800275a84161099cf28dc9ea1007c02256991a24679642591801616995f250b9612007964a38f818a0e395ce55e8702076806200e8082231806e7ed401f5908ece1c280d5005c07a005801e51f83964db401f007845201e801e005808a02380ca46b90a6818a0be5ec40cb2ae80a600280ab5268e3a52740a71a686925d9408f007a0e60058c65022c07a00580224dc8396520407b00595a201e8452007407b005801e00895a656f941e567a0be46b402b8199699007c01e005802a0e586a5019c6be0088e62011807e5e097621a480f23e1402b005835d007c5b6005c01611480161af8e62011801e00a807e056806600a80161af8e62011802201e404725289f62a38d2a874897a3488976011407b01f80d900ac016016801e008807a02987221668029016ce621af8dba0208c5225289f62a38d2a874897a34880473798d72859a30202a9efa28b8c3280982a2011402b00a80fe364808e16c895a0b7808a0b280ea682805a0e8999a0c885ce024408f51089d602340a70058e621af873605b80a5023c08e4b540bb0339699029c0161af8e621cd86c2008801e00a871a826807a02e80ca02985b1032c01639886be36e8082314894a27d8a8e34aa1d225e8d223798d728598b767d7a30202a9efa36782fe3cb877e03240a725682de02989d6277944102ec4061008afa00980de0f9811d029cd92022808e0e881e9023d44250a81de2409fa1022d31a4cc92d6390a06501ec0ba5a640671a485b1017c15a1a496d900ad42e4829641007c016815805d005c022007802a1c8859a0058ece019808a0e5831a55994e654094c236486924844017005802a1cca19e020859a1c8801e2aa802201e81061a689fe8f882de06c808e0e58b9e2878aaa27f81b286782de8f88aba1a6800a020800e0e0816682e83228f285ce0298e3a53a40a70b39c4e6fd9c5e70e80a614485ae5fb408f2ae800a867800e085808e82ea3ca1868e3a4c14107867800e2e7a3e228781060e0812282ea3ca0e5952252a819e53b412327f800e0e58165041d3e24eb869e38e8f8501ec7223b3402b00780160088e6a01e802a019808a0e580b30c695665399502364869241c92128ba94c2046946d022d4164f3930281893bd019c08a4f7402b27f8e6a003a0e649c8d3e013a43a388865e8f890a20b78eda00a816a0198692822407b005801e008807a02c81220e5869a27f8e6a0038aaa0e08106046865e1cd81b202082de) (ReplayFast.packedGroup 4 0x38e858a0b180e1006e2861148e6a2ae80b21a6800a006802638e806a553402738e952d006ce3a54f4013004801a009965e58296822f387868714027277802603d875600aa09601280a2409402b0b280768bb4027598961605795f5007c5a640f870634f9fea0c29f2612f84b6285818e929401b59c961a82f95f9004d436509944650c805250e40070b78082006800600489de0df801e009802a00bc0f601287562679f3d00ad8da6168156635402727f8e6a0038aaa83987065be81b203e401f27f8e6a0038aaa63896ee61780c604681b1004d50e5428012544401b57c942e584963258d82ca0bd8049004cbce07440072028fa9000c016169802200086be00180120078e62006815a01980820b7802a1a494e20b0837e01780e600c97ce194802500ace62546989e0b08922039803207997f5007c006000807e006c6be3988045004c006000a056004807e4618006004807e000908e8158016169802200689221a48161004c4460004007004801600086be169800656e9626007958e5108e62016804603982de00c81e9007c022590960616b969a1b38d363648016083831e0be86263e28f963cc90660f283d243786568d88e0a311805a3b0944202d906d)) (q (ReplayFast.packedGroup 2 0x78006004801a029800a02a82c27078cca32f8ca67159c5a37b9c5d006d4825de97767bf977d004d5a6507959e568a0be56f40070038e6a1cda3e223182de8a184520208aba001801200682c20df802a009802e61b991a81898a1009c37e009402b00980d264d40270b0869a0029c1e) (ReplayFast.packedGroup 1 0x1616980220008aba003865e0208e6a2e7845227fa2868f882de8348736289891a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  intro h16 h56 h78 h84 h86 h92 h96 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u124 (R u96 (R u92 (zu 27 1 [26,31,59] (by decide)) 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 (zu 27 1 [25,31,59] (by decide)) 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 (zu 27 1 [31,11,59] (by decide)) 92) 96) 124)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28432 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 37 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R Z983 u84 84) u91 91),(zp true [7,41,47] [] 0 0 (by decide)),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1887,(zp true [22,35,41] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,18,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z164,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),Z164,Z164⟩,⟨Z1162,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u91 91),Z1162,Z1162⟩,⟨(R u56 Z2069 56),(zp true [35,37,38] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2956,(zp false [17,53,54] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z350,(R (zp true [19,22] [16] 1 0 (by decide)) u84 84),Z350,Z350⟩,⟨Z1326,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u90 90),Z1326,Z1326⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,6,39] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3235,(zp false [23,29,57] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u96 Z1606 96),(zp true [14,35,41] [] 0 0 (by decide)),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 44 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1063 u22 22),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u76 76) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1965,(zp true [22,47,62] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u56 Z2793 56),(zp false [9,24,53] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (R (zp true [11,26] [32] 0 1 (by decide)) u76 76) u91 91),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1183,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [38,47,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [18,24,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1487,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨bk109.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u56 Z3272 56),(zp false [24,29,57] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u16 Z682 16),(zp true [7,14,22] [] 0 0 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u91 91),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 53 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u86 Z1130 86),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1995,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z1995,Z1995⟩,⟨Z2839,(zp false [9,51,63] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z272 u22 22),(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1199,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1199,Z1199⟩,⟨Z2206,(zp false [9,29] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨(R u124 Z3099 124),(zp false [18,53,54] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z400 u80 80),(zp true [28,62] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1515,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1515,Z1515⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,30,54] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3325,(zp false [29,33,63] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1782,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1782,Z1782⟩,⟨Z2575,(zp false [6,18,23] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 61 2 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u86 Z1146 86),(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2048,(R (zp true [26,41,61] [] 0 0 (by decide)) u91 91),Z2048,Z2048⟩,⟨(R u56 Z2856 56),(zp false [17,23,63] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z322,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z322,Z322⟩,⟨Z1278,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1278,Z1278⟩,⟨bk107.2.1.1.1.2.2,(zp false [29,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3173,(zp false [20,29,63] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z472,(zp true [47,61] [16] 1 0 (by decide)),Z472,Z472⟩,⟨Z1572,(zp true [14,22,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨Z2456,(zp false [5,9,18] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3385,(zp false [30,51,63] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1862,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z1862,Z1862⟩,⟨Z2628,(zp false [6,29,63] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z988 u91 91),(zp true [7,47,62] [] 0 0 (by decide)),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨bk45.1.1.2.2.2.2,(zp true [22,37,41] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(zp true [7,61] [32] 0 1 (by decide)),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1166,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z1166,Z1166⟩,⟨Z2080,(zp true [35,41,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R Z2970 u60 60),(zp false [18,20,29] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z354,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),Z354,Z354⟩,⟨Z1371,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u91 91),Z1371,Z1371⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3241,(zp false [23,30,63] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z618,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1613,(zp true [14,37,61] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.1.2.2.1,(zp false [5,18,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 44 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1068,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1068,Z1068⟩,⟨Z1970,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u91 91),Z1970,Z1970⟩,⟨Z2804,(zp false [9,29,33] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1187,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [41,47,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [18,29,33] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [26,38] [32] 0 1 (by decide)) u91 91),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1491,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1491,Z1491⟩,⟨Z2329,(zp false [3,23,63] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R u124 Z3296 124),(zp false [24,30,63] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z696,(zp true [7,14,37] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1731,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,30,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 55 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u86 Z1134 86),(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2020,(R (zp true [25,47,61] [] 0 0 (by decide)) u90 90),Z2020,Z2020⟩,⟨(R u56 Z2844 56),(zp false [9,54,63] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z286,(R (R (zp true [13,25] [32] 0 1 (by decide)) u78 78) u90 90),Z286,Z286⟩,⟨(R u56 Z1220 56),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,23,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z404 u80 80),(zp true [35,62] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1525,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1525,Z1525⟩,⟨bk109.2.1.2.1.2,(zp false [3,39,53] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3351,(zp false [29,39,63] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z786 16),(zp true [7,22,28] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1150,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),Z1150,Z1150⟩,⟨(R u56 Z2052 56),(zp true [28,35,41] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2860 56),(zp false [17,24,63] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z331,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z331,Z331⟩,⟨(R (R Z1302 u90 90) u91 91),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u107 Z2241 107),(zp false [29,57] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3182,(zp false [23,24,29] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z484,(zp true [61,62] [32] 0 1 (by decide)),Z484,Z484⟩,⟨Z1586,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1586,Z1586⟩,⟨(R Z2485 u80 80),(zp false [5,9,30] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3415,(zp false [39,54,63] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨(R Z905 u22 22),(R (zp true [7,26,62] [] 0 0 (by decide)) u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1873,(R (zp true [22,26,28] [] 0 0 (by decide)) u91 91),Z1873,Z1873⟩,⟨(R u124 Z2662 124),(zp false [9,17,24] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 41 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u76 76) u78 78),Z995,Z995⟩,⟨bk109.1.1.2.2.2.1,(zp true [22,38,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2748 56),(zp false [9,23,30] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1175,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨Z2090,(zp true [37,38,62] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2978,(zp false [18,23,30] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z358 16),(zp true [22,47] [16] 1 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1382 u28 28),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u78 78) u91 91),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk109.1.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3258,(zp false [23,53,54] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u96 (R u92 Z1656 92) 96),(zp true [14,38,62] [] 0 0 (by decide)),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 47 3 (by decide)),Z35,Z35⟩,⟨(R u86 Z1122 86),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1982,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1982,Z1982⟩,⟨Z2830,(zp false [9,29,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z247,(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),Z247,Z247⟩,⟨Z1191,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨Z2176,(zp false [3,23] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [18,29,54] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z383,(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),Z383,Z383⟩,⟨Z1498,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1498,Z1498⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨(R u124 (R u96 Z3303 96) 124),(zp false [24,57,63] [] 0 0 (by decide)),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z764,(zp true [7,14,62] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1755,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,54,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 57 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u86 Z1138 86),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u90 90),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2029,(R (zp true [26,35,61] [] 0 0 (by decide)) u91 91),Z2029,Z2029⟩,⟨(R u56 Z2848 56),(zp false [17,18,51] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z300,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z300,Z300⟩,⟨(R u96 Z1235 96),(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84) u91 91),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨bk43.2.1.1.2.1.2,(zp false [18,29] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [37,62] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1540 u22 22) u32 32),(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,51,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3359,(zp false [29,51,63] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z795 16),(zp true [7,22,61] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1833,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1833,Z1833⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1154,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90),Z1154,Z1154⟩,⟨(R u56 Z2059 56),(zp true [28,37,61] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2893,(zp false [17,29,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z336,(zp true [14,28] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1312,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨bk43.2.1.2.2.2.1,(zp false [29,63] [46] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3206,(zp false [23,24,54] [] 0 0 (by decide)),Z3206,Z3206⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1590,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1590,Z1590⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R u86 Z928 86),(zp true [7,28,62] [] 0 0 (by decide)),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1879,(R (zp true [22,26,41] [] 0 0 (by decide)) u91 91),Z1879,Z1879⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 42 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1002,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u76 76) u78 78),Z1002,Z1002⟩,⟨Z1956,(zp true [22,41,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u86 Z2780 86),(zp false [9,23,57] [] 0 0 (by decide)),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1179,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨(R Z2099 u120 120),(zp true [37,47,61] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2997 u90 90),(zp false [18,23,57] [] 0 0 (by decide)),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z363,(R (R (zp true [25,26] [32] 0 1 (by decide)) u90 90) u91 91),Z363,Z363⟩,⟨Z1467,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk109.2.1.1.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3263,(zp false [24,29,30] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u96 (R u92 Z1669 92) 96),(zp true [14,47,61] [] 0 0 (by decide)),(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,⟨(R u113 Z2521 113),(zp false [5,24,30] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 48 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u86 Z1126 86),(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1991,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1991,Z1991⟩,⟨(R Z2835 u120 120),(zp false [9,30,57] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z268 u22 22),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1195,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),Z1195,Z1195⟩,⟨Z2202,(zp false [5,29] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R u124 Z3095 124),(zp false [18,30,54] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z391,(zp true [28,41] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1507,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1507,Z1507⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3319,(zp false [29,30,63] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1778,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u91 91),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 1 (by decide)),Z88,Z88⟩,⟨(R u86 Z1142 86),(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2043,(R (zp true [26,37,61] [] 0 0 (by decide)) u91 91),Z2043,Z2043⟩,⟨(R u56 Z2852 56),(zp false [17,23,29] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z315,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z315,Z315⟩,⟨Z1260,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1260,Z1260⟩,⟨bk107.1.2.2.2.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z459,(zp true [41,47] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u96 (R u86 Z1547 86) 96),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,6,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3376,(zp false [29,54,63] [] 0 0 (by decide)),Z3376,Z3376⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1853,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),Z160,Z160⟩,⟨Z1158,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u76 76) u91 91),Z1158,Z1158⟩,⟨Z2064,(zp true [28,41,61] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z344,(zp true [14,47] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1316,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),Z1316,Z1316⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3211,(zp false [23,29,39] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,11,35] [] 0 0 (by decide)) u76 76),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1596 u32 32),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨Z957,(zp true [7,37,38] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1883,(zp true [22,28,41] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk49.2.2.1.2.1,(zp false [9,18,24] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 37 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R (R Z984 u84 84) u91 91),(zp true [7,41,61] [] 0 0 (by decide)),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1888,(zp true [22,35,61] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.1.1,(zp false [9,18,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z165,(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),Z165,Z165⟩,⟨Z1163,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u91 91),Z1163,Z1163⟩,⟨Z2076,(zp true [35,37,62] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2963,(zp false [17,53,63] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z351,(R (R (zp true [19,25] [32] 0 1 (by decide)) u84 84) u90 90),Z351,Z351⟩,⟨Z1327,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90),Z1327,Z1327⟩,⟨bk45.1.2.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3236,(zp false [23,29,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u96 Z1607 96),(zp true [14,35,61] [] 0 0 (by decide)),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 44 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1064 u22 22),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u76 76) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1966,(zp true [22,61,62] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u56 Z2795 56),(zp false [9,24,57] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1184,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1184,Z1184⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [38,47,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.1.1,(zp false [18,24,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1488,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨bk109.1.2.1.1.2,(zp false [3,23,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u56 Z3278 56),(zp false [24,29,63] [] 0 0 (by decide)),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u86 Z1131 86),(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1996,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1996,Z1996⟩,⟨(R u56 Z2841 56),(zp false [9,53,54] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z273 u22 22),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1207,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,18] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3105,(zp false [18,53,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z401 u80 80),(zp true [35,37] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1516,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1516,Z1516⟩,⟨bk109.2.2.1.1.2,(zp false [3,30,63] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3328,(zp false [29,39,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u86 Z1147 86),(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2049,(R (zp true [26,41,62] [] 0 0 (by decide)) u91 91),Z2049,Z2049⟩,⟨(R u56 Z2857 56),(zp false [17,24,29] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z323,(R (zp true [13,47] [32] 0 0 (by decide)) u78 78),Z323,Z323⟩,⟨Z1279,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),Z1279,Z1279⟩,⟨bk107.2.1.1.2.1.1,(zp false [29,33] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3176,(zp false [20,30,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z474,(zp true [47,61] [32] 0 1 (by decide)),Z474,Z474⟩,⟨Z1583,(zp true [14,22,61] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨Z2482,(zp false [5,9,23] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3386,(zp false [30,53,54] [] 0 0 (by decide)),Z3386,Z3386⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,26,41] [] 0 0 (by decide)) u91 91),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1863,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1863,Z1863⟩,⟨(R u56 Z2634 56),(zp false [6,30,54] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z990,(zp true [7,61,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨bk45.1.1.2.2.2.1,(zp true [22,37,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z189 u76 76),(zp true [7,62] [32] 0 1 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1167,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨Z2082,(zp true [35,47,61] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2971,(zp false [18,20,63] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [22,26] [32] 0 1 (by decide)) u91 91),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1374,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u78 78) u91 91),Z1374,Z1374⟩,⟨(R u45 Z2312 45),(zp false [3,17,23] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3246,(zp false [23,33,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1614,(zp true [14,37,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,23,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u86 Z1070 86),(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1975,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u91 91),Z1975,Z1975⟩,⟨Z2807,(zp false [9,29,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1188,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1188,Z1188⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [41,61,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 Z3083 124),(zp false [18,29,39] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z372,(R (zp true [26,41] [16] 1 0 (by decide)) u91 91),Z372,Z372⟩,⟨Z1492,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1492,Z1492⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,24,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u124 (R u96 Z3297 96) 124),(zp false [24,39,51] [] 0 0 (by decide)),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z724,(zp true [7,14,41] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1742,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,30,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 9 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u86 Z1135 86),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2021,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z2021,Z2021⟩,⟨(R u56 Z2845 56),(zp false [9,57,63] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u86 Z289 86),(R (R (zp true [13,26] [16] 1 0 (by decide)) u78 78) u91 91),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R (R Z1222 u22 22) u32 32),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨bk43.1.2.2.1.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk109.2.2.2.1.2.2,(zp false [20,23,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R Z405 u80 80),(zp true [37,41] [16] 1 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1526,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),Z1526,Z1526⟩,⟨(R Z2381 u78 78),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3352,(zp false [29,51,53] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z788 16),(zp true [7,22,37] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.1,(zp false [6,23,24] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 6 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1151,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),Z1151,Z1151⟩,⟨Z2054,(zp true [28,35,61] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u56 Z2861 56),(zp false [17,29,30] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z333,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z333,Z333⟩,⟨(R (R Z1304 u90 90) u91 91),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨bk43.2.1.2.1.2.2,(zp false [29,57] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3183,(zp false [23,24,30] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u76 76) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1587,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1587,Z1587⟩,⟨(R Z2486 u80 80),(zp false [5,9,51] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3417,(zp false [53,54,57] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R Z906 u22 22),(zp true [7,28,41] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1875,(R (zp true [22,26,35] [] 0 0 (by decide)) u91 91),Z1875,Z1875⟩,⟨(R u124 Z2668 124),(zp false [9,17,29] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z996,(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u76 76) u78 78) u90 90),Z996,Z996⟩,⟨Z1939,(zp true [22,38,47] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2759 u22 22),(zp false [9,23,51] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1176,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨Z2093,(zp true [37,41,47] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨(R u124 Z2983 124),(zp false [18,23,51] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z359,(zp true [22,47] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R Z1383 u28 28),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u91 91),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.2.1.1.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3260,(zp false [23,54,57] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u96 (R u92 Z1658 92) 96),(zp true [14,41,47] [] 0 0 (by decide)),(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 47 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u86 Z1123 86),(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1985,(R (zp true [25,28,61] [] 0 0 (by decide)) u90 90),Z1985,Z1985⟩,⟨Z2831,(zp false [9,29,63] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z251,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),Z251,Z251⟩,⟨Z1192,(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨Z2177,(zp false [3,39] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨(R u124 Z3092 124),(zp false [18,29,57] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z385,(R (zp true [26,61] [32] 0 1 (by decide)) u91 91),Z385,Z385⟩,⟨Z1503,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1503,Z1503⟩,⟨bk45.2.1.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u96 Z3306 96),(zp false [29,30,51] [] 0 0 (by decide)),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z767,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),Z767,Z767⟩,⟨Z1756,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u90 90),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u86 Z1139 86),(R (R (zp true [11,22,26] [] 0 0 (by decide)) u76 76) u91 91),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2032,(R (zp true [26,35,62] [] 0 0 (by decide)) u91 91),Z2032,Z2032⟩,⟨(R u56 Z2849 56),(zp false [17,18,53] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z308,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z308,Z308⟩,⟨(R u96 (R u86 Z1241 86) 96),(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨(R u43 Z2225 43),(zp false [18,51] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [38,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1541 u22 22) u32 32),(R (R (zp true [14,19,25] [] 0 0 (by decide)) u84 84) u90 90),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,6,9] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3372,(zp false [29,53,54] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R (R u16 Z798 16) u32 32),(zp true [7,22,62] [] 0 0 (by decide)),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨Z1837,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z1837,Z1837⟩,⟨bk113.2.1.2.1.1,(zp false [6,23,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 62 4 (by decide)),Z141,Z141⟩,⟨Z1155,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90),Z1155,Z1155⟩,⟨Z2060,(zp true [28,38,41] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨bk49.2.2.2.1.1,(zp false [17,29,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z340,(zp true [14,35] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1313,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨bk43.2.1.2.2.1.2,(zp false [29,63] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3207,(zp false [23,24,63] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (zp true [7,11,25] [] 0 0 (by decide)) u76 76) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1591,(R (zp true [14,26,41] [] 0 0 (by decide)) u91 91),Z1591,Z1591⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 11 3 (by decide))⟩,⟨⟨(R (R Z933 u84 84) u90 90),(zp true [7,35,37] [] 0 0 (by decide)),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1880,(R (zp true [22,26,47] [] 0 0 (by decide)) u91 91),Z1880,Z1880⟩,⟨bk49.2.2.1.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1005,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u76 76) u78 78),Z1005,Z1005⟩,⟨Z1959,(zp true [22,41,61] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2781 u120 120),(zp false [9,23,63] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(R (R (zp true [11,25] [16] 1 0 (by decide)) u76 76) u90 90),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨Z1180,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1180,Z1180⟩,⟨(R Z2100 u120 120),(zp true [37,61,62] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,23,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1468,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3264,(zp false [24,29,51] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u96 (R Z1675 u80 80) 96),(zp true [14,47,62] [] 0 0 (by decide)),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,24,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 48 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u86 Z1127 86),(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1992,(R (zp true [25,37,61] [] 0 0 (by decide)) u90 90),Z1992,Z1992⟩,⟨(R Z2836 u120 120),(zp false [9,30,63] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z269,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z269,Z269⟩,⟨Z1196,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u78 78) u91 91),Z1196,Z1196⟩,⟨Z2203,(zp false [6,29] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [18,30,63] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z392,(zp true [28,47] [16] 1 0 (by decide)),Z392,Z392⟩,⟨Z1509,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1509,Z1509⟩,⟨bk45.2.1.2.1.1,(zp false [3,29,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3321,(zp false [29,33,39] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1779,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨bk113.2.1.1.1.1,(zp false [6,17,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 61 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u86 Z1143 86),(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2044,(R (zp true [26,37,62] [] 0 0 (by decide)) u91 91),Z2044,Z2044⟩,⟨(R u56 Z2853 56),(zp false [17,23,51] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z318,(R (zp true [13,41] [32] 0 0 (by decide)) u78 78),Z318,Z318⟩,⟨Z1267,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1267,Z1267⟩,⟨bk107.1.2.2.1.2.1,(zp false [23,63] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z463,(zp true [41,47] [32] 0 1 (by decide)),Z463,Z463⟩,⟨(R u96 Z1549 96),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,6,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3378,(zp false [29,57,63] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1856,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z161,Z161⟩,⟨Z1159,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u76 76) u91 91),Z1159,Z1159⟩,⟨(R u56 Z2065 56),(zp true [28,41,62] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2942,(zp false [17,30,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z346,(zp true [14,61] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1317,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),Z1317,Z1317⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,5,29] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3220,(zp false [23,29,51] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u96 Z1600 96),(zp true [14,28,47] [] 0 0 (by decide)),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2505 49),(zp false [5,17,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 13 2 (by decide))⟩,⟨⟨Z958,(zp true [7,37,47] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1884,(zp true [22,28,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.1.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 38 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z985 u84 84),(zp true [7,41,62] [] 0 0 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1889,(zp true [22,35,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.2.1.1,(zp false [9,18,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z174,(zp true [7,37] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1164,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨Z2077,(zp true [35,38,62] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2965,(zp false [17,54,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z352,(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),Z352,Z352⟩,⟨(R Z1330 u28 28),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u90 90),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk45.2.1.1.1.1,(zp false [3,9,30] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3237,(zp false [23,30,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u96 Z1608 96),(zp true [14,35,62] [] 0 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,18,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 44 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1065 u22 22),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u76 76) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1967,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u91 91),Z1967,Z1967⟩,⟨(R u56 Z2796 56),(zp false [9,24,63] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1185,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1185,Z1185⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [38,61,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,24,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z369,(R (zp true [26,35] [32] 0 1 (by decide)) u91 91),Z369,Z369⟩,⟨Z1489,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk109.2.1.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u124 Z3291 124),(zp false [24,30,39] [] 0 0 (by decide)),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [7,14,26] [] 0 0 (by decide)) u91 91),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,29,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 55 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u86 Z1132 86),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2017,(R (zp true [25,41,61] [] 0 0 (by decide)) u90 90),Z2017,Z2017⟩,⟨(R u56 Z2842 56),(zp false [9,53,57] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (zp true [13,25] [16] 1 0 (by decide)) u78 78) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u56 Z1208 56),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨bk43.2.1.1.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [18,53,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z402,(zp true [35,41] [32] 0 1 (by decide)),Z402,Z402⟩,⟨Z1517,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1517,Z1517⟩,⟨bk109.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3337,(zp false [29,39,53] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 61 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1148,(R (R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90) u91 91),Z1148,Z1148⟩,⟨Z2050,(R (zp true [26,47,61] [] 0 0 (by decide)) u91 91),Z2050,Z2050⟩,⟨(R u56 Z2858 56),(zp false [17,24,30] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z328,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z328,Z328⟩,⟨Z1299,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u91 91),Z1299,Z1299⟩,⟨bk107.1.2.1.2.2.1,(zp false [29,33] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3179,(zp false [20,30,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z475,(zp true [47,62] [16] 1 0 (by decide)),Z475,Z475⟩,⟨Z1584,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1584,Z1584⟩,⟨(R Z2483 u80 80),(zp false [5,9,24] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3388,(zp false [30,54,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z898,(R (zp true [7,26,47] [] 0 0 (by decide)) u91 91),Z898,Z898⟩,⟨Z1866,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1866,Z1866⟩,⟨(R u56 Z2635 56),(zp false [6,54,63] [] 0 0 (by decide)),(R u56 Z2635 56),(R u56 Z2635 56)⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 41 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z992,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u76 76) u78 78),Z992,Z992⟩,⟨Z1913,(zp true [22,37,61] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨Z2734,(zp false [9,23,24] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z190 u84 84),(R (R (zp true [11,13] [16] 1 0 (by decide)) u76 76) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1170,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z1170,Z1170⟩,⟨Z2084,(zp true [35,61,62] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u124 Z2973 124),(zp false [18,23,24] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z356,(zp true [22,37] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1377,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u91 91),Z1377,Z1377⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3248,(zp false [23,39,51] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u78 78) u91 91),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1624 u91 91),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨bk113.1.1.2.1.1,(zp false [5,23,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 47 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u86 Z1076 86),(R (R (zp true [11,14,26] [] 0 0 (by decide)) u76 76) u91 91),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1980,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1980,Z1980⟩,⟨Z2827,(zp false [9,29,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1189,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1189,Z1189⟩,⟨Z2155,(zp true [47,61,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [18,29,51] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z380,(R (zp true [26,41] [32] 0 1 (by decide)) u91 91),Z380,Z380⟩,⟨Z1493,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1493,Z1493⟩,⟨bk45.2.2.1.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u96 Z3300 96),(zp false [24,51,63] [] 0 0 (by decide)),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,14,47] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1743,(R (R (R (zp true [19,25,26] [] 0 0 (by decide)) u84 84) u90 90) u91 91),Z1743,Z1743⟩,⟨bk113.1.2.2.1.1,(zp false [5,53,54] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 55 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u86 Z1136 86),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2025,(R (zp true [25,61,62] [] 0 0 (by decide)) u90 90),Z2025,Z2025⟩,⟨(R u56 Z2846 56),(zp false [17,18,23] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u86 Z292 86),(R (R (zp true [13,26] [32] 0 1 (by decide)) u78 78) u91 91),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u96 (R u86 Z1229 86) 96),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,⟨bk43.1.2.1.2.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z406,(zp true [37,41] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1529,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1529,Z1529⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3353,(zp false [29,51,54] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z790 16),(zp true [7,22,41] [] 0 0 (by decide)),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1152,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u76 76) u90 90),Z1152,Z1152⟩,⟨(R u56 Z2055 56),(zp true [28,35,62] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2864 56),(zp false [17,29,33] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z334,(zp true [14,22] [16] 1 0 (by decide)),Z334,Z334⟩,⟨(R Z1305 u90 90),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [29,63] [40] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3201,(zp false [23,24,51] [] 0 0 (by decide)),Z3201,Z3201⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1588,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1588,Z1588⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3418,(zp false [53,54,63] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z907,(zp true [7,28,47] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1876,(R (zp true [22,26,37] [] 0 0 (by decide)) u91 91),Z1876,Z1876⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [9,17,39] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z999,(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u76 76) u78 78) u91 91),Z999,Z999⟩,⟨Z1943,(zp true [22,38,61] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u86 Z2769 86),(zp false [9,23,53] [] 0 0 (by decide)),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨Z194,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),Z194,Z194⟩,⟨Z1177,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨(R Z2096 u120 120),(zp true [37,41,61] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2984 124),(zp false [18,23,53] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z360,(zp true [22,61] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R Z1385 u28 28),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u91 91),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.1.2.2.1.2,(zp false [3,18,23] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3261,(zp false [23,54,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u96 (R u92 Z1662 92) 96),(zp true [14,41,61] [] 0 0 (by decide)),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,23,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 10 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u86 Z1124 86),(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1986,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z1986,Z1986⟩,⟨Z2833,(zp false [9,30,53] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z260,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),Z260,Z260⟩,⟨Z1193,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1193,Z1193⟩,⟨Z2178,(zp false [3,39] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [18,29,63] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z386,(R (zp true [26,62] [32] 0 1 (by decide)) u91 91),Z386,Z386⟩,⟨Z1504,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1504,Z1504⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u124 (R u96 Z3309 96) 124),(zp false [29,30,53] [] 0 0 (by decide)),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,19,25] [] 0 0 (by decide)) u84 84) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1768,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u91 91),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,17,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 8 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u86 Z1140 86),(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2038,(R (zp true [26,37,41] [] 0 0 (by decide)) u91 91),Z2038,Z2038⟩,⟨(R u56 Z2850 56),(zp false [17,18,54] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z309,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z309,Z309⟩,⟨Z1254,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1254,Z1254⟩,⟨bk107.1.2.2.2.1.2,(zp false [23,29] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [38,47] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1544 u22 22),(R (R (zp true [14,19,26] [] 0 0 (by decide)) u84 84) u91 91),(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,6,17] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3373,(zp false [29,53,63] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,25,26] [] 0 0 (by decide)) u90 90) u91 91),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1849,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1849,Z1849⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 62 5 (by decide)),Z158,Z158⟩,⟨Z1156,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),Z1156,Z1156⟩,⟨(R u56 Z2061 56),(zp true [28,38,62] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z341,(zp true [14,37] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1314,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨bk43.2.1.1.2.2.1,(zp false [53,63] [40] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3208,(zp false [23,29,30] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u76 76) u91 91),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1592,(R (zp true [14,26,47] [] 0 0 (by decide)) u91 91),Z1592,Z1592⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨Z936,(zp true [7,35,38] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1881,(R (zp true [22,26,61] [] 0 0 (by decide)) u91 91),Z1881,Z1881⟩,⟨bk49.2.2.1.1.1,(zp false [9,17,63] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1008,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u76 76) u78 78),Z1008,Z1008⟩,⟨Z1962,(zp true [22,41,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2787,(zp false [9,24,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [11,25] [32] 0 1 (by decide)) u76 76) u90 90),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1181,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨(R Z2101 u120 120),(zp true [38,41,61] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [18,24,29] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z365,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z365,Z365⟩,⟨Z1471,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨bk109.1.2.2.1.1,(zp false [3,18,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u56 Z3266 56),(zp false [24,29,53] [] 0 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z676,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z676,Z676⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,61,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 53 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u86 Z1128 86),(R (R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u84 84) u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1993,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1993,Z1993⟩,⟨(R Z2837 u120 120),(zp false [9,33,63] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1197,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z2204,(zp false [9,17] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [18,39,63] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z395,(zp true [28,47] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1513,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1513,Z1513⟩,⟨bk45.2.2.1.2.1,(zp false [3,29,63] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3322,(zp false [29,33,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z776,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z776,Z776⟩,⟨Z1780,(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),Z1780,Z1780⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,17,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 61 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u86 Z1144 86),(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2046,(R (zp true [26,38,62] [] 0 0 (by decide)) u91 91),Z2046,Z2046⟩,⟨(R u56 Z2854 56),(zp false [17,23,53] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z320,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z320,Z320⟩,⟨Z1275,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1275,Z1275⟩,⟨bk107.1.2.2.1.2.2,(zp false [24,30] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3158,(zp false [20,29,54] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z469,(zp true [41,61] [32] 0 1 (by decide)),Z469,Z469⟩,⟨(R u86 Z1554 86),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨Z2435,(zp false [5,6,30] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3380,(zp false [30,33,54] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1858,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z162,Z162⟩,⟨Z1160,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u76 76) u91 91),Z1160,Z1160⟩,⟨(R u56 Z2066 56),(zp true [28,47,61] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2946,(zp false [17,30,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z347,(zp true [14,61] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1324,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u90 90),Z1324,Z1324⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3232,(zp false [23,29,53] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u96 Z1601 96),(zp true [14,28,61] [] 0 0 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk113.1.1.1.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨Z959,(zp true [7,37,62] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1885,(zp true [22,28,61] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.1,(zp false [9,18,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 37 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 38 1 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R (R Z986 u84 84) u91 91),(zp true [7,47,61] [] 0 0 (by decide)),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨bk45.1.1.2.2.1,(zp true [22,37,38] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,18,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z180,(zp true [7,47] [32] 0 1 (by decide)),Z180,Z180⟩,⟨Z1165,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨Z2079,(zp true [35,41,61] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R Z2968 u60 60),(zp false [17,57,63] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z353,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z353,Z353⟩,⟨(R Z1333 u28 28),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3239,(zp false [23,30,54] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1612,(zp true [14,37,41] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,18,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 44 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1067 u22 22),(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1969,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u90 90) u91 91),Z1969,Z1969⟩,⟨(R u56 Z2797 56),(zp false [9,29,30] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1186,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [41,47,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z3080 124),(zp false [18,29,30] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [26,37] [32] 0 1 (by decide)) u91 91),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1490,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨(R u109 Z2328 109),(zp false [3,23,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u96 Z3294 96),(zp false [24,30,53] [] 0 0 (by decide)),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z688,(zp true [7,14,28] [] 0 0 (by decide)),Z688,Z688⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 55 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u86 Z1133 86),(R (R (zp true [11,19,38] [] 0 0 (by decide)) u76 76) u84 84),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2018,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z2018,Z2018⟩,⟨(R u56 Z2843 56),(zp false [9,53,63] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (zp true [13,25] [32] 0 0 (by decide)) u78 78) u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u56 Z1211 56),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,29] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [20,23,29] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z403 u80 80),(zp true [35,61] [32] 0 1 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1519,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1519,Z1519⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3339,(zp false [29,39,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,22,26] [] 0 0 (by decide)) u91 91),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,18,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 61 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1149,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),Z1149,Z1149⟩,⟨Z2051,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),Z2051,Z2051⟩,⟨(R u56 Z2859 56),(zp false [17,24,57] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z330,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z330,Z330⟩,⟨(R (R Z1301 u90 90) u91 91),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨bk107.2.1.1.2.1.2,(zp false [29,51] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3181,(zp false [20,30,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z478,(zp true [47,62] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1585,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1585,Z1585⟩,⟨(R Z2484 u80 80),(zp false [5,9,29] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3412,(zp false [33,53,54] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R Z904 u22 22),(R (zp true [7,26,61] [] 0 0 (by decide)) u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1869,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1869,Z1869⟩,⟨(R u56 Z2647 56),(zp false [9,17,23] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 41 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z993,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u76 76) u78 78) u84 84),Z993,Z993⟩,⟨bk109.1.1.2.1.1,(zp true [22,37,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2736 56),(zp false [9,23,29] [] 0 0 (by decide)),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (zp true [11,13] [32] 0 1 (by decide)) u76 76) u78 78),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1173,(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),Z1173,Z1173⟩,⟨Z2088,(zp true [37,38,47] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R u124 Z2975 124),(zp false [18,23,29] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z357,(zp true [22,41] [32] 0 1 (by decide)),Z357,Z357⟩,⟨(R Z1381 u28 28),(R (R (zp true [13,26,38] [] 0 0 (by decide)) u78 78) u91 91),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3252,(zp false [23,51,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u96 (R u92 Z1652 92) 96),(zp true [14,38,61] [] 0 0 (by decide)),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨bk113.1.2.1.1.1,(zp false [5,23,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 47 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1094,Z1094⟩,⟨Z1981,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1981,Z1981⟩,⟨Z2828,(zp false [9,29,54] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1190,(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨Z2175,(zp false [3,17] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R u124 Z3089 124),(zp false [18,29,53] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z382,(R (zp true [26,47] [16] 1 0 (by decide)) u91 91),Z382,Z382⟩,⟨Z1497,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1497,Z1497⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u124 Z3302 124),(zp false [24,53,54] [] 0 0 (by decide)),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z750,(zp true [7,14,61] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1754,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u84 84) u90 90),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 57 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u86 Z1137 86),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2028,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Z2028,Z2028⟩,⟨(R u56 Z2847 56),(zp false [17,18,29] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1230 86),(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84) u90 90),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨bk43.1.2.1.2.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [20,24,30] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [37,61] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1538,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1538,Z1538⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,39,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3357,(zp false [29,51,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z792 16),(zp true [7,22,47] [] 0 0 (by decide)),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(zp false [6,23,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1153,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u76 76) u90 90),Z1153,Z1153⟩,⟨(R u56 Z2057 56),(zp true [28,37,41] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2865 56),(zp false [17,29,39] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z335,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),Z335,Z335⟩,⟨(R Z1306 u91 91),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨bk43.2.1.2.1.1,(zp false [29,63] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3205,(zp false [23,24,53] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u76 76) u84 84),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1589,(R (zp true [14,25,61] [] 0 0 (by decide)) u90 90),Z1589,Z1589⟩,⟨bk49.1.1.1.2.1,(zp false [5,9,63] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R Z908 u22 22),(zp true [7,28,61] [] 0 0 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1877,(R (zp true [22,26,38] [] 0 0 (by decide)) u91 91),Z1877,Z1877⟩,⟨Z2681,(zp false [9,17,51] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1001,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u76 76) u78 78),Z1001,Z1001⟩,⟨Z1955,(zp true [22,38,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u86 Z2778 86),(zp false [9,23,54] [] 0 0 (by decide)),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [11,22] [16] 1 0 (by decide)) u76 76),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1178,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨(R Z2098 u120 120),(zp true [37,41,62] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z2986 124),(zp false [18,23,54] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1466,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u91 91),Z1466,Z1466⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3262,(zp false [23,57,63] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u96 (R u92 Z1664 92) 96),(zp true [14,41,62] [] 0 0 (by decide)),(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨bk113.1.1.1.1.1,(zp false [5,24,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u86 Z1125 86),(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1988,(R (zp true [25,35,61] [] 0 0 (by decide)) u90 90),Z1988,Z1988⟩,⟨(R Z2834 u120 120),(zp false [9,30,54] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z262,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z262,Z262⟩,⟨Z1194,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z2201,(zp false [3,51] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [18,30,53] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z389,(zp true [28,37] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1506,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1506,Z1506⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3318,(zp false [29,30,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,19,26] [] 0 0 (by decide)) u84 84) u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1771,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u91 91),Z1771,Z1771⟩,⟨bk113.1.2.2.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u86 Z1141 86),(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2041,(R (zp true [26,37,47] [] 0 0 (by decide)) u91 91),Z2041,Z2041⟩,⟨(R u56 Z2851 56),(zp false [17,18,63] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z310,(R (zp true [13,41] [16] 0 0 (by decide)) u78 78),Z310,Z310⟩,⟨Z1255,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1255,Z1255⟩,⟨bk107.2.1.1.1.1,(zp false [23,29] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [38,61] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1545 u22 22) u32 32),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,6,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3375,(zp false [29,54,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1850,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1850,Z1850⟩,⟨bk113.2.1.1.2.1,(zp false [6,24,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [7,11] [16] 1 0 (by decide)) u76 76),Z159,Z159⟩,⟨Z1157,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u91 91),Z1157,Z1157⟩,⟨(R u56 Z2063 56),(zp true [28,41,47] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z343,(zp true [14,41] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1315,(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90) u91 91),Z1315,Z1315⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3210,(zp false [23,29,33] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨Z512,(R (zp true [7,11,28] [] 0 0 (by decide)) u76 76),Z512,Z512⟩,⟨(R Z1593 u32 32),(zp true [14,28,37] [] 0 0 (by decide)),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk49.1.1.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨Z941,(zp true [7,35,41] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1882,(R (zp true [22,26,62] [] 0 0 (by decide)) u91 91),Z1882,Z1882⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,18,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 36 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 44 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1042,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u76 76) u78 78),Z1042,Z1042⟩,⟨Z1964,(zp true [22,47,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u56 Z2790 56),(zp false [9,24,30] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨bk1.2.2.2.1.1,(R (R (zp true [11,26] [16] 1 0 (by decide)) u76 76) u91 91),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1182,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [38,41,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [18,24,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z366,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z366,Z366⟩,⟨Z1477,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3267,(zp false [24,29,54] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨Z679,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z679,Z679⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u90 90),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 53 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u86 Z1129 86),(R (R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84) u91 91),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1994,(R (zp true [25,38,61] [] 0 0 (by decide)) u90 90),Z1994,Z1994⟩,⟨(R Z2838 u120 120),(zp false [9,51,57] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z271 u22 22),(R (zp true [13,22] [16] 0 0 (by decide)) u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1198,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1198,Z1198⟩,⟨Z2205,(zp false [9,29] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [18,51,54] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z398,(zp true [28,61] [32] 0 1 (by decide)),Z398,Z398⟩,⟨Z1514,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1514,Z1514⟩,⟨bk109.2.2.1.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3324,(zp false [29,33,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1781,(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨bk113.1.2.1.2.1,(zp false [6,17,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 7 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u86 Z1145 86),(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2047,(R (zp true [26,41,47] [] 0 0 (by decide)) u91 91),Z2047,Z2047⟩,⟨(R u56 Z2855 56),(zp false [17,23,54] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z321,(R (zp true [13,47] [16] 0 0 (by decide)) u78 78),Z321,Z321⟩,⟨Z1276,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z1276,Z1276⟩,⟨bk107.1.2.2.1.1,(zp false [29,30] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3169,(zp false [20,29,57] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z471,(zp true [41,62] [32] 0 1 (by decide)),Z471,Z471⟩,⟨(R u96 (R u86 Z1560 86) 96),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R u96 (R u86 Z1560 86) 96),(R u96 (R u86 Z1560 86) 96)⟩,⟨(R u16 Z2455 16),(zp false [5,9,17] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3382,(zp false [30,39,54] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,25,61] [] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1859,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1859,Z1859⟩,⟨Z2626,(zp false [6,29,54] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 30 0 (by decide))⟩⟩,⟨⟨⟨Z163,(zp true [7,14] [32] 0 1 (by decide)),Z163,Z163⟩,⟨Z1161,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u91 91),Z1161,Z1161⟩,⟨(R u56 Z2068 56),(zp true [28,47,62] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2952,(zp false [17,51,54] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z349,(zp true [14,62] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1325,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z1325,Z1325⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [3,6,29] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z3234,(zp false [23,29,54] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,11,47] [] 0 0 (by decide)) u76 76),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u96 Z1602 96),(zp true [14,28,62] [] 0 0 (by decide)),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,17,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨Z962,(zp true [7,38,47] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1886,(zp true [22,28,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,18,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 37 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
