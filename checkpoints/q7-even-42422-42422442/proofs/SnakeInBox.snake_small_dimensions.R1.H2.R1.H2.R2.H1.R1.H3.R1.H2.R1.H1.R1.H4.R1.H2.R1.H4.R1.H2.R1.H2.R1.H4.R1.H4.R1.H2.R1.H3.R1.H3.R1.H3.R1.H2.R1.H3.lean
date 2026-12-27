import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s35017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 130849266188348) (lf 57349)) (node (lf 30239724216359) (lf 98966247473176) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 918833288083767348) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 8707610877302113878028) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79791760605869320014209030) (lf 3244399) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15906218155) (lf 1080966172666970140) (lf 15906218155) (lf 15906218155)) (node (lf 131405666967695) (lf 9372026966613175435342) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058031) (lf 936826793187835918) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113811198697607) (lf 878300895061114926) (lf 113811198697607) (lf 113811198697607)) (node (lf 8929061901273685835922) (lf 6641611585233067819048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777863) (lf 950367284923760682) (lf 1777863) (lf 1777863)) (node (lf 1135041812513849524) (lf 765702100767555620) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671546515) (lf 6420241635954756255760) (lf 10671546515) (lf 10671546515)) (node (lf 1126002723126591642) (lf 113261241024556) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 7674611221371986198536) (lf 876647) (lf 876647)) (node (lf 140204243271902) (lf 1098969576328642598) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1204363) (lf 3277117) (lf 127551939608636) (lf 1204363)) (node (lf 11342766245) (lf 783713199668314140) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906121) (lf 112162400469046) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 8707664920497642422284) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 17046683676) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 950352988990685192) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 738671711339446292) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 13087719478) (lf 5435957261) (lf 5435957261)) (node (lf 16443154611) (lf 100066832859176) (lf 16443154611) (lf 16443154611)) (node (lf 8120901705) (lf 134155384815676) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710259515496) (lf 936838887815741476) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10671579275) (lf 810727105817378832) (lf 10671579275) (lf 10671579275)) (node (lf 95509714816837451367415836) (lf 98967723868206) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1597603) (lf 1044909887320473608) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 8781451913285289263146) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 1098986069808808004) (lf 9463472261)) (node (lf 15637749897) (lf 11274616860) (lf 15637749897) (lf 15637749897)) (node (lf 59928820162629) (lf 116560715481146) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 882782501369053196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468561) (lf 6862972508620426952734) (lf 11745468561) (lf 11745468561)) (node (lf 1080978823360118984) (lf 1071979316256817164) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074449) (lf 8707664924895688933396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (node (lf 12282388647) (lf 11275272232) (lf 12282388647) (lf 12282388647)) (node (lf 1810635) (lf 129757338402924) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 8707908128071660404772) (lf 16846315707) (lf 16846315707))) (node (node (lf 122056462254222) (lf 8855364976076177129488) (lf 122056462254222) (lf 122056462254222)) (node (lf 1614019) (lf 112161863598126) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 6124958620587021942796) (lf 15638241445) (lf 15638241445)) (node (lf 3227925) (lf 1098971775351898154) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 95665565057052) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793800333) (lf 13422755912) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 8707601871202370748430) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43432789811215) (lf 10940039198) (lf 43432789811215) (lf 43432789811215)) (node (lf 1080959579624636560) (lf 9371783745845017919518) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 134704470204565) (lf 122606552842276) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159669) (lf 936830094944108564) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 117110136316053) (lf 79172890492944) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 98967589650476) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 7674512142180183867400) (lf 8389369933) (lf 8389369933)) (node (lf 139105000128748) (lf 801731997298212902) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1351717) (lf 10200776728) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 9298239972726016966702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 6125057699778824273932) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 1098976173398392882) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3522869) (lf 1044942872669356092) (lf 155659)) (node (lf 88859811120685952352403462) (lf 837753101628162072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877768) (lf 131953475846196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110232232) (lf 765688906628022284) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110512261177481) (lf 3441009) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611185293) (lf 1080973869248479260) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 138552693194836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 1098956382189092878) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600842271574581174410) (lf 819754099167117364) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325524299827) (lf 7527055300772736909352) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023635) (lf 1062972119015325738) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 8781415881189735350308) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 94567664025616) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 116559775957036) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 801715504489578504) (lf 1925349) (lf 1925349)) (node (lf 70927023808625) (lf 8707908129171172032550) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1597587) (lf 3277119) (lf 1099009158747635772) (lf 1597587)) (node (lf 11342766217) (lf 918821190502694940) (lf 11342766217) (lf 11342766217)) (node (lf 8560262138234951729288) (lf 954863184614424630) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 1044912086343712780) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 6715371534432717832222) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 122604674351112) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 70926084202601) (lf 8560036929110215540756) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 9731956873) (lf 1080966176089964602) (lf 9731956873) (lf 9731956873)) (node (lf 12148056213) (lf 102265856147496) (lf 12148056213) (lf 12148056213)) (node (lf 14564368537) (lf 122609505796158) (lf 14564368537) (lf 14564368537)) (node (lf 13872528070710125199448) (lf 1098968476816998436) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 837756402512576650) (lf 7527109330774125920272) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705591) (lf 7527091332868290822190) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852597349) (lf 8560226073697495678984) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 882798990016872490) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 1062977063999078504) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1144006672784883740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 12483231802) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 9003056020057410568204) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112709673787531) (lf 1597475) (lf 112709673787531) (lf 112709673787531)) (node (lf 1974447) (lf 9297942726354516951070) (lf 1974447) (lf 1974447)) (node (lf 1080978823225868432) (lf 1004393985898496014) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177937) (lf 936830091722719252) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801122323) (lf 6198790635077291409424) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577388711) (lf 9298239969427482083368) (lf 16577388711) (lf 16577388711)) (node (lf 2056415) (lf 6272523563778688778248) (lf 2056415) (lf 2056415)) (node (lf 70926889558125) (lf 9003074047650059616292) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2080612369) (lf 131951059927056) (lf 2080612369) (lf 2080612369)) (node (lf 97926681079912863791333380) (lf 113261375242286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 639588121490604044) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 936842189572014122) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 12080021532) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1135017065582624840) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897103) (lf 747675607630135310) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81605370651179753903570950) (lf 878301994170105896) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 92484965266054652776169490) (lf 112160789856286) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9002984002601856041108) (lf 116009483632676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528305913909) (lf 6272640672762163413028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087250813074) (lf 6715326490739862650896) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638576115755) (lf 100067101294636) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353237) (lf 7674584199774221926408) (lf 16980353237) (lf 16980353237)) (node (lf 139104597410012) (lf 801732001727397926) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 88255274378863047984037892) (lf 6641539518842936737816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 6863008549512073887796) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 738667308863750156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 1044932977064656946) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1044949469739221052) (lf 1138821)) (node (lf 8486285992611741450374) (lf 113259898847256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 1080962874669400116) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 8707628891700623392780) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793297612932) (lf 3178869) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062944631225090188) (lf 13825064988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 16107110512) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407143362735) (lf 6567779561946705330196) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 9346855575561) (lf 918833290969448500) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 8855220874082240544808) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826967) (lf 116009886285866) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 801730897786585124) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876937) (lf 7379481334988652527632) (lf 10268876937) (lf 10268876937)) (node (lf 33538661785629) (lf 139649520484396) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 882780298319200264) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 1071947979370119206) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 114357799878718) (lf 2483101701)) (node (lf 128104447402121) (lf 86869471903772) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 139650191573046) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930605) (lf 76974404370444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 756691606870229022) (lf 16040452263) (lf 16040452263)) (node (lf 114912858316945) (lf 1004392886252634124) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 765693304540315668) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940557) (lf 13423370312) (lf 14026940557) (lf 14026940557)) (node (lf 1098977826827436180) (lf 109962437656616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761883) (lf 134155384815678) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 1044925280483262500) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878285) (lf 7600959357463881646096) (lf 4093878285) (lf 4093878285)) (node (lf 34638307647519) (lf 8855256906177794457646) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 936823497874341896) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 1071950177185005610) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 954857684640038940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1135009369001230394) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 666610814203101198) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 774698310208405636) (lf 10200834072) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174653609) (lf 9297969747952281223198) (lf 16174653609) (lf 16174653609)) (node (lf 1728707) (lf 122605076447246) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 1098959680723976212) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509573) (lf 711647907975233552) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405017) (lf 6715398563727063498796) (lf 12282405017) (lf 12282405017)) (node (lf 1728667) (lf 8559919828922833928200) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658419772) (lf 6567806593440074252326) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 303139) (lf 9298239956233342550032) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 116559910174766) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 6567707499954620760076) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 9003074050948594499626) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3309929) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 918834384642424860) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 131955086458956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 8781415869095107444750) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 87420906365063) (lf 810742501865848876) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816485367955) (lf 10604183582) (lf 102816485367955) (lf 102816485367955)) (node (lf 974937) (lf 122606687076390) (lf 974937) (lf 974937)) (node (lf 139104664576213) (lf 7231871364596804927524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 6420223621556246741008) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 7527109346167288709164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1040479) (lf 738665114269679624) (lf 1040479) (lf 1040479)) (node (lf 115457138711704186634616894) (lf 1044926379994873894) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517413499013) (lf 7822176175558769311768) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 819754096281436212) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 8781388846397831544844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 8707800049377184710706) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 114357799878716) (lf 1138823)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 8855274924974350483510) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 801717703512834060) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 1135023662652096540) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523123217) (lf 17046683768) (lf 44535523123217) (lf 44535523123217)) (node (lf 8855513644349823500462) (lf 8560027921910960783380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361898505) (lf 98966986227764) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950764785684) (lf 98967321215016) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002143725928598) (lf 129756532932668) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577781943) (lf 9002812838871671652388) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080612379) (lf 9371729694952907980816) (lf 2080612379) (lf 2080612379)) (node (lf 11658617006051033448476) (lf 9372080991117006307372) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1990891) (lf 1071931485487333384) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 7231925411090868355114) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 134149009473598) (lf 4630618117)) (node (lf 11342749833) (lf 819747494782369820) (lf 11342749833) (lf 11342749833)) (node (lf 15772278987) (lf 900822188109135930) (lf 15772278987) (lf 15772278987)) (node (lf 110016824881924623630630956) (lf 1062926485121646604) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 94568603549726) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178579145) (lf 122604942229516) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577380161132188991568) (lf 765693309103718420) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3422724115) (lf 14228676692) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 8855364989270316662824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007643) (lf 127558315147368) (lf 1007643) (lf 1007643)) (node (lf 16980598971) (lf 882795695508586532) (lf 16980598971) (lf 16980598971))) (node (node (lf 4228112399) (lf 112159850332176) (lf 4228112399) (lf 4228112399)) (node (lf 11732412989545260630046) (lf 102266258800686) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778560549) (lf 1062924287440945160) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 936842186350641194) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 102816082649227) (lf 837765192095219740) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960662733) (lf 113263120072776) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298240007368016167116) (lf 738668408241160206) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 98966985670684) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1384593) (lf 9371765731446508404766) (lf 1384593) (lf 1384593)) (node (lf 64327135043605) (lf 122605077004302) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1098959680723992596) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237060) (lf 837748699420655632) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482921) (lf 8855220876281263800364) (lf 1482921) (lf 1482921)) (node (lf 9224371956932425629850) (lf 639585917903945736) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792886373586534460) (lf 8560054953404329705510) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1351843) (lf 756688302966538264) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 11677925422) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 8559955859918876213260) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 97860696113202) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723149) (lf 1144014369366392860) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465414) (lf 116562057658446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090831) (lf 8707664921597154050062) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 96217938911371) (lf 918828892922937388) (lf 96217938911371) (lf 96217938911371)) (node (lf 6863008549520194945170) (lf 9372026940224896368670) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974871) (lf 116009885728810) (lf 974871) (lf 974871)) (node (lf 139104664330421) (lf 8781397866791225835556) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893331) (lf 7600815242275805528080) (lf 10268893331) (lf 10268893331)) (node (lf 102816283967642) (lf 109962706092076) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826975) (lf 7674593206973476683784) (lf 1826975) (lf 1826975)) (node (lf 140204578889967) (lf 91268055531558) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8412490009117514285188) (lf 7379472332187444281368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 109963242962996) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 6567788564747913576460) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326251) (lf 107756703432764) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 134148203724860) (lf 90117)) (node (lf 88859811120685952419553314) (lf 100065759117336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 113261777895476) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461608) (lf 747674512547692556) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 79791760605869320014209028) (lf 3285391) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 95119232770189) (lf 102262634922012) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 1135020364117508174) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 1044913185855340558) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113811198828687) (lf 837765199141748782) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 6715398561528040243240) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 950373881993625642) (lf 2023641) (lf 2023641)) (node (lf 1103514964915290292) (lf 7674611236765148987428) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546503) (lf 6715389541134645952528) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 8855364991469339918380) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942187) (lf 8707628889501600137224) (lf 942187) (lf 942187)) (node (lf 1148555360443678942) (lf 91268055547942) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335435) (lf 3326269) (lf 1071986461069115452) (lf 1335435)) (node (lf 11342766245) (lf 810734797835190300) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 8855355989767643299894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 76969975185420) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585063) (lf 131949449314332) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843385361) (lf 950373879711924232) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 6567788569145960087572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957257) (lf 107214598504502) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 8855256902879259574312) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 8590614588) (lf 5973286937) (lf 5973286937)) (node (lf 13872528070710259515480) (lf 1044925280483246116) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12550660251) (lf 7527091316375616405520) (lf 12550660251) (lf 12550660251)) (node (lf 11658900734476825231388) (lf 8855247898978539700270) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 8929278100447367282850) (lf 74775381131272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 9002812842170206535722) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1044949471350030416) (lf 10000343173)) (node (lf 15637749897) (lf 1080956277062172700) (lf 15637749897) (lf 15637749897)) (node (lf 44535388872717) (lf 8855392020763685584954) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 8560226075896518934540) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81000834017453136398098442) (lf 3506559) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174669997) (lf 7600842271570151194654) (lf 16174669997) (lf 16174669997)) (node (lf 8855378520966094717072) (lf 116007873019916) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194345) (lf 9002812830075578630164) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 17046986878) (lf 12013756563) (lf 12013756563)) (node (lf 12282388631) (lf 138549740404776) (lf 12282388631) (lf 12282388631)) (node (lf 2056413) (lf 130856850030702) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 8781695104366632828964) (lf 16846250171) (lf 16846250171))) (node (node (lf 122056462221454) (lf 116557896908816) (lf 122056462221454) (lf 122056462221454)) (node (lf 1630403) (lf 8855355985369596788782) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 639588116927201292) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 93467078803498) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 1144009971319816220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886822541) (lf 138551887888456) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 8781388847497343172622) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863553039) (lf 13087522846) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 122606552858660) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 64329148440629) (lf 1044916486001197076) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117110136283269) (lf 1134986279256293392) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638710399027) (lf 9297969755648862617644) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241755165) (lf 6272631650169745866760) (lf 6241755165) (lf 6241755165)) (node (lf 139105000128732) (lf 7674647266661679644710) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 29140078370853) (lf 1134990677302804504) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9372026949020989390894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 6272631652368769122316) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 97865125298226) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 1062957271447273532) (lf 548875)) (node (lf 127005875364007) (lf 7822320290746845429784) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 12080578612) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992018976014504) (lf 7231889365801174908940) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 6198790635083801870468) (lf 3457393) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218149) (lf 109959216431132) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125265038) (lf 139652204838996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 78073915998222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7600842271574581174406) (lf 878301994975412276) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 29140480991253) (lf 7600842277067709333544) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 1071972721200316458) (lf 1728663) (lf 1728663)) (node (lf 8121147507) (lf 9002776810074652622884) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677893641) (lf 8855211853688846254096) (lf 1677893641) (lf 1677893641)) (node (lf 33539064438813) (lf 131952938975276) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 7674647250169005228040) (lf 1990885) (lf 1990885)) (node (lf 70926889590897) (lf 8781695105466144456742) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 130850474541116) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 927828389891653660) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769480) (lf 131953610063926) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1062926485121630220) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 7379454321087469649950) (lf 11745452175) (lf 11745452175)) (node (lf 12396716465226405969936) (lf 1004380791624548364) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 8707610881700160389140) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940559) (lf 1080971125435793466) (lf 14026940559) (lf 14026940559)) (node (lf 16443154597) (lf 8855274917277769089064) (lf 16443154597) (lf 16443154597)) (node (lf 14564270233) (lf 129749620514878) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 90168543903780) (lf 2056315) (lf 2056315))) (node (node (lf 1946378253) (lf 7822257235954015617040) (lf 1946378253) (lf 1946378253)) (node (lf 34638576082975) (lf 7600878309163263246382) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258181) (lf 8707800026287440527368) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 936842186350624810) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 1099005861018108008) (lf 11074117765)) (node (lf 90068884532267570048622626) (lf 783720896249823260) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 130306155323595) (lf 138550948364346) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823949) (lf 1044912087954685964) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552835723) (lf 756694357259911184) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174669969) (lf 9371729702649489375262) (lf 16174669969) (lf 16174669969)) (node (lf 696403) (lf 950352989393338382) (lf 696403) (lf 696403)) (node (lf 16175145169) (lf 1044916484390223892) (lf 16175145169) (lf 16175145169))) (node (node (lf 29139004497941) (lf 6420151563962208682000) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986125593821334) (lf 9372026945722454507560) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 630578718649188360) (lf 1826971) (lf 1826971)) (node (lf 70926889558077) (lf 1062939680603734052) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 2080579601) (lf 9664659472) (lf 2080579601) (lf 2080579601)) (node (lf 97926681115941660810297348) (lf 8855364992568851546158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813)) (node (lf 3522841) (lf 8707908131370195288106) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 98964099989532) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 113263388508236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 6567806580245934718990) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81605370723237347941498886) (lf 11275624488) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 92487031319406406334308386) (lf 113260301500446) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9003002017000365523092) (lf 122606553399332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 6567788577942053109796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230218758660702340) (lf 86871082516496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94902964506261946789871642) (lf 8855256905078282829868) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353229) (lf 8560027915313891016712) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 91263626346534) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 86871619387416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302198343) (lf 7527091336166825705524) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 7674584201973245181964) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 1062947375842574386) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1062963868517138492) (lf 1204357)) (node (lf 8486322021408760414342) (lf 116558433779736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 9298239976024551850036) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 8781415867995595816972) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454317793767399558) (lf 3277173) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1433647) (lf 1080977167783411740) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 138554572243056) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773255855) (lf 738671706776043540) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1140973581) (lf 12080930868) (lf 1140973581) (lf 1140973581)) (node (lf 64325524299813) (lf 9371729708147047514152) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023623) (lf 122606956052522) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 7674647265562168016932) (lf 17114783987) (lf 17114783987))) (node (node (lf 14563877001) (lf 7527055287578597376016) (lf 14563877001) (lf 14563877001)) (node (lf 68723570810925) (lf 1080958476622889004) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 936823494652952584) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1098969577134391334) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 127551939608638) (lf 4630585349)) (node (lf 1384613) (lf 1144001175226662940) (lf 1384613) (lf 1384613)) (node (lf 5302214667) (lf 1080963974181027894) (lf 5302214667) (lf 5302214667)) (node (lf 62129722466349) (lf 882782497342472204) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217674763) (lf 3473789) (lf 42334217674763) (lf 42334217674763)) (node (lf 16040452239) (lf 6420241643651337650206) (lf 16040452239) (lf 16040452239)) (node (lf 132505178595529) (lf 1004393985764278284) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084186193) (lf 765693304674533396) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14026940553) (lf 13691805772) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 112161460944936) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 14161018942) (lf 680011) (lf 680011)) (node (lf 17114833147) (lf 1062939679261179940) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537050976269) (lf 109960827043856) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216672815) (lf 9297978763947629002798) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693605) (lf 8707908112678497615880) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 1098971775351881770) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 11543085084) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 7600977402648716738632) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 6125057700878335901710) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918813498284261508) (lf 10939990040) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1417361) (lf 6863008537417445982238) (lf 1417361) (lf 1417361)) (node (lf 1990867) (lf 122605076463630) (lf 1990867) (lf 1990867)) (node (lf 111830139851395719213236274) (lf 81372450881556) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46732801187861) (lf 756683904920027152) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499305) (lf 6862972516317008347180) (lf 1499305) (lf 1499305)) (node (lf 2056395) (lf 9002641686692668473352) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658288700) (lf 765703200144965670) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 319523) (lf 9372026932528314974224) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 8855392014166615818286) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 666609714691473420) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 1062942979138617386) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3342697) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124849165) (lf 12214255644) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 13691191372) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834670) (lf 765690010568835086) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 113809185431687) (lf 819749701120606252) (lf 113809185431687) (lf 113809185431687)) (node (lf 133603213615283) (lf 138549069316126) (lf 133603213615283) (lf 133603213615283)) (node (lf 729111) (lf 1062972118746890278) (lf 729111) (lf 729111)) (node (lf 139104664576181) (lf 7674593222366639472676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080579607) (lf 6862945479326081286160) (lf 2080579607) (lf 2080579607)) (node (lf 94905178115550791936065562) (lf 102266124582956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778271) (lf 6567788562548890320904) (lf 778271) (lf 778271)) (node (lf 115457138711704186097745982) (lf 1062940778772791334) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125906229436549) (lf 92369177608216) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843527) (lf 7527109350565335220276) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 9002749775282748817420) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 8707908135768241799218) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1062977062656868412) (lf 1204359)) (node (lf 57727112241189) (lf 139648178307096) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 837769594302578742) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 801717703647051788) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 34637770743823) (lf 16107044892) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434513) (lf 139654889193596) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762365821102) (lf 8707601874500905631764) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5435957263) (lf 837769597188259894) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950764670996) (lf 8855247895680004816936) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777753) (lf 129757338239036) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365750) (lf 801730902215770148) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3959660571) (lf 7527082309176361648144) (lf 3959660571) (lf 3959660571)) (node (lf 11658900734477227950124) (lf 6715425586424339398702) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1925315) (lf 1098953083654209544) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 7674647268860702900266) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 8560226106682844512324) (lf 2483200005)) (node (lf 128104447385737) (lf 837761893560287260) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 7822338323837052616762) (lf 13893197963) (lf 13893197963)) (node (lf 110016382146554406048989228) (lf 1098955282677481484) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 9297933719155262193694) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724066449) (lf 116007872479244) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107241) (lf 801722101559345172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 116559507521576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608356753915930) (lf 1071986468652433516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816755) (lf 8560226089090658467876) (lf 17114816755) (lf 17114816755))) (node (node (lf 86441664369572064459407374) (lf 8855355968876922372112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11732696719070832541742) (lf 8855274920576303972398) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15906709733) (lf 1098953084459974664) (lf 15906709733) (lf 15906709733)) (node (lf 3293455) (lf 1044928579018145834) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 6862972516324592599178) (lf 927837185984806940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301325) (lf 8855365006862502707272) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298240007368016167084) (lf 738668408375377934) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891648401540) (lf 107214597963804) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1974441) (lf 102265185058846) (lf 1974441) (lf 1974441)) (node (lf 102762974726248130400632900) (lf 950352989795991572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 81372450897940) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235091) (lf 918813493921284112) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482905) (lf 9297942734051098345516) (lf 1482905) (lf 1482905)) (node (lf 1810525) (lf 7674485120582419595272) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 8707628905994274553894) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1368227) (lf 810731499300290584) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 138550143057966) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 8707529812508821061644) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 882803388063383602) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532865973856010252) (lf 918836583665713180) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100949364644900102929465358) (lf 131955220676686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 801718807587864590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113810124955787) (lf 11544059948) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273753084066) (lf 1134993975838441502) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038938879508502) (lf 122606955495466) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134705544077493) (lf 747687706687225892) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671562903) (lf 92368640737296) (lf 10671562903) (lf 10671562903)) (node (lf 137451504287914) (lf 8855337969871575646252) (lf 137451504287914) (lf 137451504287914)) (node (lf 843877) (lf 8781397851398063046664) (lf 843877) (lf 843877)) (node (lf 1148555360443678942) (lf 936839987327385638) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526037914533249156) (lf 94568200896536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 8855337974269622157364) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 747674507984289804) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 114354578505788) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 8590442556) (lf 155653)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 116560312827956) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 6567806579146423091212) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110510650499207) (lf 3342703) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 1144016568389681180) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 131955623329876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735727) (lf 1062927584633257998) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6420178585566483398790) (lf 11678277678) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661834789) (lf 6862972514117985091624) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777815) (lf 1044951123436044330) (lf 1777815) (lf 1777815)) (node (lf 9298262528114529304756) (lf 8560054952304818077732) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282224791) (lf 6862963493724590800912) (lf 12282224791) (lf 12282224791)) (node (lf 33539064504365) (lf 9298086849239174463532) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 9002776794681489833992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023841401) (lf 8560172046994641551398) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597579) (lf 3162431) (lf 1099008059235991612) (lf 1597579)) (node (lf 92919941079177) (lf 819741997224149020) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 113261912113206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 882782497342455820) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 1135039055815114780) (lf 61026049777679) (lf 61026049777679)) (node (lf 101553901283135817486237712) (lf 1004417075240370184) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 70926084202605) (lf 747678906030800916) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 79724190736521) (lf 12483584058) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 9371765736944066543656) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901657) (lf 14161018940) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164312) (lf 1062939679261163556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 100065222246416) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 810743598491795502) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 801734200750653482) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 1062963869859545168) (lf 11074084997)) (node (lf 1400875) (lf 92367030124572) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9298113878533520130106) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 936825696897597452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017453136196747268) (lf 3539327) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433769) (lf 95668115193886) (lf 1433769) (lf 1433769)) (node (lf 1080978823360118928) (lf 122604942786572) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175194321) (lf 801722106122747924) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 16577388723) (lf 139649252048936) (lf 16577388723) (lf 16577388723)) (node (lf 1810587) (lf 134155384914036) (lf 1810587) (lf 1810587)) (node (lf 9372081034555501134010) (lf 1044925282094219300) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 999886538786652302) (lf 8855391997673941401616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 918829989548884014) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 8707502790911056789516) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 882798994043469866) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 819754091852234780) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 139651399532616) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 738668412804562958) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 810740302842593320) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439284441139) (lf 8855337962174994251806) (lf 32439284441139) (lf 32439284441139)) (node (lf 8117540287063797563540) (lf 1062972118612672548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867093) (lf 1062930884510711828) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 810731505810817156) (lf 6420178585559972954128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399019) (lf 6863008545114027376684) (lf 34638710399019) (lf 34638710399019)) (node (lf 8389369885) (lf 738665109706276872) (lf 8389369885) (lf 8389369885)) (node (lf 139105000063196) (lf 8560090982201348735014) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88253503491431971867082756) (lf 6198817661073102192664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 1135002771931463726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 6567779557548658819084) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 882803388063399986) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 1071964470836232252) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 109961363914776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035271) (lf 138550545711156) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 7674611223571009454092) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218125) (lf 13690830876) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092016033906830) (lf 1080980466855444564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 1098956382189109262) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574514024582) (lf 837768497676632116) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 64324987412517) (lf 7822203205952626606120) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827015) (lf 1071979318270083114) (lf 1827015) (lf 1827015)) (node (lf 8523817079) (lf 765702105196740644) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573011789929414664) (lf 6715398548333900709904) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723570860077) (lf 11543707692) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 8560090965708674318344) (lf 1876163) (lf 1876163)) (node (lf 1729453183866994808) (lf 1044926381605847078) (lf 1729453183866994808) (lf 1729453183866994808)))) (node (node (node (lf 1089541) (lf 3547567) (lf 134149009473596) (lf 1089541)) (node (lf 11342766217) (lf 10603446300) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443753096) (lf 12214796342) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792478765) (lf 1071933684510588940) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 16040452267) (lf 92369580261406) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 950340894631034892) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926084202577) (lf 747678910594203668) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9731940489) (lf 102265521111098) (lf 9731940489) (lf 9731940489)) (node (lf 16443154581) (lf 9371783751342576058408) (lf 16443154581) (lf 16443154581)) (node (lf 778333) (lf 129757338239038) (lf 778333) (lf 778333)) (node (lf 8523849851) (lf 882795691482005540) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946329101) (lf 102264245534736) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705583) (lf 7822239238048180518958) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258149) (lf 8781587002582412951560) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 1044928579018129450) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 1071986462277091436) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 819749693805658140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 139650460008506) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 1062926486464200716) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112709673787525) (lf 810737552788455440) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417385) (lf 6715425577628246376478) (lf 1417385) (lf 1417385)) (node (lf 942163) (lf 1004396184921784334) (lf 942163) (lf 942163)) (node (lf 1085498367919587536) (lf 1062930883168141332) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46731190542357) (lf 7526956208386795044880) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499317) (lf 1134999473396580392) (lf 1499317) (lf 1499317)) (node (lf 1728715) (lf 7231754255613330292744) (lf 1728715) (lf 1728715)) (node (lf 70926889492541) (lf 1071946879858491428) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946361873) (lf 138548129792016) (lf 1946361873) (lf 1946361873)) (node (lf 97926681115943859833552900) (lf 9298086850338686091310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 6124985642184786214924) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 1044928580629102634) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 33538124898317) (lf 1135006070465789980) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132620) (lf 8855365009061525962828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 765690006005432334) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87420906365067) (lf 13087604776) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031319405306755432466) (lf 116558836432926) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729171) (lf 950352991003951142) (lf 729171) (lf 729171)) (node (lf 112434676557187077582389300) (lf 747687702123823140) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 954862087049461892) (lf 8855148803294062952464) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550665770) (lf 819749698234925100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553297895628) (lf 8707601867903835865096) (lf 138553297895628) (lf 138553297895628)) (node (lf 70927023726655) (lf 882796790993616934) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 88255274414894044026257412) (lf 8855148807692109463576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893181639) (lf 100067638165556) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642343) (lf 8560027917512914272268) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 97865125314610) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1071971067906097212) (lf 1335429)) (node (lf 8486322024707295297670) (lf 131951596797976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 9372080995515052818484) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255266859) (lf 9002776796880513089548) (lf 8255266859) (lf 8255266859))) (node (node (lf 7379454317793767399556) (lf 3309941) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770743847) (lf 1144027563506122780) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523155985) (lf 139654083887216) (lf 44535523155985) (lf 44535523155985)) (node (lf 9372026984762366017742) (lf 738671706910261268) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44531361898509) (lf 13087703092) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325524299797) (lf 6715425583125804515368) (lf 64325524299797) (lf 64325524299797)) (node (lf 1630359) (lf 14965784636) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 8560090981101837107236) (lf 17114783975) (lf 17114783975))) (node (node (lf 972861642219094152) (lf 95667175669776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570810909) (lf 9298239971626505338924) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 1044909887320457224) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 801734196187250730) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 129750962896958) (lf 1409392645)) (node (lf 11342749833) (lf 783718697226534940) (lf 11342749833) (lf 11342749833)) (node (lf 13893214411) (lf 109963645616186) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 936825693676224524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 6715389548831227346974) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858284177) (lf 950352989259120652) (lf 114912858284177) (lf 114912858284177)) (node (lf 70926084153425) (lf 8781415872393642328084) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 936828446616682632) (lf 13826023502) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638307680295) (lf 918826691014000680) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007699) (lf 14966325310) (lf 1007699) (lf 1007699)) (node (lf 16980599027) (lf 1071946878650138660) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663780156267462668) (lf 8855337954478412857360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216672799) (lf 9371765740242601426990) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 8781695088973470040072) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 93467078787114) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431499) (lf 810743593928343580) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323589) (lf 112163608428616) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 6272631653468280750094) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046280383705464964) (lf 10201096216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1974445) (lf 100066161770526) (lf 1974445) (lf 1974445)) (node (lf 1728659) (lf 1062972117136277518) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 1044916484390240276) (lf 16846332147) (lf 16846332147))) (node (node (lf 83417800140907063963435012) (lf 810727101253779472) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499289) (lf 7600842279266732589100) (lf 1499289) (lf 1499289)) (node (lf 1663131) (lf 630578723212591112) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672121417788) (lf 765703200279183398) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 352291) (lf 1134986279257047056) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 954858786567913518) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 666609714825691148) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 1071950178393374762) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3178861) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723173) (lf 1080963973643681820) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806795) (lf 138552156323916) (lf 61028331806795) (lf 61028331806795)) (node (lf 110620845065368920025317422) (lf 801718803158679566) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96217938927759) (lf 837764099630121004) (lf 96217938927759) (lf 96217938927759)) (node (lf 102816619585683) (lf 139648580960286) (lf 102816619585683) (lf 102816619585683)) (node (lf 680007) (lf 1071979318001647654) (lf 680007) (lf 680007)) (node (lf 139104664461525) (lf 8560036937906308562980) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3691192343) (lf 7379454313390888255504) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 8855274919476792344620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 747672308961034248) (lf 1827023) (lf 1827023)) (node (lf 115457138711701987074490430) (lf 1071947978161750054) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6641602578041397330052) (lf 8855193843688383250456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893165191) (lf 102266661453876) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 738667313292935180) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260715) (lf 1044932978675613746) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335431) (lf 3178813) (lf 1071984262045827132) (lf 1335431)) (node (lf 57727112241161) (lf 756691601501437980) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013001) (lf 9371783759039157452854) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 7674647252368028483596) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585067) (lf 983068) (lf 61027123585067) (lf 61027123585067)) (node (lf 62127843418185) (lf 1135039055815180400) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762097385646) (lf 8781388850795878055956) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1140957193) (lf 878304194132918326) (lf 1140957193) (lf 1140957193)) (node (lf 12148170917) (lf 810740299956912168) (lf 12148170917) (lf 12148170917)) (node (lf 8120901717) (lf 130856044576828) (lf 8120901717) (lf 8120901717)) (node (lf 70926621122665) (lf 90164114718756) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959676955) (lf 7600869285471334072336) (lf 3959676955) (lf 3959676955)) (node (lf 11658900734477227950108) (lf 6862999539014284247086) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925283) (lf 74775381114888) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 8560090984400371990570) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 936856483223175236) (lf 4630683653)) (node (lf 1384585) (lf 900812289282998300) (lf 1384585) (lf 1384585)) (node (lf 8634004080183119200394) (lf 112162668904506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824868412175078228012) (lf 76974404386828) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071952929991475342) (lf 9371720695450234617886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178579089) (lf 122604942245900) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 801722101693562900) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 954855488033030184) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827037) (lf 1099008066416705644) (lf 1827037) (lf 1827037)) (node (lf 17114816747) (lf 8707800041680603316260) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421577519247) (lf 9371864802941729341456) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 9297996778346138517550) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 5460875833932270125068) (lf 16443580645) (lf 16443580645)) (node (lf 3326223) (lf 1062942977796063274) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 8633913991695816810658) (lf 11677319196) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 130306155323533) (lf 116561655005256) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 7231862345302922264590) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 1335324) (lf 1171471) (lf 1171471)) (node (lf 16174620817) (lf 8855274911780210950174) (lf 16174620817) (lf 16174620817)) (node (lf 102762974726248130400632852) (lf 950352990869733412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 882786899415564308) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 9663905808) (lf 117110136283283) (lf 117110136283283)) (node (lf 1384601) (lf 9371729710346070769708) (lf 1384601) (lf 1384601)) (node (lf 8389369941) (lf 6272559592575707807752) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 765703204708368422) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1400995) (lf 837753097467166744) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 139649654702126) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 9002677717688710758412) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 1044932977064640562) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3162479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234469) (lf 954865381221548060) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929432590) (lf 13825409102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 78069486813198) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938911367) (lf 13087637548) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 94569274638376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777875) (lf 116009885745194) (lf 1777875) (lf 1777875)) (node (lf 1135041812513980628) (lf 6567806592340562624548) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10268893319) (lf 8855193839290336739344) (lf 10268893319) (lf 10268893319)) (node (lf 137451504287898) (lf 900814491527741484) (lf 137451504287898) (lf 137451504287898)) (node (lf 876645) (lf 765686707470549000) (lf 876645) (lf 876645)) (node (lf 140204511772894) (lf 1044926379994890278) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 8412526040113556504708) (lf 7379481339386699038744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 900818889574252596) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 7674593209172499939340) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162419) (lf 127550328651836) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 936856480001851452) (lf 90119)) (node (lf 88859811120682653817520134) (lf 8855274908481676066840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 8855392017465150701620) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 765688906493804556) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 13422362652) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 14228062292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191861423) (lf 1071934784022216718) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7600842263877932630150) (lf 13087653934) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 7379481348182792060968) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728711) (lf 1062965521945559082) (lf 1728711) (lf 1728711)) (node (lf 1135041811574325428) (lf 8707628904894762926116) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282159239) (lf 7379472327789397770256) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 9371873825534146887724) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 765686712033951752) (lf 1892581) (lf 1892581)) (node (lf 70927023841393) (lf 8560226090190170095654) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1335443) (lf 3211583) (lf 129750962896956) (lf 1335443)) (node (lf 1384615) (lf 900806791724777500) (lf 1384615) (lf 1384615)) (node (lf 8560226109437932765320) (lf 116560447045686) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 936825693676208140) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 61027123585039) (lf 1144046255204073500) (lf 61027123585039) (lf 61027123585039)) (node (lf 12396716465226540220432) (lf 1062972116733624328) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856946257) (lf 7231871355800711905300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956877) (lf 13087752250) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573461) (lf 7527109343968265453608) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368585) (lf 14966325308) (lf 14564368585) (lf 14564368585)) (node (lf 13872528070710259417176) (lf 1071946878650122276) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12550627467) (lf 9371765723749927010320) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148511) (lf 6863008546213539004462) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315726437) (lf 9002893888271801679880) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 93462649602090) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 1098992666878574672) (lf 13221568645)) (node (lf 32438747504683) (lf 1134999473395925020) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551661581) (lf 131953878499386) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 8707908114877520871436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81000834017453136398098436) (lf 3277185) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1433745) (lf 8855220868584682405918) (lf 1433745) (lf 1433745)) (node (lf 1080978823360086160) (lf 1004392886386851854) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175177961) (lf 81368021696532) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190509587) (lf 684626310076760080) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282290327) (lf 1080956277599633448) (lf 12282290327) (lf 12282290327)) (node (lf 1827019) (lf 6051162634893771505672) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 8781713118765142343716) (lf 2072701) (lf 2072701))) (node (node (lf 2080612377) (lf 954842293893496848) (lf 2080612377) (lf 2080612377)) (node (lf 55531042054213) (lf 9371864819434403758126) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 9002650696090946486284) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 8707800044979138199594) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898341) (lf 918833285130780700) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 1080973869785677896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929871) (lf 747675607495917582) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81604190059559036492267526) (lf 819747502097350696) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 63225610018867) (lf 900806794946347038) (lf 63225610018867) (lf 63225610018867)) (node (lf 9003002018649834406036) (lf 1071979317867429924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867061) (lf 1098959681529741332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954846693886673028) (lf 6641539514444890226704) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064487979) (lf 7527091331768779194412) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832804045) (lf 738665109840494600) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703836) (lf 8707664934791293583398) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044227608610) (lf 6420178589958019465240) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670172895966150788) (lf 9372080992216517935150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 738667308729532428) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 936846584397152306) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 107760730013756) (lf 1106053)) (node (lf 8486322024707362447522) (lf 112160387203096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455614601) (lf 139650057355316) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 8560054939110678544396) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454313395251101828) (lf 3359091) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 1080976068271767580) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9298239993616737894484) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1044913187466313742) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 878304193998700596) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 95668786282536) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023647) (lf 1098994318964588586) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 801730897652367396) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 6862972500923845558288) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 138550008840236) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 74770951929864) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1062940780115361830) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3178821) (lf 1044942872669356094) (lf 872488965)) (node (lf 15637749927) (lf 1080950779503951900) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 1098955282677465100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 11745419407) (lf 8855193846986918133790) (lf 11745419407) (lf 11745419407)) (node (lf 132505178595533) (lf 1004384090159480844) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084186217) (lf 6567806583544469602324) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 114908697043081) (lf 107214866939962) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 7600959370658021179432) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 130856849883198) (lf 1007709) (lf 1007709)) (node (lf 8389615675) (lf 936838887815757860) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878293) (lf 7527172381168909221904) (lf 4093878293) (lf 4093878293)) (node (lf 69823216705567) (lf 100067235512366) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852630117) (lf 9002947931467330224136) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 1062942977796046890) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 1099008060041363564) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 837764092583575580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886871749) (lf 1080966173204283450) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 6051198666989325418510) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552868493) (lf 13087408144) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611218065) (lf 98966650126366) (lf 11611218065) (lf 11611218065)) (node (lf 1745107) (lf 116008006680590) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 1071938082557100052) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 83572547584016) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405033) (lf 6641611587432091074604) (lf 12282405033) (lf 12282405033)) (node (lf 2056403) (lf 7674476113383164837896) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 1098968477622763556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1335331) (lf 139647641436176) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 9371873826633658515502) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 6272559594774731063308) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8781713122063677227050) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134925950983) (lf 3228009) (lf 40134925950983) (lf 40134925950983)) (node (lf 59927477723179) (lf 837769590141796380) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707854107422429315212) (lf 116561923440716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 8707628892800135020558) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113809185431691) (lf 783720904101576748) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816619602099) (lf 131951999451166) (lf 102816619602099) (lf 102816619602099)) (node (lf 778329) (lf 122606687060006) (lf 778329) (lf 778329)) (node (lf 112434676543674628493180980) (lf 747687702258040868) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954862087250813060) (lf 9371657637358869921808) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178124558541550665754) (lf 9371765739143089799212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 8781388844198808289288) (lf 778319) (lf 778319)) (node (lf 115457138711704186634747998) (lf 936839987327369254) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 125906229469349) (lf 6420223625954293252120) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 8855256909476329340980) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 8707601870102859120652) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 8560226096787239862322) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1098992666072973372) (lf 1597573)) (node (lf 1384489) (lf 10201530392) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 102266795671606) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 765688911057207308) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 14227767324) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 16912449656) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017710) (lf 7674584206371291693076) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140973577) (lf 1080962877555081268) (lf 1140973577) (lf 1140973577)) (node (lf 64324987297813) (lf 7379508369780556333096) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 127557509644348) (lf 2023575) (lf 2023575)) (node (lf 17114783927) (lf 8707664933691781955620) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 8855220860888101011472) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 9372026947921477763116) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892515) (lf 1062924286098374664) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 801734196321468458) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 130850474541118) (lf 2483134469)) (node (lf 15637749925) (lf 810740295393411100) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 8855337977568157040698) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630988) (lf 1044912086343729164) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 6862963501421172195358) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595473) (lf 116007872462860) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577380161132323209296) (lf 9002776801278559600660) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 113260972589096) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1007691) (lf 122609506189392) (lf 1007691) (lf 1007691)) (node (lf 16980599019) (lf 90168543920164) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 7600977371862391160848) (lf 1302559) (lf 1302559)) (node (lf 69823216607263) (lf 7600896323561772761134) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564517) (lf 9003074032256896827400) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 882798990016888874) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 819750793317302300) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 8855355999663247949896) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 6567779558648170446862) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401546) (lf 13087473688) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174653585) (lf 9297978755151535980574) (lf 16174653585) (lf 16174653585)) (node (lf 1744981) (lf 1071979316391034894) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1071938082557116436) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 819734300642738192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282306713) (lf 95669054717996) (lf 12282306713) (lf 12282306713)) (node (lf 2056347) (lf 6051171642093026263048) (lf 2056347) (lf 2056347)) (node (lf 114852565098911132447113276) (lf 7231889380094826070054) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 9372080975723843518480) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 131953073193006) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 7231790286609372577804) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 1098971776157646890) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 100063611633692) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 139651667968076) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 8560090969007209201678) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113810124972175) (lf 878304193461829676) (lf 113810124972175) (lf 113810124972175)) (node (lf 133603213598867) (lf 1080950780041494558) (lf 133603213598867) (lf 133603213598867)) (node (lf 679959) (lf 950357389318963242) (lf 679959) (lf 679959)) (node (lf 139104664461493) (lf 8707610890496253411364) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691241495) (lf 7527028265980833103888) (lf 3691241495) (lf 3691241495)) (node (lf 138001260109995) (lf 9371783753541599313964) (lf 138001260109995) (lf 138001260109995)) (node (lf 2089183) (lf 747672309095251976) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 1098969576328626214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113757855906) (lf 6420241640352802766872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 9297996781644673400884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 6272640659568023879692) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309867) (lf 1098976174204158002) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3244349) (lf 1099005860212703292) (lf 1597575)) (node (lf 57727112224777) (lf 774706000279355420) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 109963377180726) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 8560090967907697573900) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 16912449564) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388905489) (lf 1004379691844468744) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372022478413690945710) (lf 9002749779680795328532) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 44531361882121) (lf 12215148598) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170901) (lf 6863008542915004121128) (lf 12148170901) (lf 12148170901)) (node (lf 5973385241) (lf 130856849883196) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950943320) (lf 882795691481989156) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10671579283) (lf 98965710602256) (lf 10671579283) (lf 10671579283)) (node (lf 11658900734477227884572) (lf 7527082325669036064814) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990851) (lf 936823494652968968) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 8707664936990316838954) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 1062957272789778500) (lf 4630814725)) (node (lf 1908905) (lf 927833887449874460) (lf 1908905) (lf 1908905)) (node (lf 1679437) (lf 113262180548666) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 8560172032700990390284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433773) (lf 6715398556030482104350) (lf 1433773) (lf 1433773)) (node (lf 132505178546321) (lf 1062972117002059788) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194349) (lf 8560090972305744085012) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 1597560) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 131952670539816) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810643) (lf 129750962896979) (lf 1810643) (lf 1810643)) (node (lf 17114816699) (lf 936838891037130788) (lf 17114816699) (lf 17114816699))) (node (node (lf 122056462254230) (lf 113259361976336) (lf 122056462254230) (lf 122056462254230)) (node (lf 565315) (lf 9371783754641110941742) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 6051171644292049518604) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 1071950177185021994) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1080959575597105180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 131954818023496) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 8560027918612425900046) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 25840603766799) (lf 1597468) (lf 25840603766799) (lf 25840603766799)) (node (lf 1974417) (lf 837756400163045406) (lf 1974417) (lf 1974417)) (node (lf 102762974708232082422267924) (lf 116009483075620) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306159701) (lf 8560226080294565445652) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 117108257235077) (lf 1080943082922541072) (lf 117108257235077) (lf 117108257235077)) (node (lf 100067639099544) (lf 6862999537914772619308) (lf 100067639099544) (lf 100067639099544)) (node (lf 6241820701) (lf 666607515668217864) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703836) (lf 801731997163995174) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1466531) (lf 918817891967795224) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 1080959576134516782) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 666609719254876172) (lf 16577847527) (lf 16577847527)) (node (lf 3260709) (lf 1062947375842558002) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869319544422404) (lf 3211631) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234445) (lf 12482723868) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644899552838074382) (lf 139651802185806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058063) (lf 882783596854083598) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955783) (lf 810743601377476654) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929061900174174208146) (lf 774711502937882664) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827033) (lf 122606955511850) (lf 1827033) (lf 1827033)) (node (lf 1135041812513980596) (lf 765702100633337892) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282175639) (lf 9297915697060171284496) (lf 12282175639) (lf 12282175639)) (node (lf 137451504222362) (lf 112161729380396) (lf 137451504222362) (lf 137451504222362)) (node (lf 942181) (lf 765686707604766728) (lf 942181) (lf 942181)) (node (lf 140204511707358) (lf 1071947978161766438) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 112162266251316) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 8560036924712169029644) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227955) (lf 129749620342844) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p35017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c46b480370162367c0ed90d71b52177483d8d8b0c860c0c86d905121b236942d78dab21c216ec10b86d721c6193c37f50e38b76180a2d7c3bf03e235a43ec803720a2085c43a882f0c22198c22385af0d420f246d783f90b7a181286cc1f1052217740ed81f11ad24364870cdaf21bf0c4c6c950dd8d76181286cc5bf07820c0c36b90d8a1b70c0c0f88d690b4a16cc2db85b91b5636bc6d286d70782436632386fe8c8717740ed81f11ad207440f681e50b4a16cc2db85b9042e36ac6d78da50dae0f042d186430c0541ee86b8da90bba076c3ec81f11ad200dc0e8836921b207b40f2857f0b4a16cc2db85b9042e0bac1768dab1b5e3694199813904263584007907b0ca2180a86cc1f11ad20c146c950d78fb207c46b4803703a216b486981eca1ab01a410950d38606076c0f88d691b2626d418283131b1636bc1a086d720a521be44b886ea1a3069c0d2802a8f5f22a43d750cf8ad61d8a866cdab0e9e18f2865c8bb113143263f987e9136d431e2cc8696a18b06941be47918f220032861c6d71b5d43062e3865aa17f225c40f50bd912e21da85dc4d709b2369444ac3c108c60f9a3fec3bf0b6a13641e647cb8a4e139a227c45f089e15623d0c8a70ff91e763d087ca8ed3154c23646ef8dde055c3ce88948ec31d842a18768a173177430150b587820f9a3ccc799216942de2eb8604a16b20840d883a2906b0efc1e686ef106a220c44950b3835e0e8a331c61103aa026c2238662a163019410850af841a083c00c859104c5315e2e581d9065607da331c663049921ee0ec8c568f3f1e7c43d50ad914e1f92855c1d900a617340fd45af8b5e0efc01c8447079a1bac31e50a98bae180a853c20500ba356a3f4c7970fd121a62c2879f10d107ce30d861d0ab107c60f881f2a14b1f9c851c8a90fe11e3e11081d9055242840fc85870b121e3a850c00f002208442c8825ea13f0aa412e509d82720ba24ddc2951b020a4c15182a11375426e0d9809b04da0e641248c531039426662987aca12f0f0402985cd07c51f161e080530b9a0f923cec79d0f89314e45387ee8f1f0844238c01904bd11ae238854108d507c60ec828b051209f46d58d931a9e36040f88c531b4a17343c7823303f51e3e6298da50b9a0a2c6d58d930512353c13e8d8103e218441328303065235843c7831d1b15425606287bf90f21ece42f87b28f1f00d40d983c1013607541b38139049e1fbc3c787ad0f7e03140ab843f09ae0f9a629c2891a9e09f46c0809b051636ac30881d51b2609942d884470072314c84a8d8b06ce093c3f7878f0f5a21d4062863d03661d3c6b0832f1b5d425601c83bf06460c946b08daf0366136406283cd21271ec4848c8971065314e1448d4f00720a2c6d584470b620efc6c9827d1b0207c404d861103aa09940ec823303f6162c2e58daf0e9e18f443a88770f1e1e5c3f78833049e0f341b0836709b2362c6298d6083e3026c30881d504ca0764009802d00a607c40278da51ac20efc2d88447036603143d687b10f1e1e5c3f78833049e0f341b0836709b2362c6d788918dae0bfa0f9c23303b2423c6d28891005a012c0278d4f1ac207cc0fb8303063a0cac6c58daf1b26075c09c86d109b206cc0ab90910f7d07ce0278d610096353c016801300220efc0ec85890b1616942e085c70b9607cc6d48dab1b5e111c26c83cd105e20cc3c787970fca218c3d890931b02026c13880c50366364a849c25f05260ab415582a91b5a356c6bc860f0ba201740e9858504121b4419982fd1b152246119908f1b4a07640fa81f906060ca418e832b0b4a171c6b08d8b1b5e364c6d5813909b2075c368874f0dde2244848c78f0ffa0bb41b18d9ea11f076402985cd03f14236144908b80960342844c8771b4f225c3ee4c6d8b6600ec0f64c5b8c5202bc1304c578b961b5c17f801303f9314e09f82fe9377356c6d680a90c4a097a331c63b0fde229c43a465f8cbe162433149b783aa017414b8204821717143af41098212006408549b59ad2364c1888d60936326c44dd89b7093a12444e049b198a626dc4da84931361314e6298c57092a316a629c4a10936314a4ddc4a3093e126463649b7936e26ec24b89ae95ef1c7457b4c6780b6174c1024b7d877e00fc1e683c916fa100426c8d6096fb36bc2008da695ff2bfc2fa8b7c95ef1abc3a48c9c95cf1ad42038c6695cb02bc2ac4ab18b4619fc32e4aab95622aac57385f315c92ac657b8ab10be22aba57bc5f50bee2bda305c60b0b0e1822838c57520e1421e0e981d103aa3ba2842c0a304fe0342841c41708161462840c6250d3132ee65d8cbd0a3141fe313825ea0fb1d0c3a085a2a0cb41940e2842d834200aa213c42d0a02109a83dc3c109c217241f345a98b521c742fd50798c4618842ac484b915e212a83bc57507da10d42568486a0eb1ce4839c25306fd41c61f6848aa0df1cfc3bf506d886a119a34ec62504c51a6e34e85910d350dee0cd838706dd0de61bd855706f141ae3088638a0d30b6416381f90022097a833c5d10c2619d2832c181033e0712831c6890d16041a830c2bb0429417e322905d8ca6168a323c6470caa168a82dc1a3037d242e172833a92131be437a890b1212168a82cc5250e4514b626584ef0a5a137282bc0a1014a156282ac1d5053a0d941255053827e0bf2828c1d103d1) (ReplayFast.packedGroup 6 0x36b483782a70eda2d720abcd9300160d840f88d690cbe055c3a3875d0fba36bc44b8313103e0e6a3e0c61f0286077c0f88d6903a20a4c15482ad055635e46d68d5b0baa0174164865d0b1616942e285bb05fa36946d48303007e086c0f582050f2f42b43ec415782ae36a411f87938b761974376c5910c05055e0f88d690b5a07440ab46df86fe002a0abc1ed03d2434c32141438042004c0a181571b26099400581f11ad2328c652827304ce09d46a78d811b560ddc06c840b88a611942ac42f783e235a46518ca50b7216b46d28da9089e1b1c32e415783e235a409f8d610076002c17b82f1028604dc014801306c207446518ca51b2626d436f8dab035e1bb46d785c30dfe1d1c39c83a1103e225c3ee87c103da055c2dc84d708151bb60f88d69007607442db81ed0fba225c40f83988dbf04fc0f889b51ac2364c00582f1026e077c36f818906be089c16282cd1b3e35e44dd8b4e8dbf07c46b481d118da1f7c44187c3007606bc0aa4643843635e22d4c293052a35e4113820c8017002c6c9434f844e084a005c1f11ad2074400581df0b520bec36b8daf0b6e0d3c17c813f1ac200ec18b81ed0fba225c40f8db10e9642ca304cc53049916a600581df03e2364c2d48daf112204fc4da83550c1229a22d4cd9303e235a418983411af2367c1a28343069e002c1aa83531b62182451b85a9043636a2304c1af036235846a7813f0bf701240b245a983e235a40e88ca3194a16dc3a583a3103e207444b88a70fba21f40f685a9007e182c8418da48b531a8436186c71b5a36ac6d885d50c1e0a8c3b68672869f077c0f88d69069e36041338d92869f364c0f88d6904e609d41a78d4e8017077c0f88d691b26002c139826704ea353c6c0834f9b560826051861f21b1002e0f88d69064236bc2db831f1ac200ec6c9830303be07440f687d9114e1f943f786ed00160d3c18083330682367c6bc84171b0209fc05190d904b626ec31282ab1b5a356c2ea805d0411105e14a8365049609242c0800704110d3e0f88d6903a216dc181803b03da1f7c44187c303be04dc0a1834f035e055a1a7c029002600846518ca509ae13646d284171b0206bc1a7441784fe436462d85890c4e0f9c2308558869f13646d281f11ad207442db803b03da1f7444b881f10ee0d3c2e285fa869f13646d284d70052004c0f88d690b6e0f9c85d843f1b561d3c103c6110c79002e37681f11ad207441908daf0b6e0c0c18f8d61007607b43f0885f106e1f7c44187c30fba225c3d888770fb2229c3f78d9303be328c6528d4f0366002c20b8d79040e086c6d487930b520c040098029026e05040ab84d709b236941a785bf07ca420c2ec85a2869f16241a7843f07cd16a60f88d69064236bc2db831f1ac200ec6518ca506860d1430583f92106190a20bc1df06820c0400d820d05620aa46d68d9f0b5e3602103cd4f00160c7c6b08d930dda07c46b481d1064236bc2db8303007607b43ee889710ee1f6445387e503be32942d48417040e173c2e985d51b5236b43c982ad2102098c21d80a9090e0fb4304420783be07c46b481d10dbe098c01080a90602356c199805d040d1b7e0f88d6903a20a4c15590a6882f364c0f88d6903a2360436f841706ca367a36fc7971b0116a66a7831f1ac2364c0d986ed03e235a40e883211b5e16dc181803b03da1f7c44187c30fba225c40f87b110ee1f6445387ef0fca18341a7843f0b521b7c6c0824d0f2f0a546cf46df8c3e17ee6d5874f074516a62cd858903e235a401d81df03a2001c004809b02ae360426b84d90c4a36946d683e70baa004c103833306010d3e30681f11ad216dc062809b1b02187c866400b863e35846c981b30dda07c46b481d1064236bc2db8303007607b43ef88830f861f7444b87b10fb622a443687d9114e218c0ef8217047e089c1a78da91af20c042e98013005204dc0ab84d709b236942d485890c1a0f9c1f2843f07f203142fd800b0dbe16122d4c4d91b4a135c2e981b303e235a40e885b7007607b43ee88970f621f6c454886d0fb2229c3f290db018a10fc1f083f90b5236c2376c3211b5e0c0c18f8d611b261bb43cb823f21ad436e0f88d6903a2025c003809b040a36041498262a1b309fc130457f8d4615fa3cbc303063e35846c983211b5e1bb40f88d6903a216dc01d81ed0fba225c43b879721af36a438e8db091270fc401546ed8d9e07c46b481d10b6e00ec0f687df1106224c376874b1b61415604d80c48f2f164c2c586030f2707c46b485b70d421b0c3638dad1b561d3c2bf46439b4a0f2e1df84d9079516be30990548aff183c31c44178fde1f9412582490b02001c102440b9b4a113c1f34203813607c46b48d9f03a2080c12483651b25080e3ec81f11ad200dc6cf81d1194632943f987970ffe16bc6bc820303da07942bf85a50b6616dc2d685b9042e36ac6d78da91b4a1b1c30586031b26102c20b85930b2e17641b285190c86362c19a82ea8c870c841a1814105f9080e3f987970ffe16bc6bc87f10f261f9c3ec824503e235a401b80b11b3e0a4418181f11ad207443218daf21ae41442bd820306660cd46c581df0dae414c4da50d78b860c0c0f88d691946329410b821b1b521b1c6c989b50c06182c18285930b2e176c2ec8d8b20a61c0c1a1907b8a4e1462321c1f121be35a22d7c7d9048a)) (q (ReplayFast.packedGroup 6 0x448e265814d224505760b1815d005544ce21a8558a26322bc44d512f8f9a218445a512d8e5e1b9c895c3890ea544a638b910d8aee4432893c5430a8a0df2892c4cb22471b9426e4d9f8af2367a85fc5450a7a42fa890c84b1135447e19d911d86de2036406911b915e205a6d7c72d1b5d446602080d4901722ec40551178d164442865d0cb101544568598898a2270fac429c8bb10a613ea888c7130e2a168a887c8c110872234421510d8e661df2885c6f90ad21d8a884c6e70e45242e387890aa20f0b941bd44e782c2139a882c5210be21c9a881c4d30ab144062ee8604a1ff17040fb505b8af2416a87ec50f0a2e416a87dc5570ec543e61898f1aa1ef0cec407c89f101d43d639c8762a1e715dc3be8557037d43c639e873b0b4543be024816521db008406c47838aee1cfc3c150eb81ee121a874c4cf0ace139a873c4cf09cd43961e784e2a1c312c421a8468a1bf16ec32d50dd899e138a86dc13f05f102562bb86850f01024e049800f012943662eb85bb21b9435e06b80b71c611c162de8704a1ab0bbc1be50d38cee19f42d150cd8af242fe0c281be902720b440950bb8c3e097a859c8bb1171429e39c90838ad619343b24db1834615e482d837d0302061417e4daf8ae21c441da87709b5b22bc4564da59162369426e484d909a1d4c44f88b09b570b9418c4da5913e21326cfc18520b5360645788bc9af3175c3bd47d790c21f5a6b0c72d0ea5356e0bd905a9a9f06840df41e9807e07a2651c567079e13923f2c07d0fca229c3d14b638bce179428c4b4f8c4a1a5a4fbc73f13771c5c3be49b596fa1b5c01485a29123076c2f390d4906f16742c88063042120a602480d88f9321843e448278bba438a412c5bd0c0520862dd865c8fe3044c05f47ef8eda1aa433947dd824e03423e0c5e30d2d1b7e2e1876281b70b7c06bc0d70022036a2d7c82911061fd22bdd0bf0fb911c62f1862508e2085220bc61f213d0f9e36385bb0bba08ac301414383be050a1dcc5c90dfd0e8630c8290873f184c14f809d04990d1615785dd045642c217bc05d052e074417b82050af616040f385a900590bde0e887e50fce229c45487d90fe2079c2be802c85eb1f7c1cd8203910620820abc5d70d2d050e09f8327112100b604e82970499002e652800b005a0bbc1a1834105ea367c6bc835520b60bdc0ab82bf05a6050c14a82a11b02356c12a8105001e05920a1c15705a60afc17b83e7194a00b4005834320b636c41aa8d93068235e46cf82f505de0ccc1b082031b020a0413f82551b56353c3a681b1073e20740b288a7001e209408281428407367c0f88d6903a20e8445382030bf6353a0abc3e7194a00b4005834320b636c41aa8d93068235e46cf833306c2077c4dd83451b02105c0ab87f11152209c1dc83bb03721db46ad82b31b59105e4fb8ab3038e292a1a2c1df005a0d046bc8d9f13760f9c652800b0686416c6d8834506ee1df42d781b91ab60aac1cc8b5d0c4a105a2d7cab3157a0ab420bc76d1b590e660548b4e85ef0f9c6c9802d068235e46cf833300160d840f88d6903a235844da803b035e0e6440f881d112e229c3ee83a118da07b46c08dab0b4a0dd41bb82810c3e0bda1f3cd930016077c0f88d691946329413290bb04ea099c6a78dab1b02028c30f837506ee097c20582c701ad0e863f287ef082d055e0f88d6904ce07442d782491b5a02741598d5a8287356c0dc83b8805b07c46b481571b5600b413a8d92805b364c0f88d69005a353c01b81571b56050c5be8daf0b6e002c1b081d10dbe1d3c0f687dd112e207c3e0402d82ae36ac0f88d6902862df46d785b700160d840e8802d04fe364c6c086df0e9e18441f381ed0fb21f7445388970fde21dc40f824f0c7a0e8404b809d087e356c09380d3009206bc6b043e782ae36ac016827f1b0218440a18b7d1b5e364c3a786df03e235a4005836103a2000c12787ef114e20741cd402d82ae36ac0a18b7d1b5e077c0f88d69106e00b401f803b1b4a35841e0831f20a6162c36d8d930dbe1d3c5b187670ad615a41f344518ab2415c22848378286429c41b445188a2036241bc1571b5607c46b4814316fa36bc2db800b06c207440f687dd112e207c6c9874f073516a662987d882af07c46b4814316fa36bc2db800b06c2077c0e8883702ae069c1ba81a31b2636046cf86df04ce16a484181ed0fb2229c3f785af049236b404d809d1a9e356c1468127056603440078104a10707c46b4802d007e00dc6d28d4f08c60a3406c4b7d83be0c8436b82fc8b530a6c14a85a91ab601946bc48378286002c1b081df03e235a40e8861b0db60ddc39c82fd1b2636046cf8303063e0c841338d611b5e00ec2db81ed0fb21f743f088a7112e217c3f7881f106e16bc6d686bf16fa0a346a781b307312df60f88d691b5e16dc32d865f0b8a16ec21f8da516fa36a20abc14303be07c46b48ca3194a055c21f844f081636946a785b9007e420c85d90b30362364a861c85f106d42ee0f88d6904e6364a859c1f11ad2074406287b1112e1f740f690a78dbe364a841c097013602646c08d5b0502187c5a7c2ab04bd055e005815705020dfa3e0c1b107411b7e0ef81f11ad20c0c18990c305f9055e00581df03e235a46518ca50dbe187c6c98d9f0f82097c05180a9015e353c6ad855904e600dc0ab86bf1b62) (ReplayFast.packedGroup 6 0x7121fbc3f70a3147160a98ed2a387164c37f48b786de206c45b51c1813e03428dfc3ed090946f615c90808c7f192431f51bb809a0f828dcc3e50b8a11b207ec1c501f303e407e802a905b019441651b78bee45528dad19d0ecd41b6257906ca3671c4484e51b18b9a42d28d7c0e5037546b630c865ca357144c24651a9908623043ba5135a26a13728d3c04d07c5469636d9052a34711e4887876ea343145c0df519f8966452a8cec55308dd466e0368428a3331e2c396918d8e1a46328cbc01b02c9465639f877ca327210c3ea5191a2ba15623b9c66d0ee5463e27c8722a31b19ac3b7518b808e01042355189809203428c3d05701a94616292915e8e871d0c1cc51838e5a1c343b75181834607128bfc02102c945f600c808ca2f741e4241843ca2970fb42435149886e11a2872c04707c142be2e1865aa1430604015509f8e1a427639687708e0f10d424247018e0e162c380509b8e661dfa3cdc79b10b541a638b877ca0cb1594397838f0ea5418602985cd03f931b6399877a98cf10c423c4ab180a20f8a4dac435090d242633683b30ee9231e22585589177010c02384e4915f013c27448a98c322ac2453c789229120d62da8834913f075484d489d8af2419244bc6f11211223e1699068911b1c448a5488583be26d23f7c5d10fdd198e138866283d316e40f4441783b6105a441c1dd215d15fe2d3857e805b074c016434f83b60d3a238c1dd08e1075e0eb909c90fb0874633487383ba4282433c1db213d21860e88c6c905b076c83042eb83ae0baa176c1d705d90ba60eb82e8840b074c102424d83aa0932124c1d50491093e0ea824e84970754125425183aa09421e4c3bf07910f361df83cc89bf132c26f41e783a2079a0f6c1d103d9137626584dc89b7132c26d47718ae21dc20ddc57303751dce2b887728edf15c43b747778ae21dda23fc56f08fd11f62b7847c88f315bc23c447b8ade11ea0f5c1d103d507960e881e4903720b440d4809905a202242bc86110ad1f3643087cc9077218441d400d912e00323d3c8970f4d216645488588f2322a43c84831915220c23edc8a90fb51fee44687fa89f7227c27d4865913e2272402c89f10091e564578794900722bc40146d391761b4a42ac8bb10a9205645d8814905720ac442485f905621ca423c82b108d20e641588388f77217c3dd47a990be1ea2431c883118d1f0e44187c28b0b229c2c2485d914e21f23dbc8a70f6d1b4e44786d28b0b218c2c2485b90ce161242cc8650b0914ee42e853a90af216c29d485590ae14ea3cac8590a7513ee42a84fa801b1e54006460984de18440ea874d20d6182443a434386421b5c0a0834305f9436e293856721c942c60bd81be8eeb15c43ba50598e1e4162271c56909c535e62bb8d789a9f15e46a7507f83be436a3fec03d0ff90e7e0ea839e873307741cc487b83b642c2192c32510f541be0ee907e9b1715dc837469d83ba1a720fec1d903f907ee0ec81fa87bf0f041ef43e587820f920fbc1d903ed07e60ec81f883eb07640fa421383b6084a10ac1db0429096e0ee825a8423076c108420f83b6083a106c1db041913ae26784ea89cb133c27244e9899e13a221ec3c508790f861e083e087c70f041f144878aea121a1fbc3c307ed098e0ee826284bb077412e426183ba098212fc1dd04bd12262ba8488890b15d4242448b8aea122a246c57509191dee2bb877a8eff15dc3bf4d6983e235a2005c00b1b150bfe0ef82fe8603077c18042fd83be0bf217cc1df05f10bee0ef82faa0a7077c82941c38af2070a0dfc579037d1df62bb877c8f0315dc3c0420983ba08221a2c1db0689316e0ee8c5a8f1f09f43c7417982f206520e2c579038945e61f78518a2ef0fb425a842aa2eb10d4236517381ea45c60d181c18af207028b7d1150e4545b6020808aa2d7164c30144e3899e1bd42714d798e2a35e231fc63f222136963758da4a17b18ec419d0bd106520fe430883e9b4b132c2b283951b4945a642788b4a2cf17043024da58ea6054c6d2516584023de2890c5250dca448c078d1210e4903b607680f10055448e29285652245029e05381a8a2c7109c21285bd0bb6180a8b0c70f0e45457e38687850e5a15941ca86e722621d4a87fc1d921fd457639b87350b45456e324915a8f9f20b43e7498780ee261a8adc63f0b4522e63938899117615c445c87708fff225c3ff51598c9a1d826c0c7310ae20ea43888770902f360440b51578e620ea488350eb8af20fb425a90eaa2ab1c3c39344e78a52139a4ddc5791375454e066802aa2a318648884b7b8be617dc5bd440987d61022444c6b9113a227c4444b678d7619723cdc00d10be1e6a273c6f909cd260e4c180b716cd27de2bb89f6a28714540ca4d7b8e4e19ac8a188a0909f21844274d6f9b6a35bc10d8d7a908322ec420514f8e7243524fcc07100ea27e28a6c04101a145262b8870d2291451e8a386b6a177077485d514b876644f28a4c66d0d6e1dd48a3d0b3110d0cfe27984f1067d4516265851d02a61ba42af84dca1cb133c8724ca3899e328a8a1c6b71117223444544e387aa138a3e5c4cf0ad21be43e54d5b8af2356a8a0cf73088a37ea273c4cf0ad2139a89fc56b0ec944f6100833ea27712cc8385139899e139a898c723115b44c445651378a4a1594265814d0dca137489ad1210e45))) (q (q (ReplayFast.packedGroup 6 0x176438d474383460df41bc8743038114ce37a875e89f71dfc3c0871521e103fe29984fa81f703fc07d802aa53b013494dc09f01a54a661d2838f20094a5e027805309c94a562ca859b0d314a4e2c48698921b0de41be81a704bd14de0ef81dd06f2243223cc53708f14a3686e928d21cd4a4617d86db0db21df2947cb7d21ce437409f928d80a20592945c5430a8a0dfa944c6850f021dfc28187150a86139487385c921e14a1e21d802a9947149c65152859c1206cc7d3528380920134272528186b20d7494040ed830203b2940c2d924ff49f450051a586fe46941bc527d933e073453440ed81da10b60c081c30382060c216527ba2221e0290dc04b243549e61d88e8ca48b027c0835117a1e21df488b877e8e830d641ae874114021d041ac924514d149de2828515085149161ac8741039a0b644cf40f387ea03cc24352098b321c0a8e6c177240144de38791308303067c0c081be9daf1a7c1d986711dad1d0689b8a9d226e2a5c89b92770e8228b40e582d912b921268e683c88e8344dc1a98a7324ee053c374913724120d64424874114fe23740d190fd0e7244346d8837d15421b5c76c83b3058a29723a0c84924ee053c374913724120d641a98701059a08cc74f8ed114fe0c140d192711d86070417e85990e820e641bf5205953e1e145504849a4ee053c374920906b20d4c1b082e510921c0476182f90282067c0df484986c249dc0ba814f06ba489489b920906b20d4c4249279058a49141d28a5c90931ba42ad84dd1092202c91f9204a4f30bec36d86d70ec549de1ae913713c149d60ce83890e5e491a939c3a702ee242c0ce88110fae06ea938c18120b51c8e39188ad0eb148165398aa1240a29fa89bd13706ba071c0e482d9129d49be17e802104bd49a60e38a16a0bb186482e5137a26e49a416c926d839a272a935c56b0cae1d92934d13706ba285a403c6e9228a054c1c382e5100d499e2fc807d0f5221c2932c73f21fa1df2931d157102e3602930c481098947d602080d288f710c423d5137a26e0d7416c9259142544de8fa835906a6498416d82d9226d49868fa835d24120d6416d92250dd2157c0a99261226a3b9c384910d0e0149864f58a15247e1e2c8ec8a18a26f497438781cd12d6272491f913723b2273292ec1cd134947d61ae835324ba309c374815305b6484c912855f23ea44d292ec35d244a1c3c16c82db24ba284c374855f02a644d492fca1b0f12285292ec70f02964964374855f226a073492dc9c90f12273a92cc1cd1385495e3278764a4ab054c768525384a60de2928c73906f9493e2a9877ea49b069417e51d9a21a1ccc389876323b21d92925c6db05f942860c190a0a49303d40e0524785ca0e9c88e890aa48b08cc74a8ec7060a3af2921c70f0e1a29e2920c0f50385481e281850521e5275e903831893a327444eb523f8a8a150c8d0877c93a31e143c489d093af275c3c589d2a22715bc88951218e1e448289bc78b226d03c628e80f109b948f6397862f0ea948ee08181c0921705dc48552398b32197223ec0e508fa06ea485c3a71215215e42b88b4a46f0e941238fc2900f201c18c52358572096a919cda70f6148c631a8754a45f0e941238f96a2631b9c898522d8dce1b94602522b98961e1462643fd87fa3132914cfa30e3a3e72570c04f15a7172c0fe4abf914a229e45383b7075a2b4a453cabf075e2e9a452c52d07520ed456048538cda40da3e3c5f1114d14b61d883a507662b8226fca1b15ea072c4e743ff984e1ba45f643fd874e2bd21fdc4cb07f62124428884b10a61e7444d818d07fe1c921fdc4cb0a5a137c1fe818d0f8e1e7442988a507f50ff61fe840510a6226439252278f12311a912c51d0a4a284a206c41b081a1462911c5db0bb2146290eca15243a2bba8facc310f1230aa2bdc5bd23e90e8e0f3857b0745231646290f9a44643e47f1522386120c3479548c59e9e23148165017a02e1204814521b8b8e486a910ca0315aa072c4d2521f95b628140e589aca43b072c4e4521b851e07f290ccc090f12303a90bc99f159e072c5005211a422272a6a2cd410e9e351290ad1691ac145be373872d22de1dc2909c70d0e1e30c2908ca1703962bc2907cc870f0a322a906c37d20de0de2905c01104bd48261ae835902d13fde50c81cb15e50a1e14390ba918b0c147fb481390262312903c8091149201e4278806a40b0ea44854dab871236aa901d1151b0144c6898912ca1ef36041d4817505ca1c4487b52018e1e36041d482e521ef43dc45f480d85ca0ea43889157101a0cea8ffc6f70ec147f6326906c91531d8c3b085530e6a19344544b51876a0edc5a851fb8d0a1dfa0b7c56b0c9a119a0b4c16f002605a24c3c071130d22a64548484a3f31b94391408d802202328fbc66d0ee947d62dd8760a3e7040c24651f18902131a2c2c585105d464e31282b704bd430630f90c088fb464c23e51ef8e620eb43b851ed90ca41628f5c0a304bd47a6031916ca3cf0f142ac51e58d0a362a1fdc3fb0e49478e3418484a3c3145c0e24773875a1dca8efd0f10ef547763c48b90a3b71c3439151d98b861c0a895c72f2255216e42d90c307911a3638b868d23a1475e39f837ca3ab0aec34c51d385621a628e8d0f10ef9473e3c58b8ea39b20e43f151cb8d1a1a242d151c98b8a0f8a8e3c1a101f6) (ReplayFast.packedGroup 6 0x1dfc88682cd057e0b5416989190522189434e8923804a444248cd10d0e2a2994053856b05c6449c2a28517210a034c04f890f838a0d6c908921d121e245e4bd8911948207344f9490f8be6240490f48ff94862abc0e389f4913b15ac2b48023002a07640ee85330eba0a4416980d28a670764013801507ff0cc41ad8166814f0b8c89480a7224e0ffc489891f05ca24921ffc2e3014e449c1ff91290a660b545b08b6905ca2dca299c0a70ad21d04299489793062932299c89705c6029c893910d0e2a44a45328533120223fc172889d070e4af453a85f3147122764878533112e443438a8a65120223fc17282e3014e449c1ff871322524014488871d20061d7444e8ffe92234ae44918b6d0d5e191c7ff490f8a66225c886871514ca240447f82e505c6029c89383ff0e2644a41b483631f6a243c95c892316da1abc3238fae921f3ed417180a7224e44a438e8fb30eba3ebc44ec6af11392406480836906c63eb2480cffd06ce3eea47fc2e3014e449c89492b7181217cc58c453385c6029c89388ff188614ca47fc2e3014e449c96f4533a21a1c5453282e3014e449c2b4855b07fe1c4c38487330efe44a41af8c41120223fc538901f0eba14ca480cc4111fe03c41838bf491ff1b74374876116be243c32348f1856e083a44ecc4705ca30aa44bc2e3014e449c2b487330efe443438a851722524ad415682d3059a09f416a869d041e299400c801100420094054816d113a225c472c99f11b34b0c53448cd97e22c542f98bee912f0b8c893889705ca30ac4668b210be64ada466c8cd060e0c2c79148cd9daa0d8c7654897988e31245cf8a71060e0c1474c40a785c61ccc3bf8765014e0a0496c92b4814f0b8c1bc910d0e661dfc3b286190a0647640859129014e4544953897305ca2482053c0a7221a1ccc3bf87650c32140c8ec810b253e1d8c1ff87152252008c480889711e2246429b88d9119a193c32b891701a6244405b82cd057e438c47288ff0be60e9471b490185c60de4894891f05ca25ca053c2e306f20b4c88687330efe1d9430c850323b2042c95487150a26142428b8577014d0ffe171910d0e2a144c28485170a061ccc3bf857704ca4b641ff91d90eca042c30c92a91202029e35f82c70cba1a6425884350ab2121c92080a692034434399877f133609941ff82e325b21d9496692d31356295453d8fa7225224048a881db1ea60cd448f4901a21a1ccc3bf899b04ca0ffc17192d90eca4b3496989ab14aa29ec89489211f4e0b945f5833512020ac47a94a7b8e661dfc3b2861903ba09840129150935709941b18367135609cc95a8e089357099495a8f00935338c41348fb493370b8c13292d907fe25ce492892722a1255635f865c9013172c0fb449992aa02ec05a89a887ff099459592d313360ffc2b5856925c20b8c96c910d0e2a1c4c289850322521d0413287330efe4b8c34186bf0d861b143b086dd0e0617242118bf512e6202405c8c3f186a1264713480994f62c9c4048c3a92e725644d589731013078c40452e385c229941588a7118872e7c6234b2b93360ffc2b492e105c6099496c910d0e2a44a416c82df058e083c5fa8a6514e22e7c5408b2b1886078c5d4c6e910112e7e2f98b2894e33dc47fe8335182d29962bd860293370ffc171826525b22fd44abc39114fd25564ac80b914f50ffe2b582e304ca4b64399877f221a44a495a83ff25a625544cd86850d260acc15884c512ae29547d383351ea5295613283691c4609c41348fff259a3c724abca5506d2388c73e89571ff529567038e6d1f56255e4d1811512ad266e4aa899b05ca295470389a312ae02e453849a3817602d44d14a5586d2091c7118a5701762ea24cdc95513360da41238e2314aa02ec5cf499b9f4e381c53280bb016a266a532ca55074a29924aac38506c60e2c1b3895514ce02e470443ff8e661dfc13282e325b24ad4970910d0e2a1c4c384912905b20b7c163820f07fe0b945d083a5048e2fac7aa838b040228da5f5c3a5048e3e9a1ffc56b07fe29945cd8beb07162eb605d92e287ff15a42ad8385175a091c97183ff1f661d7438185cb1f5e4b9613b8efe975b2c0c5d68bb10be61ba4078815314ad4b8e1238fa71c0e3d4c09382a11cd94b86171826525b24b7e89492b6a5bb012c0fa52db8e820d7a8a8d10d0a061ccc3bf91d90eca042c8a852d98e661dfc1be8379034e4b5e31292d5855a097a969d10d0a12140c399857701ae15ac95691d8a5a34a041af52cf802a0342966c6190b8e4a7c0fe410b8ad21bd408590dca597246c48e90d2901345140a9885110120c6a964d25d14054b1e5d0824717e94b16312825ca587072456752c19e6e0cd477d52bf935a072456d52bd94d62a0c1728a76a57708d40fa52b9986630441728c4ea56f302c62482e518594ad631282ad04b9388695a92b704d609a471052b79e2e09c46f252b59f3e3bf413b8e04a56700840b645338e2a145c281873303b6083c109868b001e006c00f8063222206540b685690a654ac60a980f0a55f3fb40dc8e7aa55b415c94180d09c3b144c28185c50ca6035c2628423136238741348f128353186420580d103524aae92081c2a553009c0149110a54f24544899110a483490407b8698a54b1ba407852a38b8e07da950c04902d94a7e00a8017222120b62f1882c8bb3)) (q (ReplayFast.packedGroup 6 0x44a42c0837907fe240460b48e99f9a099c7a243ff866a0ffc1b483631dfe086c59043ff963e246c48e8c1b0c7e17cc60c424f8d76438a124c24f07fe0924399877f0c32000c05382e3221a1c5435f858111d24a7c48c48e98af6171c47442498e661dfc30c80a700060c0c17187470b0223dc2bd85c70b8a09247dd48f7a21a1ccc3bf861905c60de400180a70e2a1c4c35f865d11ee24041ac90e291ef23d447b905c87ff093c00180a705c6443438a87330efe44a43b28761224e1bdc44e890f07fe0b6416f82c714ca2bf44808b6504022d4a487d10d0e661dfc00182e30eca449c05387610dee22742b587150e260bac06b88e7121e036401190d312330d6453281f911d1243e175910d0e2a1c4c399877f002a012c86982d914ca23a67dd8f3104ce3ff2473c025002e036244ec1dd0c4a248c13043ff80061ccc3b2856b01ae029c3b086f705c6449c1278303221a1c543bf889d256a239c1ff8e0891cf4ad43fa83671f761b0c9408602913b093c0538303221a1c54399877f1ffa4a04174c6c314c9093e00180a706060b8c88687130e661dfc894874705d21d943b0856b224e1bdc95a824f01ae0bac44e8fff200a3e9c71185a70d5e184404d889720d621d46299281049a080457e489d81ae22744738e3d1c121abc1b38b7511ea23dc86948e786061fd41b3928106562bf410d8f00913b035c7de8e3906ce1fd64c28a4f016e2dc2175c2eb0fea3ef41368e388feb09bc13c8e0885d73ffc7d382711c45093e399877f00060b8c1748765224e4ad4053876105b20b7c16382eb049e0cac7998f1d04de3c02175cafd04360cac7998f1d1e6e3c04357836716e90ba600182e3221a1ccc3bf86190b020de417582e905b2080c57e821b1e3a3c041ffc36716e50ba6399877f00061afc05382e905d60b8c399877f000618642c08379014e443428b82b3058a080c57e821b1e3a3c041ad83670386487a175c2e30e661dfc00186190b020de435f910d05d61fd434982c5058e080c78e8f371e0209b41b38de9113a1ad41ff8f2e913b443438a87130e661dfc495892920ba035a3fac7330efe0b8c00186190b020bac1bc86bf0bd6443438a85030d321fd416c82031e3a3cdc780826d06ce37a4096813122ee359c79784070d6a30da3fac7330efe1afc00182e9014d160e49f85f112611606156890d25690bae399877f0d7e029c171910d0a2e0de4175869305660b1c0e1835b243e487417183790b0240147d386b504d23fec1ff8e228b03078413389ab1f861ad47dc83ff88ba13121d1c01d003e4442175c7330efe1afc00180a7049e0ba61ac82e0849f093c8028fa704d2388c09381311cfa3fec14b86b517ad093e2f5910d0a26140c13982671f8638240968131085635fc7dc84070d6a317a101c5c7253e07e2004c5c703f1000e39983ff0eca0a040014005807600fc01b8dd6800744a488687130e2a1ccc1ff8765014e0d6444e864f21c61d8c19586550cae1be43bf8619253e42d413283030e8e000c0028f591eaa3d4c77487f51ead001617183790eca1d8c13283030e8e00140048f011f4e16b410d83a3065a3acc146928480130cd448783631dfe086c47388e90c8d001617183791f76240448c400385c60de4894910d0e261c5439983ff0eca029c1ac889d0c9e438c3b1832b0caa195c37c877f0c324a7c85a82650606144c2818747000a108c10180091306000c124c2491e61000e4c1864f04ca1d1c12783670006243c96082e91e59093e2e9898304ca266c12785ad04361f8c42f8ff9200a100435a85f880130024175857d86ce0da47b542eb85d6000c77d82e91de1000e2d6800285d73de47b682e98d6a100461b40099f0a3dc40048ef4800b0b8c1bc889d0c9e1864132874705d20014480890f04920cd47c280091ee109267fe902f001316e400140058b5a000c12787d918a61e8400283691ed6086c17b8e7d09020acc34c4005800a160c17582ed001209241498699090215f419a821b05ee39f22becf6b0536399a127c5ad03da079c01f821b1ed90016127824b013a0a4c34c84811cfa0a54733400386ce0e6c002881f103a369c62981ed0006093a174c89d0c9e1864132874713360d9c1cd8581103e20743ff8c53049e092c004809d05260ba434c84810afa396a4cdcf1d1dda260e1b48919866a243e48d891d0c8d22760ed8213003e191a2c0c5830b020d9c1cd881f103a1ffc3f48c5305da0bac004824905261a6410784810afa3bbc72d8201136d15f619a829b1ca5080e1ac832b04ca0c0c44e82030b0615f479083670736207c3ff82ed02720cb474b457d8b0615f41328005200e3fec01f836903da1f6415f87a1041e0bac19a8f6e800b160c2be83670736207c6d387ff03da0014176489da076404479d803f0b7207b448082f48feb0d8c1cd85ad007e207c6d381ec84070cac13282cd057e0a341078303065a243c1b4889d0fe61fd46d3820307363b248038f21007a16ac0f6490f9e5e38d47fd8f7b0b5a06c410d83a2913b093c125809b052a37f21ffc0a707fe0cac1ff828b0ec10ffe2b480a705c61ccc3bf910d113a18643ae8655253e4aa41ff489d85c6029c44e91270a8a443438a87130a2e1ccc3bf87610dee24640078011002e4a7c8698625059a0b4c5329063121d246605387610dee0b8c44e91270e66) (q (ReplayFast.packedGroup 6 0x1e3643188ff0f1a3eb41398e0e91ff3ecc1398e1490c735f41398d488f1b00c410f81eb0fb21f7c85688630f1a3d747e18e73054221f23c6c71d0f19207e243812911fe23dc48c891b04e635f47da8fb3103e3eb248dce171a92383c40f8e1492333c347828f0b103e358a47fc81d11fe09b41338df51bda351c40f8df291ff23fc7948f231e56207c6b248ff84d226a46a58e2f1c52207e38e8ae6903b23fc79082691c4d03a6894910d0e261ccc281810b112e171c2e187630b1215ec2e2807f25161d042a282650006144c28b877f05c21a4c15984c5038a108c4d8881f103a23dc47f80e9202123fe13682671bd523de7d58e0d04e63c0a40fc5c704ca38747cd481d827e0c0203fc7330ec615142a08265221a1c5438985130a2e1dfc89487470b020ab495a839904be1a641b081c50042025c051848705fa01fc1cec74105c101fe1818473021e0d6425a8133063e0d6c03f80e91ee23ff48048f23203e3b2c6ca8e830542136410c8b0c81d32aac0748e5903723c72074c39d03723dac7fc90031d8e03a4802439d9d12399c7288e8b1cfe03a610d871d09b22cf203fc8f704e606c41ce881f103a1e9c3db807f1ad63cc472f8ef500b606e4074407f955623fc0dc8d671e5a3bbc03f8e9491ff355c7278e5d1ca601fe017805b080a08740c5807e91ef23dc47f8ded1b7e236c6f448ff91fe38fc6ec8dff1aa213640c5821913e123fe55588ff037238f46ea8e330e3a136464348ff9b8236f46e4821b035e1c7452248f79c9238ec6e388db83722aaa44bc2650b12000c88687130e661dfc89487650ec2150437b85cb0d16225c2c082ad24dd225e94592911c411a2e88687150a261ccc3bf92d3058e0b7c1ffc90f0d31079e1248003221a1c5438985130a2e140c399877f22521d1c88891cb21a6183430c86250d161d943b0928b0a8a15a42b5870307fe180c19081e690c3218444b8e0704d6379a44bc27125c921867158f2504d23eba3ccc79904da09cc78347999c22099c6f7463985c2034c14841e78e060cac181824b112e079c058829116e60e6c41185b3006e07b43cc87de84973f8c7ec8f951fba3c3c7ef8f5f052a1abc10d8b1083cf1c0c195889711b623dc0f38fe91f3a3fd47f98f6506ca0a543598bba83cf0c0c125839b0b4e18e443b8da7104621840f3832d1d45208e78883651df9079e10d81e687373fac1b28f9e84970e6c40e882318a61e7c31c8feb1ece3e7c14a824a8c73169c358863891ef3f9c7898f631fde3e6c14a821b06ca2c1246dc4c502620b4c5b98e1b06ca381244bc2651c420b840968127026210ac0e2835b11ee2aac95788970d5e236c7f8489791fe311c44b85f707162a2247bcf9d04de3fca46dcaab0d6a4aba44bcc4f186648bc5ef43ffa21a1ccc3bf91110c321a22124d10d0e661dfc89482490b1218641ff86898eca15f62b487408a670d943fa4249a21a4444399910d0a06042c3bf91290e2a0ac43a0820e814f171c3b04003a21a1c54399877f2252236c00182b1041d000e05387330efe0b8c00186890c321602053c7330efe443438a868911b6093c0018619040615f444b824905c61c4c289850306f2029c34286930a66246c48c892d189e24bc888905d0bea171447b8c389237236c2be8b2892331a4c34286190e2a1c4c28985030bee17cc61b892b1252444482e85c511ef108c16384c48a673dc477a82671eb1029e17183790afa249c17183790e661dfc88687150d12236c12780030c3215f444b8249014e442c28988f70ec614cc31f835b0d320b8491f8b2912322a0c56f81c7141124662a0923f121e24642f98f711eb209b46ff491995022b740e38a06921f049c098848691ef0b8c1bc87330efe443434486190afa029c37b89252221236e1ac80a68afb1ccc3bf86890c32092400180a7221a1c54894836111b60e8c44e857d06b2084a46dc3610e661dfc34486190492029c885800306060b8c886871522521bdc2e3833125020d6c46d82130afa0984008802102cd236e007801b02cd225e399877f0d12186412480a700060b8c88687152252160444b857d05620d64107489785c61ccc3bf80030d1218642c0837916e51a26399800305c61d94893868916e6029c00187330eca44a4886877f04921d8417191270dee227446d468980061ccc3b2856b225244343bf80a704921d8417191270dee1a2444e88970932236e46d857c912f000c39987650ad644a4886877f014e09243b082e3224e1bdc34480d7113a225c46dc35907fd225e7008df704de37ea344c89d06b20ffc2be8b730d120b7c623863318791a267ad8f7304de099c1958ef68afb15f47aa83631ea50ffe38a820f04261a2c1d142498e66029c00182e3221a1c4c3bf912904920cd41ff87650ec215ac89386f7113a1a2433b92cb05be225a344c89d066a1c5446d86890d1623dc06b84c5182e0da41b18faf1f6a3eac70386b3088a308a47bc33506b2180c60b833503fe0da41b189011f5e3ed43578b6b18462ec45d68a7491b70cd438a890f06d20d8c7d78fb506563bfc1ac860312021abc10d8b22912f0d8c1b480d711ee381c0ec88971346236c888490f9236247488848f781ae0da41b18e071f5e3bfc13b889687ff029c88687150e661dfc1ff8359049d0ffe0538359221a000c399877f0c32080c124833505c6) (ReplayFast.packedGroup 6 0x218c124876503521972124c015004615ac06c41cfa21a1c54399877f04920ba412481dd03be0de42ce81d9039e163c001910d0e2a1ccc3bf8217059a092c43188f50a6e3c447f28fd91c3600fc2dc81e90fc2430c2c088f9088e2d9c1cd4581887e420c1e4855b87f2180229bc1dd03be0de447a912911e60e9416288ee84930924166824903ba07640ef800304960ffe43188fa84970d64969424983ba076400a802303be000c00e826501a2218a00ec00303ba077c1bc81d903b623ac00e8efd1e1e3c4477582951046092200ec24b03ba00540ed81df003a086c17b8f511ec23d7c045836506b606442c08536849707740ef837903b2076c78a8f651fba3fa47ce826706ca0a54124c8f5057e240a0f3c5c50b921d82085ca890be628f2078ca430be228f206dcb1b0be22c5a03fc5cb06561c0a005c62523d500161248003221a1c5438987090a061ccc3bf912903ce16242d2857b021601fc06d824b07fe002c32382cd057e0b4c3b287610d32156c36e86f70b92172c14880050caa182458c8b3b1482054c345889701e22cd244bc0b712f51a2e70f90531bb119567b28f711bfe3bd47c48f8520a6111c75481b30622299a304c55b0c1219545ec82011859195632a820117424ac45e8465597da4ac4613460994e6080452e40058e661d942a2910d0e26144c28b85030efe44a4304837d20a6001434588cd0bea17cc44b821b0caa236c0a98a770402298246dcc2904022f5244bc89711b623fc4e381531d561abc75648ff816e31ca46dca7712c22a2c5308423090206fc46d8a30919b1ccc3b28545221a144c28b85030efe44a461588cd12be297c55182010bee2a242118481037e28bc46dc3b101be39a2466c8cd11b6080463880b7138a054c75584471d4d236e4cb80b71785233644b821b0402372c0a98bd2912f37846e683111bf51a2e4668c090be629ac60089a1174a02dc1008e010d5e380a002cb19167e2cec52081530caa001482887e121861a2c35886af1dc23b746ef84c9088e1e361fc83c88d173b340d88dda8cab3a6c3578ea08c131ccc3b2854100061dfc886851322524a4434e8011004202a40b6848709920fe432a86090ba62c643458f171e1e379478d8e9103661abc521468b800a41443f1885f0bf21a2c1888fdf0d5e3f8a345cec10d5e3b12304ceeb1ebe3a8c304831116351956894839d0c12086c78b86af1e3518267b486af1ecd0e766048c2b073a3bac7af858186223a8a1cec21b04023c3c6f281b114bd002e39981e707fe0e7400543ff8ad6194c3b2439d8492079c03f80db04961ccc88685030af6162400187150e261dfc89482d9058e2bf434c839d22a20d7c1ff91270b022e342998b7b010e45da299cf9d1eca3f747f48365052a2d4a1ffc2fd05f6008412f928a873b1ccc3bf910d0a2e1c542c4824b25560b1c34c82d915fa15ec89486f70ec217143c6839d16d22d5c1008f7d1ee237fc1d881b1143d0e7657e8b7b15fe2e4a17bc2f7043e086c6b942f79eca08646c6409180860242005c24903ce01fc06d800b04961ccc8868503021615ec00185130efe0e742e485cb05ed0e76399910d0a06042c2bd80030a261dfc3b085c70b8a0bde1ce8693058a131457e842313623d8c7f7821b1e25002e17b824903ce01fc06d824b221a1c4c894800b22a24a2c17d400b8e664434281810b0af6000c38985130efe44a437b876325160c043a0801b00260b8457e835b0d26022c262842b1362002c4fc898885ef09240f3807f01b6092c399910d0a06042c3bf82ad0739092e399910d0a06042c2bd85a50b12000c389877f22521a8484186850e821afc16a82df15fa1d943b086f70b92172c5b0824b24de1602125d28b25220bdc1258de510461fd217bcf951fbe3f6470c8f5f1fb60a54331424b8622092c10d82191d7e36340c8816884973d847a885331bf1036e399824b21060b5406d424b80fe1ccc886850303ce042c2bd85a50b12092400187150e26144c3bf912907fe1d943b085410ad61bdc2e485cb0d160b3415f82d304fe1a6494592910496195424084c90852010431c8021012e05b430482f71f2e39d47f48f611d7a086c14b831116010bde89487330eca4a2c948800305ee3e747b28ebf1cee0d94150831117390bde89487330eca4a2c948800305ee3e7c7358fa51ea23abc35782a106222e8a17bd1292522000c1b28c47112e1abc7b38e7905ee3b0244bcf691cf63b1417bc21b06220bda304cefd1e2e395c7888f1b1e2a0a6c35786088cab1ccc3b2856b0a8a150488685130a2e121c04f8639001e06fc08243ff8b12195482e85c301ae1d8c163812702621504074c4870d3101fe0f385890492443438a87130a261ccc3bf8265112e417431f85c30ec6150403f80d7058e0ffa03fc733112e170c3b185890af64434281810b0b8e171403f928b000644a4074929110c7218c46d8f9504e6381246dc26704d23862431cefd1e1e09b46f2481fa4523e923c6c5130a06207a074c733112e170c3b185890af64434281810b0b8e171403f85450a82169438a85130a2e1dfc3b587470e8203a416386990f1a207e25a84228f1b0b1c181881f090204cc0e2878d10c6099c1348e231b86236c714486390c623fc14d891983722b1247fcf1d04da37a2431cdbf04da39623c6d0870f1a3c1472a88db1e01))))) (q (q (q (ReplayFast.packedGroup 6 0x33fc67180a304c2012c586c58903f12c2e051825a9603170457fc04b03f12b9e2ee820e85db1b441764adf8b8208ec565c04503f12ade55b827704e6346a560c7a90fc12afe2c8865c956f338413c8ce489f30afc27c4aaf88ee2702544c54b0a9241ca53dc1b1035e32ba53aca9f0af229c657981c7143129ae3358d2e9337107c047492ba1320e7a48dd22b18a123fe4cd81ec8cc71774109463d8b62198a30bc611049913e62ba854b0a9215dc2bc891b0c7a0b4c16a81090d3634bc66b84f904fe34341bf83650c2e23fa44bc5e3041d18f61ad834d1256225c10b83030c7929562bb857917ce2b241da8bb28c7b15d42bb857905a60b54084863d19b2334c4e8c76d09bd18f613285490a1a143c2bb85110af214f427f8a55054e0a7c1528cf11a6a33fc106921104fa0a0413f806319c61d9465d863d0222274248dc5750aee15e416982d502121a6c68a8d2719a2347c153876d123518f62ba8c9f194e00dc30785b303da1f8c3cf863d087e11142628ca494ab15d452a4a4f863a0df251ec065041924ae16a892b0aea15dc2bc869b147a0b4c0848cd119ae33643a68cd50502333414e8cd2948b293c5f14a3d85a62f5c2ba85770d3615e40848cd7147a19ac5ee4a3d8aea2f22495c575147a3454522892b1a5e0b4c16a8a5592362954533c66b179129562ba8579132e2b1c0708bca949f1e1c5eb492b8aea15dc34d86bf1255291651e8a451a292936307863a948b15d42bb82d50d3634bc14f8cff050224ae4958d2c947b15d42bb8a3d054e0a6c16a869b1a1a09fc27c4a3d8a96152451e837f13ea09fc2ba82d3123629141da8bab01c22632522c5750aee0b5434d82d3123615e45224a3d8aea15dc2bc82d305aa28f447f891b0d3609fc1d78a4595862b1c33584f8947b15d42bb857905a60b5447f891b0d360ebc5618ac70cd6347c1b28d0c925315dc2bc8903159624a45da4a1f88ee419a504c1b91595281e2bb8bdd13f31e145ec49f58a96152486a49d993b233aa4f8c06304212766670874d19c9271e031820c938b177410849ab9356348469387491a3526ae6a2874d0e9634f24d4c7851681268e336866b1615225e1ac88968eaf044402c80788c2f0a7414d8cd68c2b185430b88570ead26863cb892e933748cc05e498f835a02f24c2c05b1239260e2f1821092e715d42bc81290211258614d809d0499257e20f84c692a317442fc492f80ba0a9448e492d8aea15dc34d86a120d624ae3a68d3492530e9c5df4923824e042248ec5d50409246e2ba85770af22b2c5e780e11331240e2bb8579157d23fe2ba857915822edc070898e912f0d6c44b48f98aea15dc31285e30d3d23ce054869c91b717e4466c85f0fd9225e44b889d913a290244fcaad13e6072c4bd489d838e27ca44bc579155922161ad89d890c7178c43d481f806e079227ccd1f198215e40dc811303620b4c4a84339875a0edc55b4337867213e419b477381520ad412f46bd80720f2484980be8d1700c4828468980d20194243467f8c3e0a041cc46558b661824323d0890c7518e630c85e30d7a12048ea4609806e41422c0c07d10721eaa29bc70d0f121dba1ffc6d705f90f96020812525350f8e249849718a90e7633f83f309090e6e3c2909e86eb15ac8c8434f883216fc02383e485ef1cc43b9424b830a070a124c0470b7e10641f141cf8c3e171c142865c835317cc2f88b30803b2bc49348a9c800b0b5415f8696800744a4399910d0efe1c4c38a8003003a00140d487650ec215a42b581cf0d0a163400b859b004a221403f91270d3a0b5406c824a839f443438981a90ec20074002858d0e661d942b4856b0b36000c38a877f2252073c442807f224e005c2cd80250492036496a824b9c4223f2124c2bf05a61a7431c41cf83521ccc34441a9835215a43a081a90ad60074002858d0b36092432e82bf003a00141e0910d0a06144c399877f0e2a093c12481a90ad616342cd865d003e00941e281cf0a2e15140df869905a6041424384c9085200a4894871305024a2c180828b051a084c3ae800306b6064449f881f11da092c78a8f651fba3fa475f8e1f124208041b28311113d092e2f9839c84931ccc35f877e839f06a42b4801d000a00a400b81670eba15ac2cd858d221a1c4c399877f22521d0435f835f0cba0a04145928b06020cc20d4c01d000a005c2cd858d003e000c88687150e661dfc894876303520d3c44286bf0cba0a34166828105160b4c12781cf06060d6c19688ed01160bdc77e8f0f1e223a447758de5052a208c44f41cfa21a1c5400e80050b1a1ccc3b191290b3622141bc801f069e140c1e0800323b20d7c272819112e6092447641a98e6615dc00e8005078a443428485590b1a1dfc32b81a9113a0dd496c41a98cae1ccc00e80050ec6005c2c681a9065607f20d4c6570e66420c2bb801d000a44342848763002e166c01480250b1a1c5428b877f2252073c44283790351092617b88231e1d073e399801d000a44343b1859b0b1a000c38a9129039e221443141cf803a23f4002401d80061ccc0ef81d903ba073c00e824b04920ffa174c5690ad642d2124c0150046035412484630ec900761698265221a1c5416682d514ca00720e7c1cf05a6092e47d82df03ba077c1bc859d03b2009c00a80230b1e000c88687150a12145c399877f0aee) (ReplayFast.packedGroup 6 0x16443034b9fa54607dc2e5875e97333b1c7fc84d9200529d628091429357021c4d58a74970b017c020808e8e53128424989be8e4322f488d836e81071c346bd40818102000404144f18e4213c43944b7b8e1a19ac3ba910f08f52dc625a914a96df1c34398866b23451fd638b871305f9195613b8654893312643fa4b6d8ac248f25b5c19d248d223e0ee888e921b187c48649098e222422453d225190d2296453876b11491b4e2929154899b13343694b3584522cd2127c5d7049d23c62f188f096bb011495d4b5b815248d20f4c1d103d1105e140841688e30adc2384ae1865e2b82271c52709c52d6639c910a96ab1c343b8448b891612241fa928696a71c5438990f121a61dfa5a8c4cf20f52cf62ac80ab22f52c560d185790e7215ac2ac49ab8b2a163430389ab0c052136375884d09b92c3645e8dad1ac12ace5598d6f043a087c77c4ad98782167c2c6852909ca43740b086fe95931a5c2464ac7802e1634561c23503f12af62ab876495770d343814ab39b6a3e2c10c8f428b07160c49e49ab897e26aa1b6c75114d6165416f859b004a0b1c169825f0b3e00a41ad835505fa000c1bc8697120e0db449f8915124e49cc4904a7587820f0c47bc52b0851207640e88f694d7237c0e488ce94ab033c527c1cd119d05be00b802501a2036425e816e940f078443082750f311f3e3e781b493eb1ce43b249238e2e248a4ecc4af02df0f041e2816e93570f041e18981810e14ac212492d878a0f0c8f14929846e2c02491c17f0a312436140865c9207168c29c893e8eb307f416681fa8ea3235c0e388de8a731e244a2878b0006250221dc35b12290db61e283c301ba0394246893481df03bc21d848686d70db429c836a8a5f1d442978758912b149490191548d030064068467b957227ec0e38a528a8f2ae40e389fa8a5b003c00c80d48a2301342e2889489ff1a0433d85a289f3151c29e841f083211a21fecd1304ce349a19cc78915dd0bd617a82c5067234541fe84f90a96152429e84ff0a222c541be835b064234d469887630e9629d2288c33905ea13e416285111a2a32f45b582730c3e338c2e381f900222cf413045119a2a152c2a48cff06fe2c541368cbc89ff0b2416384f90af20d6c69a92110f122e2a1fec2f5058e0ff219cc2f505920b1c2ba854b0a9215e419c89f506fe0ab415583fd09fe2bbc575866b15e21e246a144ff8aea0ed46158c25134a19ac0708cd687fb15dc2bc835b09bd0ce62bb857906720ff41a68c30867315e419c8adb07520d3456a4339875e0ed41a68c1685eb152c2a482f506720dfc1a685770af2240c4948ad90a5a0eac60e433985ea33fc19c84f91a2a334c4918cbd04da06c4529433985ea13e42a585490a1a143c28884ff06720dfc67f8d1504da099c65d8ce304662c5247ccbdd17b21e245eb481f8bba08842e081f9001e084219cc4f905ea15d42bb8cff1a2a0ce4671881f053e0a5c6978cf10bc60884108869f001e2c3240fc5750aee15e45aa8ab316ba03844c082df0d3623e219cc4f9067234b4308809d0aea15dc2bc85b3103e2d545598b5d049a03843fc89810f3e0b7c49688f994d62d6240fc5750aee0a7c14b8d2f19e21a6c16d834d112d0ce65b688f9053e34ba17ac4f9060615244d5867f0c3e2db412e890d04be0d844fa82f30032004401280a3140e0ce46718d1519a634bc65e827311f20a946788215041a161c10b82db0cb6207c3a382f491f32db469785750aee2d545ae84770cd634a43648b58867313e44d58b6d0c3e09742a4890d05e6097c0088025140e028c33f833911f227646638273195527664d58b6d09f2187c12f80a304ba152448682f300220094503833911f2293c15389d8949f33041398ce693b315dc2bc89d90eda28224ecc5770af228240dc89d8940f171c5b8823703f127664d585750af22b0c23b866b158e1b2469b48f996da19fc6688d1f11f227643b68d2693b315dc2bc8a089357152429e8765149e2af44d58cd11a4e276447cc2a70542347c47c8cee93572af452789ab19aa281c15382a11a7623e46794a079a8214f42a4876513b3281c52a49ab957a293c19c853d0a921d9427c827904ea2aec52a89ab0656276255eca4f067213e42ba857901520e6408689230b120d6400781f9156d2aee55d8cc719561e3c0058cc90546335a55dc2a705422aec00588f919652aee673878f19e929562bb857914aa2b245f389f5075e2ef2527c53d0a921d9427c854b1a2a34b469a874d15762dac13a80a319c6293c12d4abb8aea15dc2bc8b5b17322e1455d867101ca34bc6698ab58c4a0e6219cc4f90aee15e419c8ab316ba2d441d789f516a50ce627c85770af22dbc55e8ab513ea0ce25b7c4f90aee0edc1d583b116ee27d45b74b6b997a2dac68a4ad98aee15e4494852d12062b625bac32306f92ad62bb8579157a2acc1d98ab496e3187c0ee850d0a1e1e3c2e385e90b452db62ba85770d7e1a6a5b5c2791a592d9e12d825d00222c3255bcab7197232c413a8cbe96cb07742e3861f111d248e2ba857912450a1e051828696bf2d7c67d826b1a352d7e13382751a1121f60e9887c967b152c2a48a4e966b04b48f44b2b80c6022a593c59104bd2c8e09780d096370774130859b00552c5e00a80d8962b2c54696820919fe099c67180098096002258ac26f04ea)) (q (ReplayFast.packedGroup 6 0xaec41685e302124a5434d8699137616248784c678926319a5bdc49316f51f3e3e7885082830be483f814103293d767ae8c2e9bb71e2c6ed4ac1958207a27b2c78b072a376e3738dda9ec702a41314f5d8f1630aa7acc78b15dd3d560d191951b16145c55a81c49e931e143c58c949ad71474602476b9eaa140c6058b5b06aa05ec0df85510ed615e45f68d6b05260e949408cbf1e923e0a7abc2011f053d560bd90f29ad705ec0df85450302303c48a891314d22e8400180f9181a302c5db922d0e1e2d6c6029065116221946b54f51808a17040fd4bfb84020e947c14b5b86aa2fec5ad8b6105aa302490c878b000630325adcd5b16b61dac90c8bf517da0ea413282c905b632ac9638f491ea92d6e132817b037e155c6ad8bf517da303c3bf8b5b05664a045d092c71e920e947aa4f4997da2e841008b189e874a0458c4cab8152096a5fdc2af1e85036e65580db0bee2fea7a1c06506aa4a041064bb78a52057c5db4cd3833a05dc1d381ba865f0cbc6694f3b80b200bc088807c9e5f169c2e984070d6217e2796c5ab10fa3c5e1e48f1590621f9a789c1a30e7e15dc6974b3d967a4782788c52922713c1e37c91588c4f189c130461b8c3e186c1bf4efd803208423acc0450eb13be601a81b3017930761958c1c9deb0c441858f7106823f72778c62704b93bae09e81649dbb1c3c6e64ed58a2a0712764c17b03853b061d982011efd3afe2de8d090c0d3af601785a7088e3ab620283c88c5318a412f4b85a1a23972080c10107e911ee249847a8a6704945c2452386f214ca1fdc52307f5185630886149d57133c9564ea98e2e47426d8cdeb1b6137266e484689d4f46ac3c04ea38a4e10a273cc4e11cf13a665708cc90ecd3a561e283c108dd3a2626a84d305f90fd621a83f49cf718c43aa4e79a15e11ba5e9c4b517a539de1db839a9ceb18d42244e6f89a2479a6f7c71721d20f642828def21e139ae21a84889cd3195c3b34e5f8dd245826a4c4351a9212326dac72f0c6236d272ec5752265395e1ed84e49ca3117422984849c9f20c44364e49886a12b48df4e3f8aea0e7471bc5a320fa440a71ac435095e478a2ffc5ff084538be25b91e29c431d943b186490e0536a66d48f3b04323e1a1b8c3711179387e1f9851898cf19ac8d48c669c3b488c3014e1b8e6222e2706c5f322a9009e0a684dc802b005401381649c0b415c06c4e01a1ce13ac293909696a72d4c3be4dff87b613aa1b8d11b06e137f62e290b49bf347345504df790561fb245cc70d117137ce02781f480ab14ac0af80549bdf077c0ed834a9bd7077c0ee83789bcb03cc8684ddb9a62226c6d68bb29b9b05dc1d8913c9b9717142e190dc9b93171432d49b5896226d26e3c5910cb537060bb81ba8b3b167432d4dbd872614ba6dac38d0ea921362ae884c9b1b12ec1e784689aff017c0154d7b8a4246da6bcd1b908d135ce22b91ba9adf16b40f64d6b8a3a47e2297c6310a5d355e032810480ab0f5c45d9283252e0152652c55d194935262838558810b0f3c2938893010a10926a3d27514e5351611f860a877313941dc90e69a5b13cc6964cbb8c5e2a6a0bec17d197534be69785589a7b34f49168c0c9a871c648bc43df8b8a0f7a6a0c70f0e4534f6181922d0dd2322269dc6f70de6168a69bc7e90f6134c62f984f09a5f1cfc572837f0c5210f2696c865231d323e80384471c4d304e2c38698977f323c5df8c1291270f0c4494d298b8a16ec2114bdf8f5e1e923cac717012913d627a8794909b053c42647e58ac22f7a3cdc87d00b61f92385c70b0f35348638a877a9a2b12d48384d138862210442a84f518cd30063418c009a1b012c60e4d098b0e470a67fc8b7225533ee2c6859f0dfd323e5df86e9191d33d65b182128e3716342ca8602821716542cf871b021518062c685950c012b262ca83c30b360f1456445978b1e165c3014cf38a3a44d266cc09f19b133c661883b117b9339e11a8c3c99cb49d46134cd980be0412029c0532361335e6bc8a648ddb16243764cd58652334e02781fa999b107c3054cc9809e308a663c09f0209330609f82fe997f0834107806716c532f62928173031932ee1f88b509973162c91c4cb38c3e0982658c3b7076a2eba657d115220932ae35085f301b5329e09f831f05f9329628e9124993f0a049454c518b7a470c30146d58daa1d12627c05f0115310e2c485990df930f62e5828915fd30ee38b878098730a3432f4c378b8617142754c359b76062c7734c338a3a148462e4c29a4ea2ca2612c61f04b9308e2e381fc915312cc1f688a8983b172c0fd4c1b98360ebc1db8bb8983731341d58bdc98331c348b74c07a3da22c2600c4b709110fd61fa848c97e31ccc3b24bef839627325f5c57507da2d425f3c1e31e552f7e3978bde8d0b150c3bf928b0d0a0b540054bdf871a48c25eac635017211225e9c3ed01dd2f3e031808e9793172c37f4bc3891212341f684c895cb15dc39f8ae506fd2efe37286e7180d2ef62c492089777091c1b84bb791760652456c8ad09e111ee337847a976b003c0088104911322243934bb38dce18bc2974bb19fa240941338f48975b3a1473082671cdd2eae5d58fbd1fd60d9c7ff4bab97563ebc1b18f9e97570da41b28fde82170f0c268851881e3042c2fb80f082f314a40ad8178974b12445484ba38b12) (q (ReplayFast.packedGroup 6 0x1b14361846d0a4610ac48089870932354282ec73b02c6439c37d90d317153fde0e181c10a2e155c3be4f61841e28f41068595001e10b2783c43d0eee45bc9328b931712133c2bb915506be4a442948cbf22de42c42ab877f24ca05ec6a7825b247e2b645db80ed05c21b0c291890116e52e56294857902f63b245db810b01f11f2e1d28f608eef1ddc21e915515fa27ec1ad800322b22da43e58d5b059222a65b08b9116e62d5c8bc915705ca080440c880f066d1f2e8ac8ab9039246023bbd15516d210f48aa818906be2e4c57e8175171a23ec47e8b890a4a1c3c2b48b590df2442c5b987610aae1cd4399915917223fdc78387cb028a07340e38989157249245ab888d1022203c3e488bf031a1ddc03b8b8111522de23e5c6f90ad21f2c2758e01239241741984b93972a45548c78b92a2f30ecc1648b56972b45544fd835b16d22e34387917916c12e4e8ac800322d22da45ca9121172546a60e38ab8a34f07244e1517982a645e28c8d2a310121d828aad1552252294c8ac835513f6463e0e6918185be26228bdc1cd131145e62af92a4a2ab0d548b4916f0e2e1df42ab915513f626240e590cd1571455616f8b8a887b45e4940835d06a61d0426785690cf6000c8ac91550af2429c39c81a321ea1d9430d837f0ab20df4057834304be10f40819180a2f345a416d8b8aa2df2e345c88785171d45564fd8b6916e62e440ba9154a2d3473c5c65159971a47745c55155901a294a8a8c5bb0d76196a8a4c29700ba26dc07387bb0fd5255630c8954a113104c84451438262115c06b4451809a114289ec5bf234d3e267c4825093070ac44c148cd8ba62332435c5d10bf221ac856829910f923362fc88cd136d44e635385d508ee03ac33a882b0f7901ee02c80330b62100c794811900f544d629490dc879708741e548db808204b48e040d59c9203521e5c5d3080a00cc2d88f2d10fa18cc46d403d807a0f2a030c061031e022a899c24108323a7a880c22b22010bb609c82ec8fbb027c3ee48218d8e2082561c045158544be02391c8935f110c08f89ae8ddf0cac11992a28dc3166433044cd89b200f409c86d1061e1bba173c70f0dc20b9c266512b8f660302892c2af1aad443e07a824a97ab10c45ea510d901e0cfa881c565072e48c2878c56b0cae27d2874c1a30ab1009e2af80269d4f493c7534d8d8032034a6a4c5690ab10ffe2b58d4887a744bc0da415d86f20dfc0d283fe827b150c3bf408587a615542a284bb194636340ad813d1dd60324042815c87a715542a284bb07a603342344777875a19c43988776a1ab15ac32b91b49493120434d432f8b960cba51cc35b0fe928d65a283ad1651287651d8a49146a0edc1d98a1d1b3e28e2864c789167d427e151876d16253ab62d58eaca127068c39f837e800f17543098299000d104628685010a2a141c911824108221812844c23f0c093bce7d68f71052e3a0a76aced51de608746d44ed583c2087c6d44d21841e225c69047d58ace0f3c2334573a0563ed414c8f7888ff040c3bd85530aae3b5424640ff8faa210c3e9857307d6039407f847ea10f019415a820c99e71ba467940838936020a6e3d099049934b6387836f223e34b440c407b90721eac03d49238aee248a64ec21b03d523fe13b85b311fd32362c38dc6977f2efc64e8c110dd632325d3c369052a0cd45d34b838cda19c45c1507f93ee3bc4962877aa0fb049c0e2507b81ee092a652c6e520ca45a4652506b839a2652831c1c9132940be8178994a0bb004c1804cd78e66335a829c23721fd40ee56281c713fd40be0e48a5ca00f19fc3b04ff98aee1c5c28c854f0ef93fde32491fe8cf319e48df4ff58322010c11e8129189d3fce2d982770c113fc607292789cf715941cb8e7a9fdf010c0b64feb8456271223ec3eb08f9205e1d68bbb102e47ba390c2e50e42360231fc63f0d7e31b2699cd33197e3e0a5ddc72f071a2eea7f4c9bb1fcf155c8664fe580d2084245bc72f116e1d4a67fc72f05ca0e2467f4fdba04e3cac7e8c26b1f693ef68888c6c9f77192c2d1476f8e5a1e1c3b74e1b875a386a42dc3bf10b53ee6864802c986f30dc27590e708c6149c8d349618c222582794c44108060f2278cc60b0b7a0d0c19086d70c06488c29387029e1f1b1c14684630f253b0e132865c9d77118c4864d438d4e11dc252440d8d96103430548918a0a0d1c44849a182fe14ac6a148919122084c033851883d726840f54e9f8032004404743158d8e438a186c3151f720c3418983051d853a460d681af1bcd0c5674883151e520c3c7874315860e0c5478c4e919d223a4c1848e9e861b3ee475d830d1da13ee618b831106163f827cfcaf115e61e1457a4f9d943628643c28a1689bf137c6f1c9cf0f0a273226fc4df0f0a3fda430c0190022022a3ccc8610f3209e41378de29f371a9c5264f97825a3e5602090848843064c21080929f17106c3054ac180662b0403e4f8981d61eec3fb4f878b5a07aa3f6c7ed0ff2001e102800704993e162ab81c4968f1e1c5a3489380be49120adc0870a56159c1e78ca309760154212815b112603248a4420784d6081a7bfc6c70c1520d636888349e3704e40aa4ec59efe3b1475083071e353b1618883051d893dfe7958ed306163f8a7bdcd9d080a403a7b4c025002e0352193c32720a53d9e21c848c905b) (ReplayFast.packedGroup 6 0xf1e2c5916a86af1a4c23f4151888e403a086c293041e1f2a013c151004e2504535810d078e24fc2ca858d06b60d7467d8915135623b43738607126217dc825410d878e05441ab8027036e24fc49a859b0b3e168401285950b1a007c481836d13ee2504490893d06b6479467d8915021a241c3738ff0878f1d44013436d92821e144a241b589ce25020c6c5671cf105461b68027804e249c1e388d711be238c0c681511272053400b802902ce24d42cd8595000625146cf8921039a233c8b98ed7120d063646f83c711ae238c49f89350ade25040da8939029a1b9489188510f3a14941e083c31b3e416c490850502e21c3c89083fb031a17ac8cd8930836b0f1c0da88e2878f238c6ad8357804e249a0dad05b0a0a367c1e0802902a206d41ab83c109d243741dec31f224d0d5e1ab832d09c90d5e5be9126836b0f0400b802902ca33ec27441518ad232020a3d0fd0f05009e013893e80df1cc48c64027940e24d42b7893d11be14e40cd8027036a25043978565071e18044a2843b0cd2199c32c8939099614743728ca520ca051c0a888ab116a22c442a883b109e2194219847509b601bc8b0892080df147449e853911920ef426883c312460d5c29588ed0b0624c4204871f078e01bc3854659928224f42cd858d234646a456c8921126619642a288570c5e42c469583a711c510ee46f81b512820e3c2b2872f004e066c503893d0a7224d42b7843b127246a449984931a2643b221dc8df036a25043978027140e24f429c851d1b4a10ea300c9410a7215bc8cc911d117a24cc6d691a90ea6139e3728938836b009c503893d0a72237c49a83c1000625140da8731231a24e445f852909ce15a443290dd122a1b749318d3112420d5c47641b591be009c503893d0a7224d44a28731231a22f442591450875009e46f859b140e24f429c89350782005c014859511ae149469f81b500061a544a287310e1a19ac8c688bd117e212c30091b102ce24e40a680270dba3b3c1c588fd14aa4352300c8650a4a24f429c85830e4d06d649a8a071a7e235c46f819b127a14e44a0872f071e468449c8567149e25041e083c50b3616340da846708d2033c32d41b58aca24f429c848f097618042c189310da602c4067812f08ba23f473d8631116a36cc3e6818b03691b4e292853907820f14237862b0eaa22d4458883b10ca1024369807712420d4c4764d3f91be066c2cd893d0a72163449984310926158c86789450006250432c838f0c5e34fc42b50cf8ade1cc48674a07940e237c46b81cd05be233a8d8c5270ad20f0400b802909ca46ac86e4a0785be281c012801f02f6070c1648106a19343245a251ab8df2059242bc72f0ade10c442b51a98ace2b628d1c4d1078614a449151a1829a32928c7c36d11c5461e3a888e2940f29ac4714799940e1e627a8c38f16d9320639c8c809cdf14a42724c818af2068c73741618a52058257cc23b1ea115262a785490a3103864e98af901c232028c0c545157945e639c91270ec926f62b490dc8b5f02ec05a89bc87770eec2d78250a2df06e457c5169855e21ea89cc7ef10561fe2875c60f227100063d987bb018200040734f6183e6437a040c123080e020260cd00f088e38c24fec27d158508e611c8c1c93df27f44f78073160d27f6038807513f92e1e3c28c18814f0cac05381f89707062c6ce48ef91de2dde1638b5691df2bf419988ef05263d84100843d1f060e941d990eb16ee45c407b8b8705be2e0c34d8f90a1d749945b948f581ee43ac2aa81c091df0b1c4778afd03b610f48b48bfb11e945a601181df22e6068c906515983b63d828abc1b1035e376229bcded03623c8a23cc0f722e10fae1f584970cd611e429b515582a64552226c559089a461a8aac55f0e1a33ca0fec01103f905860b084e881eb03d4764511d8e5a1c342498431233219ac27a91a2a19f19ac867853690af215c5b650ed91562db2867cb6f09eb13d445e4d418a3a1b946a047978f2e1a2a5cbc04921da059a5c1c473170619bc5cb505d8a061dea803d29715a53c1e71686a51c553ab62a085530ec93aa62b591fc9aa307244c443278dae0c9a65cc17511192e4e39a90cf1971261e0198eac920330ec33e8ea88f9708043e548a980a20f8224cc73903460dfc1be905b22e20d0c803443d887a2bf424c8b8d0be62e2c164843d15fa2e344548ab9093217cc5c582df1312072452948a9887a2bf424c8b8d0be62e2c8c0843d15fa45545b48b57040223ec454800324ca2e3c5b98f6114a60e941c78f6a9153294c21e8afd09322e342f98b8b0e3a45545b48b5717220ecc57e820111f606047b08f81039a2df44fd874306b622a204ad1fb012a155c8d04777a23a0cda37dc20f112e17943c044998932294a291c20f112e1c5463644998eee45a424c82c9171512663bb88fb11fa2e4c5c484cf22de15dc8aa8b6922d210f457e849916ae08048d489fb06b614a465f8ab907622e345c78b6117163df493a86e716e63e0439f85bd16a512663bb88fb11fa2e4c5c4916922de10f48aa81811e0e0d6c4fd8f6106b63fdc932923f0a4643cc0df85030a261c4c2aa855706021dfc24c816321ce1bec5a98b8a893332ac57e80ed0fba313c24c45239ec249947fb8cab247e2bf428285150a2e1df43c085530e760c0482e80ed0fba018424cc2e10d7e)))) (q (q (ReplayFast.packedGroup 6 0xf61218d050aa2142c10d8ced037e4492015c081005604a4665802b021e0c4c132803b048634142d6831703da1f843d98081025a32d404c898e80570c4c132803b048634142d6831703da1f8c42f87e10f661f648568081007a3404023896d019633b410d85d3047a08b446585cf01020c4c13284d109aa017c4d8802b196a025c060422d848634142e9821b045a173e665805d0b6f08141508cfc845b020402382431a0a133c02f808f07f210540ac8d0302421ac465a85111a0d032e040804703b608b4031808f082a340c065811b0b6d032e26884d50102011c0ed80630056025c116831304ca090c68285ad03da1f843d984cf018232d406590b50b0e173a4b6c081008e090c68284cf087e439485a8dfd07f210542c38d071a061ac40ac8ced045a173e04080630426130e1aa808a82b316b410d85d30bf100f618982650076090c68285ad062e07b43f090c30fbe1f0c04084d90ffa00f41fc823d087e133c0ac89c28487090c2618cda82b3024c74f818902b202dc8fa8cb48487173c04084cf069e34042dc803f04860c4c13284d50322010c0b5809306060fe420f81ed1a061f8486183c90882110c683828d1969130e67c85cf0102133c1a78d010b7200fc121831304ca0c440f687df0f86130c681841f012606240d78f1b02b233dc26c8d0f06423362261c48f0626099404084cf069e340401f85b919f20c440f687e30f3e1f8486187b30b9e07842a6853f098625b465a829108d206cc22186c712b60f242518a8e92db153429f8041051a027c23380d28987123c68082650a9a141c29f8ccb090e25b465a828d1a0e119c22083c91f360fe468586c3098525b608a80991df1173e04084cf069e34042dc803f0626099408785cf196a246c66d8cf9062204a409981ed1996340c3f08099088644aa48dc4cf09aa064402181668b9f04b404045b7999626c40908cb48103020411f8ca1006215442a785090b6e0d146768cfd043207943ec90ad15a21df41bf8a35161d16de65083130aa2142c66582d3038a33f408b81b912d50f7e08b81b912d902066508d05010216dc48d83de8b6f34140408ca10062087c0f287e310be16b418985cf1a0616dc68585d10bf21a8c683828d07bd173e0408ca10062087c0f287e310be16b4189811f023232d4665828d1a0e1ac479785f919da173c454c22722d116de6828081194216dc08b8cca8b6f1b146828081021e328410f92610b6e0f7e08e8cb481033284018821f03ca1f8c42f87e10f521ecc2d6831304ca2ecc68183df1a16020403e805900b6332c6768227057502063628ca107f2246c65a8081087e030404c8ccb025647c2040cca1080a340448d83f9099e142c27e88a919b606540c5808087bf328401885ad043e07943f087a90fc6217c5d98d03062607845ea891b07be0a425eac5d10bf21aa46884bb3880e01f402c805b199633b411391690576173c68586ab0bf116de1898265087e115c3a88d0087bf133c1fc84051a0211541ef41e58626099482881e50b6e16b41818d0f19b23412568c29305660abc685898519d9246e2678bd4905b1014416431397661b742a8854f0a9a142429f8cfd0efa0dfc29c8d110ec633e43a5831312362b4460a83af17ed246e26984d5069a0c0467b836312352ece2a8854f1a1e33e45d9832d0642336c67b838119fa06bc1b18a7e9767343c5d985c31903134c2678702976732045d98cf899f73a7c0684cd989a6133c56c4c81887a34424a3c6bf0ac3186434c4081996a15846658cdb035a047404089470256340a5eac3f9080a101c6808d731a050f862a684cf0a7e35e41f049b18082134426a809f1afd130e26189b11a052ece13a82671a0d24c608c893094ab045452a4931888224c233ac5d5125e37dc33a4b7b8b0e162434b4b6f98aa12844d94b239646390481e8445207d26be20189ae96472c8c82284431c992c8e22084471c892b9600d802102090e8634b8b4f07412b662de87029593184c14c8985214a0932535c02f023e01f252ac05d14a91c9e1148726926324c42019091108a350a52ac2a5013243aa527ce2d1e4e09dc8114a0788021d424ecc1a323ad26ae60481e3167d252636292609123145c44848ff806e23fa416c0331e591d5e0ed882c8ea300fc3a84561805e1d5a21dc561087501be3c4806e899b16d426649358e2e41fa498c5b11e51081e2d98206879b16e41e6430f850a4302176c30f05d924b630c91509253049466c4679887219e2210c243084100f62da803c92471e148c149219592009a11cc04504710a3e144892880130a3c0044629815e18a2479c92d004d23264ec80268ee70ad443d85910ee5218e1e08dee90af1e245b7468d8d1a30ea428c5611ce9212629291089077069c57247cd8f122dea3e5c78b17651e7628e8e5e879b00fc1e647558082028c59147518b7221240f4472780c6260a38fd0491e96087c6dc470b809e0ca40fa42bb8576218a369c5b320a119a633392331fe5199e01b8445022a030232cc9cd039a2a7a300c9c9142a073454d447f88fe256a2c1c911129115be2b38e568a7315e42ac850b037d139e0ee8011004a02a421644db83ee07d42c4801104c1132e655825b0342070223fc1cd137111d62d9868a887712545ea443389d215b2204c1cd14810ae615c88f287f72bb457986e515e1) (ReplayFast.packedGroup 6 0x203c76e8f428e5703740728c01180508b62a18557216211f408683110e761ccc395814502a608b41aa884c8e570dbc23e810d06221fb42ab90b115e21cac1aa8ad48e571b9c2ab90b10e5636ac4008815220e0e941648ac48fdb0dbc086831108fa0e3c39587ed16d6072416f89ca8fdb0d541b7810d03920b7c4d247cb915a41921b7c311021a11f43e587ed0a86155c858838f03361cec399873f0e560d5417d8863045a21a43c592b7185a2bc41d381c906de272c40c880f05b22d0419b8201058e2f62434c145071e066c2b28869256e30b457883a703920dbc4e58815115636d41698b8c90d3159437384fd116220144328d3110d236ac56a4869a4ea0d7459048638e022134375815310c61e2c6524863871e4adc7f0485f85a6272a426cc8719ca2bb23f6c55721620d543b347df86aa30aa3ecc1c9133d1f461638ba08f970c44086847d0aae42c41c78355159e30245f683a718161e2c80247c983921f16169899e8f87182c8104767992230ac93a8aee8b9f1e2c35792b71fb906560ca8d748b93433496845b7802245fa27ec78b225911f623e873f09fa311a2d4c1c715b513f6086873f09fa0b7c298c1cd135913f639f8a050e7e155c8588adb05be07244d6447d8e7e2fd4188810d0aca1cfc395839508fa3124373878b0ea622c44328d3109a70d74594447d872a159439f85570e5611f4373878b0ea622c443284d3140a416460b90cd15b5134e39f81c7140911f639f8c48821b1cfc53f8557021a42c423e8a6906222a746a38a2c821b04344f0447d821a0d544f043d9a1963b720a7c3a51fb1043653483110e761cfc0a78a9d14fe1b9c1c4810d1fce0bec539831385ca3f82086c14f0e761ccc39f85571a120c4c1ec90cd148229fc17d8a7305ca04321ecc3d905b62a6a1ecc313029e2a7439f8a7f0622155c395878b07b2433453943d9871214940ba82e50e1e0e948988531223d0c4e0a7818914ba3f9c162835e82e721a43f6414f86221cec399873f153a28b453f817324ea0e24539814f0dfe17242e1831315360d4c52085f30f161b9c51685530a8613c444d8dad1b7a1f2c5298a8d08de033c1a5c1cb12b90c4e39f8a7f033a1e5461d8a5d0d060eac54880e503761f4488d8bbb04170b54529414f829e0c4439f8a7f153a28b493a8a730e2e05cc37388df11ba062439d85770416051466083d915361e544808c3b14ba161c34183ab15220c4c072850506a63a3443d834a87b329fc93a8a7307120f641a98a4087b31e2c3738d311bb6228c54687c921b632f403b8a8684170c4439f8a7f153a49d4539871707121b9c39d87330a860ee427585010a4e2a1c1ec8a9b0f1617c4278889b1b5a1f2c546886320720eac52e820b0d1e17a41a9860a87b3067446f88dd2512240461d8a5d07b2199434183ab151a2a445d2847c829f0c4439f8a7f153a28b493a8a730712149437381890e661cac0b48701152e053c4268ed90f160eac54d879514b90fde0c492d087a7155c2a181bf03021414946431186221ccc54f43118aae0fdc85883f706221ccc39f872b06aa0f4a268c5bf0b7a43721fbc4d107ee1ccc0e38af289a30c441fb87330e7e155c3958c4b192e0e1c0cd84d1249243340df8bdb185e05c41d282e50e1e447a268c7330cb10fde3998a1887a7312c5798c97185e0e1c5b543138b0e153c2a1928d21ba006c09d83d507ed0c463998c0c86172c841728b28832b06547b84243829e2782116c529077108962b2819b07a641920f2c297053e3dd20d9cdc90cbd065610f8eec82d705a48e241558b52185a070c22513e1020621f87fc807b393c2fc402b80563374119802b19ba15442a784d309aa00f418e837f05fd00f60158cdd01020a2c6838cf9051232d401e8ca10a9e1534267853f19ee0384194832b19b6343c3b381b30e9e133468080530f8a047423684bb12c503860158cdd010233e467b80e10a9e15441c0828b1a0e0a2465a854d0a7e42ac680846f088e2fcc1b18cfc81c300ac66e83070612336c1978d0e810300ac66e808118ae00ac1198cdc810300ac66e8d0f010208cc015870b19b902060158cdd0aa2153c2678cdb0466423c68084d9010234145809053196a0c7467c8cf7070206cc2668a7d071a2942040ccdb00563374119908f1a02136401e850b09fa065428384fd007a17ac2148ca11a021014267818b141500f60158cdd008a08d42a8854f099e14fc60e8d0f007a336c0408ac316ba423c2e3831d1a02341c3b38cf919ee0e0426c874f099a31141c58b8e810300ac66e803d19b6011411a8c1d1a1e153c2a684cf0a7e0a241458cb519f2341c3b3874f03662a6426c8d0100a61f1420a846c807b011426784d5065206440b5402b8056336c48d8080805700ac6878081062600f467682bf00c608f426984cf0422271c2c38aba807b00f4665803b0486341410d85d300ba07943ec90ad0b6d032e3b680e0807b02040158d0f0252017c1218d0509a6133c01e80cb042e086c0458ced055e45a44e3858706a21c0a065c081047a00ec0f287df0f8600f4040802b1a1e04a402f808b0312032c4d88cb5035a33e41888a371e360c8467b40cb807607943ef87c303be33dc09c830b02aa06bc67c403d810200ac68781290aa2153c0088041196a06b401e8cf9062208f451b832119fa0e0c67b83631475)) (q (ReplayFast.packedGroup 6 0x321c5098a9703362e241c58d050e1a0dc45e8910f24b12fc66838a970e820d541ad8b3b184e301464385f324c6322c5f88c891a7a1f2a689cc87152e284c0b487011a7a30140a58ed09a23284c6438c271a1f22542f98d0b8e822cea3e3c4a30f8d34265098c8b21ee309a683c2d31a0534165098bf3152d340e4e18a13039a2a5a680c18101f2070a67ec71106e12fc62b5865717e133e63208fba99ef12340134ced8ce2248a064c0c922a533967aa909299bb0a341704cdb816a33660f18de692031cfc0d18579232a24046c5496d810e25b242bc85719b23c8c13c8dec99b309d413b8e2890af391c7a08273203513d6037843109ea215a669c57905fa0be474486db21d1332e6e98ecd04e23ac2660cd9d1e56087c8104cbd9c62409c1388fb4996b03cc21a8c28994b2eec9504ca1899e4a0c7024ad398462b4c3b04c4580120d6490d4c1b8062306a614c00f0032036260dc05b0ba6499a25bc3c5096d30661e183c5090a009a178c2f12189305605182090c4e1d924abc957070e0e14529495792ae2dca600c2c904bd2fde0ee84ff25892fce0e38aec97d3309477887648e6b15a439a86f10ec512de1e184b7004d1a1e2bd87030ec113fe343802709fd2f565e883b719152c5e0118b1696ab2d5460d8ac5075a2bd25e4c553073a45725ddc021002603625d9c2ff14d12e962678d48973b2bb40e38a12973740ec52e44b7896e121a5b5c1cd139d1f3e0a9855f0f9e45125aacc1b15b52d2607c842c968f14a435d4b3d83361c341b84b2d83360dc20e2c25b195602b40e243718e62091c1d6837123dd1aee2b49061200e26f2275c56909d507f612e825b0b1207f20abc6190d76055a592cb25173a0ea45cd4b25875a0ecc5f44155813605547f94b1f8042004c0684b0d80224aca582c04503e92c0e0f18aac96030c1c57e4ac18c0642a45604ad18b82180a560c7150f052afe82e8cbe8343017c0848107034242c44304a9983460dfa547d0c9168129362c990c694771cb45868b54946b0de4925837e93771ce42b58e6891db28ec55648b7809e33042c581fa913f23b45a487891699160e0cd88b686130c245818b0507522c4a184c309075a0e945924309963e0ecc5964307860e160c15f82d3059a2c3c184835f113e2ab41d88b20913f2c3c6ad8a350006065c5a1430986aa227c6cf90cd146a155c4dd430785a60b341838355122d0c1e52681810b060b541668a8f1ab629f417c90051fda2c641848307060a40e476d832f1e6d2a3e2c1872a949b0b345268aac94fb2d048648003168629463c58b3e949b0b341698a3b948207244bd4583859a0b4c1ad8583059a0b4c204c40912f5282e2c3859124f527b672181ad1dbd23b63c28b46832f29044d889ed02f6070c858819f032e15145908b2916822cfc3c588ed06b62c62476c8ed11d615940bd86e7100e33fc59d83a5176e03e458749ed936205ec858819f012a43cc389830106b62ca41c78b2116522c3c185814e93cf0b940a749b1955a1d1c0db8a41168226c40e389e586b627ca4d8cb1916422d0c6148aac931f1cfc5a9496d8a5645da185c30b1631246e12f862904ba069c2ac466984ee19a2480c509167923763518a4c919716c401c83c8915b02a408348a78b5a087c82848638c260a64126484d8b0e2afa3f6c09b043209a4564479b8aee15d434d47678ad611b239ec02f0f351cee09392448e67159c8ba45cf8b8208dc30245c98b8208dc301447d8ad611a21e9c7650ad6034a188c219158106360138699222e1a52086c3d30fda08b423e810d062217240c688630ece00742b28525038e1e2c89b8ad48a3f229c912851f142d06360c685c907a61fb4116810d062211f41a982c70b9d1cae166835e8b93155c866818d058a08b41af43198dce0c621e9c3d3045a155c2e443d3845a043417fc72b159d06361e982d3031a08b493f418d87a60b4c17f818d0fda08b4086831108fa173e300889f242217cc373878b0f95151e6cd8d9d0e92365a1e9c73f0e7a09743f682ff031a08b4086831108fa0e3c2a383d30b9e27a44f689e713ca18c412381e31f5e4a8c77f45cf8e7e1cf412e838f13fe091c1d58fa687a704340e387ed045a0434188847d07a63d6400e43d3959e2bc45778aad0dce17cc3e543b9838e2bba17fc7ed045a0434188847d071e1cec39e87330e7e0b64166825d05fe42bc1dc8353047e0bec5d585cf0c010ee6166873d0e7e0974086831108fa0e3c39d835305f60da217fc18d06a61cfc39e82cd04ba08b4086831108fa0e3c39d82fb044e4a0417f86e700390bfe7f08f7720062e9c7d9418d8aae0634866884c831b1fb4116810d062211f41c7873b0e7a1ccc39f85570aa6150c9038181219a07041e983b905fe0d7c7b18bc909c21bfc0b282cd1b9601240c68bab0f3210f460c8b7e86d340141b48fe28fdb08b439d87330aae150c3f682c91fce481c0df81c10a2e060c3c0868305be041c2db83b925b5228e39d873d21a649ea434d1c1001e4912431c9eb003a49d4501484d845a4b6a400c30d24fd1fb616f822d021a19463bb86508fa7003c8cb4777838e07244a7472b838e28021b4c3691f6919464f581cd12d50dbe1d282010eed033e32880cf08d908b61b782c9045a302c2ab90b1159e0dbc086847d0aa62e841aa8bed0392267c3958cd30fa6) (q (ReplayFast.packedGroup 6 0x15746a0486b843a21aa390c3a90e41199e04c866697ab02748a44b9397261d8250fc29f143d2f4636590888aeb01b476a43ff8aea0ffa5cececb035a38a20bec17d21a12e2623b82a50ce9069e0d384371c6d2db619083788e3315d438c8e1e89ff16342cf84fe8c7f18fc36488f296b70f0c1e28cf6800300043fb45838aca160a067c4bd019d15be0af856e96a70de4926837e8d3f0adc34f4b3b8eda388a576d26314011f963f28c4a952f1b1480c43d787ae13a24f3c799087926d66158bd704022cfa4d8cbc11842080459948afa0c222ba1eac3d509d1263e6268bdd048e2e4249cc1f30cb513fe27f83c523e6009a49bc0bb137124066188b4504022f72461d0111e42086c7b7442f885e1222460c99f134a498c4d648438ad6438240dc51916c63f92406c1a320e51f969318c0c8f9b16fc30244dda42a13723b5c5bb220114ee12f801103f10d5e1ab8181004e2d221abc3570206145c0e144f78bae4a4c854438383460e0a1e9c3d3052113d657e843d198111e67b886af1ee50dbe4d88b42867f03dc4da417584020cfc70640ff8e6215c427a4095952e05d404a8d5b01fe0b7c687414f84023e0207fc175012a356c687809501fe000c0ba8c8b029e309c6428c87058e2f446ad8aed1712242445f880f1dba0b6459d41978c662e3a07fc17501fe31bc1ad8741190a32246438c051eca2cea04acc4102ea11e404a835501fe31bc0018c8b184e0ea43988571033605ec2b1874106b62cec6028387101a0b9488384f706de206c29d8bd1086234fa04ac175032e11e404a876b241e32223b5c175032e11e404a8d2b1915053e1aa8174812b0254858819f06aa05ec879871306023fdc6448c2717a20e3c1ad814f05ca1daa23ccd0f05be065a116c35b0459065e6428c41032e11e43c48c8688f305d46958197918611e40ba835502ea321c1ad819688f311e4644456d801e36320baca971426350c0ba44798f16321a0ddcbc3098905d60dd817517e603fc6378c8524b2000c64581a3249245c46cf847917a2321c06e8c2718f20ecc3e64175942632240ba81bb173a03fc2b68901180a2fc4645417590862f4450987e5184e05d464481bb173a068c07f856d190e07348b881bf1386142c1ac80f7167631e47898c8b111a204c676484383762e7450981a3249249623f2cb9d1b3e06ea3b8c5530aaa0df22ffc54107a3154c3b141bb952e06ec1e88c871912284c6b98789118511ee086906883770f446208c890376321416f8d0283772a5c07f8c6f190e284c23d8c050006322c6848d0524b241ec0dd8c7910862304037447b8006322c1a68d1087a30f4454b8c870f1632146a18a1287a3310454b8c8714261d1c28f80ff18de0f4423d834d184e351c3f288ab21662d4c6c08c8a88f7321c5098d49152d0f461c78a1318de32145b688ab1162210443281cd1386071c57681bb184e383468541bba21e41ec1258bd118f2037423d40ff837617fc54b89371ab62bb40cc8c8712721dc45c483d118f2321462e8c33214e32243c28c8b13ee46546c591e5184e1c243328bd102ee03fc1d891ae926f06ec2ff8a971882066c64389371912000c64587890e62321416a8355087a309c1c5835b180a0b941648bd106de342a49bc5ff03762a5c6208c87071e1e143c58c8b190a0d54613893715da05ec8588ff7012a43cc0cf835b16b62f44389830113cd24de2ff83551a26309a2ffca970376284c6a18c87171232121e8c9371712321485384b919121e146459195131e140c28983d10bfd2e263c587891912230e0018c8a8ee31dc46448003214e322c3c48c848ee31e143c58c8b190a1a0c6c54313895e3aa40f38bc883770c4c62087710376429c1ad8c871ab62bb469e870106aa309c4618d7f17a1230e8f29039076a322a0ddc771152e0c4c6208c8506b630146bc8c870006356c5768b8917aa2f4464581990e1a47dc45f88c310ca1f5c1aa8c2702ee06ec88280dd01ca317483b8c789713000c6458d5b15da0afc5c4839106aa309c1da90049af3321c6bc8bd1062631043b8835b1ab62bb469e870106aa309c6bfc3b1207135e654b831318821dc4643835b180a32241ca8c851ab62bb469e870106aa309c81c83b519161cfc6bc8b8904a641cc3a08379034a2cec17e85f3078e407a6bccdbd116221946988d0a8ee30c4c6208a131af234148538c8924ca322c3968d9f184e1c441648bd107661dc445f880f1972342a6bccc87062631046828c8514262a5c9128d9f184e499464587411676383444c880b197207345e89173138535260b48c050e0234f40a58ee68627352454b8c8b1a560c4a6b9cd431909352654b8313000632241c78c8706b61c0469e902c9a8f0b545c4431394260c4c6428a971a870b7c92c4b5384ca0d840e38aed012a2f4426592371fd2309a451c8a316a5065e6138a97180a498c6458c8906c234f43e585f30e82065a69fcc791a0f040c0e14bf1a30a321a189cbf117122a5c6838c8706aa309c6958c8b06262bb40018c891a2749d46894313990e0d54613838b06c2000c0c0835b180a1c0469e82f9062534ae1aa8c2724c6344e1ad8c049a1f469c5764d079712341c6138d0f1916147c6438a970716000c6448d130e5e39ec45888651c1a0d6459d4d0f9426343c6434d07952e2e241c58d07191644a41a68d129a0f) (ReplayFast.packedGroup 6 0x42c05a88d31402235c2b28c790dce321c45a88b1109e21948a280950ace06041e78a031b3e061450f8a05038603e411283db028a44c428d84e4879f06042b38a010dce234c46b833322be0ecc576851b0a4213c44ff905b22e228342f580f9079e22ec93b4449896210d46f28e5c87ef15e460291c11f090dae6528ee4866f197430e91be82f3066c390416b9e4e38b41348fb080ab05ac50d8c0f1932015404a91451096226c3ce858280ab042c1b583f70392273c13285290ad21aec3e28c770ac602ec64a8c770c66326460782650e560d540438055186205e419b80d90142028c5e98c7f092610c4224883d1016242c51a8c4c866f379c0f183368f8b099429486bb1286303c0ad872b86ba326464a8c650be22d1430581e31e45160e1aa8c3087ef0b7c1fb436b8392273c6078c9919361b9c08582df192a36f445888651a620cde1ae8b4482d7303c57a8a1b1ab605ac04a8355191505ae0858a1b15ea05ec4a2894304ca0d540b58569176e34041aa8c311ab63134172898f17ba0e941b58819101e0cda0b5caf51436356c26e858282bf2b84795410b8216071c085815f172227ec1aa8b690392262416f8b8b06ba2bf40b58b7682bf057c04a810b0e560d5450d8a0122aa285a395c0950e56072442f472ba426157c3e4437b8392272a129c1c9134905f62af8a0082bf042c0af82fb06aa072416988c1139d057e085837b06aa05f40e4825302be15a439c925706ba0b4c4d281b7139226540b588ec84a705f415f81c90f8a07241298c97185a2f644e587111b5e22fc4078dcd05b22d02129ccb118f2134a0afc73904a637ac0af859f16a5057e39c85690a52057a1fbc1c9139d05f60e4817c86f7042c17dc2d30eed05ae388890910263732085c10b02d62b3c6078b6107ee367c5fa9005075a0afc5d0416b82160bec0c4814b06f62ae40b5856915e214943959005057e2d52395caf115ea27d487a86dd12920b8c140837886f7042c17d872b17220dec802917b0932443c3e38b7286f7042c17d872b03120dec39c81a306fa4b6c2b488bc8e571cac6cf82bf200a0b4c5b581cd135a0eb44ca472b83121caa4ddc73903460df445ed05b24e214141a1928c829b06240a640ff892603fa17dc10b05f62d84169927c8f8f0eb45ab46d9875a0ecc60b42fb8216073417d8b8f09a70b4c4e642fb839a0bec8c2885f17190bee5c8817d85a6273a0a6c09502d20534769410b8f8e33b40858ab915ea0d54578870d11c62b3c4708ad524c6157c56d80950e7214a42b4925715de0bec562815f84a6494c83a8a8916a6162c36c86f11376439c4de815f02fa2ac217dcaf10766242445f8865101e05d40fdc35d1559042e1aa810b012a356c17b837b1916484c28e81fb01ea3b2408182d511820d742af8b19180628ec60441fb812a14742af8ba1164a2fb416a8c0918ba0bea085c35502f615a45db85291ab615e448f810b05ee0dec68081fa86f72e445b9819b18810bde64c8c491816498c61641fb85aa356c0fd8c09181e2e845fa8b2517da0bdc45f8865101e05d417dc35d163107ee90982d502f615a45db8d5b05f632bc269873124c630ac60f8baf05ee138c1d688bd117e446c432837b06ba0b8c59081fb21f234c2269cd5b1772305c62383b3121222fc432880f02ea134a657ccf724c630ac5d78caf05ed33de5dc8c17188e32bc48442fb989a30c417282fa866f0cdc1ae890085f71cd417d8fe299db1f1c4f589fb1436285c6768a05057e286c4ff8cf3875a4012676c70d14021f9439c81a306fa15a482d90cd24e214149474a3b8be6020a3e3c7c7172227ec55c8d5b16e6066c1aa8c4089bb2bb48588545033e247c5ca8095191612dc26e8bf517da302c1d486e5147513762b2815309ba30b49318c48991731346078c31100e326248fc925123e250c93189128f8f0afc3e34c878aca35823f2c55f01291f1e3e387e506aa30ce50d8a05143228044ff83ad18f2285a3f2c3551b3e27aa3e3cc870b061f1c6178bed175e305c1d68c7918591f1e2c187e51912302c2b28bf50e222e848f788bd1b5a358436e8b25245a0b4c4cf82d518123d443e38c3317fd32262b2926317720ecc8d988bd1b5a35843738c488b07326c6268c0f18622f7417283a50b061b9c64c4aed9436280c5768a04990f321c6ad8acf15e62bd45628ad50aca0ecc8d988bd1b5a35843738af0990f286c5018a19140227fc38885650766427445e8dad1ac21b9c50b4c798dce28ea0b5c16b012928ee2b28a3a98bb1c348fb91151c1924867d68ffd052a3dc225bc7e5185d03de01380f7096e2482620cb6916c21c845b94c33a1b62fe2613c5f718bd308601192ce926f02d449b4c0581ae159c7554bf38aca44b25e8c72d1cf5287e4ff8b2d1409275e2239026910f058c2b38dfe87d7125c2f883ea89bb147437284dc908333e4233455f8abe054c67943eb8cd61adc443884121660faa4a4c9d723b5029e05381f48e431cc4390448b9832122a46ec5a711b905561358154926300cc4984669813219a2333c2770ccd232e0958948916f1aac50f48918b7e2f42285c50b1121229e10e8f2e89ff0f0c27f43838e7e0e0a191c323116d1bbe01888a68cfb111c465467985161bba2b7c5290add12ce25986788cef19f433b8683004e168a041c78901052fc669a8d328abb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2574250901914fe054c52e83ab24c240ac3368aa11fd20ebe80283a514e50eae52e8a7f1fee33cc550437187c6316424e8c6a863712744dc419d833a1a6c815820b841619b4533420b98fe19bc5ee419d98f6325434d902b0ce22f5a03bc99100ee25c20a9c31b02a628b454e8aa10e1a0b245508a7f033a29741b8820a874f0024660431b82a629fc516831b0f2a40141d58a5c863729cc1d3900485ef28bc51885f1144d09ee5538a630cde2a52125c2691c61065e0a28afc82f31c9c7bc415f94a62a344ae80d7017238c20a9ca2d02a62a8453f83af2009054e0018a2d02a62a7c53f8a9d06aa29cc93a835b14d1054e516814d13c2072c169895c829b197c0859026828708ac7bc413f93be28a40e5895a8217042c649819718e904ee54f8cbb1519042e0a98b8b0c5e2dfa07ac58b0b32196a02ac4e719650056085826500aa062403787471a4e349407a813b028605a42db87d3002a135c2b48915029a43bc024843f01922b4c775813f1e563f8c0a284630816403c3ad803f106a40b20a2c26513ea409c60a8fd0828704ec02a8ed3028604b45c141439da606b4718413b828a03d603780550312042c0a58ed30b6e050c0a6804902ca3bac09d813f24a20b1c83e80f4829b0994718814d19923cac13482c70495053613290270ec209dc0af41438312052c76981690ad216dc13291891c6202d40a18cc91e56078c134817912f5050e13289f50ec21d944d681430c4e0da20a2d27d00a903d602a81890216071c00e8b9b15ea2cf456d40738ee2316a037c06f00aa05340858073181e302c606826505b20b1c16f8b19174230242f9866d0c624084815892d204d01ce0c48265133e02d471880d700e603d46514073933e06245fc80731b3a01048be80d080df01bc08580550312052c76985b7058e09ec0a28189002a03dc076427b84ca01240278e311e5609dc1349027049742ec7da41799f6a0b1485d41538c6218d46384145828a06240e3801d230a2bca0a2c1c715e901be037805481eb16dc8c4406f839a2dac32c9185139501560a28a0106aa042c0a2815317ea066c0378a0100aa2fb467e8ba101ea092c5674153828a28041aa81451402356c567806f049601520a2c15306aa054c0a280550216099417b870d06ba157c0bc809503c614a47958809115e07d20bccb2902f22c820a9c14500de01540858a170e1a0b1c50f414580de0154085814502a60d5402a8a170e1a1f94037810b00aa05140a9873904ca15a413d90611d3213ac1a9880884f701bc0a2810b00aa054c1a98be713e5054e132827b1ab60c6c0f08b47012a054c5d48af1185a0ed4763835d0e150c6e6ad831b012a45541e7431b9ab60c6c1e7c24b15e10c6e29485691ab61ce418d835d049609945568ae903c602ec6708ca11bcd0c6e16f87391ab615a4125856f099e23844718aef02b6112457183eb15d509ee16c835e828b05141aa8a1700aa2864037814518f2367c4f583b7058e27fa0fdc58b0dc1051602a806f028a356c0fd824ba00a0b1c65841fb80de01545798af115aa31e41d982c71589051650b8a19140631e41d983b513fe45cc4f540ff81a2028c050837e80df01bc1aa81450fb2051407f806f00aa042c125826503f6035c71841fb84ca15ac0e489cb03f62692125c265016a24dc4e589a50ad607ee386855f076a025407c835d12f6078c78e414580de0d5408581fb126e099406b80ff00de01540a28acf15e21c342af80950ad203e41ae8b031bcd0516085893704ca035c03780551ab605145f68bf50752388a0a2c05500de356c17b870d021624dc13280d70fca01bc6ad891f05ee03fc02a810b04ca15a407c814524c60d7466c8b2883f701bc1aa806f00aa07ec4b58d5b118107ee037805503f62b3c5f68d5b17ea0ea480241fb8216015403780ff016a15ac13281fb15e22b5438692630abe2b6c04a87390a5203e41ae8aad03c633846028de683f703fc2b5806f00aa042c132817b1ab60bdc48f870d028a498c2af809506ba14a42b780f916520fdc66c41458e1a356c60b819b165a2ebc0c08b950f9e025207fc06f00aa03fc0a2817d839227320a2c1c91396267c1258c7881ff01bc02a80ff03f62bca07fc06f06aa0154396810b01fe24dc037827b00aa042c6ad814509ba05f45f6427b959e2ba431a910311661fec1ae8aad03c609ea0bec71117ea2cb45d040ff80de01540be89cb133e273463c80ff04970ed41aa89a4844b078c18d40ff80de05f44cf80ff139905f6037805502fa07ec0e48af283f7356c1aa84b682fb01bc0e48055021603fc5678c0b1ab61c345fa819b102e2e841aa84dc81ff0d5402a810b028a2bc4386855f01fe02520a2c0551ab60bdc26e8c7919121b645d740ff95e21b9c8af8c870a4222c457188051946051418d81e303f503e62949061200e44d2037c94f039201bc50789eb02fa285c02a870d01f201543868563021615a44dd8aed140a287c0cd824b0206284407f82c9142905f64f5806f141e253c02a810b14321cb488188ab116a42cc41f843b142205f457681851a0e30ca0bec1a31b3e48ec50189ff076646ca037c94f039227ac02a8a170e1a01bc07cc17d012901be4a78a1701f228642b580550e1a042c4dd8aed143e2814125810306a628444f982c9142a01bc335849b0be6451a07cc0550e1a) (ReplayFast.packedGroup 6 0x22421f88dd10f21ecc43b909110ea42b44c3900f02763de443e85858546401209dc089087e08843c7908f1f6a0a24718809b005e0312003d02b011210fc46e88790f6621dc6d3887518a642b479586ef1b3a04ec7da839f1d160b0c71882c11ef2086c00342c3806e4152160c2af0452017c39d8e490a6504ee044843f11ba21dc6d38f2b0dde367443c87b310ea42b409d8f7904363fcc4978e311d1609fc46d413b9e561bbc6ce8089087e08a41548837138e024c71880371ade031404c8e8b06823fd4762409384fe47aa01ad0272056022421f813b051e170411b8e310b0a36740228adf15f227f47da809b05823de443187f70f66031406180350072043c769900f065e0d3c20c85671e22024a160d02b068a17744f885d91d160b0416190191cd61a9c23b8115138116161478e312056022421f802f0d8208dc2e0860f0f1e09f47bc81f921fe423c0e985d5009e403c76983bf0b620cac18e902d074f3f8c0cec7fd0da2161209dd0272056022421f8f2b027636740ce8e31006e0e9c360cfb5013603143d68c53073e185c74583450ae50e9e044902b204e04ec6ce819d1c6209041028f790d823a2c52a83a720311b06120812900be0aac4568e49011e462c1d3c6cb1999081612085dd055227c20cec2411e5616cc307843f1f2e3ed40ce8e8b073e1fe43cf8f9b0c7640643508ccc833b16cc02f8533025e0fe420c9019201e3e6c01f8833079104ee79585b3205600c41028e31033a3de41a2813b1d163ed449580bc833b00c4044843f04321a2c3f087b3033904ee79580310b66022421f834504560aa42ee8e8b15ce026408888ff0276406436583a6840b16cc81580890d823ed41038f790ae6016c10c85d50f2e0812103c0310b6610fc1a2822b1d160e7c3f987f91b4e42443cf81ed1f36081c18190190e8e115c80783cd07921bac1fc8ebf20591b0613f86bb1ef2086411f8afc8d7709fc1a282a91d1640141538a4a8ceb281c807466f925e34dc05f462f91b63a2a306c4190c15176620f80630bba023c25e8604829b107c0a6409183220242118c063046204ba2dbc02f01323cec5ef80be875f3dec4c38e4f075d160e146812d01ad158e098828d01ad034e047805f01a512fe0c9818f00c62d8c1aa8212896b099411981f8829b1b040a643518b5a406474580191a4a349c81584890d5611dc309829f20ce220443f886f21460e7c25a82170436078c04788611ef214ac0c78cf502360d444ce44b58ba219d42fc8f7907f208a474f443988ee19d2072c6cb083e0392097c041025e266a205c4410ea10f8e7958d9d1a4a349c10b8cc104321b2c7bc84c509920d142ee8f8b0a160fb428c8349078e32fc2ec82b11d4d0ebe3518950874f0d0441288c48703026c3088ed30c7600d484a43378b8e0a2c56142d184fa2ad2167cc530702093211dc1212031067608e80c682a7047c22186bc82a310041e4414d8bae08ec8b340b3880202ca09dc0c70f7e3e6a072c133099102ce22185ab0d7902c604d809908163ed2044c089016204b405982dd1482039436383a681cb02c405982d714a602240989019151a054c813863508822a7c80787390eca01340f38569216902ce04480b1026240640968127151a34946938a9b093a124c5438a9116e215042a98555087202cc146882108a2109a059d0270eca04ea044ca8d016638c407284dd204e02c4099812920323a2c04486bf205641c423b8a90811303947188a8d016204cc80c8443201e092481080b3011229040a88a9a81cb02cc0588153029a12fc25a812b1d160b1c5488a5d033a03949328a2c829b38c454680b1203211142219027201e053416b82dd0d8e29048478cc0829b2a347189019088a409c221900f0b8a02cc0588a9b09262a441698955066d02ce7188a8d016202cc0a684450886409c897900e829b04cc80c40b39c6202cc6ce8a87151a02c416e8a41029a406436590211982425c7bd414d888a101c81386c7204102ce6ce8a871c622a34058815306c22a6c24e9019098211cc1678a53029a02cc319902705a219748d6860d2056043c0958e8b00b224347da829f1f110b460f385bb075d0b3e54d8a87059e29042fa87c282bf11dc54940b18162057a069c1131d1502c605882c3151a257452e83e305a2158c71883e500823a2c06980e3014a467c548456389ba409c35f828120560e047da44dd888a111c80c84a1882a403a168c0b1151a25741688a41150e127c80c86cb204217dc54e43e385a229041618a5d09420f8c71844a184fe0a247da8cc10d8640ac1c0c29d200902c654d8a8d12ba057c25090190992137452080b1083e40840a8c5f3153902c65208a8d1536128480c8d9d01620a341458e311e56330408882191d160d147bc40b194822a340a98d251a4e409c09d87390ec246044fa856902a20e040588e3105123c6466040b1a04e02c4223829100a6403a0a8c27d04fe3304718841302a11376166815e896f36747958cc1043216ec8808f78817b026408880bc88771cfc697440b8cfe3a2a1fbc48123790f8e08e8d9c87b7046c4e4415387b60b7c0a943db82be0b540a943cf84322bf21d7cf7b20410eae80789d71c61054e0a98a8d07560b1c54d83af203212742498a8711ea2a421d7c3af033a04ac7fb43af94ba29fc83d83ae8757057c15f8a9b151a)) (q (ReplayFast.packedGroup 6 0x403c7bd86ab0b5600f601e8986828704ec8108007006a0cdc6ce828b011210fc1108009211e38c48078f7b016216ac35e8153021e044480c8e8b0d920abc170413b800e00d42e3828b2056022421f823721fe07e4847804f201e3b4c1df813b1f6a075430981431ef2175433c831d205a3f8c2da819c82870f9c003413b806a001c14585c7046e07e400886c701120c3c659856b0e7219e43b14035800e40ac0448f2b006a050c810813b1ef2075c745867f1f6a09a4718845d08c6054480c900f21861aac200887102b1075e7958143204204ec7bc821b000e40ac044843f125e1f9c3d7883102a238c405880370fe105462d6843f08ba118c80c900f007e054209dd02b028640842e88f2b0b5a00d40038089087e04ec7da82691c6211742319019201e1aac01f8401079220bc861885d10e222dc2fc8e8b0582330209dc143204200d4795813b000e40ac044843f1a4a349c33f841705523a2c1b08287217618a47188019012e02b401b81eb045227c44e385e7066612340f69019022a1aac0598477017e403c3d887b5089e28fc3ff884706ee078c2528fe303ae0fe40488ed283db1b2409982e083d74084044843f1b3a330408885b7080e3dec22a9018828700d4795813b000e40ac044843f0d8e0f9c7bc81431f6a15cc1348e3108ba118c80c900f034e367412081d0834f16e401f821900b6100c78b891c828702240038f2b02760f9c7bc86c7205610fc30f867f21be3a2c02e82a5028638c40588037022602fc3d887ad0fd21edc49780eb043211cc23b8d9d203204cc4af41438112001c33f8e8b2056349422e8453041240647358b1508ee40140dc8a2a826f016408c80ea806b3cac0038089087e04dc81085ad02863ed401a8f790436069c71882c3246618220d3c43f08ba118c33a9018806b001c0b28d9d2056184c09d8089087e069c71880b10069069e22e845305820104096835101a10596044843f0dde1f843d990c30586261c0b241439e5604dc81085ad0276001c81580890cfe3a2c0a18f79043624bc3f387db03d218240b2d00f08c638c20a1cf2b204216b4044843f1a4a349c1548287217638c400c80110042025c01b80c50f62369c8288d6f042e33041818211041a17941a0834710363b140c98164826f3cac09d80072056022421f86c7026e3ed43098143042e069c7bc8573043236740e88e310162371c16141d1825a0b8446d82bc834f001c2dd86c72056022421f834522023a2c1fc839f0fe61fdc84887b3058638c4231900f007e16e41e441439f6a40ac57e8241045636747bc85730fda261471887e708c61f6c0f4900e826f001c795902b011210fc33f8e8b028608147bc805d054a3e5c71880b1006e03143d887ad0f6e00348078455203211dc08a80ea801b42446d381d1077e16e41e6800d03da135c09b814906063fbc76941438112001c795813b0d8e187c86f856b0cfe3a2c0ee85bb2056349c6ce803103d638c405e87b10fd2050c10c84b71ef2392420b82a90bba009c0d390ba82872bf4497814283d7001c33f8e8b00b240ac044845d08c61aec80c900f1ef2046420183108277001c8158089087e099414682811c623ed40588613006b0b0c16787ac800f40ac044843f204e183c0038265006a04ec7da81d504e209ac7188f2b051e339c11a8b5d15864084816908f0b4a17440f5900e82770994813860f087e04ec11a8adf16ba2b0c3c7908f204216942e58f79201e174481681d303d70efc0afc70b063a0e9c769413ba04e3cac13b8f971c6104e602e85b30c1e10fc48e87e70272403c09d84570d4e406209cc8310baa07441df803f079a21640f584d70dc61b3c1818705205900d600382652056409c3078089087e367401a81391f6a07541388e3100960a3c81085a70ba21a8c0af900f1ef60ebc019885b042e30f40fa902d063a1b447f1415f851e40848478457044240647bc840710d504e66ce9027011210fc3c78f79027240842d3821d075e08cc84741398f1e3de402d81d3011210fc14785c1046e43fc71881f9211e00bc027900f08d63b4c1df86cb028a3a2c0888099017e1ec4848800d0ffa04e481683211fc50516155812b05c100d66ce800704ca40ac813860f011210fc79585b304ee38c401a8f790432051481086a3075e04ee22b813b20322e247454145a056175410c9027000e09ac7da82771c6200c42d982650c1e02240af8e8b054a07ac49787e7028a403c22b90190d4e10e20a2c8310606409c13b8e310b660744307843f077e24c41e688592032135c37186cf08b640b40a2870482bf07740448127055632ac1cc862906c216442cc859b027608fc17086cb10821a1450e9004827701343ee4035a04e001c795826b1f6a09dc71885b304ca40ac044843f006a408466086a302763a2c1d78457203239ac366815e875f36741d7900e827738c405182a904be16444544035800e0994813826b1f6a09dc71880a30552097c2c88589205602241a2822b1d1608441fa86030d96406423b8a5b054e4012003d02b204e022421f80352042237443a887718a64244003813b1b3a17647bc86c11f6a0e7c4318e8b013638c414488da8d8308d44fe827d0b961734816900f0ffa1c2c76945d9808a08d46928d270f1e018c7da839f1d1604a48b482af189e023c4e3817f0a562d8a09dc0072056) (ReplayFast.packedGroup 6 0x22421f8c451c6202c4017803b1ef2016c06184552032047c20380bf17be01f2061c089087e001c0168039066e367435f80972042311471880b1201e3dec2d5811d0d79025e2eb85c88073001c01680891e5600e410b80971b3a1c9c7bc821b049e4082059c041025a018204bcf2b0c321afc0368219198212dc7bc85d7068a41dc8e940399e5600b40038089087e00e46ce80c32032025c7da80b31c6200dc13482c30f62369c82881e90b5a403c810824108324362059c7271ef23cac229828d01663a2c06290210ba6054478a89b6818b186435f85bb0bae24b42088003090e1a52059c28d11b5025e01680070112349469382810cfe0ab414390bb017a3a2c71880970ad6117c08a892d201e02cc81040c3805a001c044843f1a4a349c22a845d08b2403c71880bd1f6a09a4161923303d102f630c86bf05020ab4612891b0e721cfc5bd865a80733cac003802d0d7e022421f806d00723de402d80bd2032030c7da80c51c6209a416181650f6240843d385bb0bae156c53540c580b600c421f8463201e16e420183c910721eac091807c818700b400380891a4a349c0ee82810cfe0ab414390bb0c523a2c7188025015a07ac2dd85d706ea24b205ec06d1e5600b4044843f08aa11748078e310b7202f47da8269058648cc34540bd805a022422e8e3108b2001c30c86bf1a4a349c140867f055a42ec612891b1d1602b439c8f6103d500e60368007005a022415885e3128e10d401c8689044e084201cc02d000e178c15889470d7e022422e8639095a38c4745876b03d500b60038089087e409c01690210b4e00d471880c5017a085c0ce8d9d0072406423586b10b9a423c4fe8cd504ca0e047da4039800e06746ce87271ef2031402280bd042e0224813802d204200d4718843f02661b140ac81791d163ed404c829704e2185c3fb87b303da030c01c84a101a5067605e8217018a02240039027005a408401a8e31087e00bc10e8f7905761e3c7458fb5200a09c40f6909912c102f60628089000e409c0169021006a38c42d3843f017a36743938235008a3de42e9819d203211ac35885cd211e27f41328fb50c223ee431d8e8b10ee04a402f886f011e0fe42fc419d8e4e3de411a81330d8a056474581791f6a18441388fb882f309f415682e082b304cc1598481034102f60169021017a3de40448007204e00d4718802f087e05647458099022202fc3d887e910fa057e150900482b3001c0449027005a408401a8e31005e031421f82d11f6a07b43d887e910fa031e14a9004817b02240039027005a408401a8e31005e03142d3843f044200ec15d878f04ca3a2c7da8111017a18442db87b50f3e18ec2f88b40818b00b481080071e560314660821b02f103160448007204e00b481080351c6200dc13b843f1fe61f843d982c3018a031c7da809701320ab434e8e8b0476015e15686c507ee29242ef9194806b169c21f813b1f6a075430880351e56012c1448057042e30f40fa908f205a403c1df81591b3a1c9c7bc85d302bd056610b908f201e261c417870b063a1e847698fe306d20bb202bc0351e560a2409d8fb50c22169c21f80571b3a04b439382351ef2423c2e9900f02b20b8435086c520321004466862e82b30a2411a908f201e339c81687271ef204ec7da829311b63a2c04e89b70fce428c41882510ffa0d841b483231da5015e01a8f2b0512012c21f803b1ef2015c80c88a710da20c41198987029b423c807405782763ed421f8457201e20b414b87dd1d1500ee03682b10bc6088415d8211211e3a2c02b900f1ef6261c01988390f5601f40878119152e0b8201ac13b1f6a184421f826b006a36743938f7904361c9c7bc85d302763ed413586110b4e3ee474582b300be1cec24090190d6218ec43b8da70da600ec7fa8ed2806b169c21f86ef0fc21f8c861879f130e18ec80786b108ae4062016c02d000e175c36185c8805b053410b8089000e00d47bc81431c621b0c813843f1e5609dc10c8d9d02b23ed4148861101360b0c3d68c53005a185c745829302520b820acc0351ef2053479582191b3a022400381431c6200dc8138277042e175c361843f055a42040ac8e8b20ee017404c8605018a16fc3d8819d201d05661569081086a2d3c094805f07ee02a4082923f08d905360448007006a3de40a18e310bae1b0c81381591e56170411b85cf05823ed40eb8d9d029a106423541d7811210fc02d802f03ae1ec40f642c184fa0ab4312853a83db026c13880c483af0fe484887a70cfa29ac8078413203105660448007006a3de40a18e310bae1b0c813843f04ee00dc7f987e10f660b0c06380c51f6a026415690811d161204399901908d6047c1a78d9c8287175c3619027087e0a3c795813b1f6a18441358143042e08646ce812f1d16017404e802d0fe606740ac900e833b00fc006412f825a0104159805f0a6624a4627812f0e76106485884350a8a119a0a1c28f1e5604ec7da826b0285056620c87cc828708fc580413b855a18940494035800e175c36180891a4a349c158822b112e084403386030b122dec34c8717086a1a247c5881a800f022421f902b000e00d419b8d9d027640840a18f79043a054c71880b1005e0564745867f0ae620b44c2900f0fce11543d79019023e02fa0acc02f022219ba0a9c5d11b3a10fc22e84632032))) (q (q (ReplayFast.packedGroup 6 0x5bc2b585530626119c434804d0bf21a24068872110c21b648588355114a282209ec2c905aa04f42b990271f6a3cac1358b56827b0b7c16a80d7059210f409e86cb095e181443481e4827b0b5421e82df05921f1439980d7238221a4026813d20d91f1616a843d0dc60b7c43687c50c6e236c388486d85aa10f460c82df01ae30841649083062621a4399460581ae1a8436684b908ae10e4302804119f50fd626383f5099121ae20f8e9e8f57191c55a87aa90c720bc3c087150b91217e3e488cb0da2370c6fd82a11c4520d641a882e90670ab44178783106629f242dc5e311e2216c108485d8e4e30ec4e3485b803227dc34e47ab8f561a7a42cc12107ed213e3c58af28ab704ec2ad484b98161e2c6064841a4221e2c50c4837906e32643c38c96906f1e243c58c9a905f20bc41b483d9a361a9468f483996be338241bd01b0d4a407241ac783106733343e6455b9b16156a417c6a90d5e408a40dcc3b157d188e3fd86bd08372714573841b00ce0d2440d46218c4603a62f182bb112e084438b80690efa154c31080e883d707ac35e8b3e903316dc0624817825a01045e748099afa35d46c78ba71b111f263e186b30f91188e2eb869b0d2e2dec311914b216d1ffe7588e9304d63b323fec1170e211fee44f8b448f871f0c6c947f793961e2c4e647f397b21e2c5ed47f18f061e542eb8a65058a1a5a3f4c5e1090d1f967b78fab053240523f1c6b3052e3eba3e7c4a316dd1f363e386a50f933c947b982191b2d1f1e7ba8f27043236623cac79520261abc80847958d661ad480d47838f06405435290128f071ab43599022858312841608a4f0f061a7c06982a70d151e0e03288ac8d1317e431786eb04361e5231bc5f902360592316c4350d1110163bd878305920b6c21f86a10d9a12bc22b873b087217e44c38405105e430c42e88790f8e087c7928f270b9a3c7431b862d0fdd1f1e5838b2f01c625d231bcf251dfe184431b47338dc617e40f287328f8b048c0b2472b9afa0a546c7440188021caa2e7cd7d0b9e366201ec77b0c5e10e43c185d3080a00f23e1cf2104323dba3dfcf2704d63ec23dbd00d1eda0a9473f47b58b0e084208acd931a9604546ac43f787ee3dba35ec6bd203a3a0c1538ffc80ef27bc03b894a873f0e7c6cc473b80ca1cea302c77b0c5e1ed430284051b2d1ed61e587058e0a359221cc43920151ebe80d8fad04e238a23d6c40120121cae2038d908ddf1cac37741f1884e0c4462a840103e24042200c401080636520f8c1f1043a3dba05fd08f0e160c7405f47ab85421a2a3d0cb4313522d1223ac4750f2e04543cece83043639623cbcde7043638a23cac11b12f51e0e2d385ad1e491dee304901a8ed718bc2fc8ef30dd60a5c2d68d7d0232101c60d4749a0223c8410f8d928e67046c4ca472b8e56399c14a8e6c8e570a8414d8f528e4306544bd81190e2335946cb870584d635f2377ce7d1ed60a5c7d346eb9dfe3bb414b8e588dc7102c809457f9b2e36642bf8d948dc340747d6829f1d051b667d38f1d04d63ffa369c7a711011b46089811d1ab112962528dfa8d9f38b4703829f1b851b06107820d0b0e003c0fc419d81862c3c0ce89b088e338b46fd82991c0d0c462dc819d06223dca221c4712026110c715463da01638941388fa8833b16e40ce821d2036111c71440c39ea63dcc6fd863d1ed902fe2dc80bf0d82087480d901f1d96030c7ee46c19ee63ddc75280c31ebd1af62e6821f1b3235641538d8e8b9b3c9c72c82a71e390e8e441820d041e095c3c18587074506562e68194899b133410d901d054a3a0a35dcdfb023a35d234fce851b8609dc72c468b9e3a3ffc33ec2771c4519d6106820f00322c9a337c77b0f063bc2323cd8b1de21dfa31dc4b71ee518e661d8a0b042518be1d38f728c133c8c1358fac8b9b173410d821d1ac91816811901b1e4a3ebc6cb8f730b5a21aa2fcce850bb339641358e6c873f35f41cf8d588ba335f46cc829f1ab1173e14c8d748b9b3c8c6ca82191ee116e68048d91043a3db22dac5b90b6a3dd414a8fb08b733e9c80082991ed516de0f6857718761e042818cbe8b6b0a8c14e8f528b573ff47b5821d1b1d1696814844f1eed156e313877e8887110c80544cd9e4e0a9472c44b79bf609dc77644a59c5a0a946e144a18522279a23acdfb022a399a238cc8f088a1104712438198ee0e04639446d824635d222fcf6f1aea0464733444f85460a9473e41e583ca3dd47a9829f1ccd079622781e505323a1a227cfb1054a39b221ccf1f04d63ea2205cfab04d63c821fbd015054a3a021d3ceed04d63d4a1ccc4d901290e063c28c7486a324444a9434f8afa27d2188c4471bf50bb62e090a8859f006412f42c3926a11c2160c6250bc61a7a15ac045165508ee3b0832b215615ac3b087651a1a46720f6c5090a9e1dea0f5ca4517c107a628085030bd2477a01cc0a90071075e9028a9c83ab3ddc7b684d91d4906766a58d97088e36420b2cde3139505462e090b8817f02fc6cd8d5f099a3622069cbdd13f22f6a062cc911e92324a061c749099902fe6cb87491b35025e200840a811316cc3238474807710143a84039856a355a016d13d2015001e003802d0d7e00e419b828b0b8e367404b90210076085c10e81f91ef2003c4c1403b800e00b435f80390516025c81083371b3a) (ReplayFast.packedGroup 6 0xb2416f8b3303e22d740d0835b0dde3fdc165813e870300cc16a8249211e110c235813907010ba60fb81f50b12482a16bc2a30542293c55a869e84930b5421e80330c76128409c82c905be1a2c12486470f561b0c96b92b5161e065401080ad10c21cfc8ca8a3906f909260b280d303ae02d43d082a30f2e1b0c527413985aa0b2401981392106429c0cb8ef1211e128209cc76105aa01dc16a843d05920b7c01984a10c7604e436286cb149e1a2c323876d0546427c52e85af0f2d04e6001803309420b5416b844303ce04e496b92b500220ba44fa41398066110c16a843d05be04e4366897b1482092405a8e270793048c6a542d785aa10f4019863b09420b2416b8ab50d3e1a2c1508bc085af0b5421e80330c760b24527868b05461db45e342bd8a861da20cbc5432339011e2b5926b0aa61d9c2378415008e0fd4047412f816e04bc2218dfb04921e5a0a1ce911d2504e63668443049204be3e19141025e086479284451bcd04be6cb84451a9502ce395821d1241025e5ce821d1a9606b46af407786564642019c077006604ec13f80b3204e3de48158097024e04c41638e8b203218a415284770d4e12245e54097a04e04ec8158f79014609fc84282e101ae422c026804105260aac21f80971e56403c6ce8e8b105a086409c9020816700cc13f813b00ee02cc098812d058e1e0c04985890b222bfc59f8603032902ce019827f0146156c03b80d701661fec07ec56b13ea3052059c033210a0104051827f2116035c2ad813b00ee06543e6860106b615bc06283c70d0d00ce0198127026204b405990271ef23ed474590191b3a0b4c07e8f2b051e423c81085a7043a1ac47bd88cc81fb09ac1e740b3806604b4098812700ee0b1c169843d01660a3c3ca86ef17ad02ce31785f90dc61c440598b3f0fc62c3a059c7c904321bac5eb403380ee00cc7bc8fb501fa0a2415f8f2b200a0a540598b0f0432086c6ce9021034214cc1f281431c9102ce7bc9005052a0afc14483071d1640147958f790432367405981b903862b1207ecfb51ef2409c17080d7052604bc79580fd04d6236c57e82191b3904be21f8f79204e0a3c8479021201e20b401a81d11b3903f67da8f79204e3cac1358afd043640840a182bc812f1d842b58c3d012e065c79540979e563de46938d250432086c6ce9021016615ec2108e1c806701dc01982bf012e010407e82d70a660f944498c4f095a392424187d5012a3fd4097835b0f2a1c046048bbf24aa2a6a16bc0fd00660afc03b86ef027b1fcc5eb40fd812e010401982bf230203f462790b1125103f60199181057e1bbc52e899503820724562409780660afc144807701fa025c1838195027a1f343e4848109ed04f64e48bd70c0216d41ad83551926302464886650bae13dc4da86e7104a11b480b409780ee00cc144809681fb0afc377809714ba0b2c0694097857e0c1c0ca857b215216d441a8bd6806700cc02581f5211605bc03b82e100660a3c02587dd187a1d8415e80c50d2629f40fc858b2116028406b8437004a07d48478b1f1842025c263927701fa0d6c32880be81ff3dcc7b88af71eed031641b80c4812f16e4149843d163e035c3ca8467018a27242a1877d08be03fc2d58717060230ac19a8fdf1b120f2c7ee403380ee10f406b862f1072025c22d8033008203440508e9f10c221ac85884ad083a103c3bd88ed0082086c0e880b319be146422690790bbe1de434a4033887a025c8a1843901ae10fc03b82e1052604f415986d914fa18bc388882d0ef600cc10c87c70f9a3c9477f86130baa1db42d8867311023514848878c827b10f404b91430872035c21f807705c229f42fc82930c5e1c44416877b0066016c10c87fd1e4a3bfc36c85b1013a06e407387b921220f241fc860a812f10f403b86e3012e236c2fc813d0f2a0f6a09ec07705c2025c46d804101a2218406b8437163e44cc23385430ad60af407f90a90b1616f41aa830106b60644186884b1811025e21e86e30e22048c4bd87c9139101de03b80971ef20b7c09d902b204e028c13f80d72116034421f8f2b009a01042d9900f1b3a08641d790210d9640642c281a6812f0b7c03b80a304fe04ec06b908b01a2010404b86cd032a12bc1648b0b10d245c4476409780ee09fc05180d7012e0344020804d001e462409d86cb0592156c04986290b1216442338567012a04f445684b30c0d04f60b280d31886117c2d287b7089e13647674097a106429c3134077812e0a2402587dd00ee3de47da8e8b052e0b7c144908f201e0a3c810902701ae422c21f8035105a1b346ce84b91d3d01de16f80970512012c61e87610fba0b2409e80770d8a079452e82cb9fee418c5624077812e0a2406b908f211610dc233828f00961f7461e876103ea04f4342807702df0d6c43040778592109c18e835b069a1bbc03b8808827b0b2437780d2812f04f436186c502de409c7bc8fb51e56408480c86110ba609ac10d8035012e2bf47dc900f05ae4a74745416f827a1b1436186a102de049c09682cb05ae065427a86e30ed62c3a0b7c13d0d8a1b0c35082c905aa10f43bd86e3007a17e434486d902de3fdc48c416f8d4204f436182d5087a00f436286e302de18da01ec0d7087e236c8e081950e22013401e416f827a1b1416a843d0dc61b0c3bd8c2101ae0b2485391812106)) (q (ReplayFast.packedGroup 6 0x3dcc02980c081ff08cc25b40c184660e9a01ec00d05b204bc006813f007a0b34162843d00a6030441792b50466003407f834f01890306006813f032d014e16680a300a6156c062405780ae0ae204cc09902223cec06083f9087e132201ec00d007a05e202eca5f016a265a01fc2971c0d00f6097800d007e027c84682cd058a21a401e8795090220ba01ec03d087900fe09f812f001a085c0f8901b1f5e3a142e98297136e1f9c41882cd058a035c21f803f046a365c4c3900b22861e548098119132d00fe06b843f163e10f47d7901b0ba63a144db87e710621f6c14b805d013a074c792823b0f2a450c80583bf105a00fc1e68d971f0e1e4426b8041060605240b687fe84773ebc742829717ad07c609f812f001a08cc166843d0ef61abc0cbc35d0c0105e611984a0827f0b6c006413985420a94800411f823e389c0888e80823f047c08c8dc2825f08fc00640ff894209943d580030fe5030e09182d9139102fe09882b3090221a203fc82d201d014e07e80d680670994068400d801a014c019807f018603fc71882d3017e001a07fce31204e001c1838afd211e02d405d897d12ee18c40cb913f12fd030e029800d006638c48138f2b04ee2c0203fc053204e00cc718800d00fe030c795407f84ee0b5457e400d8066014c7188f79204e001c03f80ff0166367409481331d1640640d68ed3001a0b4c385400d888a02647bc805d1e5609dc01b821b0cce40843d8860b001a1064807407f80fe030e061800681ff00cc0298e311ef2001c0598d9d01fe01140d68ed3065206443e9808a81ff00cc0298f791c6202cc6ce9027000e3cac10d9021199a182c0d6901909ba1064769812108d6064423f894c8167001c10c821d01663caa061c2d5017f1c2c02f40b3a042170466a805e80ff3de40038f2b0432086c6ce90210d961b0c80c902b14aa3a2c7fa805f835a3b4a029c13914fa04e4019813f00be0b4c847805302662b7c23584430f2a31c2029c13f00be0b4c847870b087a0b1c0298003027200cc05988630fe60bb403f847905d2025c19580be816704fc02f82d3211e1c2c21e82c700a6000c09c803315362f5c03f864705d20bb4195809701fd01fe31e86ef0b6a04ac176846b03e1017e09f8053000604e401980b300be01fc431879502f205647fb86ef0fe60afc21e8b050f5e0d6c2f9801c80bf014c09c812f008a030c15f8bd70dde16d40ac805f189e0684176808f06b6064c1f690ab0845030e582835b0c0102ce09f8053000604e401980c310c61fdc176817908f208e415980b30fe508e63688dc3022e352a061c13f00a604e4019812f15362724061860106aa26d435d40c385260afc385908f0186180404b835b20a504fe0298003027200cc250813f058e0b4c21e863b0f5604f209fc239006612840298003027208ec41a88330fee098c09f879508f205643cb81131d0a1abc741413f999a182c09f841908d6110c4d8426386aa27dc430869c847700cc2508053027204ba11cc0330942014c09c81950c1608e416382d30c8e18a455a8b7109ed08e609c81950c1600cc2508053000604bc41a88330f921fdc27b87f3095a217a097c60113922a6c1ad81c9021a2bbc3bf926509ce0ab434e407f999a0bb43c14077860e0b82029c13900a60312030ca9b017631c2029c0610476018403b827d057e0b4c3b0812f027200cc02984c9098a0fb41318239062229341768ea300fd0c462da8f07132a297405b8bc50f122f1a131c0610ec2014c03b827d057e172c09c803304720c1c6388bd7062242a42da414598e22a6c05b89c880ef1d8403b8061a30204bc09c80330942051416982bf00c249ac8788737032e098c1d083cf07960c1a1e7c2d3079d0e8620a8e9e80c3051415f82d3006612843b0812f0272132426283db060e0f2c20f841d105e0e845bd8a4d0bbe0f94381856917d622ec03043e58ec20d6c190886122f21a721e5c19507961f321edc14505a604e48c083cf8c02272454d90b1049307245774145806612840ee9181025e04e421e8145156e09242b5876513ea3a542a78553032e2fa495a81e7058e293c1ba868b0eda325441784130bb60b5e24684c6849310f401984a1025e04e40a2869f0c76460412482c70d16070416b89188493051417082ad1d5a06ea097c139025e031209fcf730d663dba097c13900661d8409f82bf049204bc13e83cf00a6110c63882ed0f29014e85586f900a50f3e3c185b517ad04be019813f04920b4c09c8307025e1e543c183cb8af642a2097c9c9153604bc63842bd8f2e37ea124c2bd24d504fe09c8033027e423c235844318e21fc43ca85910b9104fe21e9181027200cc250863b0d160b5c124813f149e1e0c165c76d17c5092634584a1055a0aac52787830d3e07043b6916e833b27245eb87e5024211c209fc6290d362d3c55a87e8827300cc35082df05920b54124908f027e1b14365813918761dfc323810d032e16d452e819d008a0d6c62782ca827304fc36282d5027210f416482df0066059406981d7016a37ec71182a31c590e060b280d303ae02d4238413f85aa092484781d902720b24019846b070215dc47988a30b12172c2e086cd0d0604fc5b382e904be1cfc8ca80ad16ea140c2848433087504fe16a843d0492423c019863d070223cc0ec88a30b821b34341844308d6) (q (ReplayFast.packedGroup 6 0x884561858713e101860298faf2046184c01d882f087a00b400684a10442423c31e901b01c238ac04d829305d61fbc440887f2122428c128836117560c9419190251996020403040e185aa04ba029c0e105a600b4250800d0442014c2f182bb056205540ff8ad1042a08ec3578178847738a47d68e8302221fdc4cb829b1ff908560ff800d005a128411080530bc60aec56887270ec20cbc11c89c912ba1abc5ce41ff85aa03820f8cc1d0ec1055607082d3001a014c393802d094208842f180e105aa2b446ca86af05760552070c00d005a12841108053017f0ac42f18211001e030c44b405380a60b4c006802d0942088405f82c700a7003401684a1044200ec02980e103fe0afc0e9c1d3147a30ec062800d005a12840e987612302088451e8c1d068e06fc5da41d3805a20bc0bcc9c900db01b411c40e180a6003401684a1044207fc0bc8063056a0114047852b057e03844e3885d0b0e179c2f2817f0eb2152406282f503a505e60ff805304ca00ec417800d005a12841108d951a9635f404d81f102f228f461d80c51afa36643a3857f10ea314c30b829d1b1d05e66cc839f0ba21fe44cb8a5f0f3e05e20f8c293055e07c20ffc2d500a505e605b88dc80a700ec417800d005a12841108053025e0b84157815584722722097c02d001a128411082c9017f1b0405f8211001e030e1a681f4817f12842c3834d03ed014e11081db00c601145638ac30b0e16244f880530c720b24062403b801a00ec01684a10bba0b542e4403b805a128400685dd103e0b242e4402d801a02fc7d7803b021e04b409381311b2e3a14809802d025e08ac16e8795018504be0068131025a365c0938e8500b2043c16982b10bc608448098c29087e05e480d8795080e12ac42290910f4e261c805908f1e4a00c410f807c805b016404e901320461e0c14f847701d61ef4423882b0952129c45b83f9080610fc016901a8077003411380bf025e0a247928265001a0b540aa85e30e4e0ac41088d970ada05e421f827d2036115c10f803b2015055605f812f05123c94006815520360c1c15f821f1b2e2cd40b6c355138d055605f90231f5e04bc16a8289001a076c2ee834516b63a1414f82bf138a003c00c81550fe605b20c3c7170a4504be006803d025e061c2f182b1042a0d4c1704187801a089c00681db007a04bc17082af16b618e405f90231ffe1db40c3882f1929061e05f8faf001a04bc17082af1d0a027401e90231ffe1db414986130cc60ccc1dd8341175504be01e800d025e178c15882db042104be05f812f01ae10f400682db0592098c16d86cd0972205c2028d96825f015c00640bf801a04bc11d80bf0bc60ac40c382d902620b4c108827d1851061e00680bf0562061c110828904c5061e00680bf0562178c097823b03fe061c166889704220a843578f2306aa0d343e9927f1dea3b2a150c00d05620b3444b83550c0109f62f1821101d218b434d4187801a02fc158812f047609f205fc00d025e08ec41780bf05b204b40938131058e0b4c21e8187187a1b043b08283987603120c3c5d90c121efc382840b080e11dc63d8d1518bd02fe006812f0476076c05f8221187a42343b08019004a18e406240bf801a04bc11d80bf059a0afc1418b35102e21744f889c70a5605fc2f385e50a9203143b2853d030d0a0e006812f047620bc05f8307057e0b340658065147a331c1a390bf037e2af440c40cb8d7a2f5a05fc82f0476076c21e80d70f7e02fc3888b3500c608a440b88db1c922d6c2ec8ec90c72032a05fc43d0c1220bc05f827d844e0b8205fc43d0f7e183c06b843f05260abc36c80bf0fde450c44084392122261a11dc2db05be0b5416480d704c608ec2f1803d0421098e8468aff00321ed211dc2db0d9a12e440b82d5087a0b7c202870483e335f46ca839f1b32363c308913883a71d940c3c53f16c504be00681db0bba0d14115828f02f22d6c0978b35025a018c40b89f104623b2431c907105920afc3c1843d0bb21efc065c0cb0db105e611583450d860ac444b89c5030e01a431081310ada05e47c58ff882f32dec34d9077216d04be147800d04560d142ee81db16b604bc21e82d505a60afc4e28ae7001e006461d8155018905b6006822b103105562bd915d07a504be147800d04560d1413285d90e221efc3528057025e04c4163840b138a11dc65a8c7a825f099402b828f0f7e1a9441c83450bb208ac2ee86d90a16070c1ef40bf8f7e17642058e6b02322aba02bc22b05be0b244e2803d801e1a02006c03d1ef2409c006821705b60b3416282d9025e408405f8fb5027e38c40b686a30d6240ac80c80571d1605e40aa41978ad627d20bcc217013208f46ce416d842e0b3416282d9027e38c416d816d1e5608d40bc82d120562e2c2c2805c82f338c46ce8e8b0222057c4cb416d84ee2e2a09fc5a70016035c842902b087e013402083ae817f3de42e982cd042e04fc35186b12056406405f815584663caa0a4c03501ad02fe308826b1f7202fc745413f8b4e0b6416682db042e2e2c13582711e5638c411a804b027e47044668e8a817f02fc71880c702a904fe6ce8f7b080e450c80c40999fe61f843d487b304ee00c43348099203103fe2b489f48183028c141908a80a71d8469d8ad2807b003401e8f73059a10f407f800d059a10f416c82db007a) (ReplayFast.packedGroup 6 0x24400040c3825a04cc0b5881d0d5a2f5a048c5bb21c623e42c88cd70cb50226044805701220af42da80c300061e043bf85170aae06fc086835b0c024844420878b0cb1030e47c82bf087a020405a80b795362a843c48a9c8123015c00085bb0b2e1c6c04884fb0189024604480570002335c05b8ccd012223e43f2819d01021ab40908e2c8123015c000808919ae02dc66682bf087a05ac048881c816f16d447c87c71efe0afc21e87931c920204061835b019602dc5508cdb181d032e54d89ab016a379a061c0810c02026c05bc7890cd631f204dca1b039a2a82048c6ad139232540908b3a8113000402b828d0112024204cc45d0ac502460e8819481130a343c98f7f21c63c3c22e83ef03a2019a040d25b1395019e3e187c7084a1ab4295860080af000402b86c70d920b2416a82df032a230c2da8905132a048415e80d30082306445187810c96140c289852d1a52023a02bc2df0c9a1b1c36482c9032a230c2da89950242160c15e40538c9e035a023c2bd02422572016c79d1ccd00362dd841101ca107c22582d6800b3dd480e821b1e4d000600680010f1e00b47958001001a0aa400280470bc60b3416d82c3169d011e016800d0456408410b80010552409c815860f0d46019c16682d9010100160068001055200140068001055200b47959027000e40ac307804700a6015c81086a301122c445a586711672024471882770caa2bf405b82d312f90246154827f027e1dcc31481310911022616a82df15fa020609f806880af003400082a9005a409c1a282051d16367402b90b90b12011404982d3013238c202bc2d500ae2bf4034c2771c61014e0068001055200b46938d25000e014c6608063097e27c44e38b350bce17941a3834d1c6206b4769809116a205a2029c5dd068a2714573850b06820d341aa81c305fe1f4c7624035838e039a000c00100a61a840168fb5204e003411080692056178c15882bb02a2225c1089021001e007c01a8b01001a076c2f98355085a0072034c2210d421a8c0a89020800300b479580530d42409c0068001042e08ac11490211b3a1a8c358902b20320b3416c81491c62026474584810ead00060168fb5204e3cac1358b0100a61a840168d271a4a0034000902b0bc61c9c15882bb0a163304070820e800300b47da90271e5609ac029800d0d461a9c0349021203238c42ee83451122026c8028e8b201e06e4089829d12c2111c0004069805a3ed48138f2b04d6014c00686a30d4e408480c823102620f8c1038d9c80a70034029822300a600b48138fb50c220034795826b00cf085c0038229059a0b6416d8d9d1316022421f90d680a7014c0168fb5204e003403380690bc61c9c15882bb0422083c6ce8e8b001e030c16982891c6204444cb829b200900d613282711c6200d46144069801a00b48138fb500a6019c8158069204e3ed40338d2704ca09c4718804b15fe1f740fa85871d160c7428581c3200a0da41bc81b915b9019e30882c905aa0b7c847881f0102098c80790211b3a38c475e85b104e2111c85e4053805a3ed48138f2b04d6349c692800d00a640ac2f1872705620aec108820f00ce032c06c8cc101c30d24206862081b300b47da90271e5609ac029902b001a1c9c59f80cb8d860b5427a4053805a409c135805300d3401414e8b8b057e2f5a029c2c905aa401414e8b56808f011c6c58c3b1105011e15b885a8077018c0b6916c8073047c08a402d805a089c006402d801a00b4154803b019600ec006802d0f1e011c154902300720b4c3b9843d0cea01147428935217220bc03480d8807300ec0238d191a360034016878f05520b8413f80391c5617741a28205138a2b9c7428d971876038408886030f0626542bd862307e900162f1885b0c4a00140294047801a00b4154803b008e032e2f1806190b62d3a023c03b00c203f41698039801a00b415480470072421a023c82f001a00b4154830704fe1e3c07f8c3b019605540628047028905567168dc3017e388a07fc82f001a00b43c782a91106271c10683a303d6006c3b08b7d22f103f603082d3001a00b415489c5068a00ec07086a5107a1e0c68e841b07e90386006802d05521774532881880c300ec006802d0f1e0aa43b9843d0cea30ec030882f00d21a7c52780d98d1602fe15382ca80d320bc006802d055219d461d82e110e61dcc3c780a301b204b407e81ea80c30aa402290b880770b5401d4039807221ec2c88d9f1ec500ee006802d0552014c16f803a80a7178c77e9192808b161c2c482cf042100ee006802d055219d449a862910e610f43b9878f210a00ec029821100d20112029c00d005a00ec21e878f055221cc84287730cea24d431485e7008b1234160403b855219d43b091810076084400c825b04be03fc8a78bbc807746043b085870b22164c43380ff229e1c0a016c06105a6014c006803b0e4e365c0168e2b0942088415d8e8502220ac40708faf008a1fdc4cb829b1ffd0116006802d0942088401d82b10bc6084400781f0807701841698053001a00b42508faf01c2018401d8e2b0136406c1329023017e01146cb822103a504be1418a3c808b346468d8221138e27c4169804500c60ad44d0808e817f184c149824d22723ffa030c00d005a128411080bf087a00b4029803b01c23ebc811882f00c22f5c14e82ea8103))))) (q (q (q (ReplayFast.packedGroup 6 0x271c1a68066823f1b0407fc34d232103a60c38c6c81cf000435f80050002015c05fc5e30c320ac434b8897128e0b4c89480e90962197a030c5e3056e018202bc227000900b60738d4a800b001402b802c80e701cc09083c8812f16044c3408d852e20b2023c125112500fe62f8c71092231ea016c001000a00b404b80ff007e04ec1468c3908c60b84496845d027a08f4490808d084e1ad42008c5e807f03fc04b802d000a000401f82e105020a2c53e824f027a022415e80bf032900fe07f8097005a011c00080050c320b3421e865f0cb6161c2e38947086a04f4044803f036604562b38740807f15dc2408459007e02f495a85092329025e01680470002001430c82d905a6025c08a80ff0cbe24b432d8587128e10d408f81b3025a065453e411f85a6000407f865f000a00b430c865b0b0e251c21a892d022a011c04b82d90a8629f43be81950a2604a4243411585a600b400080050c3203fc32f865b0962304a07fc003008d025e16986190b8e000c32d402d808e000400280030d261a3c07f82c5058e0acc15f892d012e29f4044802d0236230a04bc0470006000415f865f000a24b415982c7058a1a4c34780ff08ba29f404b808881ff18640ec85c7031900fe07f803e822746b427184c880e7389c08e8d9280cf48646054047800a01cc02382c500020314166843d02ae1a6c47c82d90102186434b85e1109a019c524867f06ba248404686b50c0102367b78fab052a3fea033c4350ad641dc243845d011a0b143cd803f016a0b64166823901fe02f496b92b5199e345c0338d5b01be0bda07fc6eb04d2044c736403f9bf632dc6e180bd007d039e6be82691ac901ce023800500022a3c062824f0c3201cc16982c70d361a5c1f9884d096210d4243890f0252210c847819480e72a3c127808100e60a34140828b057e065415e88f9017f1bbc0ac8121118501ce17082b300e6023404bc02d02260af2039c009005a046c04c88c280af1afc000404780021afc002c0050002015c30f81dd050219fc5ad804700e6171c6c5826104ba0b1416482c70efe29f40ca822d10c101ce33f8b5b03ba13ea023c5bb0d8e3ef486f400d8c3e025c612400580e6015c000867f008e003416c82c716ca2a3c47c8005099a3dc47338f6b0d5202fa039c047018a01cc02380810002015c622867f011b0cdc11c40738002015c1408073058a309439c90bb015a187c049843d0cfe011c04088f9094a02d405c808d07fe2a6c0738f7502723a1a073c66d04f5023602b80010cfe0a04023800d01b231c407083f680e7015c000867f0502011c0068073087a020453e8005057a02d454d81130d523a0a039c057008e003453e8f950329011e02382330002015c02382850b8e187c164853a80cf0064046404785be0b6c02b80010cfe1b24023864d001a187c3d081650592230c0498474808f0b6c0008057008e0a0433f86c9001a1e8416f8195118603f423a8164808f0004006805705b619fc364864f087a187c16f82c90126019c46182bd126e011a033c97b161e2164252400d80ae000400682850b76187c363823720a607e4847804f151e223c069400d81ce019c00085bb00ae187c12082811042196c2b58f97001a0b1c09986290c1a11a2006c05700020a040738067048219fc30f8821001a3e5c2dd865b0c16106427c809108fa153478c807281fb028c88c40978e72246a033c0e7018a00042dd80570c3e0774140867f10422d6c2b5806701fa112c04b82d9058a23e45f490bb0e7202b41ff84c70bfa38dc6778d1f054a334204bc0fd0c1612ec04b40fd807204d4040406781ce031400080570502187c410856b04120a1c22e846321ea0b1416388250c162a3c2ed806681cf1b1c00040918ad60f4423e40898fee272202bc00100ae171c0ec808905be02440958c19058e13ec2da88f881cb497c50b40918002015c04482df066e0a2c2e381d916b6079416c82c70012423c09e809111f231b40f48513040610a409a86451ece1302044c0570466022400080570516171c0ec81f9211e4a8c00b804f14fa13ec069c0c50102000419b867906b613ac04a8b990c02026c3c4876d142e01c46cc409784720202044c2db0002015c3648c190b8e076427d800100ae022414582c9087a0e0402b80010112034c14585c703f2013c007801105924a8c36481d91832041c5e4910b012a0cdc363908f0cf216d40ea8b0f012e2972069c00100ae0224364833703ca00e4164899481130b6c004405780ae0b6407280d30112000c2da813c8113015c06980e501120b3421e816b059a10f447c847101ce1aa433689cf023a173c1208f7105323eb2073c8f908e2272405a8a9a8113015c06980e50002039c04c88f9059a1f94044808081cf034c07281e511f10396162805681c31ad4356901c81b306ec06c85410aa61b7a06cc65d0c3a06ea06acc2120be035a069c2db00ad022609188db0b9d015e02b808905be0b1c169843d161e0794093812b02d620743568b3e8113015c0448a7c81973c8c71482691f59030e78e8fa704d2388a044c05700021b2416482d5087a0224061881d161e11c4090897a81870b541648041018607942998893013e0352044c05700021b2404480c385922c3a044c7e50b9e048c4bd405780ae022416382d3087a16d4061819501120b4c02b82c70b6a) (ReplayFast.packedGroup 6 0x268a02dc2bf05a625c202bc3e7000100e6029802d03b6001400086190bc60ac40308039017e1a6410888971f6a0b84802801f05160a6c34689710b763302029c2270059013e08c8111203202647184035800a367474580590002015c21f8455201e3dec04b402d800a36740008f79005a0b2416f86bf0d920b6c363902b2032408410e80351d1619fc7da857300b601cc7184035854a04644b8402d800a3de46ce8001005a013c810821d00a640ac01a8e8b0cfe3ed42b9805b1c62049c146806c80b708740028007000202c43f68ac91e56099405d908f00fd00d610e805b000a24bc01a87eb20321ea408c84070061014e0028d9d043a016c003800100a619fc1598fb500ba4064203830702462bf41708031024e1e94718883104d202ec4c3814d1e5501761598005000204ac24088cb05c2131c21f845504ca0a2c1fc900f0ea23caa029c0051b3a08742e9805b00023a2c02990190232101c01887a3215a21f44db82931f6a0a1c140813505c1014e0028001013238c4058815f000a3674088821d00b6000443e873d0fd60fe47bd87bb08aa03ac23984c0809f00b40028d9d1ef2001c00085bb00ba19fc7da8053205615cc0329019009e01ce0028001024e002414687dd01ae3cac026843f034e403a032c005000219fc7da85bb000e0264027ce310fda3cac14581f9009e017a02ec0010b7600b40028f791b3a3a2c02e902b00ca406403982191e56438c145828f0cf2164441090df211e0242039c47702320a9402d8005000226143f587a90f7600c40758403013a02c48078fb51d7638c2032c0050002026471880b3006b00140008007013238c4017811101620a9402d89850fd61ea43dd803500f10176000802d049d00c6002800114d601f4718803100123caa029c24f000100b60028f791b3a001c0008217005a19fc16282d9059a3ed411f902100a640ac2b980731c6202c456480b500ba0194355901880e70014000806d82a6035a032c0051b3a001c000873d01763dec22a899280a700146ce802d047e4084000867f1f6a0b3416c82c5042e3de4032901900a6031c21f840700b60014000887d105a1fac80787a908c629ac7184065949212040018c8d128d00b60028f791b3a3a2c16282d9005a406408c815f1329014e00290191b3a00044aa80d70b8a38c48078427135d00b616682d9000a3a2c7bc8d9d000208fc810805320560a94016805781b2197a029c0051b3a3de411f90211d16349c692800100a610fc22c8455017a403c0468fb480a70b3416c865f02261d02016c43f08aa01fa002c00500a608a401682af13e2179c4e380010e4e04a402b86c900ca0684036839c80af0014016805302520abc11489f10bce271c393805700ca0684242806d8aaa4332032c2af02124494055848480af0014016805302520abc114885d018a0004170865700ca271c02b89f10bca179c2c9858712e61314264841d16a2152438c853f15761d8a02bc18502fe2ed40454053805a000400282af00ca014c02b82df0d7e1b2416d82d522d228f42c385910bce19843838109020e06146a7405780a6001401682af00ae0aec097405381a600b4000867f000a076c03682df0d7e1b2416a863f0c9a10f4029816b018601cc3b689ce80db034c01680010cfe0014157834500ae0aec8b48a3d01d2161c2c985e5151e0d541a68341068e0384170806d051a195c03984c509922fac381816910010386093812b05a61d2421e80e1192a05ac3b680c281a70014016800100c7088414592a3055e00ee1a686c0807318643e0402d807200140168229138e000419b811f00c6039c42e80c505aa034c11489c70e4e00ec0a2411f800a00e401680e7000208a43938337138e03a408f864d0c9e035c0928145887a05ac1aa83470186070c4e8411f800a00e4114802d0e4e03a403189c5138e000407382e1051a0a0432b8a8f11f21b3c3708355068e070c0a285f32421034e43984c2807300b407380050002047c02b80d307ce16dc3d08165018a1b240a48009007105263a4812302363562069c057023e00b407380010d7e034c044411f81ce00040a4864d0c9e035c0008149000a1b24073802d02a2193c35f86c7007225ec4ca811f0d79054616d8149805a039c002800100ae01b4069ccdd047101b604091290a4500b60a880e705920afc162802d01a6001440b8b350a560004036846308ba108c283850d097d01b61aa806c81a7001415881db058a2d6c01680630c72000419b82bf087a0b2415481510196030c0b586a90eda3252016c2c5057e0b2400282b102a20004016865f01a60024231845d084e052453e40d3805a0b240738239011100b616282c9000a0ac40a88001005a002453e80d308c61174213814881a7054400082c5005a002407382c914fa0afc00282b101b201b43a4835501c21802036c84d0a5a084a016c003057e10f416282c9000a0ac4154815101ce000401685c7254607e4847804f01a629f2016c02d0196030c0b586a90eda01b44e9415180021b1c0a88001104e00120a8c22f000905263a480e10f5a317a09fc3b91535049620b867521761ce41a080ad06f9039e16f80e700ae00140008125027307b42bb82d3058e30ec40d80e9041e150c2ab8587127104960738057000a000416982c7087a0f9c0628a8f11f2047c2e686bd03c6)) (q (ReplayFast.packedGroup 6 0x37e454e4163800601720acc179075a295a075c3a9240213cc5c340d982f2295c1d68a7880bb00e416a82bf02da0174002814906b6017c1c7816280bb05b406c835b069a017402f80eb071e060a02ec2170002271c964916500b903ae4d689952532269206cc21702920564000900508f64a444e380d91fc63de495b8335136a17cc60b80eb17d905b654d8a5d12ba085c54e81390be6061c1ad834d13c205b453980711b4640cc100842117e1061e09c8a9d153e29a40b586e7204231448164183839a28120bfc74d1b6d05e60bc83a507662a120bcca590752298a0b8ca9f15361e1c550416d94e629741d28a7e82d72a7c53f838914d1058e623878b1891057e5508a9f14e6297403989e082b304ac0a4c14918960e1c6064149872a0e3c5fa40d998962f6c1d28c2e80f30f1c56c403985a600e439c8079069a0b5417890f102b22df437b8379121a45e203cc0791b3e052203cc2bf00721ce40ac815d050245e436b8db10072056439c815d050245e45be82cd15ca0564878830705aa1ce4001876522f215042b4928b029e1b5c193827f0e062dec5e180d90256039c0aa807881b32a740a280d882b343d464f876080f326fc4ca89cf00f226920aac1c9025d053e107820d0b26006c17e40b397de2bca03bc3b1029d01be4c683b712d1017e32c8a1880730afc0378d9f00be01bc6ad803914320734269403980ee017c0378d5b00720b3405982d505a6031418392c900e60172059cd5b142e280c4f989ff076602cc1cd407780de00e46ad82d300ed017e15f806f00720b3452e8d5b13c22a8454f8a4103ae01cc02f41538cb2278a0a6c70d109101be15f806e8257001400a407399720ecc40991b280df01bc169813e80df00e4166835b06aa01cc03782d5018901be037815500de0b4c0e4812a80e729040398a9c827b0e54037406d80da2a72095c99f072a2732039ca2d14ba2a7c09e8aa1101e22fc73b4039a32a145c82d82bf007201cc166803913ee1cfc6908a9d192e05340958c0a829b2d045788c2d02a62f6201cd265057e00e20a4c355027d00e61698039026f0d6c09f403985a60b3447682cd00720b4c16a8136827b29cc5168edd14b904de4fb873f232a1c4c5a982571a421c0404a851d1a7a04f40a6813702920724044414d9f26412c2f989b4827b4654384873f0efe19944fb8d210bd62b042df824f0e4a2264450880b111604f47c99041209e26d435b848f0882024c23589b0827b3d740a48edd027904fe09f814c81a7227455640399bd61cfc16680391ab62764849880d04aa367c1af82f306420c7c169905b22e2051c282818309d2034c456403993ee00e20aacacf072a2bca09fc7770696278208fc13f142900e615f82d50e7e0b34690811f06b614a401c815514fa04dc7ae8149027a1dfc8ca83b104021c543898f7d16a607242f985f7210202244b68c5e82ab0b3408f852900721cfc690835b02aa05645128acd18562b5c55483950be640820acc2cd05a623b457785f3158a08047c6415582aa0b4c1298a7280730f1c01c8ac1194e449c26841558e7e0b3469082d302aa23b20abca9b039227220aad02f02a70ec47ab415187b2383208fc2d5023e04dc17d8149909e2bba08fc2d3059a0d7c08f82bf029205363288a2c8293488430083070be640cc1d88b9a823f047c305414595421e2454d4139953a04de54f878b153503665508a7314ba036454d412f95e20ce457a412b872a001206dc0db163a30442fa8bfc824b0e5c29740398c162b042c38038823f149c1ac8ac10b0e13441de80399582209401c411986b6259a088c1110009044e26a844882230e4421e410984ca035a075c6e70f9503a62ab8545173d039e0d781b11bbd03861c8800481b30ecc42940d3878242841ee91ca818f151487d40bf84020ecc7c140bd87160012059c8bf101e416c0b8888c816300141cb843c80af3d5402b40ab85be2a3a045c08b210500d613f8034807f0dc401f409d821e1f3a04dc78717a1025e3c483ea807b32d401e4091855e1cea046c5a109fd022e464831280ff0b1c300407d8766317203cc6711d8101de04d89ce80e70d6c00e406d86f62bc2032ca7304a62b52031c53114090186230845080bf367c539405da0d627fa02dc5f311290166603906480af4b140e285170cdd014e36e86e5110e0252027c163008b149c1eb403b892610c442840398a4e0f5201ac0a30ab500be387855e805b4b14323400783022d22000c0051b3a0004016800705be1afc36482db0d8e0b5481590192042101c01a8afd005e19fc0318fb51e5609a40368e30805f40ac745811908ee00ba01ac0050002001c36382d505b60b240168cc100764a8a017c975227625e2003c02d000a349c692800100a600c47da8007068a0abc0318f2b198201dc09382d31c6209a457e4007800a36740008e8b009e001474580011a4a349c016805300623ed404e8d9d007200bc815829f000e406423b81370f7a20ac45b88272041001e0298005000e000404c8e31006a330414592a30652017a01ac057005900c630f828105520114486865b0ad60032017c0051b3a00b40298e8b007240ac02b902100b20a7c0179019080e22dc3698030805f014c02d8afd000a36740168e8b007240ac02b9021000e000404c8e31005e00d405d82c702722c4c5888b090962) (q (ReplayFast.packedGroup 6 0x7c01c8017004a03dc06880f8804f023401491a9004d00a601c802f003e166c2c6866111ce250446f89330c6a02ec72640278072009c00b83c3004a00a4068833f230d00a6046802707820f142cd858d0ace040200fc59b0b3e16842ca858d120624f40a388c90072007c2c689550279007e464803905be3da40468569002e00a4012858d003e27d458d82db03f212820a3c941004e005c1e2859b0b3e00a42d083c3004a163400f8747127e1e2c49e836d007200bc7178e350cee233c7b489330cc2362c05c8635124e2c6c70882470592241a09ec6c91831023646f8039011a25040588039005e02344a08397127e06d42cf858d0dfa40b2046d18f0006023400b8025007203dc06888df01f3233c01c802f016a03e4493838b1c6103e601c859b004a1ce40d180f906fd03de16380f6811b237c09e82df119e051c39c808d0392238a046c0390b360094046825f1531051e01c802f017a249a09ec58d0b2a16842cf859b120624f2080ce9508d212bc32d40f9833a097a06ec1b917a902161488799005f294c21e81ed010a2e3c09e81ed14a6051c21e8b8d16c2071c4fd80dd012a00bc07c40dd828e021452981ed038e27ec08680dd01f30d545b440dd899e2e3c5c68b61038e27ec1ca86e711f623f42b2843d02ee1c3c93a8b7301ba47ec5c5835d15fa376c6988b7f1132226c2b785671b5a1d4c29a80f916f214848898b810d2604045c240f991f6056c6a840dd887a2d5c1d89004810b000c0a38a53038e27ec1ae8a53028e2e340f68b61087a00545c8815f16d20ed40e389fb005e02542b480f90a5205dc4ab87390e1a23ec47e8afd039206c44c482df171617cc042833b1022202c40787d7113222fc0c38d7b0eea03745bc86650cd634545c0408585c60c141be8de91e62338c65080850c15057e0af835513f5057e52981c7028f07b4529843d028e057c5b48b61157244a400a8d9f12ad057e0f68a5303fe051c0f6847b16d1051e5c681f1171e294c0f6833303fe2d8421e870f157206040a38b7305f2057a0a3c395087a356c8b8814713f62ad40a588490706226c1718803063107fe5c7843d027b04f45b041f183da294c21e8b8d16c22ae40178003012a00542b489571ab626ea0f6c34d16d20d6c4fd8a5303e207340f6898883e30d6c33d41ed86b223ba0f5cfdb03d63d2c1378f0c83d7099c13a8fd283d307a4774829f1ca507a615282991ca907966758d39043e32a20edc5751b52190c6b441d59aaa37d410f8e4a83a709bc72a41d183a236fc13c8e6083a309d41398dc4837f070409f41a79b9e136470541a1875a3e9a0cec2ad05562d6a0cdcf45204209cc7254179a1661cb43b788550cca10ba06cc0d902f229ba03ec07d13e5066607281c7025d06565eb8c2b00e62cfa0c3c1991b81027604e89b3063627220aac08102aa02da081c103150506160c38c4880df01bc0c2418d832a302204ec09d18be127c638417582ea2a7a0b1c1cb13b501be0b18965076601ba0c2c9a712de0ec44cc407d93fe2854501820112120ecc03e910d117d060e0c183b3076a2b120c1ccf115e901760b8805c82fb2ee44d680df15b505d60be8af282e728845178a2500fa28ca0b6c73f21a20dfa0b1c3b500dd057e17283891fc502ce0598a1880730b4c01c40eb8b522812041c005204101760af8a4080b705cc1a9835d1405013e1ae813e80730b5402d804f06a600e492e8a728073013c940835900b6017401c808302c614c2041c04f2502016c02e803914fe000c05b90f71541013e02d804f010607344bd408380b6013c075405b809e020c01c804f00ba016c0b6928106ba058c502417393e60d54590416d809e016c02e804f00722ca458c8163870e0226001812a80bb013c01c826502c601740c4840906a64a04964926d0a4a1c3c0e68089139a26b42b2913082c7099401c804f00ba0b34075c18906a1017602e808386b2279202ec05b01060d741aa805d16822ca45a18b191642227c0754083829227cc46888d51432280450a8a0506a61594397819b142e280c373870f09fa1e2c1728cff0f9644c445583a50bda17bc27784f309da202c40a82e7067a0dcc30a817280bb05241ae835516822ca41b78b4311d62d1458c8b3f06162c84373872f033605ec85888070f1634b42a28095074a2edc1ab8b0e80b727841ae8a40809f0b540b18083069a017401c800302da013c29881cd0102272c4e4805b1349013e1a6835b01ca253c50287311406285446b88d3142e0ea46c085f3117222fc28f852110ca203c37c8a0d02ea072402789ff000e27aa0b6c05d0106058c001835b16d6286a0b1c08300ba00e416a834d06b6000c53f80b7154227843008a9d00b629ca041c1630072020c0ce8a9c8107058c01c8083031a00e40b182d5057e020c0b6821706aa060c8ac812b070e48645f68bfb174105b60b68355031905b610b818322b2305c6238c4d17720ecc3c48f5681070b540b18217007202dc53f816d06be04fc0c2808282db058c16a80b7057e017401c835501b240140b690b10302460417c82811fda0d9c7e1419d9892302c0cac387025506360958063070e49fa0c3d2271899060e95f8183039204ac1c38ace830704ac1c3899e82072a143c48a808107070c30085f312ba278455085251c36020c52e8103152105b65348a2d14e6) (ReplayFast.packedGroup 6 0x1f20bbca9b02ee00946ad807c82ef047c05581a302ee2f5c15581c082ef1ce42b58039052618a40a94089807200bc6048a9b0722022205acd5b188e02d41ad818c816b00e40178d5b188e0e2c01289c9016a15e48588003192215142aa8557033e0d546498c2b0aca1c3c1ad8c0919a60b9440391311c32321428d8c04826704b48a64129807200bc16f811d816e0e440334103848629a207fc01d0be6047a074cd551c82380c4168e4a814f00e40178001030a0e2c05b409b98920e2c54e40098072315c01c80a7001200e404d801119661d8204dc09b063a449c87a409b813600e40fb81f501d2162c00982fd24a1002601c80090e720de41bf831d01d100263b080390e16423c04d85c725460024565831d06b613ac0018001007200bc07f81031c2a377471d81291aa5040e0d8826d1d6e36147e08fa303160d8c4ee40ff812a00e401780ff036209b40ae810309b23acc6ae8eaf01b204741b182c712b1040e7db8f9901b20d8c164810281ff02540d380ff1bae38cc6a68129835e062c1b289dc81ff025426c8ddf1ba237541b180ff1bb21c7462440ff8d8e061205fc8ed004a034a055c7391531026e01c80fe80fb09244e44073984a3bc43af406380c629fa02ec005204d014654e801580a2326464b82c7004a00e40178015069a30b450b8bd906b201cc5a04043817e02ac02182c70f0a1c342b88025007200bc16c82df069a017403e8565072e06540008d23013604cc094812d115638c485981ab124605e410540bf8156010c02880fb058e0d645ed8b43069a30bc8ac80be81f72a7c0128a70802f005c07d4007802e001a06ac01701a9056e00b84488193005c064414d802e456a0a1c0171c7d050600b83748273005c86840ed802e03b209ac0170859049600b91108227005c2d140ab8086009401c802f01561e1400a89e1022629a200ac3970029044e02180ab0f0a00e4017801f0dce1e1401c802f029a226c6d68dbd05be2a6a055c039005e2a7c60683910255021e01c802f00b7044c7da8e1704e63c32021cc9b1542016c00b8039005e0e5c4a180251436000402181c701da2bd202dcaa1007200bc1cb805100023b4c0d6812d1c61014616f80c4807700ec16f8c7080771a8406286a10072042c63a80390d42197c813802f072e2a32012c35d00a20d6c07b82df004a062401c802f00b6290459f8b1916822d0c318839314a21c3c37385650aba04943918095116a22c428d8521107e219459884f1010e056c2f58b3322ee02ec01d8b3680a30d6c0128039005e014452080030156007a088c58f0b3900961ad802480c302dc05e8184804b018416f8039026a01440888024826b04e4030c35b00c1036e06d8f4104ce3f2a06dc27504de3c12030c1430002085c01c817725ba05dc098813502860b1c16f8039005e036c2958355084e10ac283850d14ea0fc40308b0b028207ac288846309c2197c462805080c3005c02680f721a24694051906f00c220a206dc13503360b7c01c80db005d05de09a819b02860b7c01c802f02ee085c01c802f211e37cc53a88f701b505de10b81e503aa044c03482731ae233a4786821d00623bea09ac14305be085c01c802f20a6182c3768177022601a43c990df0976014409a81e30cfe3c320bbc2df042e1bb401c9053058e00bc0bb809303d5066e1638217007200bc0cd819d25ba3d120cec1e104ea23a414390488337085c01c802f1c9609e4139904925463d120a1c2df042e00e4017812d010e0d6c58281430c16066c0ce835b02730b7c01c802f000a04e41c880b11819067609682df042e021c3058039005e0d6c5828143000601440f18537016e3d120c3c39718c503c607885f50be631820b6c01702d903c66138c9081b7085c06d839101e1050e10b80870322036c0f180f10722050a078c21701e22a8c2fa8a8a82ef438c3c9860b07de118c22e8980803f0c0c00f415f8b32162c01c87350cc105767eb8eb909b23f120a9d1710a7206f482d4151a43e0e1490b414787160e340a9413d9e1209cc70941138226099c12541139e5609b46fa406980d23cac6fa82791e9501a60898069204d044e13a82731c99040601c810081bb174c06e410183fa0b1426d40f981f231ec080849518e104064e480f98e5203e424d89b881f31ca463540f783ba077c1bc8925122600e4017838503ba077c002836881e7161c94940cd8e723bc204bc8e920410236002900480a3014416f8c0880a300e40178a69000604ac1c58bf500a2356c5674051981601445fc80030d42019c489808d02b635ac1aa8bed18160d7458c81510fa10236605805117f20d545f68a690006303c1da8039005e04ac1c58bf50d42019c3878bff0c6602ec0468569012e39340d7836a812f15145ff80870a5600e4350861b0cba079c2bd842912da0fa46338c02811b0d545348003007200bc095838b17ea1ce401c86a10eca43d42e1865d0c3e0572028c017011a15ac1fc86a1122600e4017800300ce29a4095838b17ea1ce404b8c03096210d40798051019203340894051908603dc02880e6812f303c04b8c0a81ef005c39c856b089212c41f0884281a309cc782408d97fe127401c802f0c66000c60585f10a421a840338c0f0e1a2222014c38b17e9009e09c8025800602da00bc8df004e005c8c7401f8722005200bc0270006)))) (q (q (ReplayFast.packedGroup 6 0x19405382c90199019605c80bd004e187c0db82db0022192406582df0006026404a8b0d061a139c35f82c90d92053c061806504b6095c09f812106aa01ba032c03901c209c409f835500da28b4374806500ee2972061c03904e204fc0f183551bd237846f88df50eda240205cc0270c3e06dc05780ad05b61d6c053875d0eb600e4164819f24a21b5c71040a783ba00e40af8ba5029a143c28686bf05921b1c0cf85e924a20d041174027804e0b6c01380dd014e026401c800900b60b24002909b01720d6c1aa80bd01c22a8452e8a730766030a05cc2df007204fc055806304260e2c05e8aa1151a257452e834d02b202e41238e0881bb009c16f8039027a0374119814b06b6171c11d8039021e000209ec0dd004e0264043813d06b60524002413d85be00e4002810f828e018a06ec039014e009c04c80dd05be362c043800501e2075c058805e81e300e41ad8d5b04d1037601c81fb06f2171c065801300720c7417e83530295032e25a8038814f1afc013c027007201fc04c808900b5009e01c8027011201fa013c039040e01fc04c80a70006009c065823f0c05029e04c803900fe16ec0658003004f026401c8005004e005435480a703ce0b1c16280d0814f04f413682671be1009e01c807f0132022400180ab010e00140c280390716009a04cc039021204b401c810905be00e4103807f188a0424087822301320b1c16c8127042a000c14382110002079c00a8489033a029c1a6820b025209dc7ea90371f222acc06e8096814f00e411380a706f24a2c5be90f4814f000c01c8109004a0894053809704f607040e18135018e14140269163007e03c41849030833b00e408482d9033906a6198830d017905e65558179035203c45a0427b81fe034a13bce6304ce39c20c0c181002e04d20c3c2770946061c5434277939a0e5c4ae41e796f6079a0a9cf331c7209cc7ff40d7834e080427380d702a509c6135820111d909ae4768d5b122d03e64ae849b1521027624780f920e20272134c8e504cb0e441c98a9e80ab0aac8b8805483a72eb42ec827503a5098e371826304de09d478142639f8e099c79e42439ac609bc6b641d383a62eb2068c06d11da17cc00a40cb81960344136824284a73f3c81182671e8d090e1338dec842b01fc30e85ff0b863b0a016c243005a1df41298509107507165d8826f04ea3c2a06dc0db0ef5058e01c808505be0422068c0d11c1d030e01c82db0d7e052c0b180c304e6099c704417b84de3ba20b1cf011e6a0a7c14c8e5b147a3bba05ec0bd11b2085205ec163007208540878bed14d20b245d0927f1ab605ec5fa81c5017a48da0b1c03902c611ec534812b0716367c5fa416386aa098c13281630429098e131826586aa27a410a81cd1445098e0e4821585be267a0c1c333030506de10a803882f306dc0bc421b843635da0bfc54704c605fc6dd42638e961d3c6dc4143886a192c0a142618db61d1212fcf451dc60c5c825414f8682053a12ec459118d096e81c8f37062e3b6a12bcf3f208e0c5c7704255804a1f620b5c5c700a505260a4816a84a7189402c41d583aa00020daca91092e2a1a017c4bd005e06d423342518716312a099c265026509361328c5680e7099403940cd84ca0332125c26519c907ee13281fa8223099408840cf84ca4b72017c0cf005d00e601c802e81630994058402d84ca00b202bc26500ad0926132914c84870994323424184ca3082006c2650019035613280d481fb099407e423b84ca2b2a11cc26515fd08c613286c0845f099433a40f584ca03d2116c265231108ae1328b9680ab099402a422984ca42ea113c265177508961328b16807b099401e422384ca30a2110c26517ed085e1328be8842b0994600421384ca255a103c26510990816132891a838b09940e2420384ca2c7a100c265099507fe13290de83fb099458541b384ca06ca0fcc26510d107de1328cb283eb099438541f184ca1d520f6c2651ec1079e13291ac83cb09945c941df84ca1f720eac265158506f613288da836b099483041ad84ca189a0d5c2651955069e132862883430994611419f84ca30920cec2650f25066e1328ade832b09945b3400b84ca002a0c6c2652569062613292d682ef099455a415784ca2d720a5c2652545047e13287428217099484740ed84ca316a06bc26520dd02ee13282e0816b099412d407f84ca197a03ec2650cc10166132825e80a7099432d4015802a30ac1a6803900fa01fc623802f19262a6c1cb805900a6285400a8c2b1812052c6488bf30dce22c44028353044a2cfa03fc0151856367c0bc4059802a30ac03e8c93007200bc06289f7188e0e3400240538fbe005654d807d192600e4017893b072e01fc50a811f0c020054638865f021602ec71580ed008201246cb818b1d99005603e8c9300fe047c30080b5142a00e449d801519ca03b46238c9100b21b9c0298c08802b010c00a40b5807202c203fc07d192600e4012815715de02c405a407d82f205dc01c807f01ae01f4093917080ff05e401c802f02ee31c454d80bb00fe388c1c58c470156068c0448de904ea38e433f81c0811308cc004407f8112000c64a835b069a30ac1d9807f17ad05e6577811f004a055a0bbc17700fb311c01c802f153602f403e838b0006325408f8601058e2f5c2658247034101f654d8025016a) (ReplayFast.packedGroup 6 0xc601c801f00ce00c432682df23020904164808b03f20d6c0df4031803e15ac0188b6d21e900c601c801f00ce000c01e81eb08ba015c23184530c8a00ac00a82f50ad60d641ad80490de61d6c190832d20ae04cc000807100c602ec06a838b00621a4407c4071802a0b1c09380710d361a5c2f0890e80e339ac0188a7f035e082c0a34049807a0d6c1ac81eb002a031c0f28071066201240ef81c1027e01bc0538097049e00c40758a7e80e30d340f5831f060230dc0a68203012a029c133815c80cf000c042864d0072016c01ec061016e02ac09781c9038e020401280e4806300c41b183671f7e1ab47e140319046099c7d286ad1f4100ae038802a803f007c01880ab14d22b3c12a82fe8063007c014c003007229a4014812a803f00f401880670c9a005432980f70072016c22e845300ae007c53f83850002349c69280a7026606f407c80a11cd6121c2f08140803f00c401c8003003d00f60188067007215ac39c805b08a601cc01e83910002349482b8132807b15ac01c873900ce1934055803100b6114c039845d00ae43d400a86530c8a03dc640855920ae06940568113007a03ec116403d88c6114c22e8ca309ca06d42808e51007a243c2438691020902b638181250dae3b12018c00300ce1934018803880cf000c01c913f0e7207ac00280ad017a019a039c54b07fa01ca03cc23f00f2328c30540ad81c20e1453f40a7800a0004096805a814b46ac0b3409f9da609d413982671dca377c1438eb88137016c00e82c505b6069c114819f015a02440a4809f01360ddc4629280813f045400e409b80b6187c0d9807304e63314661825c8123016c11480ad033e069c2b5873900e609cc6628cc30019023e1198039011e1e3c0a7408f801200e40fa824d01ce023c5218a470c6205fc1c98ee5146e062c442408f80f609e47258d55043a380a03dcdb9209208747c74075849604fa038cce904ce349202bcf3f2032099c7e44045800a000c0a2804100062a7a020c2510071005e04d8038801f003c04282c90ec201a40028019002e080200cc13704d1005e02b80138346052a007c01901461d8400b82c90d960b6c09d803503fa024c0d38599174646fc842800f002601340248041008a041c0d4800122e2008c90880b309be413c61a807a80470d6c1aa82fc803300640f58005038a1d2c3b080170d96098c02080d30246273200cc01705921b2c361876103d600140e2874b0066030c131801900220084011809f1fd6122c0e98477179a07a4152829f04ea3d6a00bc07101b60b2416d876103d6001404881c5003200440108023013e029438e874b03a62f945a689d501be038c57d8c83002e023c634807501a5024603881eb0ec20b6c06d80050212071438e874b169a092406981eb000a029c0658165022e048c0e98263095e0242065c2db05921bec7f48355069a27dc0a840a7814e036a038c0a30ec20b2416d813b006a07f404986cd0b2208b40d4815905de0d6c107815f08b603f400080710f422c3c0a9810f05463bec13a8f8e80e31d8455980cb015e05947ce876d00e205fc64d40af8e3e09d4057415f81ae04fa0acc761017a07c4132800082a73d3413a904c826b04d40a7cfd304f2385a09ac26d04de3932023c8610491001e0208007026a0604023414d803a118c79c8ea108ca30dc1cc8f4e824b0494116414b83ae05940e481cd1f3e42c47ce41498b86014a0a3ce9d1d6a099c76740538c3e014a074c0e904e602ba089c6f10dea044a09ec18314e502ce05992110dca270c09e83fa828b00e41cb838d14fd04f60e58a128253193400e4125804a05a2090c0bd181103ee01285fa819703ec06540dd9b161df430c8124802f005c8cf40c384a6030c13782751e11034e388824304ea099c6c140a781ba029c069824280f709d479c8f3f1cca01ec6b8410f9e6e023413a9034806f38c402d8f2b05560aa401b85ad1d1632747bc40fb81f63df410c8da081f7087c10d40dd84ea099c0f080db043e360a069c21d02f5032e0658f3081a3136463740cb9dde08746b340c38f7e094a05cc153017209e413a8de8817319f478e40af9e8a3bec10e8d70814f3bdc7a0821d1ad9027602580ca81330b64084407f827e416c087407d80720014000833700b501de01c928101c2075a039cce919d61562013c0fb02e90076013861f0072007403e85c50b86171c03f82df05b60b2411484e700e623b409f8161017a09a40f180051e5501ce0138039003a01fc164822909ce187c03e809500720b240cf82df0b8605d409f806d0dca03c4032c005205900c607080b6803b00740328039004e187c76185c3058a067c2be90f4803b00e4013861f00ca3b0c2e180c7042a00742dd81cf0006026433f81c100e614f429f8569006201dc012816901a602745d980ff04bd0276094800480ef00e405d82ad00ed01ce0138065013200e40e7861f1d86170c063867f038208542dd800321ea01cc20b818d058e01de0dd809d017e04fc0ed819101a201b44f68145208501be13d802501a100761ad802700ca00e430f8ec30b86031c04c801d0cfe06fa00ec3590b7619fc0018039058e067c1148499069a2d640088021017e09ec00e81670a3e020c8ab80b702e63a3c0dc903280cb009c30f81b705be01941ad84e7027d0196013861f036e02bc05682db0072)) (q (ReplayFast.packedGroup 6 0x1ea005c089000100166228000800700040ec80090006171c014400380121cfc1bf85550072000402581d902da088c9458379000e000c18e802e800700e40048001009607640b682230e7e0dfc2a880072516056c00d8379001200e48ca8d8b0fea03cc1ac823880030024003803905b20b7c163800104961cfc00191951b1627dc37d8deb0a06145c2898715000a00d40968131024e0dfc0358555034a04e448780c9009a1584212803f04c5001600382c705be002401c8005010a0dfc945801d0c32251c2aa84b10365001600382c705be0b6401c81a7031205dc84080ef16e212c4305801d02f2215a000c007058e0b7c01c800b00020074018856b050e003405b8039000e0b1c0058001003a00c42b5800921ea191402c8021004a00440528287001a001439c81b114f606bc65682048003002c00382c70012009401c89f5032e15a4009812d0456000400c800f035e027c7504019800e004c09680010072002400581970446126416382df05b202fc00c834d041a02dc05781eb0dda024a00cc00b001227d42b480070932009416c80bf032e00e4009822b0262025416f80151766078c0818ea11d361acc74b4013800e0b7c01c8069016e00e4034800b001f0024003849905be00940cc400b800e010c028400780160b2400582c5000e011c01c82a9055a0aac004826b04b2362c8b88015027e0d6c037800f002601a40848f95045a000405780790ec20062009c00b000e0aac0049171027e0b1413582ad002600046928d270106063c0c992230629004e00e862b027e01b41ad8009007200642b590f50dba34c4450888b0d72123c73580f907222392007c11d0009002e023803900260024005800f00ba01a405d823d01360002007c0070072003c11484e7009e001c01c800f0452139c0098047007204fc05f801906b6001479581e30179003e00580090026011c01c8069001e0014078813f00fe0d0c08f400b8026001c023803901460a1c084822d0066092402c804d0002002c0078c430ace39bc272850500fd002e02380130072080c00480070016362c05180590b12166405d835925020d4c03b86ff05fa2312009c0090072001c00980470006008c00e8229025215ac2738155001b00340488d268047000c01c800700260334023806923021d841a780bb24a202e435083210dae04846d880e1027e0d5409e4013819a0a1c89f8108800f011c029801d006200e402480f502220024009846508ba118c101805f0056015c1bc8023027e18042bc81a320b6001c0f69277030e0002009c0470026021a024c053003a002402380310072017c02d82c905b6015413580191e56078c024405f80a60074023803100250156120845d08ca19040d19171028607e2009c005001200e4078801900ea004a029c0470072015402f800f00a600240788379068601fa02ac047010a015401c405f808e00e40f5800900bb00e400280f100ea017c058817080ab00c4084400d806200340488d2480a7011c01c8005000207ac7ca8068808f007c004803d00720d6c08f813e805b449c1bc873f005901161ac801e808329dc51883b114c100f618e801e806f01948078ed307560342014c73f01b9007e044803902ae00041328c0d072e29a200bc5890139002600f8045007200a401b8017008e051401e800900822f6c1238a7e8013005c014801f008a00e401b8055001201c404c403d803e011401c803700aa014c16c8109007a011401b802900a608d46c382d9003e00e402a804b03be39cc02381450082045c4b14053808a007c0148037008e05140048052808f00e402a800102ae04b411a8046802f00a400f8045007200dc02a82c5058e033c00b8001008f0d6c023401780520b1400f8045007200dc02a800905920a3c0a28041002e2a9452385f31f9a09bc8244055826a32f201bc029003e011401c818d006e0b24162800900aa0174000902b03364084351801480c340d413c8e3c806f00a401b81010072091400f8045032a07bc16d8235046e023c0ea4037807207f416380c08053007c022803903d601a405181fd026606b416380010212051489f8052803f00a401b8303008a00e4000801f033e07dc00880a903423cac16282c703c6218476480be803f011401480371a4a349c0008303003a00e403e812d04920cdc232801f0142415c0f9810d0daa09844624037842600e2014c045005200dc0248055828a014e0208a9e8093007401c800100fa06f419b845d1d16015c01c8001025a092405081bd2502011c0e0808d023606e408c40378052007421f80450072187c104819f03ee105c0c6829305920b14163805302d607fc2e28049204200dc8154049808a00e40a2804114da291c0b780e8808305140204029803a00e4044804900620b1c02a8137005101160028145008a29fc0208089000a05140228a7f008200e41c880630ec22fd437986f700c20b7c4d682c900e22ee40b1810901da088405a81ab03a205f40718c3f091a14548e34061808a29fc0028145008200e4001806080c700140a2804514fe010409480030309012601c801d033e00c2022c06300920114004800500720e2c1c2806114d20b24038834d059203640334071807215ac10b803c80cf0b7c0948039021202e2031c003008b011400280390716075a024c00500720e14940403d8112) (q (ReplayFast.packedGroup 2 0x241bc9127003e02240038025058e00b400a834d01ae07d412680c51c0200dc01d851f017e039c0308b230c6603fc0209243091e2222002c0450001000e00382c7000200e400180a3002e0162001c0010012001c01c8003000a002c16c82df051e04b4093801f002a03141a6823122e200e401380bf0c62) (ReplayFast.packedGroup 1 0x1000600f40448009000e00e489383790ee2001416c82df02160c3c2374005800e0b7c0008039000a042c00e8003007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35017 : (runProg 6 (evenMask 217) (s35017,get4 s35017 0) p35017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h48 h78 h88 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u96 (R u92 (R u88 Z1656 88) 92) 96)
  have u94 := (R u96 (R u92 (R u88 Z1662 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1669 88) 92) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R (R Z7773 u94 94) u95 95),(R u1 Z3 1)⟩,⟨Z941,(R (R Z4986 u48 48) u112 112),Z941,Z941⟩,⟨Z1849,(R Z5629 u124 124),Z1849,Z1849⟩,⟨(R Z2675 u124 124),Z6955,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z166,Z3821,Z166,Z166⟩,⟨(R u88 Z1125 88),(R Z5144 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2032,Z5849,Z2032,Z2032⟩,⟨Z2820,(R Z7139 u94 94),Z2820,Z2820⟩⟩,⟨⟨Z345,Z4372,Z345,Z345⟩,⟨Z1306,Z5327,Z1306,Z1306⟩,⟨(R u107 Z2228 107),Z6422,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2995 u124 124),(R Z7415 u95 95),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4799,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1517 u94 94),(R (R Z5489 u48 48) u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2495 49),Z6812,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3262 u95 95) u128 128),(R Z7544 u95 95),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,(R (R Z7790 u94 94) u128 128),(R u65 Z28 65)⟩,⟨(R u88 Z1016 88),(R Z5059 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1883,(R (R Z5682 u48 48) u112 112),Z1883,Z1883⟩,⟨(R u113 Z2718 113),Z6988,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3862,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1165,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1165,Z1165⟩,⟨Z2065,Z5978,Z2065,Z2065⟩,⟨Z2840,(R Z7201 u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4496 u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1337 92),(R (R Z5358 u48 48) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2250 43),(R Z6596 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3074 u28 28),(R Z7455 u94 94),(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4835 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1544,(R (R Z5516 u48 48) u112 112),Z1544,Z1544⟩,⟨(R u113 Z2520 113),(R Z6858 u95 95),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3339,Z7585,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R Z7832 u128 128),(R u65 Z62 65)⟩,⟨(R u88 Z1034 88),(R (R (R Z5083 u48 48) u78 78) u112 112),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1955,(R (R Z5738 u48 48) u112 112),Z1955,Z1955⟩,⟨Z2763,(R Z7021 u128 128),Z2763,Z2763⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R u88 Z1230 88),Z5224,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z2096 u112 112),Z6092,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2872,Z7244,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4704 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1388 92),(R (R (R Z5409 u48 48) u112 112) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2315 109),(R Z6700 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),Z7479,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z4885,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5561 u48 48) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z6887,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3415,(R Z7610 u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1093,(R (R Z5112 u78 78) u124 124),Z1093,Z1093⟩,⟨Z1987,(R (R (R Z5808 u48 48) u112 112) u124 124),Z1987,Z1987⟩,⟨Z2785,Z7078,Z2785,Z2785⟩⟩,⟨⟨Z309,(R (R Z4234 u48 48) u112 112),Z309,Z309⟩,⟨(R u88 Z1250 88),Z5267,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2201,(R Z6316 u94 94),Z2201,Z2201⟩,⟨Z2950,(R Z7282 u128 128),Z2950,Z2950⟩⟩,⟨⟨Z501,(R (R Z4765 u78 78) u124 124),Z501,Z501⟩,⟨Z1466,(R (R Z5438 u48 48) u112 112),Z1466,Z1466⟩,⟨(R u45 Z2337 45),Z6758,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7514 u95 95),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z883,(R (R (R Z4916 u48 48) u78 78) u112 112),Z883,Z883⟩,⟨Z1779,Z5582,Z1779,Z1779⟩,⟨(R u113 Z2613 113),Z6932,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3495,(R Z7703 u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R Z7777 u94 94),(R u1 Z12 1)⟩,⟨Z962,(R Z5009 u124 124),Z962,Z962⟩,⟨Z1862,(R (R Z5643 u48 48) u112 112),Z1862,Z1862⟩,⟨(R Z2679 u124 124),(R Z6963 u95 95),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z186,Z3828,Z186,Z186⟩,⟨(R u88 Z1133 88),(R Z5161 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2046,(R (R Z5855 u48 48) u112 112),Z2046,Z2046⟩,⟨Z2827,(R Z7143 u94 94),Z2827,Z2827⟩⟩,⟨⟨Z350,Z4422,Z350,Z350⟩,⟨Z1314,Z5332,Z1314,Z1314⟩,⟨(R u107 Z2233 107),Z6436,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,Z7420,Z2999,Z2999⟩⟩,⟨⟨Z565,(R (R Z4808 u48 48) u112 112),Z565,Z565⟩,⟨Z1526,(R (R Z5494 u48 48) u112 112),Z1526,Z1526⟩,⟨(R u113 Z2507 113),(R Z6830 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3269,Z7557,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R Z7794 u94 94),(R u65 Z32 65)⟩,⟨(R u88 Z1021 88),(R Z5065 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1887,(R Z5695 u124 124),Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R Z7004 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1175 88),Z5196,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2074 u48 48),(R Z6028 u128 128),(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨Z2845,Z7210,Z2845,Z2845⟩⟩,⟨⟨(R u88 Z385 88),Z4538,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u92 Z1347 92),(R (R Z5368 u48 48) u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2272 107),(R Z6608 u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3078 u28 28),(R Z7459 u94 94),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R Z665 u78 78),Z4851,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1585,Z5524,Z1585,Z1585⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z7598 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R Z7845 u128 128),(R u65 Z66 65)⟩,⟨Z1063,(R Z5087 u78 78),Z1063,Z1063⟩,⟨Z1967,(R (R (R Z5744 u48 48) u112 112) u124 124),Z1967,Z1967⟩,⟨Z2771,Z7029,Z2771,Z2771⟩⟩,⟨⟨Z277,(R (R Z3954 u48 48) u112 112),Z277,Z277⟩,⟨(R u96 (R u88 Z1236 88) 96),Z5233,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨(R Z2101 u112 112),Z6116,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u88 Z2882 88),(R Z7259 u94 94),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z469,Z4735,Z469,Z469⟩,⟨(R u92 Z1395 92),Z5413,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2320 109),Z6718,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3169,Z7484,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4894 u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1754,(R (R Z5567 u48 48) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R Z6900 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3437,(R Z7622 u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,(R (R (R Z5122 u48 48) u78 78) u112 112),Z1101,Z1101⟩,⟨Z1991,(R Z5814 u124 124),Z1991,Z1991⟩,⟨Z2793,(R Z7087 u95 95),Z2793,Z2793⟩⟩,⟨⟨Z322,Z4268,Z322,Z322⟩,⟨Z1275,(R (R Z5287 u48 48) u112 112),Z1275,Z1275⟩,⟨Z2205,(R Z6346 u128 128),Z2205,Z2205⟩,⟨Z2962,Z7398,Z2962,Z2962⟩⟩,⟨⟨(R Z508 u78 78),Z4772,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1477,(R (R Z5449 u48 48) u112 112),Z1477,Z1477⟩,⟨(R u109 Z2361 109),Z6787,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7521 u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z906,Z4924,Z906,Z906⟩,⟨Z1784,Z5587,Z1784,Z1784⟩,⟨Z2626,(R Z6938 u95 95),Z2626,Z2626⟩,⟨Z3501,(R Z7707 u95 95),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7782 u94 94),(R u65 Z20 65)⟩,⟨Z985,(R (R Z5037 u48 48) u112 112),Z985,Z985⟩,⟨Z1873,(R Z5647 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2688 49),Z6967,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z191,Z3842,Z191,Z191⟩,⟨(R Z1146 u94 94),(R (R (R Z5173 u48 48) u78 78) u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2050,(R (R (R Z5863 u48 48) u112 112) u124 124),Z2050,Z2050⟩,⟨Z2832,Z7191,Z2832,Z2832⟩⟩,⟨⟨Z354,Z4438,Z354,Z354⟩,⟨Z1324,Z5336,Z1324,Z1324⟩,⟨(R u107 Z2237 107),(R Z6446 u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3018 43),(R Z7436 u95 95),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 Z605 92),Z4817,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1536,(R (R Z5502 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2511 113),(R Z6849 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,(R Z7565 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R (R Z7807 u95 95) u128 128),(R u1 Z38 1)⟩,⟨Z1025,(R (R Z5070 u78 78) u124 124),Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R (R Z5701 u48 48) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2749,(R (R Z7008 u94 94) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u88 Z1181 88),(R Z5205 u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2079,Z6044,Z2079,Z2079⟩,⟨Z2852,(R Z7218 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4604 u48 48) u112 112),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1358 u94 94),(R (R Z5385 u48 48) u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6624 u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),(R Z7463 u95 95),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z685 16),Z4869,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1589,Z5528,Z1589,Z1589⟩,⟨(R u49 Z2528 49),(R Z6873 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,(R Z7602 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1068,(R Z5096 u78 78),Z1068,Z1068⟩,⟨Z1976,(R Z5750 u124 124),Z1976,Z1976⟩,⟨Z2776,(R Z7044 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4101 u48 48) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1240 88),Z5245,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6136 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7263 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z477,(R Z4751 u78 78),Z477,Z477⟩,⟨(R u92 Z1442 92),Z5419,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2324 109),Z6726,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3180,Z7490,Z3180,Z3180⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4899,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,(R (R Z5572 u48 48) u112 112),Z1769,Z1769⟩,⟨(R u49 Z2576 49),Z6906,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,Z7628,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3799,Z158,Z158⟩,⟨Z1105,(R Z5130 u78 78),Z1105,Z1105⟩,⟨Z1995,(R (R Z5828 u48 48) u112 112),Z1995,Z1995⟩,⟨Z2807,Z7104,Z2807,Z2807⟩⟩,⟨⟨Z331,Z4318,Z331,Z331⟩,⟨Z1286,(R (R (R Z5304 u48 48) u112 112) u124 124),Z1286,Z1286⟩,⟨(R u43 Z2213 43),(R Z6372 u95 95),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2978,Z7404,Z2978,Z2978⟩⟩,⟨⟨Z512,Z4785,Z512,Z512⟩,⟨Z1490,Z5456,Z1490,Z1490⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6792 u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3234,(R Z7534 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z926,Z4946,Z926,Z926⟩,⟨(R u107 Z1819 107),(R Z5595 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,Z6943,Z2645,Z2645⟩,⟨Z3519,Z7719,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R (R Z7786 u94 94) u128 128),(R u65 Z24 65)⟩,⟨Z992,(R (R Z5049 u48 48) u112 112),Z992,Z992⟩,⟨Z1879,Z5659,Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z6983 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R Z5181 u78 78),Z1161,Z1161⟩,⟨Z2056,(R (R (R Z5867 u48 48) u112 112) u124 124),Z2056,Z2056⟩,⟨Z2836,Z7197,Z2836,Z2836⟩⟩,⟨⟨Z360,(R Z4458 u124 124),Z360,Z360⟩,⟨(R Z1330 u28 28),(R (R Z5347 u48 48) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2241 107),(R Z6586 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3045 107),Z7442,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4825,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1540 u32 32),Z5508,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u113 Z2515 113),(R Z6853 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3324,Z7581,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R (R Z7817 u95 95) u128 128),(R u1 Z42 1)⟩,⟨(R u92 Z1029 92),(R Z5076 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u109 Z1930 109),(R Z5722 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2756,(R Z7012 u95 95),Z2756,Z2756⟩⟩,⟨⟨Z263,Z3880,Z263,Z263⟩,⟨Z1190,(R (R Z5217 u48 48) u112 112),Z1190,Z1190⟩,⟨Z2087,(R Z6068 u94 94),Z2087,Z2087⟩,⟨(R Z2866 u24 24),(R Z7226 u128 128),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4676 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1382 u28 28),Z5399,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2311 45),(R Z6688 u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3141 109),(R Z7473 u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4878 u48 48) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1593 u32 32),(R (R Z5537 u48 48) u112 112),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u49 Z2532 49),(R Z6880 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,(R Z7606 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1082,(R Z5104 u78 78),Z1082,Z1082⟩,⟨Z1983,(R (R Z5797 u48 48) u112 112),Z1983,Z1983⟩,⟨Z2781,(R Z7073 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R Z298 u78 78),(R Z4138 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 (R u88 Z1244 88) 96),Z5257,(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨Z2175,(R Z6168 u128 128),Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R Z7270 u95 95),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z485,(R Z4757 u78 78),Z485,Z485⟩,⟨(R u96 (R u92 Z1450 92) 96),Z5427,(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u109 Z2328 109),(R Z6739 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3184,Z7496,Z3184,Z3184⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4905 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R (R (R Z5578 u48 48) u112 112) u124 124),Z1774,Z1774⟩,⟨(R u113 Z2603 113),Z6912,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R (R Z7697 u94 94) u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z162,Z3816,Z162,Z162⟩,⟨Z1115,(R Z5137 u78 78),Z1115,Z1115⟩,⟨Z2017,(R (R Z5838 u48 48) u112 112),Z2017,Z2017⟩,⟨Z2816,Z7124,Z2816,Z2816⟩⟩,⟨⟨Z340,Z4338,Z340,Z340⟩,⟨Z1301,Z5309,Z1301,Z1301⟩,⟨(R u43 Z2224 43),(R Z6414 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2991,Z7408,Z2991,Z2991⟩⟩,⟨⟨(R u107 Z542 107),Z4792,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5476 u48 48) u112 112),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6800,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3248,(R (R Z7538 u94 94) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z932,Z4957,Z932,Z932⟩,⟨Z1837,(R (R Z5620 u48 48) u112 112),Z1837,Z1837⟩,⟨Z2651,Z6948,Z2651,Z2651⟩,⟨Z3525,(R (R Z7769 u94 94) u95 95),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R (R Z7774 u94 94) u95 95),(R u1 Z4 1)⟩,⟨Z958,(R (R Z4997 u48 48) u112 112),Z958,Z958⟩,⟨Z1850,(R (R Z5633 u48 48) u112 112),Z1850,Z1850⟩,⟨(R Z2676 u124 124),(R Z6958 u128 128),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z167,Z3823,Z167,Z167⟩,⟨Z1127,(R (R Z5145 u78 78) u124 124),Z1127,Z1127⟩,⟨Z2038,(R Z5850 u124 124),Z2038,Z2038⟩,⟨Z2821,(R Z7140 u94 94),Z2821,Z2821⟩⟩,⟨⟨Z346,Z4378,Z346,Z346⟩,⟨Z1307,Z5328,Z1307,Z1307⟩,⟨(R u107 Z2229 107),Z6426,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2996 u124 124),Z7417,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4801,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1518 u95 95),Z5490,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u49 Z2499 49),Z6814,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3263 u95 95),(R (R Z7545 u95 95) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3604,(R Z7791 u94 94),(R u65 Z29 65)⟩,⟨(R u92 Z1017 92),(R Z5060 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1884,Z5683,Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R (R Z7001 u94 94) u95 95),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1166,(R (R Z5187 u78 78) u124 124),Z1166,Z1166⟩,⟨Z2068,Z6006,Z2068,Z2068⟩,⟨Z2841,Z7204,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z371 16),(R Z4504 u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1341,Z5359,Z1341,Z1341⟩,⟨(R u43 Z2251 43),(R (R Z6597 u94 94) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3075 u28 28),(R Z7456 u94 94),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨(R u109 Z660 109),Z4841,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1545 u32 32),Z5517,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u113 Z2521 113),(R (R Z6862 u95 95) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,Z7586,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7836 u128 128),(R u65 Z63 65)⟩,⟨(R u92 Z1035 92),(R Z5084 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1956,Z5739,Z1956,Z1956⟩,⟨Z2764,Z7022,Z2764,Z2764⟩⟩,⟨⟨Z271,Z3885,Z271,Z271⟩,⟨(R u88 Z1231 88),Z5228,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2098,(R Z6098 u128 128),Z2098,Z2098⟩,⟨(R u88 Z2873 88),Z7246,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4706 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1389 92),(R (R Z5410 u48 48) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2316 109),(R Z6708 u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),Z7480,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z4889 u48 48) u112 112),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5562,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6892 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3417,(R (R Z7611 u95 95) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1094,(R Z5114 u78 78),Z1094,Z1094⟩,⟨Z1988,(R (R Z5809 u48 48) u112 112),Z1988,Z1988⟩,⟨Z2786,Z7079,Z2786,Z2786⟩⟩,⟨⟨Z310,(R (R Z4236 u48 48) u112 112),Z310,Z310⟩,⟨Z1254,(R (R Z5280 u48 48) u112 112),Z1254,Z1254⟩,⟨Z2202,(R Z6320 u95 95),Z2202,Z2202⟩,⟨Z2956,(R Z7286 u128 128),Z2956,Z2956⟩⟩,⟨⟨Z505,(R Z4766 u78 78),Z505,Z505⟩,⟨Z1467,Z5441,Z1467,Z1467⟩,⟨(R u45 Z2338 45),Z6780,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7516,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z894,(R Z4919 u78 78),Z894,Z894⟩,⟨Z1780,Z5583,Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z6933,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3496,(R (R Z7704 u94 94) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R Z7778 u94 94),(R u1 Z14 1)⟩,⟨Z980,Z5023,Z980,Z980⟩,⟨Z1866,(R (R (R Z5644 u48 48) u112 112) u124 124),Z1866,Z1866⟩,⟨(R Z2680 u124 124),Z6964,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z188,Z3829,Z188,Z188⟩,⟨(R u88 Z1134 88),(R (R Z5162 u78 78) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2047,(R (R Z5856 u48 48) u112 112),Z2047,Z2047⟩,⟨Z2828,(R (R Z7144 u94 94) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z351,Z4424,Z351,Z351⟩,⟨Z1315,Z5333,Z1315,Z1315⟩,⟨(R u107 Z2234 107),Z6438,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3002 43),Z7421,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u16 Z576 16),Z4809,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1527,(R (R Z5499 u48 48) u112 112),Z1527,Z1527⟩,⟨(R u113 Z2508 113),Z6833,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3275,Z7558,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z7795 u94 94) u128 128),(R u65 Z34 65)⟩,⟨(R u88 Z1022 88),(R Z5066 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1888,(R (R Z5698 u48 48) u112 112),Z1888,Z1888⟩,⟨Z2734,(R Z7005 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1177 88),Z5199,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2075 u48 48),Z6032,(R Z2075 u48 48),(R Z2075 u48 48)⟩,⟨Z2846,Z7211,Z2846,Z2846⟩⟩,⟨⟨(R u88 Z389 88),Z4540,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u92 Z1348 92),Z5369,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2277 107),(R Z6613 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3105,(R (R Z7460 u94 94) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z673 16),Z4853,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1586,Z5525,Z1586,Z1586⟩,⟨(R u49 Z2525 49),Z6870,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R Z7599 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R Z7848 u128 128),(R u65 Z67 65)⟩,⟨Z1064,(R Z5088 u78 78),Z1064,Z1064⟩,⟨Z1972,(R (R Z5745 u48 48) u112 112),Z1972,Z1972⟩,⟨Z2772,(R Z7030 u128 128),Z2772,Z2772⟩⟩,⟨⟨Z283,Z3986,Z283,Z283⟩,⟨(R u88 Z1237 88),Z5234,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6118,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2885 88),(R Z7260 u94 94),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z471,Z4737,Z471,Z471⟩,⟨(R Z1412 u95 95),Z5414,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2321 109),(R Z6722 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3171,(R Z7485 u128 128),Z3171,Z3171⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R Z4895 u48 48) u112 112) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1755,Z5568,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6902,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3439,Z7623,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨Z1102,(R (R Z5124 u78 78) u124 124),Z1102,Z1102⟩,⟨Z1992,(R (R Z5818 u48 48) u112 112),Z1992,Z1992⟩,⟨Z2795,Z7096,Z2795,Z2795⟩⟩,⟨⟨Z323,(R (R Z4294 u48 48) u112 112),Z323,Z323⟩,⟨Z1276,(R (R Z5293 u48 48) u112 112),Z1276,Z1276⟩,⟨Z2206,(R Z6348 u128 128),Z2206,Z2206⟩,⟨Z2965,Z7400,Z2965,Z2965⟩⟩,⟨⟨Z509,(R (R Z4779 u48 48) u112 112),Z509,Z509⟩,⟨Z1487,Z5450,Z1487,Z1487⟩,⟨(R u109 Z2363 109),Z6788,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,(R (R Z7531 u94 94) u95 95),Z3211,Z3211⟩⟩,⟨⟨Z907,(R (R Z4932 u48 48) u112 112),Z907,Z907⟩,⟨(R u43 Z1789 43),Z5590,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z6940,Z2628,Z2628⟩,⟨Z3505,(R Z7708 u95 95),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7783 u94 94),(R u65 Z21 65)⟩,⟨Z986,(R (R Z5042 u48 48) u112 112),Z986,Z986⟩,⟨Z1875,Z5648,Z1875,Z1875⟩,⟨(R u49 Z2694 49),Z6968,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z192,Z3847,Z192,Z192⟩,⟨Z1148,(R Z5174 u78 78),Z1148,Z1148⟩,⟨Z2052,(R (R Z5864 u48 48) u112 112),Z2052,Z2052⟩,⟨Z2833,(R Z7193 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4450 u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1325,Z5339,Z1325,Z1325⟩,⟨(R u107 Z2238 107),(R Z6448 u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),Z7438,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z611 92),Z4818,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1537,(R Z5503 u124 124),Z1537,Z1537⟩,⟨(R u113 Z2512 113),(R Z6850 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,(R Z7566 u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R (R Z7811 u95 95) u128 128),(R u1 Z39 1)⟩,⟨(R u92 (R u88 Z1026 88) 92),(R Z5072 u78 78),(R u92 (R u88 Z1026 88) 92),(R u92 (R u88 Z1026 88) 92)⟩,⟨(R u45 Z1905 45),(R Z5702 u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2750,(R Z7009 u95 95),Z2750,Z2750⟩⟩,⟨⟨Z257,Z3877,Z257,Z257⟩,⟨(R u88 Z1184 88),Z5208,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2081,Z6048,Z2081,Z2081⟩,⟨Z2854,(R Z7219 u95 95),Z2854,Z2854⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4632 u48 48) u112 112),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1360,(R (R Z5392 u48 48) u112 112),Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R (R Z6626 u95 95) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3134 109),(R Z7464 u95 95),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z688,(R (R Z4871 u48 48) u112 112),Z688,Z688⟩,⟨Z1590,Z5530,Z1590,Z1590⟩,⟨(R u49 Z2529 49),Z6874,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3378,(R Z7603 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R (R (R Z5097 u48 48) u78 78) u112 112),Z1070,Z1070⟩,⟨Z1979,Z5789,Z1979,Z1979⟩,⟨Z2777,Z7068,Z2777,Z2777⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4102 u48 48) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u96 (R u88 Z1241 88) 96),Z5247,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6140 u95 95),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2916,(R (R Z7264 u94 94) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z478,(R Z4752 u78 78),Z478,Z478⟩,⟨(R u96 (R u92 Z1444 92) 96),Z5420,(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 Z2325 109),Z6729,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3181,(R Z7492 u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4900,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,Z5573,Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R Z6908 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,(R Z7629 u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3800,Z159,Z159⟩,⟨Z1112,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1112,Z1112⟩,⟨Z1996,(R (R (R Z5829 u48 48) u112 112) u124 124),Z1996,Z1996⟩,⟨Z2809,(R Z7106 u128 128),Z2809,Z2809⟩⟩,⟨⟨Z333,Z4322,Z333,Z333⟩,⟨Z1287,(R (R Z5305 u48 48) u112 112),Z1287,Z1287⟩,⟨(R u43 Z2214 43),Z6388,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2979,Z7405,Z2979,Z2979⟩⟩,⟨⟨(R u43 Z519 43),Z4788,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1491,(R (R Z5459 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6795,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3235,(R Z7535 u94 94),Z3235,Z3235⟩⟩,⟨⟨Z929,(R (R Z4947 u48 48) u112 112),Z929,Z929⟩,⟨(R u107 Z1827 107),Z5600,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2646,Z6944,Z2646,Z2646⟩,⟨Z3521,Z7723,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7787 u94 94),(R u65 Z25 65)⟩,⟨Z993,(R (R Z5050 u48 48) u112 112),Z993,Z993⟩,⟨Z1880,(R Z5660 u124 124),Z1880,Z1880⟩,⟨(R u113 Z2712 113),(R Z6984 u95 95),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1162,(R (R (R Z5183 u48 48) u78 78) u112 112),Z1162,Z1162⟩,⟨Z2059,(R (R Z5868 u48 48) u112 112),Z2059,Z2059⟩,⟨Z2837,Z7198,Z2837,Z2837⟩⟩,⟨⟨(R u16 Z362 16),Z4470,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1333 u28 28),Z5348,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2242,(R Z6588 u94 94),Z2242,Z2242⟩,⟨(R Z3047 u124 124),(R Z7443 u128 128),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4830,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1541 u32 32),Z5509,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2516 113),(R Z6854 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,Z7582,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,Z7818,(R u1 Z43 1)⟩,⟨Z1031,(R Z5077 u78 78),Z1031,Z1031⟩,⟨(R u109 Z1931 109),Z5726,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2757,(R Z7014 u95 95),Z2757,Z2757⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1193,Z5220,Z1193,Z1193⟩,⟨Z2088,(R Z6070 u95 95),Z2088,Z2088⟩,⟨Z2867,(R Z7239 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4694 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1383 u28 28),(R (R Z5403 u48 48) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2312 45),Z6692,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3143 109),Z7474,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z750,Z4879,Z750,Z750⟩,⟨(R Z1594 u32 32),Z5538,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u113 Z2549 113),(R Z6883 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3388,(R Z7607 u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1089,(R Z5108 u78 78),Z1089,Z1089⟩,⟨Z1984,Z5798,Z1984,Z1984⟩,⟨Z2782,(R Z7074 u95 95),Z2782,Z2782⟩⟩,⟨⟨(R Z299 u78 78),(R Z4144 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u96 (R u88 Z1245 88) 96),(R (R Z5263 u48 48) u112 112),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨Z2176,Z6182,Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R (R Z7271 u95 95) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z489,(R Z4760 u78 78),Z489,Z489⟩,⟨(R u96 (R u92 Z1451 92) 96),Z5429,(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨Z2329,Z6742,Z2329,Z2329⟩,⟨Z3189,Z7497,Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R (R Z5579 u48 48) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2604 113),Z6913,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R Z7698 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z163,Z3817,Z163,Z163⟩,⟨(R Z1121 u24 24),(R Z5140 u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2020,(R (R Z5843 u48 48) u112 112),Z2020,Z2020⟩,⟨Z2817,(R Z7127 u128 128),Z2817,Z2817⟩⟩,⟨⟨Z341,(R (R Z4350 u48 48) u112 112),Z341,Z341⟩,⟨Z1302,(R Z5310 u124 124),Z1302,Z1302⟩,⟨(R u43 Z2225 43),(R Z6416 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2992,(R Z7410 u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4794 u48 48) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5477,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u49 Z2490 49),Z6803,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3258 u128 128),(R Z7540 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z933,(R (R Z4961 u48 48) u112 112),Z933,Z933⟩,⟨Z1840,Z5621,Z1840,Z1840⟩,⟨Z2652,(R Z6950 u94 94),Z2652,Z2652⟩,⟨Z3531,(R (R Z7770 u94 94) u95 95),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R (R (R Z7775 u94 94) u95 95) u128 128),(R u1 Z5 1)⟩,⟨Z959,(R (R Z5007 u48 48) u112 112),Z959,Z959⟩,⟨Z1853,(R (R Z5638 u48 48) u112 112),Z1853,Z1853⟩,⟨Z2677,Z6960,Z2677,Z2677⟩⟩,⟨⟨Z174,Z3825,Z174,Z174⟩,⟨Z1128,(R Z5147 u78 78),Z1128,Z1128⟩,⟨Z2043,(R (R Z5853 u48 48) u112 112),Z2043,Z2043⟩,⟨Z2822,(R Z7141 u94 94),Z2822,Z2822⟩⟩,⟨⟨Z347,(R (R Z4402 u48 48) u112 112),Z347,Z347⟩,⟨Z1312,Z5329,Z1312,Z1312⟩,⟨(R u107 Z2230 107),Z6430,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2997,Z7418,Z2997,Z2997⟩⟩,⟨⟨(R u107 Z557 107),Z4802,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1524,Z5492,Z1524,Z1524⟩,⟨(R u49 Z2505 49),Z6816,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3265,Z7547,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3606,(R Z7792 u94 94),(R u65 Z30 65)⟩,⟨Z1018,(R Z5061 u78 78),Z1018,Z1018⟩,⟨Z1885,(R (R Z5688 u48 48) u112 112),Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z7002 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R Z5188 u78 78),Z1167,Z1167⟩,⟨Z2072,Z6008,Z2072,Z2072⟩,⟨Z2842,(R Z7206 u94 94),Z2842,Z2842⟩⟩,⟨⟨Z380,(R (R Z4534 u48 48) u112 112),Z380,Z380⟩,⟨Z1342,Z5362,Z1342,Z1342⟩,⟨(R u43 Z2252 43),(R (R Z6598 u94 94) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3076 u28 28),(R Z7457 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4844 u48 48) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1583,(R Z5518 u124 124),Z1583,Z1583⟩,⟨Z2522,Z6863,Z2522,Z2522⟩,⟨Z3352,(R Z7587 u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R Z7839 u128 128),(R u65 Z64 65)⟩,⟨Z1042,(R (R Z5085 u78 78) u124 124),Z1042,Z1042⟩,⟨Z1959,Z5741,Z1959,Z1959⟩,⟨Z2768,(R Z7026 u128 128),Z2768,Z2768⟩⟩,⟨⟨Z272,Z3886,Z272,Z272⟩,⟨(R u96 (R u88 Z1232 88) 96),(R (R Z5230 u48 48) u112 112),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R Z2099 u112 112),(R Z6100 u128 128),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u88 Z2876 88),(R Z7247 u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z459,(R (R Z4708 u48 48) u112 112),Z459,Z459⟩,⟨(R u92 Z1390 92),(R (R Z5411 u48 48) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2317 109),(R Z6712 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3153,(R Z7482 u128 128),Z3153,Z3153⟩⟩,⟨⟨(R Z776 u95 95),Z4890,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5563 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z6897,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3418,(R Z7617 u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R Z5115 u78 78),Z1095,Z1095⟩,⟨Z1989,(R (R Z5810 u48 48) u112 112),Z1989,Z1989⟩,⟨Z2787,(R Z7081 u128 128),Z2787,Z2787⟩⟩,⟨⟨Z320,Z4262,Z320,Z320⟩,⟨Z1255,Z5281,Z1255,Z1255⟩,⟨Z2203,Z6336,Z2203,Z2203⟩,⟨Z2958,(R Z7289 u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z506 u78 78),Z4770,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1468,Z5443,Z1468,Z1468⟩,⟨(R u45 Z2339 45),(R Z6784 u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7517,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z904,Z4921,Z904,Z904⟩,⟨Z1781,(R Z5584 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z6935,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,(R Z7705 u95 95),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7779 u94 94),(R u1 Z18 1)⟩,⟨Z983,(R (R Z5024 u48 48) u112 112),Z983,Z983⟩,⟨Z1869,(R (R Z5645 u48 48) u112 112),Z1869,Z1869⟩,⟨Z2681,Z6965,Z2681,Z2681⟩⟩,⟨⟨Z189,Z3830,Z189,Z189⟩,⟨(R u88 Z1137 88),(R (R (R Z5167 u48 48) u78 78) u112 112),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2048,(R Z5857 u124 124),Z2048,Z2048⟩,⟨Z2830,(R Z7150 u95 95),Z2830,Z2830⟩⟩,⟨⟨Z352,Z4426,Z352,Z352⟩,⟨Z1316,Z5334,Z1316,Z1316⟩,⟨(R u107 Z2235 107),Z6440,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3005 43),(R Z7422 u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z589 u28 28),Z4814,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1528,(R (R (R Z5500 u48 48) u112 112) u124 124),Z1528,Z1528⟩,⟨(R u113 Z2509 113),Z6834,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3287 u32 32) u48 48),(R Z7560 u128 128),(R (R Z3287 u32 32) u48 48),(R (R Z3287 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R (R Z7796 u94 94) u128 128),Z35⟩,⟨(R u92 Z1023 92),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1889,(R (R (R Z5699 u48 48) u112 112) u124 124),Z1889,Z1889⟩,⟨Z2743,(R Z7006 u94 94),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1178 88),(R (R Z5203 u48 48) u112 112),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2076,Z6034,Z2076,Z2076⟩,⟨Z2848,(R Z7214 u128 128),Z2848,Z2848⟩⟩,⟨⟨(R u88 Z391 88),(R Z4542 u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u92 Z1349 92),Z5372,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2297 45),(R Z6616 u95 95),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 Z3108 45),(R Z7461 u95 95),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4854 u48 48) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1587,Z5526,Z1587,Z1587⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,(R Z7600 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R Z7850 u128 128),(R u65 Z68 65)⟩,⟨Z1065,(R Z5090 u78 78),Z1065,Z1065⟩,⟨Z1973,(R (R Z5746 u48 48) u112 112),Z1973,Z1973⟩,⟨Z2774,(R Z7033 u128 128),Z2774,Z2774⟩⟩,⟨⟨Z286,Z3998,Z286,Z286⟩,⟨(R u96 (R u88 Z1238 88) 96),Z5235,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6120,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2887 u128 128),(R Z7261 u94 94),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z472,Z4743,Z472,Z472⟩,⟨(R u96 (R u92 Z1440 92) 96),(R Z5415 u124 124),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u109 Z2322 109),Z6724,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3173,(R Z7487 u128 128),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4896 u48 48) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1756,Z5570,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6903,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,(R Z7626 u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1103,(R Z5125 u78 78),Z1103,Z1103⟩,⟨Z1993,Z5819,Z1993,Z1993⟩,⟨Z2796,(R Z7098 u94 94),Z2796,Z2796⟩⟩,⟨⟨Z328,(R (R Z4296 u48 48) u112 112),Z328,Z328⟩,⟨Z1279,(R (R Z5298 u48 48) u112 112),Z1279,Z1279⟩,⟨(R u43 Z2210 43),Z6350,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2968,(R Z7402 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R Z510 u78 78),Z4780,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1488,(R Z5451 u124 124),Z1488,Z1488⟩,⟨(R (R Z2381 u78 78) u112 112),Z6789,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3220,(R Z7532 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z908,Z4933,Z908,Z908⟩,⟨(R u107 Z1815 107),(R (R Z5593 u48 48) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2633,Z6941,Z2633,Z2633⟩,⟨Z3506,(R (R Z7711 u95 95) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7784 u94 94),(R u65 Z22 65)⟩,⟨Z988,(R (R Z5047 u48 48) u112 112),Z988,Z988⟩,⟨Z1876,Z5652,Z1876,Z1876⟩,⟨(R u49 Z2699 49),Z6969,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z193,Z3848,Z193,Z193⟩,⟨Z1159,(R Z5177 u78 78),Z1159,Z1159⟩,⟨Z2053,(R (R Z5865 u48 48) u112 112),Z2053,Z2053⟩,⟨Z2834,(R Z7194 u95 95),Z2834,Z2834⟩⟩,⟨⟨Z357,(R (R Z4452 u48 48) u112 112),Z357,Z357⟩,⟨Z1326,Z5340,Z1326,Z1326⟩,⟨(R u107 Z2239 107),(R (R Z6572 u94 94) u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),Z7439,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4821 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1538,Z5504,Z1538,Z1538⟩,⟨(R u113 Z2513 113),(R Z6851 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3321,(R Z7579 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R (R Z7814 u95 95) u128 128),(R u1 Z40 1)⟩,⟨(R u88 Z1027 88),(R Z5074 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1918 109),(R (R Z5720 u48 48) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,(R Z7010 u95 95),Z2754,Z2754⟩⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,⟨Z1186,Z5210,Z1186,Z1186⟩,⟨Z2082,Z6050,Z2082,Z2082⟩,⟨Z2857,Z7224,Z2857,Z2857⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4656 u48 48) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1371,(R Z5394 u124 124),Z1371,Z1371⟩,⟨(R u45 Z2307 45),(R (R Z6628 u95 95) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3137 109),(R Z7465 u95 95),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z696,Z4872,Z696,Z696⟩,⟨Z1591,Z5531,Z1591,Z1591⟩,⟨(R u49 Z2530 49),Z6875,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3380,(R (R Z7604 u94 94) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨Z1076,(R Z5102 u78 78),Z1076,Z1076⟩,⟨Z1981,(R (R Z5791 u48 48) u112 112),Z1981,Z1981⟩,⟨Z2778,Z7069,Z2778,Z2778⟩⟩,⟨⟨Z296,(R (R Z4103 u48 48) u112 112),Z296,Z296⟩,⟨(R u96 (R u88 Z1242 88) 96),(R (R Z5253 u48 48) u112 112),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6156,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7267 u95 95),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z480,(R Z4755 u78 78),Z480,Z480⟩,⟨(R u96 (R u92 Z1445 92) 96),Z5424,(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u109 Z2326 109),(R Z6730 u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3182,(R Z7493 u95 95),Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4901 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,(R Z5574 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R Z6909 u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,(R Z7631 u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3810,Z160,Z160⟩,⟨Z1113,(R Z5134 u78 78),Z1113,Z1113⟩,⟨Z1999,(R (R Z5830 u48 48) u112 112),Z1999,Z1999⟩,⟨Z2810,(R Z7120 u95 95),Z2810,Z2810⟩⟩,⟨⟨Z334,Z4326,Z334,Z334⟩,⟨Z1292,(R (R Z5306 u48 48) u112 112),Z1292,Z1292⟩,⟨(R u43 Z2216 43),Z6392,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2989,Z7406,Z2989,Z2989⟩⟩,⟨⟨(R u43 Z522 43),Z4790,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1509,Z5460,Z1509,Z1509⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6797 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3236,(R Z7536 u94 94),Z3236,Z3236⟩⟩,⟨⟨Z930,Z4948,Z930,Z930⟩,⟨(R u107 Z1828 107),(R (R Z5603 u48 48) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R Z6945 u128 128),Z2647,Z2647⟩,⟨Z3522,(R Z7726 u128 128),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3598,(R Z7788 u94 94),(R u65 Z26 65)⟩,⟨Z999,(R Z5057 u78 78),Z999,Z999⟩,⟨Z1881,Z5662,Z1881,Z1881⟩,⟨(R u113 Z2713 113),Z6986,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1163,(R (R (R (R Z5184 u48 48) u78 78) u112 112) u124 124),Z1163,Z1163⟩,⟨Z2061,(R Z5869 u124 124),Z2061,Z2061⟩,⟨Z2838,Z7199,Z2838,Z2838⟩⟩,⟨⟨(R u16 Z364 16),Z4472,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1335 92),(R Z5349 u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2245 43),(R Z6590 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3063,(R (R Z7453 u94 94) u95 95),Z3063,Z3063⟩⟩,⟨⟨(R u45 Z634 45),Z4831,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1542 u32 32),Z5510,(R Z1542 u32 32),(R Z1542 u32 32)⟩,⟨(R u113 Z2517 113),(R (R Z6855 u94 94) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3326,Z7583,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7822 u128 128),(R u1 Z44 1)⟩,⟨(R u92 (R u88 Z1032 88) 92),(R Z5079 u78 78),(R u92 (R u88 Z1032 88) 92),(R u92 (R u88 Z1032 88) 92)⟩,⟨Z1939,(R (R Z5727 u48 48) u112 112),Z1939,Z1939⟩,⟨Z2759,(R (R Z7015 u95 95) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨(R Z1200 u95 95),Z5221,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2091,(R Z6072 u95 95),Z2091,Z2091⟩,⟨Z2869,(R Z7240 u95 95),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4696 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1384 u28 28),(R Z5405 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3145 109),Z7475,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z761,Z4882,Z761,Z761⟩,⟨Z1678,Z5540,Z1678,Z1678⟩,⟨(R u113 Z2550 113),Z6884,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3390,(R Z7608 u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1090,(R (R (R Z5110 u48 48) u78 78) u112 112),Z1090,Z1090⟩,⟨Z1985,(R (R Z5802 u48 48) u112 112),Z1985,Z1985⟩,⟨Z2783,Z7075,Z2783,Z2783⟩⟩,⟨⟨Z300,(R (R (R Z4170 u48 48) u78 78) u112 112),Z300,Z300⟩,⟨(R u88 Z1246 88),Z5264,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2178,Z6298,Z2178,Z2178⟩,⟨Z2946,(R Z7277 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z495,(R (R (R Z4763 u48 48) u78 78) u112 112),Z495,Z495⟩,⟨(R u96 (R u92 Z1456 92) 96),Z5430,(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u45 Z2335 45),Z6751,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3201,(R Z7500 u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1777,(R (R Z5580 u48 48) u112 112),Z1777,Z1777⟩,⟨(R u113 Z2605 113),Z6915,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,(R Z7700 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3818,Z164,Z164⟩,⟨(R u88 Z1122 88),(R Z5142 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2021,(R (R (R Z5844 u48 48) u112 112) u124 124),Z2021,Z2021⟩,⟨Z2818,(R (R Z7137 u94 94) u95 95),Z2818,Z2818⟩⟩,⟨⟨Z343,(R (R Z4352 u48 48) u112 112),Z343,Z343⟩,⟨Z1304,(R (R Z5322 u48 48) u112 112),Z1304,Z1304⟩,⟨(R u107 Z2226 107),(R Z6418 u95 95),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2993 u124 124),Z7412,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4795,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5478 u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u49 Z2491 49),(R Z6809 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7541 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z934,Z4970,Z934,Z934⟩,⟨Z1841,(R Z5622 u124 124),Z1841,Z1841⟩,⟨Z2664,Z6953,Z2664,Z2664⟩,⟨Z3553,(R (R Z7771 u94 94) u95 95),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R Z7776 u94 94),(R u1 Z8 1)⟩,⟨Z960,Z5008,Z960,Z960⟩,⟨Z1856,Z5639,Z1856,Z1856⟩,⟨(R Z2678 u124 124),(R Z6962 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z185,Z3826,Z185,Z185⟩,⟨Z1131,(R (R (R Z5160 u48 48) u78 78) u112 112),Z1131,Z1131⟩,⟨Z2044,(R (R (R Z5854 u48 48) u112 112) u124 124),Z2044,Z2044⟩,⟨Z2823,(R Z7142 u94 94),Z2823,Z2823⟩⟩,⟨⟨Z349,(R (R Z4404 u48 48) u112 112),Z349,Z349⟩,⟨Z1313,Z5331,Z1313,Z1313⟩,⟨(R u107 Z2232 107),Z6434,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2998 u124 124),Z7419,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4804,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1525,Z5493,Z1525,Z1525⟩,⟨(R u113 Z2506 113),(R Z6817 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3266,Z7552,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3608,(R (R Z7793 u94 94) u128 128),(R u65 Z31 65)⟩,⟨(R u92 (R u88 Z1020 88) 92),(R Z5064 u78 78),(R u92 (R u88 Z1020 88) 92),(R u92 (R u88 Z1020 88) 92)⟩,⟨Z1886,(R (R Z5693 u48 48) u112 112),Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R Z7003 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3866,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1168,(R Z5189 u78 78),Z1168,Z1168⟩,⟨(R Z2073 u48 48),Z6016,(R Z2073 u48 48),(R Z2073 u48 48)⟩,⟨Z2843,Z7208,Z2843,Z2843⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4536 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,Z5365,Z1343,Z1343⟩,⟨(R u107 Z2270 107),(R (R Z6600 u94 94) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3077 u28 28),(R Z7458 u94 94),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨(R u109 Z664 109),Z4848,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1584,Z5521,Z1584,Z1584⟩,⟨(R u49 Z2523 49),Z6867,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3353,(R (R Z7597 u94 94) u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R Z7842 u128 128),(R u65 Z65 65)⟩,⟨Z1044,(R Z5086 u78 78),Z1044,Z1044⟩,⟨Z1962,(R (R Z5743 u48 48) u112 112),Z1962,Z1962⟩,⟨Z2769,Z7027,Z2769,Z2769⟩⟩,⟨⟨Z273,Z3890,Z273,Z273⟩,⟨(R u96 (R u88 Z1235 88) 96),Z5231,(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R Z2100 u112 112),Z6112,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u88 Z2879 88),(R (R Z7257 u94 94) u95 95),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z466,(R Z4733 u78 78),Z466,Z466⟩,⟨(R u92 Z1394 92),(R Z5412 u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2319 109),Z6716,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z7483,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z778 16),(R Z4891 u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1745,Z5565,Z1745,Z1745⟩,⟨(R u113 Z2555 113),Z6899,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3432,Z7619,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1100,(R Z5119 u78 78),Z1100,Z1100⟩,⟨Z1990,(R Z5811 u124 124),Z1990,Z1990⟩,⟨Z2790,(R Z7086 u94 94),Z2790,Z2790⟩⟩,⟨⟨Z321,Z4266,Z321,Z321⟩,⟨Z1258,(R Z5282 u124 124),Z1258,Z1258⟩,⟨Z2204,Z6340,Z2204,Z2204⟩,⟨Z2959,(R Z7292 u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z507 u78 78),Z4771,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1471,Z5446,Z1471,Z1471⟩,⟨(R u109 Z2360 109),(R Z6785 u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3209 u94 94),Z7518,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z905,Z4923,Z905,Z905⟩,⟨Z1782,Z5586,Z1782,Z1782⟩,⟨(R u113 Z2617 113),(R Z6937 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,(R Z7706 u95 95),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7781 u94 94) u128 128),(R u65 Z19 65)⟩,⟨Z984,(R (R Z5031 u48 48) u112 112),Z984,Z984⟩,⟨Z1870,(R (R Z5646 u48 48) u112 112),Z1870,Z1870⟩,⟨(R u49 Z2682 49),Z6966,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z190,Z3833,Z190,Z190⟩,⟨Z1140,(R Z5168 u78 78),Z1140,Z1140⟩,⟨Z2049,Z5858,Z2049,Z2049⟩,⟨Z2831,(R Z7166 u128 128),Z2831,Z2831⟩⟩,⟨⟨Z353,Z4428,Z353,Z353⟩,⟨Z1317,(R (R Z5335 u48 48) u112 112),Z1317,Z1317⟩,⟨(R u107 Z2236 107),Z6442,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R Z7435 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 Z599 92),Z4815,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1529,(R (R Z5501 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u113 Z2510 113),(R (R Z6848 u94 94) u95 95),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,(R Z7563 u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7798 u95 95),(R u1 Z36 1)⟩,⟨(R u92 Z1024 92),(R Z5069 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1890,(R (R Z5700 u48 48) u112 112),Z1890,Z1890⟩,⟨Z2748,(R Z7007 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1180 88),Z5204,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2078,Z6036,Z2078,Z2078⟩,⟨Z2851,Z7216,Z2851,Z2851⟩⟩,⟨⟨Z392,(R Z4544 u124 124),Z392,Z392⟩,⟨Z1353,Z5383,Z1353,Z1353⟩,⟨(R u45 Z2300 45),(R Z6620 u95 95),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3115 45),(R Z7462 u95 95),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z683 16),Z4868,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1588,(R (R Z5527 u48 48) u112 112),Z1588,Z1588⟩,⟨(R u49 Z2527 49),Z6872,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,(R Z7601 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R Z7851 u128 128),(R u65 Z69 65)⟩,⟨Z1067,(R Z5091 u78 78),Z1067,Z1067⟩,⟨Z1975,(R Z5747 u124 124),Z1975,Z1975⟩,⟨Z2775,Z7038,Z2775,Z2775⟩⟩,⟨⟨Z289,(R (R Z4032 u48 48) u112 112),Z289,Z289⟩,⟨(R u88 Z1239 88),(R (R Z5242 u48 48) u112 112),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6134 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,(R Z7262 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z475,(R (R Z4746 u48 48) u112 112),Z475,Z475⟩,⟨(R u92 Z1441 92),Z5418,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2323 109),Z6725,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,(R Z7488 u128 128),Z3176,Z3176⟩⟩,⟨⟨Z830,(R (R Z4897 u48 48) u112 112),Z830,Z830⟩,⟨Z1768,Z5571,Z1768,Z1768⟩,⟨Z2575,Z6904,Z2575,Z2575⟩,⟨Z3458,Z7627,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z151,Z3795,Z151,Z151⟩,⟨Z1104,(R Z5127 u78 78),Z1104,Z1104⟩,⟨Z1994,(R (R Z5823 u48 48) u112 112),Z1994,Z1994⟩,⟨Z2797,Z7103,Z2797,Z2797⟩⟩,⟨⟨Z330,Z4314,Z330,Z330⟩,⟨Z1281,(R (R Z5303 u48 48) u112 112),Z1281,Z1281⟩,⟨(R u43 Z2211 43),(R Z6368 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2971,(R Z7403 u95 95),Z2971,Z2971⟩⟩,⟨⟨(R Z511 u78 78),Z4783,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1489,Z5453,Z1489,Z1489⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6790,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3232,(R Z7533 u94 94),Z3232,Z3232⟩⟩,⟨⟨Z924,Z4938,Z924,Z924⟩,⟨(R u107 Z1818 107),Z5594,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2639,Z6942,Z2639,Z2639⟩,⟨Z3517,Z7718,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7785 u94 94),(R u65 Z23 65)⟩,⟨Z989,(R (R (R Z5048 u48 48) u112 112) u124 124),Z989,Z989⟩,⟨Z1877,(R (R Z5658 u48 48) u112 112),Z1877,Z1877⟩,⟨(R u49 Z2700 49),(R Z6970 u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1160,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1160,Z1160⟩,⟨Z2055,(R (R (R Z5866 u48 48) u112 112) u124 124),Z2055,Z2055⟩,⟨Z2835,Z7196,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z358 16),Z4454,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1327,Z5343,Z1327,Z1327⟩,⟨(R u107 Z2240 107),(R Z6582 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3044 107),Z7440,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z618,Z4822,Z618,Z618⟩,⟨Z1539,Z5505,Z1539,Z1539⟩,⟨(R u113 Z2514 113),(R Z6852 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3322,(R Z7580 u95 95),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R (R Z7816 u95 95) u128 128),(R u1 Z41 1)⟩,⟨(R u88 Z1028 88),(R Z5075 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 Z1925 109),Z5721,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2755,(R Z7011 u95 95),Z2755,Z2755⟩⟩,⟨⟨Z262,Z3879,Z262,Z262⟩,⟨Z1187,Z5211,Z1187,Z1187⟩,⟨Z2085,(R Z6066 u94 94),Z2085,Z2085⟩,⟨(R Z2865 u24 24),Z7225,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z406,(R (R Z4674 u48 48) u112 112),Z406,Z406⟩,⟨(R Z1381 u28 28),(R (R Z5398 u48 48) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2309 45),(R Z6672 u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3139 109),(R (R Z7467 u95 95) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z724,Z4876,Z724,Z724⟩,⟨Z1592,Z5535,Z1592,Z1592⟩,⟨(R u49 Z2531 49),Z6879,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3382,(R Z7605 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1077,(R Z5103 u78 78),Z1077,Z1077⟩,⟨Z1982,Z5792,Z1982,Z1982⟩,⟨Z2780,Z7071,Z2780,Z2780⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4104 u48 48) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1243 88),Z5256,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2155,Z6160,Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R Z7269 u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z484,(R Z4756 u78 78),Z484,Z484⟩,⟨(R u92 Z1447 92),(R (R Z5426 u48 48) u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2327 109),Z6733,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3183,Z7494,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4903,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,(R (R Z5577 u48 48) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2602 113),Z6910,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,(R Z7632 u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,⟨Z1114,(R (R Z5135 u78 78) u124 124),Z1114,Z1114⟩,⟨Z2006,(R (R Z5831 u48 48) u112 112),Z2006,Z2006⟩,⟨Z2815,Z7123,Z2815,Z2815⟩⟩,⟨⟨Z335,Z4328,Z335,Z335⟩,⟨Z1299,(R Z5307 u124 124),Z1299,Z1299⟩,⟨(R u43 Z2218 43),Z6406,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2990,Z7407,Z2990,Z2990⟩⟩,⟨⟨(R u43 Z531 43),Z4791,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1510,Z5463,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6798 u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3237,(R Z7537 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z931,Z4952,Z931,Z931⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨Z2648,Z6946,Z2648,Z2648⟩,⟨Z3524,(R Z7732 u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3601,(R Z7789 u94 94),(R u65 Z27 65)⟩,⟨Z1005,(R Z5058 u78 78),Z1005,Z1005⟩,⟨Z1882,(R (R Z5675 u48 48) u112 112),Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z6987,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R (R (R Z5185 u48 48) u78 78) u112 112),Z1164,Z1164⟩,⟨Z2062,Z5956,Z2062,Z2062⟩,⟨Z2839,Z7200,Z2839,Z2839⟩⟩,⟨⟨Z366,(R (R Z4494 u48 48) u112 112),Z366,Z366⟩,⟨(R u92 Z1336 92),Z5352,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2246 43),(R Z6592 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3073,(R Z7454 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4833 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1543 u32 32),Z5513,(R Z1543 u32 32),(R Z1543 u32 32)⟩,⟨(R u113 Z2518 113),(R Z6857 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R Z7829 u128 128),(R u1 Z45 1)⟩,⟨(R u92 (R u88 Z1033 88) 92),(R Z5081 u78 78),(R u92 (R u88 Z1033 88) 92),(R u92 (R u88 Z1033 88) 92)⟩,⟨Z1943,(R (R Z5733 u48 48) u112 112),Z1943,Z1943⟩,⟨Z2762,Z7017,Z2762,Z2762⟩⟩,⟨⟨Z269,Z3883,Z269,Z269⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5223,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z2094,Z6088,Z2094,Z2094⟩,⟨(R u88 Z2870 88),Z7243,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4700 u48 48) u112 112) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1385 u28 28),(R (R Z5408 u48 48) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2314 109),(R Z6697 u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3147 109),(R Z7478 u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z4884 u48 48) u112 112),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5541,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z6886,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3412,(R Z7609 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,(R Z5111 u78 78),Z1091,Z1091⟩,⟨Z1986,(R (R Z5807 u48 48) u112 112),Z1986,Z1986⟩,⟨Z2784,Z7077,Z2784,Z2784⟩⟩,⟨⟨Z308,(R (R (R Z4172 u48 48) u78 78) u112 112),Z308,Z308⟩,⟨(R u96 (R u88 Z1247 88) 96),(R Z5265 u124 124),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z2179,(R Z6314 u94 94),Z2179,Z2179⟩,⟨Z2949,Z7278,Z2949,Z2949⟩⟩,⟨⟨Z500,(R Z4764 u78 78),Z500,Z500⟩,⟨(R (R u92 Z1463 92) u124 124),Z5432,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u45 Z2336 45),(R Z6755 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3205 u128 128),(R Z7513 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1778,(R Z5581 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2612 113),(R Z6916 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3493,(R Z7701 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z165,Z3820,Z165,Z165⟩,⟨(R u88 Z1124 88),(R (R (R Z5143 u48 48) u78 78) u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2022,(R (R Z5846 u48 48) u112 112),Z2022,Z2022⟩,⟨Z2819,(R Z7138 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z344,Z4370,Z344,Z344⟩,⟨Z1305,(R Z5324 u124 124),Z1305,Z1305⟩,⟨(R u107 Z2227 107),(R Z6420 u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2994 u124 124),(R Z7414 u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4797,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z5483 u48 48) u112 112),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u49 Z2492 49),(R Z6810 u95 95),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7543 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z936,(R (R Z4974 u48 48) u112 112),Z936,Z936⟩,⟨Z1847,(R (R Z5627 u48 48) u112 112),Z1847,Z1847⟩,⟨Z2666,Z6954,Z2666,Z2666⟩,⟨Z3557,(R (R Z7772 u94 94) u95 95),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35017 ok35017)
