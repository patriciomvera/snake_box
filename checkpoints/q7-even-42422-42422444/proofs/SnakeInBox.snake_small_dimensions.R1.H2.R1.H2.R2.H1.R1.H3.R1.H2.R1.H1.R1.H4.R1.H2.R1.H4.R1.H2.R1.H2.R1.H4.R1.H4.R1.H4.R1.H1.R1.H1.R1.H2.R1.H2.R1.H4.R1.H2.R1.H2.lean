import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s21075 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119855827861590) (lf 155653) (lf 155653)) (node (lf 401447) (lf 8265096218100487585864) (lf 401447) (lf 401447)) (node (lf 62128917192781) (lf 6125039689778361270292) (lf 62128917192781) (lf 62128917192781)) (lf 3490073)) (node (node (lf 1155085) (lf 125352379449368) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 125351171489878) (lf 16040452263) (lf 16040452263)) (node (lf 6241869901) (lf 7010528444612839030810) (lf 6241869901) (lf 6241869901)) (lf 3473755)) (node (node (lf 46731190509587) (lf 837764095536480300) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819325087) (lf 5682272789415183171592) (lf 12819325087) (lf 12819325087)) (lf 7584145509) (lf 119855827861528)) (node (node (lf 6375612447) (lf 128649974825014) (lf 6375612447) (lf 6375612447)) (node (lf 5436416009) (lf 7305577262904345001996) (lf 5436416009) (lf 5436416009)) (lf 132507192090799) (lf 131950724382774))) (node (node (node (lf 1597575) (lf 123154362843232) (lf 1597575) (lf 1597575)) (node (lf 129204361715875) (lf 1080973869785677896) (lf 129204361715875) (lf 129204361715875)) (node (lf 132506252353737) (lf 6493947550754970746902) (lf 132506252353737) (lf 132506252353737)) (lf 3522861)) (node (node (lf 7527046280383705464964) (lf 8412553052910864777244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 1053962167626055770) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832803997) (lf 7010510435711887654948) (lf 14832803997) (lf 14832803997)) (lf 3441003)) (node (node (lf 84023517546408279781031942) (lf 918828890037256236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624206496) (lf 828750301493461000) (lf 106115624206496) (lf 106115624206496)) (lf 991345) (lf 918820095219302428)) (node (node (lf 14966841503) (lf 954865383637680186) (lf 14966841503) (lf 14966841503)) (node (lf 129207314768067) (lf 6125012663782550487052) (lf 129207314768067) (lf 129207314768067)) (lf 132507124760752) (lf 918839886428602432))) (node (node (node (lf 11074084997) (lf 131950455947366) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 8412724216084984234060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726246480931749908) (lf 828755799991205910) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3408193)) (node (node (lf 1695903) (lf 8265060165114212745244) (lf 1695903) (lf 1695903)) (node (lf 1396149973036711974) (lf 128650914381926) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1585320401457348640) (lf 909828290939273254) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3408249)) (node (node (lf 120407194837147) (lf 1080958476085936172) (lf 120407194837147) (lf 120407194837147)) (node (lf 112713432342723) (lf 7674593206973476683784) (lf 112713432342723) (lf 112713432342723)) (lf 130857723322538) (lf 94567328563244)) (node (node (lf 123708011454609) (lf 1080966173204283450) (lf 123708011454609) (lf 123708011454609)) (node (lf 130306155323595) (lf 7010501415318493364236) (lf 130306155323595) (lf 130306155323595)) (lf 761917) (lf 981894679258415176))) (node (node (node (lf 1630343) (lf 94566053412888) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 8412697198885266473044) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 828750302701420570) (lf 52232909840411) (lf 52232909840411)) (lf 3178833)) (node (node (lf 14026940557) (lf 8855446047466539712540) (lf 14026940557) (lf 14026940557)) (node (lf 12550750362) (lf 101166881873968) (lf 12550750362) (lf 12550750362)) (node (lf 1876069) (lf 7305766433879904206896) (lf 1876069) (lf 1876069)) (lf 9328574471)) (node (node (lf 18143888187405) (lf 1026937269984591926) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 7674728314962298044424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726093) (lf 94567329103916)) (node (node (lf 15369281699) (lf 105561170034752) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 936849886958714892) (lf 6375989323) (lf 6375989323)) (lf 3178761) (lf 1053954472319729740)))) (node (node (node (node (lf 548875) (lf 128652189450326) (lf 548875) (lf 548875)) (node (lf 303113) (lf 8634058121173113978952) (lf 303113) (lf 303113)) (node (lf 101553901350691461298487312) (lf 7453205263087864905748) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3375389)) (node (node (lf 42333143932933) (lf 131949449314328) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288702993) (lf 128650914381910) (lf 3288702993) (lf 3288702993)) (node (lf 6510321693) (lf 7674701303260138422298) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 83418980732527781374738436) (lf 864785693300752428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356162593) (lf 7231799291609604079624) (lf 35738356162593) (lf 35738356162593)) (lf 7584145481) (lf 6845300747)) (node (node (lf 4228112407) (lf 128650914381878) (lf 4228112407) (lf 4228112407)) (node (lf 14027399305) (lf 8781316788803793485836) (lf 14027399305) (lf 14027399305)) (lf 16040943791) (lf 954865384644313146))) (node (node (node (lf 1335443) (lf 1080987065200279648) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 954875278034370636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8265082710607389065360) (lf 6272613643467817746454) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3424567)) (node (node (lf 1187979) (lf 8043645193033766928412) (lf 1187979) (lf 1187979)) (node (lf 8855301943827497320592) (lf 1026943868396666976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332690034775) (lf 7010555471708161441828) (lf 53332690034775) (lf 53332690034775)) (lf 3162479)) (node (node (lf 10604437638) (lf 8634031084182186917932) (lf 10604437638) (lf 10604437638)) (node (lf 5033746499) (lf 8191075019440519381000) (lf 5033746499) (lf 5033746499)) (lf 59930565173323) (lf 85771235803164)) (node (node (lf 35736342749209) (lf 8634058113476532584506) (lf 35736342749209) (lf 35736342749209)) (node (lf 8634058123378647646346) (lf 7010456379322219577356) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 811059) (lf 1026926277485690944))) (node (node (node (lf 13221601413) (lf 8053899275) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1026932872072429644) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295802005) (lf 855785094336987158) (lf 14295802005) (lf 14295802005)) (lf 3547567)) (node (node (lf 1140957193) (lf 918820093944234012) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 720652914447876108) (lf 1531963) (lf 1531963)) (node (lf 15101321425) (lf 7674728331454972461094) (lf 15101321425) (lf 15101321425)) (lf 3539321)) (node (node (lf 120409073901723) (lf 1080958476622889004) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377182403) (lf 7453250292487068925960) (lf 125908377182403) (lf 125908377182403)) (lf 7584194667) (lf 918828891312324652)) (node (node (lf 8265006124671624773776) (lf 8043699256020504772672) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 130306155323533) (lf 828753600296828940) (lf 130306155323533) (lf 130306155323533)) (lf 1958111) (lf 1080973870792310856))) (node (node (node (lf 900799099506311300) (lf 1026926274868150296) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 1008922872817385556) (lf 4228243499) (lf 4228243499)) (node (lf 104576584825607806998102042) (lf 7453205266386399789082) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3391829)) (node (node (lf 11879587985) (lf 8855464061865049227292) (lf 11879587985) (lf 11879587985)) (node (lf 4362575917) (lf 5682227753418909384712) (lf 4362575917) (lf 4362575917)) (node (lf 6778560549) (lf 936857586492899398) (lf 6778560549) (lf 6778560549)) (lf 85770966892568)) (node (node (lf 85837127663781805736230924) (lf 125351037157430) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 109964519030918) (lf 8191246156226359771144) (lf 109964519030918) (lf 109964519030918)) (lf 16175177901) (lf 112159514787894)) (node (node (lf 1026915284114751620) (lf 8855446067257749012544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 5903633724897170210836) (lf 14027448523) (lf 14027448523)) (lf 3244301) (lf 116557292945492)))) (node (node (node (node (lf 1106053) (lf 1008926172627337306) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 1026930673049174088) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573321) (lf 7453250299084138692628) (lf 123709085573321) (lf 123709085573321)) (lf 3522845)) (node (node (lf 81000833945388945089052676) (lf 774704904660156444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703057) (lf 1008926171352268890) (lf 7583703057) (lf 7583703057)) (node (lf 15101305051) (lf 7453250305681208459296) (lf 15101305051) (lf 15101305051)) (lf 3514795)) (node (node (lf 14295474325) (lf 8043681230626878980140) (lf 14295474325) (lf 14295474325)) (node (lf 1441187619047604256) (lf 5903651732698609958920) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 843849) (lf 9060679704)) (node (node (lf 10805829783) (lf 864793391090106426) (lf 10805829783) (lf 10805829783)) (node (lf 50032947060803) (lf 6124994649384040972300) (lf 50032947060803) (lf 50032947060803)) (lf 7583965233) (lf 981886982677020730))) (node (node (node (lf 872488965) (lf 125351171489803) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1026932871938097228) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 6125057705276382412822) (lf 5839167571) (lf 5839167571)) (lf 3391803)) (node (node (lf 1695889) (lf 864776898415689756) (lf 1695889) (lf 1695889)) (node (lf 3959840803) (lf 1080987063925211232) (lf 3959840803) (lf 3959840803)) (node (lf 15101321423) (lf 8191246171619522560036) (lf 15101321423) (lf 15101321423)) (lf 3482023)) (node (node (lf 18143619751945) (lf 8412697176895033917484) (lf 18143619751945) (lf 18143619751945)) (node (lf 111063963566275) (lf 828752500516749320) (lf 111063963566275) (lf 111063963566275)) (lf 109412288176133265261609002) (lf 1026906486276390940)) (node (node (lf 53330676293657) (lf 1008908579166224442) (lf 53330676293657) (lf 53330676293657)) (node (lf 59928820162635) (lf 6272613637970259607564) (lf 59928820162635) (lf 59928820162635)) (lf 958549) (lf 105562176946240))) (node (node (node (lf 1105927) (lf 128652189565034) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 1053954470105104460) (lf 130304007577765) (lf 130304007577765)) (node (lf 1540278906820018198) (lf 999900282413105174) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3227975)) (node (node (lf 2214731785) (lf 954848890963263516) (lf 2214731785) (lf 2214731785)) (node (lf 94905178124558541550665754) (lf 765696606900404250) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 7231916403891613597738) (lf 15101304993) (lf 15101304993)) (lf 3391869)) (node (node (lf 8043618172539944263818) (lf 1053947873035026486) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111478853765) (lf 855785093397463048) (lf 117111478853765) (lf 117111478853765)) (lf 7584194661) (lf 981879286095626284)) (node (node (lf 2886000675) (lf 918839885153534016) (lf 2886000675) (lf 2886000675)) (node (lf 8707800064226900869260) (lf 6494019602851450667020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15973728446) (lf 954875280517398604))) (node (node (node (lf 106507) (lf 1080976068271767576) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1026937271326900308) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 828752501724708890) (lf 122610245001371) (lf 122610245001371)) (lf 3539285)) (node (node (lf 1812111379) (lf 1053928082765594652) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 7305541231908302716936) (lf 35738356244535) (lf 35738356244535)) (lf 15839568036) (lf 102263641554968)) (node (node (lf 720662262378037388) (lf 1053962166686400566) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120453701) (lf 5903624713299868942348) (lf 44535120453701) (lf 44535120453701)) (lf 8855504637150434525356) (lf 119855827861558)) (node (node (lf 95668720124038) (lf 1026926276210622528) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966972619) (lf 7010438369321756573716) (lf 14966972619) (lf 14966972619)) (lf 3260687) (lf 1026937272333533268)))) (node (node (node (node (lf 1597573) (lf 1080983766665396314) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1080973869248725064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178579145) (lf 5903651740395191353366) (lf 132505178579145) (lf 132505178579145)) (lf 3195179)) (node (node (lf 112710479126669) (lf 1053928081825644572) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607919) (lf 1026940569861783642) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305045) (lf 999900283084193824) (lf 15101305045) (lf 15101305045)) (lf 3457381)) (node (node (lf 47830836387863) (lf 8412634126500250615852) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691323553) (lf 7010456377123196321800) (lf 106115691323553) (lf 106115691323553)) (lf 8121000009) (lf 85771235541020)) (node (node (lf 12819095707) (lf 918836585410691130) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 7453160222693544607756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507057660081) (lf 102263910350906))) (node (node (node (lf 4630683653) (lf 125353386246244) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 8412697194487219961932) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 828753600967917590) (lf 1744981) (lf 1744981)) (lf 3522875)) (node (node (lf 1302663) (lf 900805694226759708) (lf 1302663) (lf 1302663)) (node (lf 1507476) (lf 8855491123045232099428) (lf 1507476) (lf 1507476)) (node (lf 1008928926708908190) (lf 7453250308979743342630) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506547)) (node (node (lf 50031738724379) (lf 1026915279886385196) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 6494001586253917896712) (lf 55530505183301) (lf 55530505183301)) (lf 131407546245291) (lf 1080949681804935196)) (node (node (lf 123708011454623) (lf 1053944574500454458) (lf 123708011454623) (lf 123708011454623)) (node (lf 100344827939109294114947084) (lf 7305631306099873546252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1007675) (lf 109960223178824))) (node (node (node (lf 581639) (lf 85769960259608) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1053954471044661324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1736904) (lf 7674755344256643710998) (lf 1736904) (lf 1736904)) (lf 3391821)) (node (node (lf 5436219409) (lf 8855419025868775440412) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 855775196920397862) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 7453367404769078444074) (lf 6913040483) (lf 6913040483)) (lf 3506557)) (node (node (lf 18143888236565) (lf 109959216431158) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 999900281473581064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693613) (lf 94567328956460)) (node (node (lf 1351717) (lf 954868680964603968) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 828759097855049740) (lf 5436465227) (lf 5436465227)) (lf 3350935) (lf 1026932874287022156))) (node (node (node (lf 1155211) (lf 119854821228568) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 1053958869091172436) (lf 11745452199) (lf 11745452199)) (node (lf 120960977551514) (lf 7010510430214329516058) (lf 120960977551514) (lf 120960977551514)) (lf 3490135)) (node (node (lf 10403094675) (lf 1080958476085542956) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 7231790284410349322248) (lf 12953575611) (lf 12953575611)) (lf 7449927751) (lf 112159514787864)) (node (node (lf 990879889489035404) (lf 123153356161078) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4899528713) (lf 6493920523659648335884) (lf 4899528713) (lf 4899528713)) (lf 110620845065368920025317422) (lf 6845546507)) (node (node (lf 3288653861) (lf 1080969471739166784) (lf 3288653861) (lf 3288653861)) (node (lf 16040845519) (lf 6272586620770541846548) (lf 16040845519) (lf 16040845519)) (lf 3162391) (lf 1053958870366240852))))) (node (node (node (node (node (lf 548869) (lf 119856096297046) (lf 548869) (lf 548869)) (node (lf 319497) (lf 1053952271081717832) (lf 319497) (lf 319497)) (node (lf 62128917192777) (lf 6272613642368306118676) (lf 62128917192777) (lf 62128917192777)) (lf 3522841)) (node (node (lf 24740957921293) (lf 131948912361496) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583343) (lf 125352379449430) (lf 16040583343) (lf 16040583343)) (node (lf 6241869853) (lf 7453250302382673575962) (lf 6241869853) (lf 6241869853)) (lf 3490139)) (node (node (lf 46731190542357) (lf 8855274919476792344620) (lf 46731190542357) (lf 46731190542357)) (node (lf 864796144299262110) (lf 6272568599774962565128) (lf 864796144299262110) (lf 864796144299262110)) (lf 8121016421) (lf 119856096296984)) (node (node (lf 2080595991) (lf 131948912361526) (lf 2080595991) (lf 2080595991)) (node (lf 13490512009) (lf 7453151215494289850380) (lf 13490512009) (lf 13490512009)) (lf 16175194319) (lf 9060679734))) (node (node (node (lf 1204363) (lf 123152148201483) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 8043735291414593568844) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085524113) (lf 828747003898052630) (lf 123709085524113) (lf 123709085524113)) (lf 3178801)) (node (node (lf 7527046286980976582794) (lf 837755299443458076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 1080983765390327898) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832738461) (lf 6494019616045590200356) (lf 14832738461) (lf 14832738461)) (lf 3457387)) (node (node (lf 86871553228934) (lf 954857684774584364) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115221553312) (lf 7231844327605877866504) (lf 106115221553312) (lf 106115221553312)) (lf 925769) (lf 954848891969896476)) (node (node (lf 8191210140627843104918) (lf 1026922976333447226) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8043708269824413548682) (lf 6272586616372495335436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132506990543024) (lf 954868683447631936))) (node (node (node (lf 13221568645) (lf 131948912361483) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 1008918473562914892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308438262509764628) (lf 7453250300183650320406) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3440961)) (node (node (lf 1695919) (lf 8412634117704157593628) (lf 1695919) (lf 1695919)) (node (lf 1396149973036711958) (lf 131949449314406) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1585320401323032608) (lf 7305766428382346068006) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424633)) (node (node (lf 102814874558611) (lf 94566053888044) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111478853827) (lf 6494019600652427411464) (lf 117111478853827) (lf 117111478853827)) (lf 1071986469458493610) (lf 837764098019508268)) (node (node (lf 864779649745649808) (lf 8043681241621995257920) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 121510062301381) (lf 7453223273088327909388) (lf 121510062301381) (lf 121510062301381)) (lf 14020074998952721350716) (lf 1026930675263766600))) (node (node (node (lf 79791760533807327459983364) (lf 128649974431768) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 981901273845153876) (lf 4228259887) (lf 4228259887)) (node (lf 104576584825608357357961290) (lf 7010483408616565243930) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244369)) (node (node (lf 10805715081) (lf 1008892086491807772) (lf 10805715081) (lf 10805715081)) (node (lf 4362575931) (lf 101166881923120) (lf 4362575931) (lf 4362575931)) (node (lf 7315693667) (lf 891820490707484740) (lf 7315693667) (lf 7315693667)) (lf 9060532235)) (node (node (lf 85837127663781805736280084) (lf 116555078336566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848774) (lf 8191237149027105013768) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906726061) (lf 102263909990454)) (node (node (lf 11611185285) (lf 8412697187890150195264) (lf 11611185285) (lf 11611185285)) (node (lf 6375989319) (lf 7453340366678639755276) (lf 6375989319) (lf 6375989319)) (lf 3260681) (lf 1080976070084001868)))) (node (node (node (node (lf 286739) (lf 131950455947350) (lf 286739) (lf 286739)) (node (lf 401417) (lf 8855419050058031251528) (lf 401417) (lf 401417)) (node (lf 101553901350691461298454544) (lf 8191075026037589147668) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3391773)) (node (node (lf 42334217674757) (lf 6862963500321660567580) (lf 42334217674757) (lf 42334217674757)) (node (lf 7583703085) (lf 131949449314390) (lf 7583703085) (lf 7583703085)) (node (lf 6241820749) (lf 6272631663363885400096) (lf 6241820749) (lf 6241820749)) (lf 3375457)) (node (node (lf 10537312403) (lf 8855301941074556616748) (lf 10537312403) (lf 10537312403)) (node (lf 1441187619047702576) (lf 7305586267904576503816) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 925799) (lf 9328967704)) (node (node (lf 6375596055) (lf 131949449314358) (lf 6375596055) (lf 6375596055)) (node (lf 936859236700815496) (lf 5682272791614206427148) (lf 936859236700815496) (lf 936859236700815496)) (lf 1080995317913600174) (lf 954865384912748602))) (node (node (node (lf 1597587) (lf 123154362990688) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810634) (lf 8634031101774372962380) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8855378520966094717072) (lf 828750302432985110) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3506487)) (node (node (lf 1187975) (lf 8412580074508629049372) (lf 1187975) (lf 1187975)) (node (lf 1080969475564880016) (lf 1080987063388258400) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12913153249393488019486) (lf 882806693040783396) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3285391)) (node (node (lf 18143619768341) (lf 954857687056285740) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 6125057697579801018376) (lf 13356277955) (lf 13356277955)) (lf 59930565173291) (lf 981870489734168604)) (node (node (lf 35736342732825) (lf 981886981401952314) (lf 35736342732825) (lf 35736342732825)) (node (lf 8634058124478159274122) (lf 7231817308207136849932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13651140117477859147826) (lf 105562176798784))) (node (node (node (lf 11074183301) (lf 9329115238) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 8634103159368411021388) (lf 130304007577771) (lf 130304007577771)) (node (lf 120960574849172) (lf 882806692101259286) (lf 120960574849172) (lf 120960574849172)) (lf 3195205)) (node (node (lf 2214731789) (lf 8043735265026314502172) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 747674512212148236) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 7674737338654227218470) (lf 15101321377) (lf 15101321377)) (lf 3187075)) (node (node (lf 120409073868947) (lf 1053944574500094006) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747322053) (lf 828759097586614280) (lf 117111747322053) (lf 117111747322053)) (lf 7315742821) (lf 954857688331354156)) (node (node (lf 1008911880453079184) (lf 8412634137495366893632) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 121509793800333) (lf 7010510422517748121612) (lf 121509793800333) (lf 121509793800333)) (lf 1958079) (lf 109960223457352))) (node (node (node (lf 109960357789828) (lf 105561169854488) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 1026937270118940756) (lf 4228243495) (lf 4228243495)) (node (lf 122610379350219) (lf 6125057707475405668378) (lf 122610379350219) (lf 122610379350219)) (lf 3424597)) (node (node (lf 14027071633) (lf 1026906485001322524) (lf 14027071633) (lf 14027071633)) (node (lf 4362575901) (lf 5903588682303826657288) (lf 4362575901) (lf 4362575901)) (node (lf 107598678076771388835266596) (lf 999907981276201030) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 85771235328024)) (node (node (lf 88521223397525) (lf 128649974693942) (lf 88521223397525) (lf 88521223397525)) (node (lf 113263121064070) (lf 8781541966586139164680) (lf 113263121064070) (lf 113263121064070)) (lf 15906676941) (lf 116557292929078)) (node (node (lf 3691307043) (lf 1008911877701107776) (lf 3691307043) (lf 3691307043)) (node (lf 14966989007) (lf 6124994653782087483412) (lf 14966989007) (lf 14966989007)) (lf 3162383) (lf 981901276059746388)))) (node (node (node (node (lf 1138821) (lf 1026940571136852058) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 8855464086054305038408) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595529) (lf 7305793440084505690132) (lf 132505178595529) (lf 132505178595529)) (lf 3244321)) (node (node (lf 81000834017446539126980612) (lf 774704905868115996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 1026940568653824090) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832853205) (lf 828759099197227040) (lf 14832853205) (lf 14832853205)) (lf 3309923)) (node (node (lf 14295408773) (lf 900814490319781932) (lf 14295408773) (lf 14295408773)) (node (lf 1441187618913386528) (lf 6051225685288554807304) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 8121098341) (lf 9329115160)) (node (node (lf 12819112095) (lf 900822186901176378) (lf 12819112095) (lf 12819112095)) (node (lf 58829040083011) (lf 6272568601973985820684) (lf 58829040083011) (lf 58829040083011)) (lf 132507192107217) (lf 1008908580441292858))) (node (node (node (lf 1409359877) (lf 125353654534244) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 1080976068271849548) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 6272631657866327261206) (lf 6107603027) (lf 6107603027)) (lf 3440955)) (node (node (lf 1302667) (lf 7822320292945868685340) (lf 1302667) (lf 1302667)) (node (lf 3959840787) (lf 1053967664244637796) (lf 3959840787) (lf 3959840787)) (node (lf 15101321375) (lf 6494019617145101828134) (lf 15101321375) (lf 15101321375)) (lf 3359091)) (node (node (lf 1261025489527685140) (lf 981879284820557868) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1613893) (lf 7010501413119470108680) (lf 1613893) (lf 1613893)) (lf 109412288176133265261412394) (lf 85770967498780)) (node (node (lf 87045020344130017658339344) (lf 1026922976467779642) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535388921869) (lf 828750301761896460) (lf 44535388921869) (lf 44535388921869)) (lf 25233924212) (lf 105562445381696))) (node (node (node (lf 73735) (lf 131950456012912) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 1080976068271980620) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101239497) (lf 1071957876451164182) (lf 15101239497) (lf 15101239497)) (lf 3260743)) (node (node (lf 3288473609) (lf 85769960734748) (lf 3288473609) (lf 3288473609)) (node (lf 94905178124558541550600218) (lf 747685507328426016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890896033) (lf 909828291207708714) (lf 123709890896033) (lf 123709890896033)) (lf 3416479)) (node (node (lf 8043618171440365453450) (lf 105561169854518) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571875973) (lf 882806691161735176) (lf 125907571875973) (lf 125907571875973)) (lf 7584194637) (lf 1008900883859898412)) (node (node (lf 11208532131) (lf 954868679890862144) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132620) (lf 828755799320117260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195139) (lf 981896878013235276))) (node (node (node (lf 221195) (lf 112158239719448) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1053958868151615572) (lf 11879702695) (lf 11879702695)) (node (lf 122060556427466) (lf 7010501423015074758682) (lf 122060556427466) (lf 122060556427466)) (lf 3359063)) (node (node (lf 1812127763) (lf 1080949680529866780) (lf 1812127763) (lf 1812127763)) (node (lf 11732412989545260630046) (lf 5534689829625983565832) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369535652) (lf 102263909990424)) (node (node (lf 990879889489084564) (lf 119854821228598) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4899528773) (lf 6051198665889813790732) (lf 4899528773) (lf 4899528773)) (lf 1957999) (lf 119856096297014)) (node (node (lf 11208507526) (lf 1080969471202213952) (lf 11208507526) (lf 11208507526)) (node (lf 16040714443) (lf 8191029990041315360788) (lf 16040714443) (lf 16040714443)) (lf 3293455) (lf 1026937272601968724)))) (node (node (node (node (lf 1138823) (lf 119855828107354) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 109959216676936) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724066449) (lf 6051225692985136201750) (lf 114912724066449) (lf 114912724066449)) (lf 3326251)) (node (node (lf 112711552966797) (lf 85769960472604) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 1053962166686498906) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305037) (lf 6272640672762163413028) (lf 15101305037) (lf 15101305037)) (lf 3506533)) (node (node (lf 47832447000599) (lf 918828888829296684) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288670369) (lf 7305604282303086018568) (lf 106115288670369) (lf 106115288670369)) (lf 991333) (lf 837755301926486044)) (node (node (lf 14966579355) (lf 918836586618650682) (lf 14966579355) (lf 14966579355)) (node (lf 113813212455107) (lf 7674521151578461880332) (lf 113813212455107) (lf 113813212455107)) (lf 132507124990160) (lf 1053944576715079738))) (node (node (node (lf 4630814725) (lf 125353654681700) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 981896875798642764) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262509879364) (lf 7010510428015306260502) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3277119)) (node (node (lf 1433735) (lf 8633977032190565351452) (lf 1433735) (lf 1433735)) (node (lf 1343636) (lf 1053967665184194660) (lf 1343636) (lf 1343636)) (node (lf 1843297) (lf 828759099599880230) (lf 1843297) (lf 1843297)) (lf 3539315)) (node (node (lf 85232590831888008332066826) (lf 8634103141776224976940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 828753600028393480) (lf 55531042054213) (lf 55531042054213)) (lf 130307900137643) (lf 85770967646236)) (node (node (lf 106113677893777) (lf 1080966172667330618) (lf 106113677893777) (lf 106113677893777)) (node (lf 100344827939107644646129676) (lf 7453205258689818394636) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1007709) (lf 981894675969933319))) (node (node (node (lf 1122439) (lf 918828887084204056) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 1080976068808933452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1835208) (lf 6125039693076896153626) (lf 1835208) (lf 1835208)) (lf 3457357)) (node (node (lf 9731940489) (lf 981870488727535644) (lf 9731940489) (lf 9731940489)) (node (lf 12752216234) (lf 891803993939427366) (lf 12752216234) (lf 12752216234)) (node (lf 7181475939) (lf 882806693846089776) (lf 7181475939) (lf 7181475939)) (lf 3539325)) (node (node (lf 18143888236557) (lf 1026932871938015286) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 7305766411889671651336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315497005) (lf 1053936880133685292)) (node (node (lf 6778363941) (lf 954868682172563520) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 7010555458514021908492) (lf 5436465223) (lf 5436465223)) (lf 3514795) (lf 1026932874555457612))) (node (node (node (lf 1269899) (lf 123152148201496) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1080980466855444564) (lf 12819226795) (lf 12819226795)) (node (lf 1810525) (lf 7674593216869081333786) (lf 1810525) (lf 1810525)) (lf 3359067)) (node (node (lf 10403111059) (lf 94566053494828) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 7305577260705321746440) (lf 12953575599) (lf 12953575599)) (lf 7449927719) (lf 116557292929048)) (node (node (lf 1302559) (lf 125351171489846) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 828743704692031500) (lf 5436416069) (lf 5436416069)) (lf 13503521126143398363182) (lf 128651921014838)) (node (node (lf 2617548809) (lf 8043699260418551283784) (lf 2617548809) (lf 2617548809)) (node (lf 1712209) (lf 828747003763834900) (lf 1712209) (lf 1712209)) (lf 3227927) (lf 1080980468130512980))))) (node (node (node (node (node (lf 155659) (lf 9060532310) (lf 155659) (lf 155659)) (node (lf 3288637449) (lf 8265123239698251857992) (lf 3288637449) (lf 3288637449)) (node (lf 101553310987325458780586000) (lf 828750302298767380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162395)) (node (node (lf 42334217707533) (lf 8053899288) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 131948912361558) (lf 1450033) (lf 1450033)) (node (lf 6510321749) (lf 7674611231267590848538) (lf 6510321749) (lf 6510321749)) (lf 3539291)) (node (node (lf 46731190509573) (lf 837764096744439852) (lf 46731190509573) (lf 46731190509573)) (node (lf 1581121) (lf 828744803935240200) (lf 1581121) (lf 1581121)) (lf 843877) (lf 125353654517784)) (node (node (lf 4228112411) (lf 8053899318) (lf 4228112411) (lf 4228112411)) (node (lf 14027399365) (lf 7674512144379207122956) (lf 14027399365) (lf 14027399365)) (lf 16175194287) (lf 9329115190))) (node (node (node (lf 1335435) (lf 123154631278688) (lf 1335435) (lf 1335435)) (node (lf 129205167022243) (lf 8265096220299510841420) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178546321) (lf 7010456384819777716246) (lf 132505178546321) (lf 132505178546321)) (lf 3359031)) (node (node (lf 7527046286980775231620) (lf 837755300651417628) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 1026943867188707424) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8265136760400524181660) (lf 7010528450110397169700) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506539)) (node (node (lf 86871553228934) (lf 8412670155297269645356) (lf 86871553228934) (lf 86871553228934)) (node (lf 1597507) (lf 7305631303900850290696) (lf 1597507) (lf 1597507)) (lf 991305) (lf 954848892238331932)) (node (node (lf 1318945) (lf 102262635151418) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 6493947545257412608012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1007699) (lf 105562176667712))) (node (node (node (lf 10000375941) (lf 131950724382822) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 8855446073854818779212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832804037) (lf 828759098526138390) (lf 14832804037) (lf 14832804037)) (lf 3506497)) (node (node (lf 7600842271574581133446) (lf 918820092736274460) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1396146124410372118) (lf 1080992561483350122) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15101321437) (lf 7453340380972290916390) (lf 15101321437) (lf 15101321437)) (lf 3449251)) (node (node (lf 120407060603027) (lf 8855491092258906521644) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571876035) (lf 7010528434717234380808) (lf 125907571876035) (lf 125907571876035)) (lf 129758144315562) (lf 864785695783780396)) (node (node (lf 1008894837821505680) (lf 8633977051981774651456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 130306155323589) (lf 6272640659568023879692) (lf 130306155323589) (lf 130306155323589)) (lf 1941725) (lf 1026930675532202056))) (node (node (node (lf 79174032212100) (lf 8053506072) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 981901275053113428) (lf 7449485359) (lf 7449485359)) (node (lf 104576584825608357357961242) (lf 7231844337501482516506) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3342673)) (node (node (lf 11879456905) (lf 1026906483793362972) (lf 11879456905) (lf 11879456905)) (node (lf 4094124077) (lf 5460866824533992112136) (lf 4094124077) (lf 4094124077)) (node (lf 6778806341) (lf 909834889216999492) (lf 6778806341) (lf 6778806341)) (lf 9329115143)) (node (node (lf 85837127663781805736280076) (lf 1053958868151468086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113812943986883) (lf 7453376393276635529224) (lf 113812943986883) (lf 113812943986883)) (lf 16175177957) (lf 109960223064118)) (node (node (lf 15369347237) (lf 981890279936835648) (lf 15369347237) (lf 15369347237)) (node (lf 7449731143) (lf 7305793435686459179020) (lf 7449731143) (lf 7449731143)) (lf 3178765) (lf 112159246712908)))) (node (node (node (node (lf 548883) (lf 9060679766) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 981894677983346760) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 6272640663966070390804) (lf 114912858317001) (lf 114912858317001)) (lf 3440925)) (node (node (lf 42334217805837) (lf 7084324429206577840156) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 8412724223781565628506) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241820701) (lf 828753601639006240) (lf 6241820701) (lf 6241820701)) (lf 3440993)) (node (node (lf 14295408787) (lf 864785694508711980) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047702560) (lf 7674521149379438624776) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 8121016393) (lf 128652189450264)) (node (node (lf 6375858207) (lf 8412580091001303466042) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 5903633720499123699724) (lf 1663051) (lf 1663051)) (lf 7584211025) (lf 102263641784378))) (node (node (node (lf 1597603) (lf 123154631426144) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 8855392030659290234956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8855446076609906966672) (lf 7453205264187376533526) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3522871)) (node (node (lf 1302673) (lf 864776897207730204) (lf 1302673) (lf 1302673)) (node (lf 1080969475564863632) (lf 123153356210272) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101321435) (lf 7305793448880598712356) (lf 15101321435) (lf 15101321435)) (lf 3309935)) (node (node (lf 13745439023113) (lf 1026915279752052780) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 6272631650169745866760) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 981870490002604060)) (node (node (lf 53328528777241) (lf 8412724206189379584058) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679437) (lf 7305604284502109274124) (lf 1679437) (lf 1679437)) (lf 991349) (lf 105559961894923))) (node (node (node (lf 13221666949) (lf 1080992562758418538) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 8855464088253328293964) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641372183) (lf 891813891356016662) (lf 52232641372183) (lf 52232641372183)) (lf 3162439)) (node (node (lf 3288473613) (lf 8265096193911231774748) (lf 3288473613) (lf 3288473613)) (node (lf 32439015923739) (lf 101165137092630) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025113761) (lf 8191246172719034187814) (lf 123710025113761) (lf 123710025113761)) (lf 3219847)) (node (node (lf 6862900449933387776138) (lf 102262634922038) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840344261) (lf 7010555456314998652936) (lf 125907840344261) (lf 125907840344261)) (lf 7315742797) (lf 94567060389932)) (node (node (lf 1008911880453062800) (lf 918839883945574464) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8707854109071898132676) (lf 7305658327697637818380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1827007) (lf 109960491892808))) (node (node (node (lf 109960827576454) (lf 1053952271081603096) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 8634103163766457532500) (lf 7449468967) (lf 7449468967)) (node (lf 122610379350171) (lf 6272631660065350516762) (lf 122610379350171) (lf 122610379350171)) (lf 3473749)) (node (node (lf 14027202705) (lf 1080949679992913948) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 6272523563778688778248) (lf 4094009373) (lf 4094009373)) (node (lf 130307497435301) (lf 936859785516154954) (lf 130307497435301) (lf 130307497435301)) (lf 94567328481304)) (node (node (lf 86322065875085) (lf 8053768246) (lf 86322065875085) (lf 86322065875085)) (node (lf 113263053914246) (lf 5534689831825006821388) (lf 113263053914246) (lf 113263053914246)) (lf 15906676909) (lf 116557561364534)) (node (node (lf 6912663591) (lf 1026926275002662976) (lf 6912663591) (lf 6912663591)) (node (lf 16040730831) (lf 6272568606372032331796) (lf 16040730831) (lf 16040730831)) (lf 3211535) (lf 981901276328181844)))) (node (node (node (node (lf 1204357) (lf 119853613269003) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 1026930674257133640) (lf 58827831861283) (lf 58827831861283)) (node (lf 132506252353743) (lf 7674737328758622568468) (lf 132506252353743) (lf 132506252353743)) (lf 3227943)) (node (node (lf 81000834017453136398098442) (lf 918820090991263772) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 106114751783085) (lf 8634103167064992415834) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853197) (lf 855785095008075808) (lf 14832853197) (lf 14832853197)) (lf 3375461)) (node (node (lf 954848892909928580) (lf 8633977040986658373676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 6125012661583527231496) (lf 106115691389105) (lf 106115691389105)) (lf 7584129097) (lf 774704907143184412)) (node (node (lf 14966595743) (lf 900822188109135930) (lf 14966595743) (lf 14966595743)) (node (lf 58829979623499) (lf 828744804203675660) (lf 58829979623499) (lf 58829979623499)) (lf 132507192107185) (lf 1026922978950807610))) (node (node (node (lf 4630585349) (lf 1053967666459263076) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 112158239801420) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 7453223278585886048278) (lf 6107619411) (lf 6107619411)) (lf 3473723)) (node (node (lf 1433739) (lf 8043681221830785957916) (lf 1433739) (lf 1433739)) (node (lf 12416491669) (lf 1080989262411513956) (lf 12416491669) (lf 12416491669)) (node (lf 14967070927) (lf 828755801064947750) (lf 14967070927) (lf 14967070927)) (lf 3391859)) (node (node (lf 1269787) (lf 8855446056262632734764) (lf 1269787) (lf 1269787)) (node (lf 46734412128323) (lf 7231862342004387381256) (lf 46734412128323) (lf 46734412128323)) (lf 109412288167125515646877738) (lf 85768752300043)) (node (node (lf 106113677910173) (lf 8634103149472806371386) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336231399437) (lf 7010483400919983849484) (lf 42336231399437) (lf 42336231399437)) (lf 1007723) (lf 918844284206678088))) (node (node (node (lf 188423) (lf 131950724448368) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 112158239932492) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034122440) (lf 7453367393773962166294) (lf 15034122440) (lf 15034122440)) (lf 3293511)) (node (node (lf 5435957257) (lf 8265123215508996046876) (lf 5435957257) (lf 5435957257)) (node (lf 94905178115550791936065562) (lf 101165808181280) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101206689) (lf 936849888971980842) (lf 15101206689) (lf 15101206689)) (lf 3441021)) (node (node (lf 8043618172539877081226) (lf 981894675969933366) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377247941) (lf 891813890416492552) (lf 125908377247941) (lf 125908377247941)) (lf 7584194605) (lf 1026915282369413164)) (node (node (lf 11476967587) (lf 8043735284817523802176) (lf 11476967587) (lf 11476967587)) (node (lf 8707854107422429315212) (lf 7231889365801174908940) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260675) (lf 981896878281670732))) (node (node (node (lf 352267) (lf 116556286296088) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 1080980466318491732) (lf 12819243183) (lf 12819243183)) (node (lf 122060556427418) (lf 6272640667264605274138) (lf 122060556427418) (lf 122060556427418)) (lf 3408215)) (node (node (lf 5570224147) (lf 1026915279751790636) (lf 5570224147) (lf 5570224147)) (node (lf 106115691405487) (lf 5903624711100845686792) (lf 106115691405487) (lf 106115691405487)) (lf 129757741613220) (lf 109960223064088)) (node (node (lf 990879889489084556) (lf 1026943867054456886) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5436416071) (lf 6124985642184786214924) (lf 5436416071) (lf 5436416071)) (lf 62129856929895) (lf 123154631229494)) (node (node (lf 11678310534) (lf 105561170165824) (lf 11678310534) (lf 11678310534)) (node (lf 14966972615) (lf 5903651739295679725588) (lf 14966972615) (lf 14966972615)) (lf 3326223) (lf 116557293076564)))) (node (node (node (node (lf 1204359) (lf 119856096542810) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 8855491107652069310536) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353741) (lf 6125012669280108625942) (lf 132506252353741) (lf 132506252353741)) (lf 3391789)) (node (node (lf 6346382602072256233604) (lf 7084387479601361141788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 1080983764853375066) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101304989) (lf 6494001601647080685604) (lf 15101304989) (lf 15101304989)) (lf 3359083)) (node (node (lf 84022336846697872777953286) (lf 8633995055385167888428) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115624272048) (lf 6125039683181291503624) (lf 106115624272048) (lf 106115624272048)) (lf 827465) (lf 864776899690758172)) (node (node (lf 12819095703) (lf 8412670162993851039802) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 5903651734897633214476) (lf 120410282221763) (lf 120410282221763)) (lf 132507124990128) (lf 1080966174479351866))) (node (node (node (lf 9463472261) (lf 128649974824971) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 8855419052257054507084) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509879316) (lf 7305658333195195957270) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3350935)) (node (node (lf 1695879) (lf 7822338307344378200092) (lf 1695879) (lf 1695879)) (node (lf 12349374612) (lf 1080989262948466788) (lf 12349374612) (lf 12349374612)) (node (lf 53332689952801) (lf 7453277330577507614758) (lf 53332689952801) (lf 53332689952801)) (lf 3252619)) (node (node (lf 85232590957989897410068490) (lf 1026915281094344748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 7231871349203642138632) (lf 55531042086981) (lf 55531042086981)) (lf 131407411765419) (lf 85771236081692)) (node (node (lf 123705863938193) (lf 102262635282490) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724082885) (lf 6272631652368769122316) (lf 114912724082885) (lf 114912724082885)) (lf 1007677) (lf 981894678989979720))) (node (node (node (lf 1237127) (lf 1026915279751708696) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 116556286312532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034122440) (lf 6272613645666841002010) (lf 15034122440) (lf 15034122440)) (lf 3490125)) (node (node (lf 10805715085) (lf 8412724189696705167388) (lf 10805715085) (lf 10805715085)) (node (lf 12752216218) (lf 936839990213214246) (lf 12752216218) (lf 12752216218)) (node (lf 7181492323) (lf 909828291610361904) (lf 7181492323) (lf 7181492323)) (lf 3383707)) (node (node (lf 33537319477275) (lf 112157031759926) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412670172895966150788) (lf 7453340364479616499720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175177963) (lf 1080958477897957420)) (node (node (lf 11611185315) (lf 981890277923536960) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 882806691430170636) (lf 6376005711) (lf 6376005711)) (lf 3547567) (lf 112157031759883))) (node (node (node (lf 1400971) (lf 123153356161048) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 119854821228630) (lf 16040452267) (lf 16040452267)) (node (lf 6510321755) (lf 6494019610548032061466) (lf 6510321755) (lf 6510321755)) (lf 3391835)) (node (node (lf 84672462880915) (lf 7084387488397454164012) (lf 84672462880915) (lf 84672462880915)) (node (lf 12953575583) (lf 7674512142180183867400) (lf 12953575583) (lf 12953575583)) (lf 6912794663) (lf 116557561364504)) (node (node (lf 2214846487) (lf 1053967664244621366) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 7010429357724455305228) (lf 44535120437257) (lf 44535120437257)) (lf 16175194347) (lf 128652189450294)) (node (node (lf 319525) (lf 918844281992085576) (lf 319525) (lf 319525)) (node (lf 53331750395977) (lf 7010456383720266088468) (lf 53331750395977) (lf 53331750395977)) (lf 3277079) (lf 116557293224020))))) (node (node (node (node (node (lf 286731) (lf 6845808651) (lf 286731) (lf 286731)) (node (lf 401445) (lf 981894676775387208) (lf 401445) (lf 401445)) (node (lf 101553901283135817486237712) (lf 7010483405318030360596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277083)) (node (node (lf 24740957888517) (lf 128650914381848) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362477613) (lf 8053899350) (lf 4362477613) (lf 4362477613)) (node (lf 6510321741) (lf 828759098794573850) (lf 6510321741) (lf 6510321741)) (lf 3277151)) (node (node (lf 10182728842672787832836) (lf 8412580083304722071596) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738356260897) (lf 7010438362724686807048) (lf 35738356260897) (lf 35738356260897)) (lf 8121098343) (lf 9060532248)) (node (node (lf 6375596059) (lf 1080992560946430006) (lf 6375596059) (lf 6375596059)) (node (lf 13490495625) (lf 8191020978444014092300) (lf 13490495625) (lf 13490495625)) (lf 16040943823) (lf 918836587893719098))) (node (node (node (lf 1597579) (lf 1053965467436007520) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 8412670172889455689804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353681) (lf 7674539171474529533974) (lf 132506252353681) (lf 132506252353681)) (lf 3408183)) (node (node (lf 81605370723245044590002182) (lf 7527136358968959959068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 8855464099248444571744) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1826911) (lf 7453250307880231714852) (lf 1826911) (lf 1826911)) (lf 3539307)) (node (node (lf 10134634630) (lf 954857685848326188) (lf 10134634630) (lf 10134634630)) (node (lf 4765294659) (lf 7674566185375712411656) (lf 4765294659) (lf 4765294659)) (lf 1925227) (lf 85770967367708)) (node (node (lf 35736342749213) (lf 8412697184591615311930) (lf 35736342749213) (lf 35736342749213)) (node (lf 8634058124478226456714) (lf 828747003226963980) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1007667) (lf 981890281211904064))) (node (node (node (lf 11074117765) (lf 9060679782) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1008918474770874444) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832803989) (lf 8191147084731138834454) (lf 14832803989) (lf 14832803989)) (lf 3522881)) (node (node (lf 1187857) (lf 8855355975473992138780) (lf 1187857) (lf 1187857)) (node (lf 1573049) (lf 720652914045222924) (lf 1573049) (lf 1573049)) (node (lf 123710025212065) (lf 7305793449980110340134) (lf 123710025212065) (lf 123710025212065)) (lf 3506553)) (node (node (lf 120409073885339) (lf 1053936878858616876) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840311491) (lf 7305676339897124077576) (lf 125907840311491) (lf 125907840311491)) (lf 1941613) (lf 900814492534374444)) (node (node (lf 1008911880453079196) (lf 900825486644019264) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 114912724033677) (lf 6494001588452941152268) (lf 114912724033677) (lf 114912724033677)) (lf 1933532) (lf 109958008471563))) (node (node (node (lf 900799099506311300) (lf 102262634922008) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 1008922871609426004) (lf 3154468903) (lf 3154468903)) (node (lf 104576584816600607743361050) (lf 7305631313796454940698) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375445)) (node (node (lf 14026940553) (lf 8634103132980131954716) (lf 14026940553) (lf 14026940553)) (node (lf 4094124061) (lf 5534653800828964536328) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 936856486981271620) (lf 7315693637) (lf 7315693637)) (lf 9060679691)) (node (node (lf 85837127663780156267462668) (lf 116556286296118) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 927851487757353094) (lf 7674737322161552801800) (lf 927851487757353094) (lf 927851487757353094)) (lf 16175177933) (lf 112159246352438)) (node (node (lf 15369281669) (lf 8412724209487914467392) (lf 15369281669) (lf 15369281669)) (node (lf 7449862223) (lf 5682272796012252938260) (lf 7449862223) (lf 7449862223)) (lf 3195149) (lf 112159515148364)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329115222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438613270563) (lf 8634085142770878251080) (lf 32438613270563) (lf 32438613270563)) (node (lf 123709085573325) (lf 6494019607249497178132) (lf 123709085573325) (lf 123709085573325)) (lf 3490077)) (node (node (lf 80999653353768227677749252) (lf 8412490002516081475612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583834161) (lf 1008926170144309338) (lf 7583834161) (lf 7583834161)) (node (lf 6241755165) (lf 7305658338692754096160) (lf 6241755165) (lf 6241755165)) (lf 3490145)) (node (node (lf 10537312389) (lf 7527172396562072010796) (lf 10537312389) (lf 10537312389)) (node (lf 11806208975238779502624) (lf 8191029983444245594120) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 991335) (lf 131950455947288)) (node (node (lf 10805829787) (lf 864793389882146874) (lf 10805829787) (lf 10805829787)) (node (lf 58829174317131) (lf 6051207673089068548108) (lf 58829174317131) (lf 58829174317131)) (lf 62129856716849) (lf 102263910219834))) (node (node (node (lf 7158066364012550996100) (lf 125353386098788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 954875279242330188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8855446076609906933904) (lf 8191075027137100775446) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3359035)) (node (node (lf 1433745) (lf 8855301932278463594524) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 1053965466160939104) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195679) (lf 7674728330355460833316) (lf 123710025195679) (lf 123710025195679)) (lf 3342703)) (node (node (lf 18143619768329) (lf 94566053756972) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 6493992579054663139336) (lf 13624729795) (lf 13624729795)) (lf 109412288176133265261609034) (lf 1008892087766876188)) (node (node (lf 53330676293661) (lf 8855446063959214129210) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388921925) (lf 7453178237092054122508) (lf 44535388921925) (lf 44535388921925)) (lf 958565) (lf 1080969473014235200))) (node (node (node (lf 13221798021) (lf 128651921129578) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1026932873280389196) (lf 97318390243469) (lf 97318390243469)) (node (lf 1540282755446358038) (lf 936849887629803542) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3211591)) (node (node (lf 5435957261) (lf 8412670146501176623132) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 909809595953266710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305041) (lf 7010555475006696325162) (lf 15101305041) (lf 15101305041)) (lf 3375485)) (node (node (lf 8043492070650799079562) (lf 1026926274868150326) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 7305703361494888349704) (lf 125908377215173) (lf 125908377215173)) (lf 7315742765) (lf 94567328825388)) (node (node (lf 2885984291) (lf 8855355995265201438784) (lf 2885984291) (lf 2885984291)) (node (lf 8117504253868195217548) (lf 7453232280287582666764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040845503) (lf 954875280248963148))) (node (node (node (lf 1138699) (lf 1026932871938015256) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 8855464092651374805076) (lf 7449600047) (lf 7449600047)) (node (lf 121510733373595) (lf 6493992588950267789338) (lf 121510733373595) (lf 121510733373595)) (lf 3490133)) (node (node (lf 1543675923) (lf 85769960865820) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 7010393326728413020168) (lf 1564735) (lf 1564735)) (node (lf 15839568068) (lf 7674737355146901635140) (lf 15839568068) (lf 15839568068)) (lf 9060139032)) (node (node (lf 88521223348365) (lf 1026940568519524406) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 5682263784414951669772) (lf 1646665) (lf 1646665)) (lf 15906480301) (lf 9060401206)) (node (node (lf 88859811120685952352403462) (lf 8634103152771341254720) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 828744804740546580) (lf 13893198023) (lf 13893198023)) (lf 3244303) (lf 1008922874092453972)))) (node (node (node (node (lf 1335429) (lf 1053962168901124186) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1053952271081848904) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556937) (lf 8191246162823429537812) (lf 123709085556937) (lf 123709085556937)) (lf 3260711)) (node (node (lf 95118293082253) (lf 1026906483658768412) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 8855464095949909688410) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853149) (lf 891813892027105312) (lf 14832853149) (lf 14832853149)) (lf 3424613)) (node (node (lf 1237015) (lf 7822338316140471222316) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 6272586614173472079880) (lf 106115691389089) (lf 106115691389089)) (lf 925797) (lf 85770967105564)) (node (node (lf 10671579287) (lf 8412634134196832010298) (lf 10671579287) (lf 10671579287)) (node (lf 58829979607107) (lf 7231799293808627335180) (lf 58829979607107) (lf 58829979607107)) (lf 132507191877809) (lf 102261426962443))) (node (node (node (lf 4630618117) (lf 1080989264223535204) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 8265123241897275113548) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839151123) (lf 6272640665065582018582) (lf 5839151123) (lf 5839151123)) (lf 3506491)) (node (node (lf 1695883) (lf 8265042150715703230492) (lf 1695883) (lf 1695883)) (node (lf 1507492) (lf 125352379465828) (lf 1507492) (lf 1507492)) (node (lf 14967070879) (lf 7010528451209908797478) (lf 14967070879) (lf 14967070879)) (lf 3424627)) (node (node (lf 32437539397651) (lf 1008900882584829996) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412161093) (lf 6272640657369000624136) (lf 46734412161093) (lf 46734412161093)) (lf 131407546245323) (lf 1053928084040663068)) (node (node (lf 123705863954589) (lf 1026922977675739194) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 7231844329804901122060) (lf 44535388872717) (lf 44535388872717)) (lf 1007707) (lf 954873081225707592))) (node (node (node (lf 319495) (lf 85768752300056) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 8855491109851092566092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1835220) (lf 7674728322658879438870) (lf 1835220) (lf 1835220)) (lf 3342667)) (node (node (lf 5436088337) (lf 8412697168098940895260) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124557991190806554) (lf 792724802137096230) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1013431976714698912) (lf 7453340383171314171946) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473789)) (node (node (lf 1286173) (lf 1053952271081603126) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 936849886690279432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315693645) (lf 94564845453323)) (node (node (lf 11476983971) (lf 8412670166292385923136) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898083468) (lf 7453250294686092181516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293443) (lf 1008918476045942860))) (node (node (node (lf 614411) (lf 8053768216) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 116556286443604) (lf 16040468655) (lf 16040468655)) (node (lf 999920078253801626) (lf 828753601236353050) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424599)) (node (node (lf 10134659219) (lf 1053936877918666796) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405471) (lf 828743704423596040) (lf 106115691405471) (lf 106115691405471)) (lf 129757741613220) (lf 112159246352408)) (node (node (lf 990878240020267148) (lf 1080987063388209206) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453641) (lf 6272559594774731063308) (lf 44535120453641) (lf 44535120453641)) (lf 62129856929839) (lf 125353654517814)) (node (node (lf 95668720124038) (lf 1053947873974894656) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040714439) (lf 6125012668180596998164) (lf 16040714439) (lf 16040714439)) (lf 3227925) (lf 116555078336523)))) (node (node (node (node (lf 1335431) (lf 1026943869671735392) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 1053952272021405768) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556881) (lf 6272586621870053474326) (lf 123709085556881) (lf 123709085556881)) (lf 3457325)) (node (node (lf 7526974222789667537028) (lf 7527109337371195686940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 119854821326938) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832804045) (lf 828753601907441700) (lf 14832804045) (lf 14832804045)) (lf 3391851)) (node (node (lf 84023517438318590189256710) (lf 8855355984270085161004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115624272032) (lf 6272613635771236352008) (lf 106115624272032) (lf 106115624272032)) (lf 8121098313) (lf 900805696441352220)) (node (node (lf 14966579351) (lf 954865382429720634) (lf 14966579351) (lf 14966579351)) (node (lf 129207314784459) (lf 6051225687487578062860) (lf 129207314784459) (lf 129207314784459)) (lf 1085498367919390896) (lf 102263910498362))) (node (node (node (lf 10000343173) (lf 128652189450342) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 981896877006602316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308434414017740820) (lf 8191102048734865047574) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3375425)) (node (node (lf 1433759) (lf 8043699236229295472668) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1080992560946430054) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457348688) (lf 891813892429758502) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375481)) (node (node (lf 102815008792731) (lf 1053936877919060012) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681079912863791333380) (lf 7305658325498614562824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130857723322570) (lf 94567060127788)) (node (node (lf 123708011454621) (lf 1053944575440011322) (lf 123708011454621) (lf 123708011454621)) (node (lf 121510062301387) (lf 6493992581253686394892) (lf 121510062301387) (lf 121510062301387)) (lf 893021) (lf 981894675969933323))) (node (node (node (lf 1368199) (lf 1080958476085461016) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 8265123246295321624660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794139) (lf 6493974574551758274586) (lf 1794139) (lf 1794139)) (lf 3539277)) (node (node (lf 11879456909) (lf 1008892085283848220) (lf 11879456909) (lf 11879456909)) (node (lf 104466155389082) (lf 1071947979034574886) (lf 104466155389082) (lf 104466155389082)) (node (lf 106993846205060452603936802) (lf 936849889374634032) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 85771235328007)) (node (node (lf 15944730714125) (lf 112158239719478) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 7305793433487435923464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726117) (lf 94567060668460)) (node (node (lf 125905692565667) (lf 1026926274868330560) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 909828289194442764) (lf 5302214727) (lf 5302214727)) (lf 3383707) (lf 112159515000908))) (node (node (node (lf 1663115) (lf 1080989262411497496) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 123153356161110) (lf 12819226791) (lf 12819226791)) (node (lf 6241869909) (lf 828755800259641370) (lf 6241869909) (lf 6241869909)) (lf 3440987)) (node (node (lf 1220629) (lf 8412553061706957799468) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 8191020976244990836744) (lf 12819325103) (lf 12819325103)) (lf 61029808136231) (lf 9060401176)) (node (node (lf 4228128799) (lf 125352379449398) (lf 4228128799) (lf 4228128799)) (node (lf 4899512329) (lf 7231790286609372577804) (lf 4899512329) (lf 4899512329)) (lf 132507192090831) (lf 131950455947318)) (node (node (lf 3288653833) (lf 8633995070778330677320) (lf 3288653833) (lf 3288653833)) (node (lf 62127843418185) (lf 7453178241490100633620) (lf 62127843418185) (lf 62127843418185)) (lf 3408153) (lf 116557561659476))))))
set_option maxRecDepth 524288 in
private def p21075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9c1b046d38c8e170a367c4210b451b3620c85a28d9715842e346c58ad6342235ec0eb03891ade2e1864706191ac607186af807e346a049c0710125102e1ee840a8d5b09ac6c1464d82fa193208fc17d023d018e02980628a6716d429945358b6a14d2298c5b50a6114be2da852e88d316dc23444638b6e118a275c5af09d5086603a8218827701cc09d413d80e604f21b0c05906c1023e038808e86bf01641af436380b20d8a0f7c05703dd048602a8120823b015408e439980ee0e62048c071012102560388094887f16c421f44438b62110a220c5b1088110f62d8843c859f16e416744678b6e119a232c5b708c91aa62db8cf885af16e416b42d58b720b52169c5b905a50b462dc82d0887716c421d46a38d8a1ada33bc6c50ced18a636286288d2f1b1434b46918da61b3a32cc6d30cb11876369861c8c171b4c30545f78d7a17da2f5c6cb0bd5192636586a88c8f192432346398c9218e2310c6490c41184632486108c071924301468f8d221a3a341c6910d0519e634886788cdf1a44337465d8d221972307c6910c1d1a7635886a28cb71ac432d46998d621a62344c6dd0d3918f631e86ae89bf1a2426f46ab8d121ab2343c6ab0d0d174e36685d28c971b3432545c38db6170a368c6d90b851b3e36885c28d771b3c2e146b98dae170a349c6d50b8516ae35d85aa8baf1ae42d544df8d26137a007c5d7001d17562ea800e8ba7174c0074d7d84f615f417c822e9a7f16dc6be427980fa09e268cc07d1a7d0e8e03f83a2814b01e405240a180f202821d2c07f07490ea603f83a883e7017c0f941f580be07d2117c07d045d089e03e8226845301f4114422b80fa08aa116c07d045904a602e812880db016c036409f80f2027a04ec0790139028e03c80a2824b0174092406980b601a20a7c07b029d053603d814c82a701ec0a9436980c20da21b5c06106d50d9e03083669a2b010468a4613808634620fbc05f03ed06ce30981b29b1f15ac2e34d21856a334a091c05d024503de07b812780ba049a30fc6b10c3d30262e3856b03d11336266815b02b22e0a266cbbb02be302206dc4cd1a4100f601e80db1a35363626885c686db01841b64d8b8afa174232bc63d0cad34c60208d309b1310641e646058bca1b2c302464d81de04ac08e45f180f6066c32640a78be2029a6b5c0411a39193607683eb0189024e6b580928bc319342f04d8780fa09c406243a780fe0e9a14fc29f01890eae03f83aa9b0b017c13980c49b07061403980f3057e17ea330c661080d17d62fa80a6823f014c097811e8bd717ac05346b58da61ad42d5403580a600d41bf8062881712f4205463b8d5618ea6b2c00f014e35942e94d6b9ad6029a2f6c5ed014d3446053840b1a2217aa6c0c2770b3535fe33283129afb11f421a84a908c918b602f862c9af72a4c1ca8a48842f01d410b4d7985d20a1c18946318da618c26b6c2b504b9093e03c80df049e35b2332c6c30c8517662ec86649a77170c36086d30da1019605680b900c9176e2d6843308fe176a316c2730c5919f669d84c08c7f1b4c33e462f8c5e1b7431f46c38d8a1b0a2f9c5f3014d19a63698668936b140c4da4d778616177e2ef862e9aeb06fc1904d738646358e06e8d629ae300a400a81e9057535be1f680c49ad3036c6b446158d7a18522fdc055014e17ec0904d078dba18ba2f3c6cd0bcd1ace2d585c31a0e1aca6b6c0470139186636686189ad717ac36585e49ad301e401e809c8bb3029c2ec85f48bdf17bc05346518d7a1942032c03f00c9359e6b380a68bf717ec35e85ee9acf17c4695811c9ac701e40b78d6283e3017c0f846078d56181a326c6cb0c99359636685ec82a301ec0a84617815a0a8a091c0f7024517f62fe86ab0c2d17e62fc86cb0bc1349603f8d248d3f1b4c34f4d63808a02726b0c05f04fe18b60e981f080d7016c035415580f605522eec5dd0c59350e2518d428bb710f433785b30bb61b1a6afc489035a130231fc63f0619026604c83d69abb04e40b14d4b9a9618ba6adc5c10619177e2ef863e9ab318fc312c6dd0c49355e24a85c69aab046c16146b78d6e16aa6a9c60d0cd71b143354d5181d60c8a300c5db0c01353e34186910c6d3536333867b8dba19ea6a5c6dd0d7d352607482a29a8f11942d5867f0d8a1ada339c6dd0ce5351615082990189350e0dd809902e9350608d844e9a7f09ec113427984f208a269ec4bf1a771b0c362868c9a7316c4218843a9a6f005401583569a6b0b74170807d03aa09ec1144d3385f20b72698c05b01ca0192697ca2f0a36289a4ddc50f137534b605880c10389019e02d80e300cd34ae35585fc9a5302dc05e802e9a4f170c34b86c50da934961f883aa9a47126c1e94d2187d6347e0ca84b89a3b038c68dc05b00c93466071805b070e019a0e6c49b07ad072605580b90391071e0e680ad038d345e2b785c69a2b016c07280689a271934688c6cb0cc1134e26985c6898f06540e284c70b8d0ef603f832d077a0fa41d14d0f8b860c2c36886d30c8134360f381e1005d342e2b78d098946171a683c6dd0d9d34162db854d072a14ca681c23f1a03170c30f86b10dad33fe2b78cfd8936171a67dc5b709020e542334cf988fa119267bc4110846031267ac5ad0b6533ce2dc82af05e20b8c16741f783ae09e40fb4cf188fa16dc254843508c5) (ReplayFast.packedGroup 6 0x203c08d8c1d160207fc6104bf7815201e4009807d00f61c4c5fb825b0ada15a47104bf7862a0c6c6128d1b18c604bc58c4ad180f201ec62d8bf702c22e8236cc5b900fa01ec16a8ad10db138962b4825a9c47153c10882d50a621a7431a4e2190aa145c41d4e1f80f201f403d8ba318ba05845fc4e1d83ca097270dc5130e61386629087389c2f171403c807d053a096a703c5b905ca381a603c7e11b5a1f6a5dac139102d150e03f807d0a852ea65d4884d0aaa1d6a5d4c5490a9e1d722fcc5b91c0d137e03c807b0bf22ea2007c4df001d17e62fc8c0702be2ed270ac6310c4d2ea65d48c629c270b0c67a85dd0d91384603f807d0a9e15643be8dad0eed383e01180b302493836290879c9c1710cc16bc2d70d252ff63ee843a97532ff40b08ba88bf305640ad8b7c823b146c3ca4035806a17e408e4e0980920282703c54f04221aec68382ce9c0b074c0f84e0381da10b2700c0e906360a8a5f1c3af076e2f8a6ffc193018937f6074819501890fde1fb836a9bf709c41238df983aa089a670c31b062e33826fbc5190a262862509c5070a1a140c5094df585d20c326f9c4db09d5378e6f180c51be301ec17047d99bde1ed419d87d89bdf0cf419b87c29bdb0ecc1d78b7e9bd70ba41468d0e8bc317841af4de784ea0a8a6f2c68f0da1378e03e827b0189378607780f316dd37461e480a10ad210b26e2c3e509f20d826e0c0c3016207c400b806881f7065c07d812487eb0fd41b542ad83320b6413d8302854b0ab405782a4909310c421e48438932171a41ec0f9029920c66a98166904715742e348158aca168a403c0e101411fde19683568fbb19bc36847c788fa13023d6c1e505751e5e35c869d0a6913d61aa84f48eaf06fc18f4735892a0e7c2394709892e1a92371c60f0da11a960a384748cbf19bc305c6c719e911a633f82d78cd610f2169c4910b8d0a7e24d86ca837b0a5c14f407180e2197c33f407185ae182c41184691bc21b8c037807300ee06f43fb80710e6a196440a847505a6050435285d08cb311fc6e042d385de01c439a860b104611a46f0807300ea11d40a387970cb21c2416946a58b0a160c06281b7084e135a332c585018901c630588231bc211a416b865900e2182c4118de10b8d0ee6332830c837b19641dc41b7837a06dc062465985ae182c41184691bc217042e38de30ad220543ab847505ca0bb43cb81470e690ee616b860b104611a46f087ad0e6a171c038c07300ee01c42a385670cb21f7435386a5091e184432e83b902ca0fec0d284d68f5b01c403a85c70a8e15a432c87570d4e188412181d90ef3044415d47098c16208c6f082d70c6a1a742e386598a8e371216bc2d70c16208c6f0865910861b2c3ee848b0f8e1fda234c07300ee129c2568815100e10d42344659907a19643ee85bf109233d4360869f1bc919662e0860b104601cc03a8481091e205439a84ad08ea051c3cb865905aa0abc3bc46598cbe18ca16bc60b104637846f18815108637443ee8de70fee182c41184ad05ae154c03b8071109233d4360865907760cf441885338abe171a16bc8430aa601dc03a883d05ae15cc29986a10cbf1b0c67a884885af16d42a985b100e601dc03a85d105de212432f863919ea1b0434f86910a6a1c242d488310b8e0b5c2b687970eae0be417487ac8cbf154c03b807100ea197c35383b90b1a14ca6e8c8431ba221226f4c5470b8d379e305882310861f1e424851f08a61f1a6e8c5c70ad637426f2c7091b1e20c26f1c07300ee119c21a88069bc301cc03b847b0922126440a8dc10fed377e14e83209bbb341c3044ddb843e15026ecc29d0b45375e14e859e9bab09f46e9c1d504511c2603b80751b85182e424860b0e12121c3ee85670ad6210c6e8c51310611c263058547109216b403b80710e121e5c2dc8cf50d82196434f86911b8a0b946e988428e132124384860d9b921832384c60b0b8a151c403884900e601dc03887090f5a0be46998dcb102a051c39a8cf50d82187432c869f1b8a210c6e88dd38eae15bc3ee8401077137462a3807300e201d4176824102ca0a140d283208e13201c424807719ea1b0431f8cf1102a1c2439a814708ea373e2e682dc8e1301cc0388dce8c17201c424807300ee01c438487ad19ea1b04305863f19e220542e3847b092e1cd46e7c2eb1b9b06bc0b24709900e21240398709102a372e69f8dc90cfd1c263bc88071b961e5c69985c7028e11ec24987350fee10c467a86c10cd210f408187089b970abc2e3807300ea125c39a82e705aa18cc6e4c6c319e9371e1f584270189371603b80750aca1574418883d1b87136c29a4dc18866119a6a1c4a31a86031403c81749b7f125423c4dbd8092027a6ddc3a707560cb40e64db9893a05e22f0c5e100c536de13b85971b6b0fb42c54db38ade0f526d8c58d09f215e26d7c0f9031e05ac0a64dad8abe15126d5c47302a136a62ca82a89b4f01e40bb4da58942171a6d1c36d07151a1e1c4806c89571a1c2554da18d4619fc231431984ea03a418c82a29b3f15842a24d9d8ac234226cdc19d025136660098d1a8a8715f42a14d978b32171a6cac2510b8d364e24f85c69b23159c2e34d838ad2097217bc2f7018933e62b38d088bd317dc2f446dd876e02422eacd2b0ba91b6e12a85c68db3341c35d46618bd6198236bc4fd0dab)) (q (ReplayFast.packedGroup 6 0x183c0ed8ca30d5e329c5de8c9b191630cc13087190dbe1c841c78393010a022c0be80f303d6359260dcba1101202d401281f1046202a403e8315054e171c2b2860f03b6301e5f886af0e31183e05a802503e21ddc398860f0fbd2efe11880b501522efa404c231016a02a410882cb059a20246038bbf90460a9c5df4c0784222fd25dfcc43104601fc03e8dad177e1b2c5fcc72102721f525dfcca5177e204a5fac07f00f611e45da480980fe004c03e802503d236b4386877d1c26046c4044ba1846202a403f801300fa009403d8bf904222e845d28b1303d20ad46d68d1b0e1a1cdc41381ad18322fd40968b10974308c405a80a900f2004c012807b054e171c2b3855d0aca1f8439b81e9174220d25fcc0b5004a07c411880a900fe01e403e807b1746307c63a8c8317f231b411e8c7d062a0a9c6cb85c71902159c64282bf07661da25fcc07d00f6317415a87df17f204ac3754ba580f201ec11c823317492f065e082351951300e10886d88c6f01fc03c841d07a5117e7078257166608c400980250b8e18dc601845f180e1f7c1088c890a4221342b2856703d220d460d87e0991304e411880b5015201fc009807d004a36b42ae856103d20a9c6508b1303b61f6a603c5210e72159428d87309807383c12b8b330b8e18dc6018b9f0e5a205c10887de9807383c12b8b330b8e08c405a80a900fe004c03e80251b5a15742b081e9054e2e7c4098bbf0fa92e7e03f807b095a11da3efc07d1c3e1f7c0ad815f18051f7e70f807900fa2ddc0ac8bb08d5f01e403e8bbd02b6322a31bcc2715ea02a43578025056a02d40f8807900f61f7c38c87730272301c3b4808d0c6e2e7a603c0b5004a07c411880a90ad615842b38777054e301a3efcc2715ea02a435782b5055e322430787df180e15745df87210faa04e40ed8b12977f01e4652872d1032023414581db177d329670c8ca180f201f403d8139011a2c4c5d2823317451f7e3078231056a02a43578c2715ea0abc64480b5062a0a9c2ae8ca10a1e1f7a650c07d183608440ed8bf0983701e403d8737176a2e8604681db173d183e11882b501521abc6138af5055e322407f80b500fe01f43078315054e15942ae87db1026309441a460f855e322403f807900fa01ec19082ef0c1e36b42ae87db0e62204c41b808d02720a2c5d2460f80f201ec30782110e6e1f845da808d162618de5d081fb15d1183e15782e5059e18dc3078c1b0aca14846504c1b8e62306c4094ca18e72206460dc2e500fa01ec241813902ce306c5894c89846216b405a80a90ad615842b382a706420bbc6038731102620d42418e06980f01f40ed8b13176a0844596cca3165a07fc64d4bb5976a1cda599c07900f62ccc5fbc49d037e05d2599c0a90026346c05a802503e20b942dc80b70166006c03c807b180e1b0c2518d4302ee2fdc18d83170222171c2a3856b191231ec3ba8b33103d322605a802503e21db43f98b3383b62cca63dc48518c531ce03f807d0a89301e603855b18df0b94635c5b918c716b462fcd3b0b65301e03c807b08f6122c243817702221fba361c2e50b7216b403c807b0fae16cc3618c010d2611ec242817702221f42600c07f00fa153c2ac8c06966701f45898bf10596328459981ff19512fc66528c33057e326a5f4c39508c52f9e21e84330ee52bd603f807b092611e2389c713101e0c5c5f8480f97ce2db40ad8be88e272fb41658be684af383c05a80b30152004c012879f101e095c39e8139103a317c2488493105a1ffc61387131a3607140f88103035a30041018af498bf1e7c707880f04ae1cf409c881d188701fc03d8478984f008c009811484af1e1405a802504ae07c45fb807900fa01ec2e28c270ec2096c18d82b502e1309e24b881d09461f9c03f8079002601f4012807b04620ad40f481711b5a0c5c4288c2584220e546138cd684af095c3b08c2508f6128425184970ffe1f9c40e85b11886316c07f82ba98b710cc21e4c438ab60b943eec5b90fb9309e62182bf1971309603c807b02ea05dc0df811108ad307626d8211072a14d260dc23d18f92c4e03c807d00f62e7c636823518dd203e407873d0f0a02dc05a80a900f201f4012807b03e22c4c3b0825717ee1714251849d1c2e096c3f3882d10aa10b418a8401191231ec15f8c2697ef01e403d82b502ed095e03c807d00f6095c12e831b162b17140ba4b138152004c5898d1b17ed2c4e58a807b183a2c4a58ac23100fe01e4009807d004a01ec15a81e902ee36b4251849710a21f9c40e8211072a320a589c23100fe01e4009807d004a01ec58982b503d205c46d6831710a20844640480f80fe004c03e802500f62c54118880f18360ad40f48dad10a2084464083171c3d306e4078b15016a00940f88b13815201e4009807d00f61c4c68d8bf7173e31cc60d8c6d162608d418a8317025e317a5fbc07f00fa01ec0ed883b1b5a21441088b01962e07ec63a480f962a1e1405a80a900fe004c03e802500f6203c0f88c1d03b620ec6d68d1b10a22c041088c74962b1d8458a8bf6983b31ac15f8c1a962b1d843c280b5015201e4009807d004a01ec389880f04ae0c6c68d81f11602316c58a812f18392c0615f8b0103f6306a407c0b5004a07c43c2807900f60ad4407831b18432b4415f8be7183205845c5480f8152004c68d871300f6) (q (ReplayFast.packedGroup 6 0x95c23d848508fa11e43f6425784ae069417285ad0b7201fc03c860b0d1e130c1fd8cf50d821a442a3855b1802128c1e9425789760b942dc80b7016a02cc00d807b1a861b0c2ad8c62830b00d43a48725090a182c337868f030a095c0d282af05ca16b42dc807f00fa0c7c1778e070e6e36b43a0873084af121403f807900f6130c26083fb094e11dc396843308760ccc1e782570e41061639284850c161a3c33782e50b5a16e43948495030a1c82394c5c50e4a121425d807f00f21cb4252843308760ccc1e883fb097e12a4394474f8ab630023a4c2e50b5a16e470887190be61db424286d10cde1a3c242807900f61d3c0d2817502e2125c3a4474f890a01fc03c84c30982129c3a784a3092e1da43b9843304ae10ea3a7c48500fe01e403d817708ee1d2607f8be68e83156462f4713863a023414282408c3b02345d345298912081417285ad0b7200d42948cf50d821a442a385550a9e156441b8543106914a603f807d1b5a12240ab82e50b5a16e403c807b19ea1b0434885470a9e171c0fc8c7f04762e9a102c0350e8208143a5861d0e2a123417382af0b7214a20adcc0517f6056c5bd452b85ce31aa294c5ad00fe01f467a86c10d22151c36f87490e261ad42a2875b0a5214ac669471380fe01ec2198dbf0ea1187609b87530c3a10cc3bb84970ea11876242807f00f201ec67a86c10d8e19a43478713087a10ec0d280ff098605dc251874904af0edc1d78bde840b1d0401a8e0f15ea1d4410284a109321c5409c8256840b2bd43a8807b0dda081438a81391846046c3a742578e2a1bb405980a900f61d4c0e281ad18c1081603c807b072500d67078257006a187410287588f1f1234635477780fe01ec21984790ea118de2b386368ec70f541e9841706b51d6628787588dbf01fc03e86de8e2701e403d817502e2125c07f8c5b0ea11b7e2ab854d0eaa36b43ad42058dbe148410246af891e120c3ea44df80f201f42b68e1c840b02d401281f106360c5408e807900fa1e0410284df0ada35b226fc11d0d5d081603c807b02e21ce43ef84df0596081236fc11d00f201f412d856d0a421abe28d88368c3b00d43a1811d0f3a148412b411d80f201f414e8e2481a7171412d403584ae383c05a8025006a1d8c0f880d3026e1e4c67a85f30d8204743c545f380f201ec22fc4a1072704440bb413780f201ec5fb411d8cd201fc03c807b19ea1214363868f023a1e4421985db087603fc0b88177034a0c5c25184c30f0e0ebc1db8be317320afc5e7411d890a01e403d849702ee03fc424878e81a704dc2d6807f00fa1c6c17680d30f26122467a86c10d2216d43cd8dad023904de03f807d0a9e15643cd8dad0f29034e38d8137184e1e2c0698791046712445cf40d381a6171c24d8787011a01fc03c8c730de61e6c0818395170504de57a84990f22171c069c23100fe01e400980250a421e742ae85650ace1e6c3ca81e90f0e076c04683951785021635585f2806b095c7078b33006a0214119807f00fa36b405a802503e202cc0548079026e0ad4307839306360c5c0e280d30922126c0fc8bf90c3a023422f8aed03fe2f1230ec07f00fa1c64612872c872701f43ef87190dd61ca408d8bed160604c46144137826e02d401281f1046201f464d83930402328a1c9c07b00fa31b405a802503e20c547008c06826f02d401281f1046201f41c9860f026e082459b4137816a01e403e81fb026e2c0c57683151c022d1458f82bf02b61c62307c0a91b310e4e03e807b03fa31d2119c085006a383c12b8b33016a00940f882310152004c03e807b03d2146c39887770726346c119881302722c021c9c07d00f631b4357831717e108ce05980a90926124461381c50fbd021601a8e0f04ae2ccc05a802503e208c403f807d0422021418a8e01046636b41c7c50f0a3620ca119c47b05ca16e42d6877d0e6e07e410280ff184e127c3f0855b011a170c3088166840b01e403d8c2109bd021610880351c1e095c59980b5004a07c4118807f002601f40428205174a2c4c0f482b51b5a1df439b8ad103da20fa102cb330422171403f807d0a8a07e623d82e50b7216b45da84950fc206162ad8c5e810b08442e280b3015202146398bb509220712042c5c5016602a403c807b174a2c4c15a8c730e6e1c340e2849909361fe43f08103011a2dba01ace0f04ae08c400980850636347401a80d304222e941c78b1281a702d401281f100fa01ec63a8c7d03fe2c5a01ac0131a3a0c6c59980b5004a07c403e8233006a034c09b8b37040a32ca09bc1fb03f22d0a069c0b5004a07c403e8b2c806b08cc2e380131a3a0c5c18d80b5004a07c4118807900fa0ad40f48c0909da15941c981851c3204dc22f860f16ee2bb45e28b9317aa034c15f812d0069183e03c807d00f6057c0468713181a0afc3b4445f80f201f45e8815f181d0e4e03e8ccf196e07fc5a24233862e0c6c118807904220b2c119838f178108ce11c823317b50e3e2e3807f002601f401281e91b5a1594290884c810b383c12b8b3305ca08c42d6807f002601f4012845f1742202404281d903d20ad46d687df0e321cdc2d982af0a9e1b0430e8631047e0b3c14282ef064102165d08809010a38643ef8139184e2bd4045c5211031021660d8ba1177e202405a802503e201fc03c806f00fa171c2b3856517ea) (ReplayFast.packedGroup 6 0x10bc2b384288bab017402d8b0f165204ac57f457980c2017c1bc8203199514b612382a288c3125c2e342f380c2017402d8c4d16aa04bc64b429183ca0ada031cd1b002e07c2001c5e30ca60ddc1af800300c5061e6ac830c81e3033c0c3815f08c21b7430280f085130cb41d140f181e2057c09d413d88c204f20c6c18d04de0bca10cc04d08920d72042c0770a5a074404282190c36186431e85ed052215e2042c28b051202142bc45978382107c26b457782ea36e407c815488ef1a74340445f890616dc15781391a8d00fe01f806a872f127426b43938b8a0e460ba8173008a02821a9c4f109de013c3fb4345821a0aea19dc34506a600ba167c067023a0acc422850f10a90ace290850b1095090e26f883a80cf019c3cf850f0f3108f62da85430f35081633381678ce6113a043c48d02062122033c167026e021c03380350ec21cf4102849b047a2e7c40e423d8ec208ec42a855505ca04dc39e82af0272120c14f8c0310a1081603c807b0fce0234119823d1039059e0338035010e0abc0b3820515ea20743b0807900f6090c22f873c84871f9c03c807b011a08f609c8ba6840b20b424f82050d962142102caf5103a11f43b0854f0422127c57a881d05ca01e403d86d902720e4c39e416780ce1d84172882d010e0abc2dc87ff0b6212140b38205047a21542aa824310a2212c26e86b2848701fc03e8d9e847b019c3ff8167105a12143b08087006a01fc03c8567047a0f4c24a84a3103a1cf409c8759056508f62b387ff040a121403f807d083208f46d68851059e090c26e884a859f10ec19984ee848716c415785b90b6508f63e687ff0ec2009c009802510760d6c0f4833b0721081603f807b086636fc40e416780ce1d840438167016e02a4216854310a208443a787e7105a1ffc24285b105ca0abc2dc8035047a081412182851a05090e2ce8565063a20ec177833d09b60b3c27586970c65081610882e50b7200d42b9859708ee090c046873d063a0bbc2e782cf040a18d440e869d1a0908f6033823d0567150c428423d80ce1f9c3ff8761006a01e4013801300fa084415985650b3220ec1ae833d19a208f45ea42b383b213c41cb4167806a019c3b0874f0ffe0b9441685b900fe01f40b382b310aa0e5c6d6856510a2168c108828508ee08fc0fe8cb488ef12142d88d00872f1f9c3ff8761004e004c012883b06ba07a419e839183b632aa159c7e70ffe01fc013801300fa100415988511b5a20ec1ae833d19cd0ace1088cd48563151c684874e84af03fc21e420f8a9a3072102c07f00f6125c23b41f983f22e6c1d78b9683f30ecc1da8c568317099c2f54185865235920b3c0b502cb00940f84101854e0c8a043c0670f09020e6f284c080cf00d47078205030a1b0c03387190eea07e404182330ee5020e3b6848d1c221b8417285ad0b7201e4037807d00f604e421985c30d76184433d86890cb211940418769011a0e445d18b8b02ce0594107810502021754326408387c204e43b6848d1c221b84172807900de01f403d823b09361e04389877d04220e5c5d18c1f0db2020c043818b0b520acc15885310ba615dc2f6423b893618da0fccaf509321dcc09c807900fa01ec63f8ba7042202343be86cb0ed1019e7078035040a061436181f915ea095c033823b0e53210c408423b8b5a02d403c807d004a01ec2418139055e0b942dc8c7f174e308c11d85c30c720b4415f81f118ed019e10281851c1e00d436181f904ae0abc17285ad0b7201e403d854700ce120c09c85c30db22e9c6118639046a08e41688c8718e20afc3168c7680cf383c01a818503f22bd415780b7004e004c40887290e06114c26a88030f820d9c033811b189a2c141bb8c4e8e5300d418f82ef15ea384c381811b1005095e57a872f0e5a1264421803500fe01f412b87210a361cc46d687410e6d095e31b856b1c361ce20fcc205030a1b0c0fc82570e521d243f7877709061d8a3bbc2110a9e0abc17287770db11d26172854f0f1d1ca61028185006a1b0c0fc82570e52209c3a486cb0fad1d263f7807f00fa209c6d6881f00f2009c00983ad011a1d22394c205030a00d436181f904ae01e403d87290ff21c4c3e8808d174e1dde09c8763973e1fb2394c205030a00d436181f904ae0b942dc807900f6123439487630fc202345d38b9f17691d8e2d686371752317a394c205030a1b0c0fc825718e6151c2468c6e8e2701fc03e8dad00f2009c009871284af1cbc12b87248e2715843b1425784ae11fc5cf872c84af095c637461d8ae617422a1c55d0a8507e601a8205030a1b0c03f807d03f2124424d861d04221c4c39687290e411c4e15785ad0422153c23d82e50b72381c2e186d905de18843898bf88c3b08140c280350d8607e424d84910b8a187403f807d0a8a1cda30ec07900f631cc3f08bb50c3907e623d85c500fe01f439781f9092a204409c87590a8a209a3acc2af05ca153c60141f9806a1cbc3eb808d0fde01fc03c8027002601f403d8bd3174e08440fc8dad103e1d261ae833d17b91b0e2f986c28e830844394c39519a5175e2eb866f08751b0e09b84568c17122c62f45b38cde175a294c5650b8d061610285290b66061212bc07f00fa095a2d9caf505ca16b42dc807f00fa17cc396847d0b661b0434882578a9e156439b8dad0e61061603f807b030a)))) (q (q (ReplayFast.packedGroup 6 0x72c15182ab04c712743a641fb843e09620c6c26301b21644688411980920272065c07301e6060c6b2403380661cc201bc4a302f100ce0198379019600dc019875906de0f143c740cb80ba016c01b80cb0d862c32048c49f089500de0658037006604640fd812b06de016c3a48091031908d62b58cfc83a311fc219843a823304641b78033006e03fc05e80ab00be016c0e881fb025a08d41338b1d164e13f4423876106aa10a42648805089a1752133c44506de017c02d8091168213f4423851f10821c642e34235804200441ab835b00be016c11a84fd1682024458e42358fea040c30241d1846a00da0c6c37316450606324857a827b0c4c261868f0c8904661ba803281970de4019c36f019600cc04883810af1033e14682e90625024605e80b901561dd426a81c51a1210a2042c37f0ee500ce065803300be01841018c8e806702140198579019502161c080ca8067032c0428203017a02ac1b784290196018401b805f00662f341e3837f198d00ce02e806100be30f407780bd015610a41d6813101a200cc048843908a90216067836f099e0212067c0cb006e04c407f8db90dd202e40ab801d00c200dc06580cf0e7a053c248816106de171c1e2837f17c9033e0ab80ab0022027c24d836f0109032e2ec805b00c20cdc5b38731006e017458580ef16aa0dbc01080110302046c0958119164a13442658b690b8e033c2b7856d06b2032a067c3dd00be018402d8b3f017602ac067813d04c209ac1368b4f19c236a45b5413d84ce017c030805b167e02ec028801f014e17bc303863b0c2a07445a3822704520b2429d853916ca2dac09e818d16360b645ad42678176018402d801f00ea01dc5a38b650a7608a2067c0bb0156018402d8011019e03645788b4f0142159c18d82a883a30744133851103dd062e0c585e483030cdc39881810932016c030833716ce0dbc2e3837d0dee0ffc38787190e262d7c1d78b6486fb1c442b3851f0e1d06061b7818109361da406540f1807203c219bc73100b6018402e8b0b006e13545928235825607ee329871083031bec1b7806100b6008400886f706ae0cdc5af403786de02f4055806100b607ec1e18707006e0604214842f046a17ac57d423580be017402d8373167a2c2422684fd100906061e187070197018402d80938e92032c5af40378e0e0f0c030805b006e024c5af8b2509aa032e1bd8b668127016c1b98b2309aa1d2201bc7070786018402d80370ec62d5201bc7770e0e0f0c0fd806100b60df43cc8b5f00c2016c1b7837b16ce00dc57880858792171a01bc05b00c20dec5b3818106de032c01b85c70176018402d8051003e024c2cc855d0ad2164c3898b4f04522dac5b28261168e0f9c27d8084812702f405d80ab00c2016c028801f08560eb42b78561078208a45b28b4707c2099c0498235054e2d3a1e4c0bd01560f243b6842a8f330f0c383805b0f320dcc57c47998eee1c1c1e1805b056a0dcc0fe8b3486fb007400884cf0932127408a837c8e930dd43a4433986de0ce21bec05b06fa2bf23c7c05d00b60dcc58447778e0e0f0c030805f00b62cfc1b98b3c8e0f0dfc3834759899e171a2f5c5eb0eb11dd626a842e8ee70e04677470780c20f0c1bc805f0406331a329c50d0e0d0f0e0fd877307860de402d836f004200441ab844900ba2bcc22685d98a4a20321e1c36f0eea0f0a255c4ab0ca50f0e2ec877306de0de402d83c315f917661ba877288131764204477380c2016c3bb8773182a0e0457d477386de008400887728f030844679477786de1e0426787768f030dbc05e80ab08520f0e1e187778b8e0f1605e80ab078a1c64215476d8022201c3a6c5690b8d1b6640587a5051a1d320fdc7310db20dbc030805b004200440fd876d09922da41b9877316c51dd622487748edb1b640fd87770ed90ce63ec87cf06721fc23bbc36f00b60084008837506e61dcc5b0477586b61d623b6c1fb0db20dbc030805b004200445b3837b0ee62d7a326c47f18b507ee1bf87310db21db4264836f00c2008400881fb0ee6193467341fb8db21cc43b684c9098a07ec224806107020de467741fb86de018402f82b50b8e0d6c3ba8377198e07ec656477580be33240fd8cae86b70084008835b0ad60d5a3b9c44906b60d5c2b587588edb018402f837919d6333415a81fb19611da6010801106b6363c1ab476386e62d4a36cc06100b61b6457d8763070230523b1c6d90ec6018460b84c91056143441046d986f2016c57f836f08b6016c26486d915f91d8e25d87308ec3143428c882e8eb300740088d0902291d261b98b608e830e045aa409182c2024239ec73d18ce057c5dc473d82c205645d64733873e14fa398c36f08b5026e2b7809b07ad1c6601080110ace15941ac4713817a008437045e98926171a084c10915d6057c588410982c205645744091812217a408446e18ace15741d246dd888a171a36cc06100b60dd457d42058862081421f46c380c2017402d837516151a262b284ee86fb0184344837706fa304a344c06100b62bec1b88af88c23017402d86108c9b0ddc1be8ce28c6f15b42e34635893e1b2a308c5fd0c222bdc02e805b0c3704ac582461180ba17f402d8b208bfb17f4097813117dd17f6602812d185504860f785fd0241181668487328bd7111c2e345e3825e3262217c0bd0156) (q (ReplayFast.packedGroup 6 0x14c653c89f714b20ba441f440f8866248a01bcba516d2127467c840f037e34cc17c8321026a0b6c13882a7164e1b4c2cb8037094e03fc5d084650cfe19ac21e850114ed103e67c86d3081e214c2808846881f33e45ed8be3027e04d45b48b351a12151c67c85b70b5e103c16d820d17aa2b144fc883505d21a0c35c84650d3a129c30e853097ab16dc2d78bd505d20a3434886bb0c8219ec1898465034a129c2e8839704fa36d2369c433086a2972207cd090a8e33e417782ff0b9a1b4c20781a5072d2f8e5b48d090a8e33e42db8b3505ba2bc417782ff0602173400f840f072e06943698bdb929214044a146d38b5e1b4c5ea89f8974329ec4c5888917422a2a5eac50113e92e961d68b6b083f2e942808a9e881f107c20780c48d4b127425686a488ef11dc67d491f8b6a120448f4bd18ace0d2c6c44bcd828e0b725e2c04f06b200b40f44b6988ae044415d8d35028e04fc5b48bbe95ff10d457f4b6996d22f0e17c81d505b52f064f282e912652efe0888bbd858e0ae234dc33d0d3609e25dcc5590a96251a5dac50f14d52eb632c8920974b2a8c67c8a3e95ff046c57f46d385d21b4c6fa4ba188662e6a57fc4a915fd2e7e16382b69737046c57f4b978b0a35145c9cb0901892bfe57f84648bd716d42f542058236081259fc13502e517ae1ca85ea8a63136c2984a958b6e16d454a4aff95fe113a498c3f109711cf64f182e912611036206873c967b11dc297471f85d22cfa32cc395067a074432c866d026a1a7438f82e08f9f0cf459e47cd8f9a1f3a33bc435095219dc69f4b6b828e34d415b8d33058d20d62da854f10692da617c82db04522d9e061827d16cb12e42e84b6387e20e9a5b0c67b08c9297e08781e70575012652f804902ed2d7e21a84a91a812d5619984f6969f0fc41d24b438b06104c2cd4b0d83aa2c32366c6cd041a0b82512c56509ed20be4178a2487770eec11c8534945734f467a49299456156c2a68928945728ac2a789168d5310cc3544a5f82e605dc06e80a0944b2894243847d14452896512848114bd2d06242847f15212cfe143830a967b10c43fb46f580661bd232cc47f0cb12cde23e8a64966b01ec0128af096671284088844a965b13742ba85309653016c03080ab017a10b41c54b2785b60c84592c27101be0a9a16fc07b00fa0b7a591c07b1b4d2c7e0e58174963b0be418f4b178b6e16d45504b138b6e16d44b84b118d9233d2586c2710451247e35d867b19f5247648e854d0a9e152448f43fd88020ff45054945928a153c2a4894896172c2c2a6854f12412c2e4a3855b14b12c260dd832096070bbc2e84b018d2219041894a579ad20e2a4a2cac50aaa251a48ec91d14ae156c4a246778cfe19dc6a0491d8aa6155448e4aff8cee19fa31dc63b0ee92bf61438c9282c718340b14afb82362e3257cc0df01392bce5798a910906238a579c47d0912236a578c2e105ba09ec1144aed8ace364a33ec67d19e92ba657488c9090e238a574c48f0912291a520ca41090e12244614a419482123c46e4ad18926013c025844a94c7298c2408a28946f15342a58a26924710d44914a138ad2375a466ca1308fa120c4664a1394be122446549198ab21a4242ac47f10a9235624e814f05c1230621988bf886229f241bc48d106d0266251809890ab0cf432c47cb88fe122c51c46b38f960e9a272c4e50d6521162ab883f867a1fda41bc47f090a2352405c3e9101520d617486d0905f11fc2458485146d202e20e83a6901310842d0406381ca018a38fc20d0e3d1dd617c82da8d371dd434d4805829211d2401cd810b451fde2d88bfc8feb107426b4697883a166a32ec047014917ae19e854d0b621b4434985eb0cba1a5c1dd823904f11f362a587cc8f97030c05887ca8fe310842cd47cf8f9e15642ab891c8f9f24ec2ad8a4a8f9b153c2a689188f970a8c3b947a58f4a1f2c45e848711991f2e244848f14491e962458485091a23023ccc047013d1e5e468848f145d1e3e0d786b68eef15342a58a4e8eeb19bc221477387d20fcc2cf476d829611d23b4c3e907491b362a686cc8ec700cc3e547619a9e0b523a4c69d0e3d1cf620d80c48e6335fc67a471f8a96370a371c3f304fa08bc01683aa8c770be431d41698dc605a2366c4dd0d99196621986591a9a10ea345c67b0d151c6608185da8d431a8c35085348e0f06bc1dcc3b919e91b7e0c780c48b5316a416a46cd8b6a1e5a361c27d0b41194e019871e8c9300cc3db463b87921742302c1af13f117ae2da854b09b61e5a2bbc49d0aed000e06a80028bcb0b9471143c587ca36c213cc54b078909ce173827883f7158c0fd406384e6018a2ecc0e11ba1164e2818df68af7159c366440b81ae102a04dc4a3013515e62a58df28a771214424451f8aca13c228ac55f0a7d14262ad86de847b16e411e44e9874a0cb42254429815e02c4114802d07490ffe0df839687cf09cc0fa43e183a607ca1eec55f09e10f261f9827d0a7a162a1e3c66908790df623f837c878b0cf46f943c387860f142a9855114950f161e18ab90aae295a1e1c5490a9a152c526437d891a122c45f43738a2a142428f8ab686b714842858a1a86af29dc19e8a54867f140428a851314350cde50a8a1314210b660ea81e88553066c41e4279890635720ebc1d704f109b601d837b09d20cfa133c0e90386) (ReplayFast.packedGroup 6 0xc0a03bc83b181201fc03c806f00fa01ec60b860f0dca1e1442887b305be383c3cf884b05e22c645a28aef16ba2d3458382130422085406683df0652060c0798077014e35941ca8607011204ea425c07d00f62d1c4258b1a982f01e403e82df00ce15b412d4c15816a02cc033830296b719441b0484d80fa37c23cec75d109a08443ce484b85962d6a41dc84b0a0a20ea609cb590715303e2da854d091e1a42456c02b1b7e22b42394c0d91a212144714c0b891212144674c0980fa01fc6d641fb843e07ec12e80df013d301e17684890d21300669883229727284c5b44295852a2e4a5fcc4250b450b5610882d497e7087c11281e897e3063c6994be985e216e41718d0e97a30be418e461b85ca186a5dbc04501492eae2b684f0974f0fe45fc4ba583362e92466c1ed11992d661ae845306b12af6248849d029d201e0238806930f10d45f44981957a26044c34b298ad613da589c0f908e92b9e250844a957b05844c3422f84fa08ba431c1ed10c5057e67982f11aed056655e815f02b22eda55ecbab02c231924c3cbb302b22e9a4c0c15f18c1145e28b897d8a1e146c2908ab48a2f145c55e850b156d145e28285171585237e28e8abc82cb0594062442b815a030421542d1855e0b42456c19b0299067e0cf812890af21cc343ca350236257a073c0e70d0d0fbe46f8857036222b2197c3ef065e0db24b8c55f0a8125ae02a8057058909662b482588f8f0e7c6df4773892212b423a42f585ea0b6c6c3831c880f12a43e343d987b2101a041c4890105195e48d850f124118661f883a28aff1dcc2bf853e8c130e8423945ed85ce1a422f3c2af09120b9c6e682f10c12341c16843999a9e119210bc55714b102560c7814c80ef0ca41ef805900ee060c2fa85ed0cae18642f38399042e04e404a496585ba165413e853d07e60f3c117802d1aae0e92136c3af04d9254657382031721252e2be859c8e1315f42a045d5892611d221bc05d0baa10dc605812f17e510de0968131185d051e0a38dcf0e1103be0778437089d178e62885e316b1246629e83a491ef04e469f40f581ea03bc21e48cd855e0b02389c6b50c4e0b121e0c71300c2016c1c583c1165122661a786889057121433e46cd8d9a20aa431c2af05e20b0241bc569053a1672405c46b0a7d1dee2b18dda8dc70fec1c545e1874e159c4058dba89eb127c5e843d1906e23321e7c53d0dc5077e2b584f4823f15b40ef400d80aa359a001c3d10b8a0f3a000c12f00060ddc695811f001a00042f0429b8b5e246214ac29b052a031204bc97d130e1df43bd886312960b9c17182e51132254447b849d072e171c25984b10aee025c12982fb0641218e3bd85c112fa261c3be89711312218c44c849d072e129c4b58435130225946e4867f08ca04d45f848638ef625f44c3877d12e2262443182eb05da254447b82f905b60c8412585c70e3212644b2477b8ef612644b28863131225f44c3877d12e2127438c88988ef725f44c3877d12e2262458985ad1302259423f8dc90ef52fc60b980ff0cbe10f24c0c98908a626044ab477d89222fc23bdcde90d25025e3be877b12960b9c1728899012e23da026c04d1a6e04525fdc1ab17f5261e4c38421180d261e6008986980f255c4c08988980b0a3c6874c039b6e17424c0c50d13013006290898897fb07045fb497d931226042688507130e14a4281897c8ccb160c3324bfb890610cc081843d1aa609ca5fcc2771bf92fde17e82fb01892fd60e0832097e312b426b44c1835e12242604bef97de2b142a98a5897df15242a68a5a84bf097c12e8295045d2fb65cd82a6963f01ec03c8b1e97cf01e403f83d497cb0d242774be388fe122c3ea4bdb837e36e25eac48718c5077e0ef84f09783063c0aa4143805e050c16e4af782f205d40858bc08c37084411f45fd8bfa2c8430d8af697870d242254bc180f600ba5d6cbad14d2121c5174bad890a122c5234b1f815202cc58f4ba583420b725d0c485098508ae138822a96c3030c5b04b9b84e209dc2a04b6b84e2089a30bc0bf0c2d2d8605882a2969707541164b358332055233aca7d0cea2a22593c29d04bd2c5e2b285150a8a075448f4145892e05144ee89fb969e11e24eec4970e8e11d41d281451a5122fe36988bf14c9248e686810b05711d061ba8740923f15142c08226907f042c0174821850207c23e7c2f105c60ee23d8c1e504bd182e3058cbb04062d2a3d5c35b1432143c5104747892e11ca366c50f104106de3d8850f0f55025e0db80c5012e15da305c20104162cea201c5ad0c150bde20183fd13f50bd617a82f68737348c6dd839b1a490da6019874686570cac1b44683882a109c6f14037806e2da424e811105761a0c0df8179008e2f0c0f44683977e00da33ac395146900de28d80368cb310cc21889dc8c3b2d8435d425788fe10c408d8b9b089e04d433a81730cd2095a2cbcb69083f12742e3403796d600dc20f85018a0211fc2408a2e8a0329942458a3e883f00dc5d2847f19f229dc2808a7a827f0c0409f82dc806f2da459a849d006e107c0df8d3305f20c8409f82db04e208a400f85c70ae216546a285318962174220fc0370f9a2dac20f86d30b2e2dac58b85af0a62187432c850514a918764ed8a2f14ee0ba41ca891f026a1b3220fcb17083e2f0453287cf14f9165e4958bad128d))) (q (ReplayFast.packedGroup 6 0x394036402785c60abc17885f8804b130c6e4868c8037006c044818300a600940b2808a804b0b2c26f8027059230240448183004a014a00dc01b004f0224029884d1c19006e0c1801b05920b2c604808900a6137c012c521014d008e1728211051a057a00dc5b705963024044818300a6006c03c80270026009401182b30e72137c57b811117521d7424e87fb05ca31ec414402385920b2c604808900a6008c0098157022a137c06685210eba1e7409887e2819b15ac30740cb8866040c21e40a780f201ec0b887390f3a1f7a044c18300a601e403d80a702e2059404480cb102e302438540cb80a6029c009818300f2009400d802715ee0224251884d047a01ec0b8811101fe1abc2d682cb1812137c3cd87f9030a0f7c3ad4089814e004c0c18079004a006c0138af709461274426823d00f605c4088816501fe1abc0298213042a032c15882e5011203343d387a10f4617ac3d440cd85ca16b441a86b90cde1a74066823b042201fc03e8395041e324438281b1103d03363ea864d0fa1032e10980a70026060c03c80250036009c57b84a30d5e014c066851300f201ec0b880ff02ca21340888013004a006c0138af7093a128c10a82e3047a153411d854d00f201ec0b880ff02ca21340888013004a006c0138af7094608541ca82e3002601e4012801b004e2bdc24e884d047a01ec0b881110b5a1a4436886410cde047437e87ef0362032c186411d81fe316a066c11d01990856009802706ba08f403f807d0f161e443c3879508660cf42ab869b072a33643fb81d9046e14243a14213814e060c03c807b02e20444426816501fe014c10980a7030601e426f807b02e204440b280ff00a608543a885db0e9508560538013030601e4012801b004e2bdc25184df030a1274426823d00f605c4088816501fe1abc02985ad05ca08ec10a8e0b0fa108ee3f68c7b10210856108818300fe01f41ca8079014e01ec0b88b151a4213c2053c0a715ea08cc22b416199ea352c679411d80a6047410a40cd80a6146c3aa40a78596029c2b28c090476060c03f807d109a137c06681610dd61c6c39087370e2a08441ca8c91071e1cbc0d880890e390e3e2b2884282c321340c1807f00f6058432b875b0dda1d0c1ca813918d206b4421875282c321340c1807f00f205841c7808d099a1bcc3cd8395177606b44218792899b060c03c807b027208445ce870d035a210c372438f8f0e08443f04161909a01f403d81310f0e1be409c8c5d035a210c3eb413180fe01e403e807b011a2f5c5d1839502721e6a066c84d00f201f4381872d0faa1d4404680cd176206b439440a79812060c0118013022a213426f80a70e5a1d4406687de814f060c11d80130046045442680a900fe01f405386eb0e361c8439b8715072a08446088c910262346c5a440a7909a060c03c807b0fbe058426680a70ff21f843cd875b0206023409c8b6e814f213405383950cad08ee1c7823a8e17146c409423b80fe01e42b383d3093e08ec22b438f847610642b3870b08ba183c1c7470b80a6106428685191066159c11d860f08b91abe00d8079004e004c012847b0e4a1abc57b872d090211f4385472580f201ec57a816502e21c94246848f09121f4411d87ee8e4b1c9424584850e171c8411d872e8d5f122424186af04762042372c053104e302440f85031049133602987030df20e543868c090e15058603f807900f613343728c6902c22eba385c7050a061c2a372c07f00f201ec2668bfe8c1f127c1aa8be68a27014c28d87da8a1301e403e8d82871f014c28d87c485970e3c02941858e9e142432b4183816602a404481cb038612740c285290112014c0c182158a361ea20c1c183016602a404481c303961274591811101fe08542dc805305c6146c30741858306022405980a90396070c24e8b2301fe044410a85b900a6061416582e30c1e144c40c85db0ff5183e2d688130fe610cc23f843d0b8e19bc2a386d08597014c3d485130f5d06160c180b3015202240e181cb093a2c8c0888d8f030a302426f8ba901fe08542dc80530b5a0b2c3d387a30e8a0f7e21982e505ad0b2e0c18089016602a40e581c3093a2c8c07f8111042a302426f80531752090e2dc82e318c50856426805304271e2c2ed8790830b2f8c3f684810fa1060e05980a900fe01ec0c181c5092211e20c1c07b00fe125c23c416595ea006c03c80270046004c0128115092e2bda09dc84d0f3e20b423e85b7016602a403c807b0f66072c58f82e302e2128425180ff0ffe1f9c2d8864d0cde1b442848557048502de1ca854d167a118a029c053016e009c1b640cb80fe01f403d8c91059631a2064c5551bd502d66838cf2810b32540978c4880ef0de4042406f8406082c1048c9c80a701f403d805305c21e7a029c077040604ec428806f0592014c05b80b50166006c054807f00f201f403d81651c1e00d46608bc918ee32fc65a8c39019200c41ef8329042a084c065406f8276214403b820300a602dc05a80b3003602a403f807900de01f403d87b302ca1e14426879f1c1e0c0c1788cb718f22f2c6628c3b1986085410980c90062060c07983df0309181e24482e70b7206bc580413b981220ea066c7910422205a053c2110f220e543c3407780ee029c26f883a814f02d405482a301132134167407780ee213405a80b3059e) (q (ReplayFast.packedGroup 6 0x6bc09e417d893e345a083c2f104b903be6858b6881af0a842b28bf8807310c42428cf510561b0435f86c70cd219cc34788491a72113c07784bf007205f4095810701ae17dc0d9425d855e355211ec5b105ad08ee24181390c3908c62198c5b08ca03fc59f400b87da002a112c2eb1809082e24d87f4810b02145a8420988e6171429f42078ab6301a0fec34d0d1104be6468c39025e2cea0f8c13905ce06ac17882731bba0b420f7c39508ee14ba0ebcd590581074e2dc82af0d69073e6a28320839b16542e341a189b216aa0cec34d165106660cc888d05c6222a0ccc2e905ca22720cbc2ed05ce24120cac14d02a6066c239419383f231520c8c017005204520c7c5b90bd906361eb84950756000a0c4c3e90745060e07c814e82ff03e40c7814e81bb0374022809e82f70bdc1fe8a3c82e30bc467985df061d0026004837302e214642868ab482e30dcc46f41698ac21cca0afc56904750486014801503d10106020806a81e7158c10f825c81cb2af42e340e18ace33f206ac10f01a903662b48dd881ab078c15d407f882e073203ac19b126101ce5638ac902d101b62a48b2c80d3157c112833b09dd018e1c28ae680b310c419e848b0875015e174829a80a700bc112805280ab044c56882ba80a70e7c6cf4043981a12342448a6880772d0459b8a68801b0f341ea80e10139002e1418dfe80130cdc2c9833f1441000603a800116f1001e1388054800b09c4296400180022b94101820916ea18b45b940018036014c5ba8001015e02c402c4001800e2e040298b7509fa00245c4801b00162dc402d8001000a03645bc800d04ee01b45c280c517060f6c1ba83f906522e1c1b08d13081500160038b8100a62dd427e800516f2164401d4005800e2e040048b890036002c5b8805b0002003413b806d170a03145c1800507b60dd41fc8329170e0d8425e86510cc610146f680431a35014e0048b8905022084702801716e6346c07281d68013002427c8b8109f62dd402980af031a07c2029c00909f22e0427d8b75070601a46e081828013002401dc0e7170900260038b8100122de40298007170200245bc83750b1a00140058b71070e2dfc03180570ca22e1c331803b02e22e0a003c0730706001c6e08b7480e701cc5bc80758402081c5ba83e116e501ce00d800101ca361411e8b7480db0fcc13b81ce80c70f6c1b886d4801b03b40064059800208041018b79039e2b9202bcb8109f22e0419383db06de0d8432886630b1a102a01dcb7f17020c9c1ed805900fe0dbc002800107e200ec5c4805716e21b8c02d80e5039e36146c3827516ea2ddc5be84ff02fe2d6c03a4057800203a426580f3039500ee1f883fb000209dc0e7838a801b09dc6b7400783fa08045b98d1516f100060908ae500022e041c1815e800b035406b8062800300ec5ba800104062b92000c15f03122e141ed800116da065c5b7807302f600ec5ba805703222dc406b819d16fa09ac2f78651000900060c48b8507b600ec5ba805702f6001c5b880d7000211345c381a103362df45b78de104d60afc03985ef001a19440978ae502be00161b783870dae2dfa000c189170a001c5b880d707b600ec5ba805702f602b40008ae5000a2df40cc8b6f00e6064c0ca85ef0ca20d8c1b7806c832b064c0c48b85000e2dc40028b7d03422e1c25e83db00762dd40bd826116f206541b784ab06c506560c48b85000e2dc41ed80d70002014c5724193807613f45ba400583122e140038b7107b6035c01d8b7504d613f4002400783122e141ed803b16ea001c0c7819503262b945b78b8716fa035422686ac83130484572838902422b940afc0ad00d9048601d820316e9038e171815e80c72dc40058ae4807702b405f81f1002e074c68d803b15c9015612382a6807708245b9400b800e35ac5b9820700c62de2003cb75000e08045bc400781c6039c0368b85070600ec5c040058312015415f80050bde17ec30a800b03dd001600280070241075e1038b78839f016c07280c480eb01d413485ee831b005c016838306ce02c403440f386362dea01dcb7b0c262dfc6988b730076075c02d801b174e2e1c13b832701c606341ed805906360aac133818f0322064c5b78b6d00e603cc226835f0c9e192c2e9826d039e2e0c4b28b7683af2e240048b791a620aea0c6c37706e22b943098b7e830309f41f9853d07920e941d3802d08de1d3411440d984022dd2004c2650b1e03641ed805906ea082c100820715ca2dd45b98d6b1ac22dc45be817f030237141928009065217d40c68661170618f425e83ad078a2e1c2938b4e83030604158820716e6082c5728d6b16e208045ba8d6116fa05fc2c780d904ca0a4c11883db00b2195432886ab0bde0f1403a852703ae2dda158c20b0402081c5728b7516e635ac6b08b7106122df20c0c4f904ca163c1ed81810c4508f60fe8d3116e508ee2b38392842716d410942378096045210ac86f118628e451389cb17f6265a0adc98102b5084e2db85b9135106161ab8ab6830700641b3404f809e0d720b8c3af07b1059628d8a86827b0bac244813c8263052416e411d823a080c0fe8b30823b327c1048b3a819b0b840cc82da814f066c2368150811710cc234846280df029c037808b014e01bc59740a7840e08240fe8b388117080459540898aba2e6c2c0859c80a7) (ReplayFast.packedGroup 6 0x74428b418b80c2016c008801f0b8e072c1c58449069e062c15d41d18022007c3a681e8839312a40e441cb817a02ec0558011070a16642ec83c1054e36cc21641c985ce08ea0d4c2e705ed059e22b80d38392059c3a684210062284c14e80ab0022007c24e849b013e034c2688d7d1bbd059e0e484210172018402d801d0022080c23d8491157a126424e849b022a134426281cb02ce0e2c199851f03520ae405e8021074600c418a82dd162e33d4360866903a224a411841d183a234e440042318e4614ac3c441a98f061c44406811b0351072e10181c90936072a101c1c901c214a40e5c42100c2016c0108011182507260e485210a1e21020e4c8530a16211a0dbc10317d506a63fe8031017202ac02e801d00220ffc26b873b022a2af424d8103013e203a0c5c25103d105d6218826882df00c4055801117b6098c07080a082cf016c030842107160084008857b102a2d620abc49308950346175873080630b1c018408f8a361f0a03fc65f091a34e2028c4e50fed00c619c803100a21bec229803100a21bec03f808582220ae203fc0310e221b3467a86c70d1e06dc37481af00fe1302028c0310e2200c419c8051010a10e400e8011011e045415c408f8d9a33d4360863f0cd2127404784d708421484387408f893a129c256870108fe08c2042c031036e02e405581a50386023c37f808501fe0ae2047c2ef0dde0bc437882b902d60b72042ccf50d821b2433486471ab6212203fc0610392325c02e8c2b089a06dc02f805b03921c9c6468b2105d607fc3984051897610e422b4031875a01fc01880510ed60214179805d00be016c09787e9089a080c582408580ba016c67a86bf0ce6178c22b87e9095a046c3f58435089d0146018807f0c2203fc02e805b075a01442f18457095a33d42ed88010d7e1dc4218811b02cd014600e83ad002201fc308811508ae1274253803101fe0ce42e38397082e02ec05c80210022007c67a85db0d8219a402886a513ba1d1c18185370ba1014640087d309162122018c3ad08ae01fc1d687fd067200c423f848b10361f9420b877c80630eb43fe807f0c2203fc40688490cda1a6400e8011022a127415b81d90b8e00c442980e1104614a43f2884f04f220e2018c547075a1ff403f861101fe203442486710c0619b430f866b003a004408a849d056e16c40db816f02ea02143c182ef036e0eb43fe807f0c2203fc42486710c06199c33984310b621b9c00e8011022a055c02e805b05e6017c097805102360ab45668b0502662e542278c41019203440d48031011e0f8c0c540858c2203fc02e805b00be04bc0428783057e2b3409983070d2505be040854703b209543af82e9051a091203fc07f101a0eb403f87fd057203fc1dc81a5036e017c02e805b160a30e409985ff0c0219a432288490b8207fc189407f817202ac0e182b902d603fc0e5849d034a06dc05d807f0b8e33d40b786c70d920adc16e82e10c02191c177824d1ba604cc188855d02361b620b7ccf50d8e1804099811b0f9e1e3203fc0b90156070c15c816f01fe072c0d283ad067206dc3b7876b19ea10c436086c90cd2191c424843f09160ccc3b3807f01c21cfc067877e875b0ce405c80ab075a114c0e543ad867206dc02e861108a6044436681b118560eb440683b982361e0a1d6c05d0d9a06c4615805b05e6017c09783ad19ea1b1c347876f0e2e11346af43ad82360afc39382eb07710ce60db805f00ba016c0198763075a0ccc19c84591666194c37a82eb035604bc6158765057e0ee219cc3ad06661d8c0db80b90156072c0e18b33034a00cc3248cf50d92191c19c8369019e0f143e4848b01c21ed219cc33305220ce42b784d301350f160198cf50d8219a415c87b901fe21221d6c4590dea00cc3b2805d0f72046c62583ab88920ae219cc7d906721eda1ccc2e505ce224a1c9c393156e147450d43938a22141450a438981b200221aac56b06aa13ba1c3c07b0dbd0e0e1368bf286f30e5442a4377850e0a3c4a443758b5e16c453843738ad21b3a1b8c43513a90dbe4c589f905e227021b3c51b149907e636785c509ad064e0fc819317320edc62c407f8ade01fa1b1c8bd119209ae1be826a816f120426e8575016d0d861e58dbc86bf03041d1435d884e167a132c26509ad0b2e16588c7091229121abc3f31231045e25484351a7e101c2278135034a045c0d1434d8f2e123424588c8867f0de46744337863a2ff41914119893610742d183d301be0f4c08c83cc86530ca4527855b12790ca62ac855712410c365dc893d0a9e2aea0f7c435027207ba0ebc1d706190b2609c82c8864f0b2470a8862864b0bc431782c884e706b43068272861f1aa434584c08613143c45c42f7891a04e421982d187320b4216bc4890f1d0b2e243848f11c10b2617882d0810706bc04142b3883a168a158cab10c0a23ca0cac19508f1002e075800a819711fc06540ef9b3a03ba045c47f01150aae1ce88ac8537153c30d42938902261a014c55d0afd00560148014806f138401b4267817e099a141c56f1aad09261248b2484b30a7412c42818aba1c2213ec569164d09de249847281bb05bc06e417f82d605fa136c55f09dd09ae2d88c5e84d316c42eb41458aba247a00ac0150289099e17d8b6684cb124446a4261896e201203ac47100e906ce28d8a6c827b))))) (q (q (q (ReplayFast.packedGroup 6 0xdae45c82ed12250ace2b382b286d3059c2448a00866f084419b435d8952117a1acc1af00e70234039435389321d32055c57d0aba02aa19dc4a9086a117a06dcddf0afa362c06d8a1286730844350420f827210d41074337872a10d409c876108cd083e23b820e862304e457f430f827233ea183c0b10182070a182c305060e0ecc1d78bdc860f33941db8bde860b2f8467683b519cd0bde60a825484bb12cc0bbc58b0ba100e601c8176830f0bc40d8818704b90bd610880e285e703042c542df89660ab45fa8244859b12d42e842bf83220aea156c2a10559053e0a781831ae100a60a382f905be0c8458481b5048a2d942e883eb00522e4a156c1ff048a14c214ac63b08e5017e256805e84f3037c051401180220e1a139c011066d002e008800a80d3004403441cf8022073a137c011052909560088bf684a3004417a4245802219920a1c011028508ee008892284630044341422380222e5a104c0110819081e008833a837b00440de4203802217c20ffc0111a8907460088d0c818b004406241cb802233da017c011005d069e254867c8317155c16b41698afa05a20c0c2e518c505ee24b882282df362c23a82ad0501059e2468485116d014602884e309ce09a20b1c5671aad0576254830e82b30a842d1411d83aa0a02084c4dd0b6503c62be8567018e0efc2cd409d813a006469240cb88fe032c081883081cb0bc416b40b98172146c1c940d389b60e54219833d09020de402c82690cda0b343a440c78aba15f429f40b9942a023e2878a1080bb07b40eb40538b6a023c029805d08a901860088609005d01760308491095a017441185c7017202ee16d85390ba1014e03080550b6a014c047ca1f0b6a21b42d38b110bba255c5018a17023607b4162405380c2124c299805d00c22bd4249808f0896014c19680c680a700441ac87c70296014a047c0ff00c2023c02e80d308b61a943b9813501ca16ec2da85bd0175039603084930b8e12b4411853701721742069c061018f09dc256845a8177271450f88bb10da06ac0b140b9811e02ec05c89c6817702ec05cc0b900c2172c2e68735041225f42af85e906a502ee05c805d05fe023c2e581f514362564510877b03da0a3c1528ad681730bbc04785b50b4e16f44e28957143a280c147830b0c8618a46aa886c8157362c16e80750a7d01862db85b5141202ac505855d00c202e4502808f138616ec2de894b0b360a141fd8a0d162228ac32384a716060c2a055c5b7015502e605c80618b92172c03040b98b6e16d4504805d01720bfc11182da817316dc5068a070a0e004405c85b70f8202ec2e884b3018a031c1b585b5141201743bd8911140e255425d808f13861efc3dd8a0b0aba107c1408dc706ba22d40fb8dfd01be07b456f8adb15a62b645658add07ca069c137808d081102ee00880b90b6e16d4504805d141a281c3e083010a0e031450584270aba166a05cc5b70b6a282402e877b011e283450380b10a0e282c15180288157142c503408f8022023c05584ad0b6e16d450484b10966017417c82df0eea088c06281c1064235141ad8a0a815716dc0558a0d0b6a2824502808f094e01742dd85c91a6601d429f8a2b0ac215740bd40ab8022023c25b84b500ba0be416f85b50172287c0558d45017902ae05580088173004404784b7096a129c02e82f905be02e46a28321034a02ec05ec55d129502ee2dd85b50cfa283a05cc5b5001202ac50b8507143902ae02e855f0176171a047c05d05f2018402f845a80c316d42db8a09141a281c6c585071415017e17c85d105b634cc0a58149092211cc072863b0ace060202ec5b9132a143c4c9405b8ac2355a01ccbc102f100ce17584830c3900c6008810f107d00862d283c6803f10c411e401d83ca2eaa008c01f0ec6007c0108033006233d4360866900721b3402d8649006603843da848b002205bc32981030196110c3de8def092214a2008c48b003a004407f8115088612742948dee8073007c01884bb08b900c6019801f0b5a01743668cf50d8200c41b480390b8e17a46c984a10f7a1ed432985b7040d00c6019801f00ba017c030805b006202ac0088da51b26027c0f2827c80c3007c019808e80bf007c018842f0ada0e2202ec4990b8e00e6019801f0072016e29087c8807300cc2b2808e80431bd400fc0d30d9a007c23d810900b633d436086c70c7e1a3c0108167093e128424986f70dd21c042db84a91b9633c42038a2b02ba0ec45ea402180b6042406986cd19ea1b1c3478601003e00e422b847b0d9a02f405c80ab00ba008400e8011093e1284249809f074607140a7872b0ee206b46af811b02662e346168c19098611140788158807333d4363868f0d7e19cc0188305095210d46af8d4100721c5c250876a80b7042400f80d30d9a00c405e80b900be017402d87110f06046c030881b097212a45878c51187e07fc22b8447188e0c6c21b4109901a1bfc00f80d30d9a00c405c80ab00ba016c00e8011023a059c24f84a1013e07140a788010e4e34cc0d6878d04e604e4084812d1831047600f80d300c102ee23682dc80c3124c22b401f80c2017c02d860b023a004400f80bb1b2a07a205dc52900c20a4405d80ab00be016c153860a80c3059c069805f00b6062c03782b500c20e14225406180b6034c0b3818b00be01bc030838b069e) (ReplayFast.packedGroup 6 0x316029805708a62264062839b06d6014c02b83d70f9a0b1c0e383ef15aa0f52062c05700a6114c0298057113203120b0c3c507a50316029805707ae03140b082f91a660b6c0c0814f17e2066e0cd83210b2a17420c0c2f90302160c16641818b8a098417c801b039e037c21284290b42172413b41618f9a09cc206818107a9037e2ca82a103fe095425b85d0818b014c02b83d7078e006c5a180c504aa037c2e385e905b6099c6e98447057505662db85b5152a140c54d40df80a6015c1eb87cd04e6130c20640c5884a056202bc0570aca115c20f80570aca014c22b842110061b3c06f86171a921df416380c505720adc0c18d34818b143c029845700ae159436780df0842200c6a4877d042606640fe8407018a09ac53140df80a6015c2b28b4303fa115c210801b01ae171c12a847b09220ebc16d821301be143c20540df98c6143c1fc40c58a1e13942038c62813b13741ca830880af014c04e83b508420f3406f8057028e00dc06287cb144e120453040c580a602741da8421079a037c02b8037018a051c54a87cd19ea318c36086bf0e7a1a7c33983b305d2195c47a885d127624b42078160876721a44eb89df129e272c4f7865902c3046c26e839508a213e429740c587e627b202bc3b300ae33d4360863107c60314245865712b6272c0b08a4a87c72674245899680af09cc3e6805687671f3428184cf07c6122c1d943e384e6015a06fc0df079b006c1ff82df096612c40ff85a0876b02745b4827319f21f3428d840d07d2318c17283cc80af33d43608c6300ae12bc1f540578a060f94171805712010ece4cf8a7312c627640b0892686330fa463142738b7216d44da84e4818b258453689250f02275a04ec09d01470b1c11b409d80a6115c18c8421003609cc04e85c5014616842c282df07660312051c1ff0b2a0c5425985d0813b014c22b8421075e1dd42068319013a171c2d1849105420e9c051851b0792143c472893915660f8c25f43af880a075415f431988422d0c25885830b8a174418c84d684e7108400d83b504e616540ff84b3075d0ed6210801b0b460a840ff825507690b7e2e782de813b108400d85670936037c2bd8b43054207fc0dc809c8987318c0c0c2e7030110be28d8c0a840f081c344440d8a36143c4d943d78ace106424f834b09ea0f5c1978a568737146c1cd440b88162244173890088170bb417288a2880f138c267430f88660c3a1fcc3f909c6101c52841cf838a073a204c51b07810a6e19e82688403080414d403180620ae208cc2e905c6046218cc3190b410fb628d83ed1a5e123c46743ed891a122c46141b9837210321d6c51b11cd0dae28d83ec846f0adc15c8121046d0ce628d88d683030b9428d888e82cf146c44b41198a3623fa04ec567023206e42f0809d0415002e1cb831d0b46002c1914053885e059c26681670a4a13c45b480b90a5211ec19c84c30a1e014c489818113250ce6251852901710c26157833882cf143c29284e102ce0c2420584f106d6123c20342b3835e35e20b3c08f0aca33f40b340df875a1614159841d1a920a8c105877d01bd059e2788525011e0d54287816700a610241b58c6289e3007404744e58b7216d44dc44e38ab6153449f44cf94a2133c4ae44e18a1e285a243c481090e2a3a267c91b139a05844cc44078b5a33d420386c0899b1274294808e80530a7401444c38986243c2a689148987153c2ad89fe8127024c463848111b1024e2478483147901de03b8092867f1d0419f8b56897f08440468bd6897b235c24088c28977120c51c44b58ad6355a19bc2af066d12be17182e911fd05861088160895706d46ef4485869e13ca23bc44b08df126422d446992e236b42c383a2889f143c53a44378a1e113c21b43ef8a1e0fba233c5210a1e27ca226c50f089a2afc2a68a5288cb15542a9891a88c7273c2ad890a889f15242aa893e889b15242a98a50887715b43d843fd8a1e2502104c20907fa0e2a21cc5210a1e29d42428aaa886f2afc2a78940885f14941ad850f143110b67018d510859105e01787ac881b12bc26b440b8a1e27f2204ca170a9e244a203c5b50d22303c2a786568347131426881a2880b08a413886c28807006c10384ee87d3100c28783e88807100c245850f1485100e2878a6687fb0cbc00143ef87de06ac0d7887a87f322442ad88c484b71e6412d43f38f9a24e41748ab3149229ac2da840287db0ba4175888e87d7241c172898c87d312142438a2887cb2424172898e87c735ec55943df803615a40de85a28737143c4f6419983320e6c17382ed11f90f6e016801903d10f665408aa50a7629aa1eac51b1482318a1e9c50f15010f362878938879717541f883be8793143c52443c78a3629021e2c50302c90f062878aa4872306d424b81410721023e28d8525011d0efe24983b9832a03e423c409d8ace027408c43b583720c7a1d7c01b0b420ebc0ff83b38372135a0fcc4811195031600d81ff018a07040fc41bb837605ca1d8c413084a031210cc2190715042e59a8dab021635c2017c113005d0e6e175819881bf159c15980df07350ebe2e284cf0b350eb62b38696836728dc0d943978b8a16721c4c0f902a501462468050870f0cbc1c5405188620142017c10d005d0de66ab8a9682bb04e40ae41a7835e069a1b4c0f90229059e0b383691165)) (q (ReplayFast.packedGroup 6 0x2bcc430893311f6241449b892f0622224a1b8c30512bd0c660f0834906310d4e15b845908b60d4c1b5c1e5001108e66188c3704722e421b3c3dd001103a60748bec85330a6418a822905b50d8e26986bc86b716643ac41158c5a358418e40198056006408a41c5815e02fc0e2434186b6288219fc1c5017e0a9a195c4d5064500d6426803480a7112415d404188b2116c24c832b0082014a19cc57115f2000a196c49907ea0fdc26b83170ba1014e004805309e5010624c85c70892002427682ba807f00fc02082ba8657116c19584d506460c7c0768275054e0a44004432b864e0cfc195826b84d60e041bd8b52864f00fc02082bc8203030c0588d2d02010c6601782b88617046c4bf42f794ba046c4b342cb90fa046c4bc42ab842224aa150c48d08fe236a0d4c8eb136e25fc0d48a98821314ec21885b1055e0422139cac50a162b02135cb5706fe339a130cc53189e163c622425b87c20ada12cc487147611f4521423b8476272424188a684a322ac09c89e2840b081419684788477123c24088a8813316fc04c422f892a14a2111ca8d0906237200bc659002d08560fe84a484170b840668182840b27ec2ea41fb89221d320fcc04b05b106ce0d581b283bb07845cf41cf966617cc1a48140837b045c15b82b915e2079c1b441b99ac207dc16d41b5893e1d320d9c8af0362238208fc4df0ada2f9408f8416834b12440dc418785c6061a0d0c2f905ed06761718326811f023c1c9419b892a0aaa00ac02b002906062d6837480fb2134128406980fa01a20b8c2e302e105e62d781a082bf158c0fd414184760ada06fc3bf074a030441e83ca80a70ad4225401b88fa122446b401786e2274a002c141003a057c0a0801b000a014c0b082ed05ca009429080df13762da422986c5002e113a0b0c52107f9057e0a0801d000a006c290846705d20ff20a0c0050a2d046608c88a105d6263208cc2e305ce22aa08bc1e1057d00860568390803714840b080210036128400280530222045c1e1834b0895045e02980050042006c0af81610222045c08c85b518c62f5423e83670696055c0a041618042006c029834f1665057e0b0801a813f027c221401b800a006c28b41418a362a5a04fc43f091610c4519401b800a113c0af85b50282006c21c8c628037057c2da80050282318c24582350135005e0028053003613cc00b8333057603fc0bc84a7040a027a0bcc38507fd006e24e81bf000a005c029801b013e05e41ff877d094e095c2878a9c82f306fc4038423082236e412a82b50ead026e2878a528043026c010800500a60d3c22981790282318c2da815e82f30b2c0b3c56b09dd057e002850f157d00860028025000a026c0a0815f089e1234010415f800a037a0a0c00500a6113421b81e50339008667a810318c60084360409b800a026c0a0815f02c3114c029415f800a045c2da81190912318c2a38d930785056601583a4828300140ac809b0282057c081800519ea1c643608669087a110c2d28c630a8e0f0c273837882b300140ac415f8a3621fa0acc09b091a050628d8a6e8233146c5534117800a146c55c40258a420092085c4bd091e12ea06fc50f1105027e2878a848137146c474409986fa02642478483144502662dd85c106fa07e41b1403198060c82012c50f11d9005e2878982800b014c02b8005002e1284088808508960e1406c82c6802f015c002856900a6006c5a18aed108617a400b80d90b4600741cd811902b20f54171840d02162e7a00bc00500ae2bb42b480531686006c212809900620a7441b802504aa377c5f8822f002e077404f827c8063001402b856907f6171c23d8aed0bd2210c00e839b023210240ac816107aa0bac51584a90671001606f8053000a015c20c809b0682036400d8b9f03ba0b1c01840df800a015c029811701b200741cd80df081a09cc171811904c60c6206fc5691686037a08bc00500ae014c212841301a2014c21083e900ae00741cd8117081a09cc1718c630233146c1e4854d0a1e2aca08bc05300ae104c2128005027e026206fc13f07bd034600d809904aa12aa002c05700a6001405680b1084a0f7a002c0570ad2014c5a18004804b15a412d8258800b015c00e80570132014c01280d106e612cc16380df06020b6c00282b681bf015c1cd840d05c609cc0298373050a108467a87310d920694323877d04160c2c28d821507da318c178854d012d034602b856907360584029840919ea171c36086bf0d8e18fc339868f01be0c040988ba5094a045c2bd8339050a06bc06840df99ea1b1c347842f00ae15a4029840d04e60b8c63180df050a15ec2d1851b03660fec1e48ba10a9a06bc1d640df85c633d4364864706161cc417880de804b006c14e80d904aa0dcc2bd83fb1bbe10241f681a50049042e0de82470199037e0d78166818b143c4bd40998ad2006c0de82450b39018e26e85e480af015c0298453018a2da444c827300c60e6c08c80990f9a060204cc56708320d2c2bd880301320a8a031c05300ae114c0628111010a018c6d28567094202c420985830b420c6c0bc8e0915cd018e6d280df094204442b3889916d2006c27481ff00c612e40a08b09021606ea0a0c255048a2d9206fc0ad05fa06d40cd815e80c73694250801b01be11e413b80630b4205042e782228303102428d8bd50791) (q (ReplayFast.packedGroup 6 0xec368823d0cf2259c43a8a5d14d22d7c53240239266008c55040e39342259c4ed892b14f60aac07141798bba05e21afc197007608f20c3c9db030e21d205ac30d03020f1c02189a112ce276c15580b486930fcc4f841a995322a0c0d484a915510b5e4758a99150623dc55441a993e20fcc0d44063855e04e403141b391821102083c2d7121903260cc80cf01921aec1a48625020d057e0cc835f019e057c0d943d587be1df21becb0b0a020f5c1ea88c1087a19b433386991a0e0fac1f7837c877326bc4f482f112ed0e961dc83a5169e030441e8474866f26f44778a87153e261452a8337128501665438a7700b229521faca8314e214ec5544353895a12441a98474859326f44778a9f059226121f9c9b705e225fa013c9f1157626dc4bf802712790e461c88aba87df0cf41d643eb87d625fa1f6ca4f157626dc475897f153224f419b8a8287d72aec4db87811279030e53b84dd01850dae52789b711d625fc5548a99127a02341b543e98a8a14fc2c48df886b3071c1ac43e5912a0bc444f40b5809a02d435d43e383220e821ddc197175a27c44a989f513a2276c4c889e5067a1364157843304d1033e17486b7019e0dba17bc5b105ee21d204fc50114b62b0c1918949154629ec562809f072a13743368c350cb61a741dd429b853621920c3c96714ba26840c38a6887bf05ac3b9429b90ce0abc14d43d5832e259c5328a7714e226841ea86d3055e18e40bc43d7832e24344a989f513a2276c4c8801713ca27dc2d8809c87ab259c53c892b0f02268217bc5b114ca29e417b8a2f072a2b3a1d6c4eb0af21364560429b90e6221443b887509b210c414d43ab911221cc442887710f221f44438435095202da132c2db04620992196c1c7121a22c44a9832d13a10d661ac886a865b2784196808d15f50b5e47d83ab126d01ce1828ae9038e0f4c0d8807282b316e416b4095895a1244183877308e6056404a40c7818e0eb414043d39136234c452818711c504b60008aeb025a2e3211dca471336257c0c38a3483570d0448688b112a627444f089910476279419b89f6820f06ac08342f391821fda094c1290ba202fc179435995d22184439885906b221f21c9c1c715d20d041c9430b86162a0a083c89b11a6041c4524093958a296c4c58a8b129223cc0498aa3066e27021e6c57503dd0f1e2dc85b5137d0d7e43e885906920b5a175c35f13e10b8e4d882f112f1013617582e3114900be017804c87270e4c486415f878e0326064815f0d6d0f2e5548a991506220433b897e8793270444489f913162a2c0c38ab0878f033c0d88348819f170c35b8647019e241417888fa872722c44e8832d00e50dd6486890510c223ec44981f112650d7e1ba8aa88607174413dcd1904f60c0c016835e8693219c178886482bf0e4c43040f38ab6155452d404582be0114079402f869200ba1e2c3c308d2346411385890ba10f0e2e486190a7d05162ae857d028a0efe2cf8b6b0501062625c8d8a828b06240a243a38c320e8c2e880c1060509ae135802e876b0bc44ba43b3935a2284260898c875f124c08883b8875b15742be80bd0b362dac016818886a720f46d7842b0ef90186256849106a601820d8c1b10356238a1d5c90510c2061c4974375910225fc4db81871505085e3bb821686830d041ba890c87432bc41cc818286eb0d041ba432d90d60cb44584399817e08a406642598a0609621c9c1ab11250dfe4d589a104ae2692071c28d01c50c8e191888885d30ba41bf4391936e084449e437d86fa266a174c2e505d226421c7ca7b003e2a2a1c0ca7b08fe2a8a1bfc90505c624321bec9d112be24843c08a58855729e415589a0827704ec40e437b85c621121bcc53d04590dd6175889286cf0d9c2ab8559122d0dc65348a7b080228ba1b5c1390bcd0d9e492855b144d0a861508a65090623421adc47b0d961e921a9c4910ed90d0617682e911610cb60d681ab13d50c8e4c5811b15150c16464899b12be28fc0f889d0828b15740a2853e857b221c42c887710f2219c4408873041e218213ac8d1134224ac5178a6505ee023409c8b8a847b230411e426b87420efa0d4c1a914e1065e2db85b91355030e4688a65134228bc0f78a5c8173064c182811b146901de54f864d14ed018e2ba806280a70e640cb88a4808307445f285c5178500fe29185111585002601f8459001201dc222852908b201dc02980090172036402040b988b201dc222845b00a6002420e874d1789014e0298077818611641358009144a02e4061800904ea208c22d803500ee105421384d5099200c213ac46f08b101065768bc48013002402082bd04ea014e0298458857b078405c403184aa00c2004c00908b2030c13a8035069200bc15d84ed0dba116213ac27509e6002203bc0c308b20cb403b427581861164135c2b508ed030e19380c308b209ac15e82750633111c411427584d60d9c061426b84d61164061855d1086116a135c45904d60dac13a8319001109ae061826d0011000e00183708327064c464899b124228fc1088139183d030e22c83ab0186116c22c826b071e02e2135c32304d50cae1828a5886470d6c19540c388b20eac0614275909a019a061c27504d60c8a03ec229045a02bc05f80c300f90c8e002834084eb0d4c22d84d506460c7c0768275054d093e1278d7286e7) (ReplayFast.packedGroup 6 0x46c16281330c0218aa04ec1db0392136c04e82110a6a326c3538621040102764de894d10ce02744d241c991e22a244c4888714b2023408d8b8e80ef24dc4bc8aad059601da0d9cab7150625fc440839103da046c61b4191807600140a2c55d00af17a422b403b858e002407f805715da159c20c819103020514109800500a60c3401d414d87962a644db813911d505162be83be80af053400c8191028a015a0a6c31900ad042e18b8d2d1a3e1742069c3e703ea09fc03d40b5839202d204ccaa911d606bc4f8403580da004c07b80ff058e00d4004825901c205345db838904f600640c88099028a1f341098005057a042c13a81b30cda1a6411c8905125e251c49080d3126506ce42481b3067a28d211cc1db04720eb213dc245058d09e646d808d147d042e029810b07d909660368516847314140c2406d80da08e422b4241907a0aa41fb423980260ad416381f3890a0022059c053066d027608d807783da08e2036c01301ee08d416380350012091413c806d0aca14a406b814d08420e2440a8b4301660c540d1406d832207cc00c8bb701ee03fc48e8223107a09ec1d48063800a0bdc02982730126018c13a806d013a224a036c06d128624144978933124213741e6406d9182018c029821305160654108806d0cda021c03b896d0cea0a6a036c61f0d3a0904036825884f712441d242798322006411a855f05a60f12122c453001107c600283c7061a07040f880e4816b060400280b4844f07f422a415d82ba25ca0c9c2a5051e03cc3d28079032508961478ae2842b143c232420f8a0a27d20f8c28703e2181c102c505137903960cc88fb120a224c48680e5126d07064498287038106764bc8aad033a26c2044c57d12e202246fc851e835315942f441a5850e240a02cc50500b1063e002815993ea142c4fc40cf800a0f1c4a280cf056206bc1718224827b0e7c1f483dc80f303cc03c8a7b06de270455885b102b101e6079828f00f206bc09e831306e2100432085b1031e266a03cc93712f22ab403c8a46816b06a405a88c1034a2794458895313ea27844c889eb09b20d720d2c005033206920f8caad0a0a2aa20e4c567031315f405e859b16c2185c0768de70311029e0cc81c3000a084c18681ab15e60dac0ad85af014e0a1c2e181c10c8e0aca0e1c55d0afa0a0429f827b1b160fc430c84b9005a02fc11341a582b60a1c0d281c1914a226c17a88f0834b0a1c109804f0b6206942a780830c0e2a444bc80411559020e4d589a5136212a404141a5937e06944c441b7834a26fa04ec19711b6232445288ef113623c4369809c834b2a840208ac0832b26f44a689ab133626fc0f68395011a32f413c8bce83272344452889b0b622fa20adc8fb1286241444980411265054e49a83b90e3d005e0cb89e513b622c44f0899113d6005c2d881c880f307b40468bc6809f29944b38a771342010609c819c80270ae40098041057601e40278013058e002422b814d895a124421084d7034a070418b82450ba103f66fc8dfb05f601ea060c56505a6115a059c24503fe0e5a03cc5170026010416382bb009e01e422b40a99112142c442407b838a0c8203cc4b5001212b424882d30ee611cc276855f065e088c0a6802b0ed21df46b5838a809f0b1c004849302ae17a40f8834f069604840ca851710461b8410280c10299004e03d801300f202a40598e0f059e070c68d82c70bfa056c375404185720aec1638009008203f41078215009e115a093c667136e19ec16b411d87b6047402b404f8242054c093818107b60a840cb805307c20384210865d065204740278b4b07da0af41d481b70da60bcc0c984db0d0e14141ca89bd130a0c244a142f38a0a2b0210ac20f058e00242948215058e00242b282a1032e014c07087f1018e15cc585868906660bcc061c0c314f1083e10783db08ae038408e800485371374184420f858e0024294821501c2031c00240fd808203f422b4151894a14cc00240fd81fa145a081c29b110103f602082b9058e0aec11a865d041e03f4002805304e6024c11181510206018e42c888510ce219443c806310c1040e13a825d0206142c4a1425d8a1623ba081c1030a16000412cc08d14a9088e05f80c105fa09720dbc1b714c9083e15c82c7046a0aec0f080090abe05942c48df908d200ac20141b792e62a7c53e88db03da046c0db40f381e624842a9894882cb157c4b88df91bf6346405785d1098e0c82094c12902ca217c2a9885a82cb156c2aa8870825305842ad8555118e28f438c8a2c80830ae4163800908a60fcc0208aed1132015a053c0a7126d015e12c805700a60dcc15e83ed014e14140b289bd11de26141888a9e814f29fc4d88a91155e238c1078a468037006c11140418a2e0ae416383f301fa002422982bb0702029c02040fd9b36067c094404181fa0102053c151014e0fde05f80c105fa05da1f9c2bb05720b1c004845307d60a041f9851684b32ba412c8a4087e70ae4163800907df0d3c13643eb84ce37e21c0c44b069e116a08ec11d028907c65e183da82630c040984097937e025c44388f103e22a82026c04d11620b9c4c84305860a21ca011c0e3070211fc4b989ab0046279211dc9d1047621ca1efc43109b609a2065c139019505c60d78170876b0ed44d642cb859629fa1ebc2dd030603045d281768077)))) (q (q (ReplayFast.packedGroup 6 0x1afc334862505822334161896b03d601c44728a4915020f6407a843100fe041435a8335001d01de2be880b1b1501b60f2851e80a7014c001401980060064029c0530a2d006600c800b00061d3407884a480b329c44758ab7150625fc44081ed055e021c18586670c4a0b12027c04f13b5006e4de8505136d006602c80030036016400580030a2e0064047406780b2103200cc57d053e158c210859f052e0a0429f82470746006415d40598006014e0f283dc804f2bcc01380590272019c02989e080cf04e42d784350952117c16884d905e227d2031ca9911d62adc4bf804113e1007e00f89b08017000c08f800b092600d63a685168017000c08f85631086002c0a6801b006716bc0cb8003040a007c01a896d12e6254c44d8435095204e401985570aa2257c0da898a806b007c0268197055e009c01a80599162234c477843502f2218a01ac04d003e009c2d7813900a627d401a89e080a706bc192403589b20cea013c2af153e236c4f281ed05e206bc0eb401f93d62a4447181390339002e28d8003023e158c421800b003700241678517002f036c2be801385f60bf41d88a128017002c00b8013055e103200bc01b129e005c4ba401382320f0467a86bf0c4a0b040f689ed0e0e2392005c01b0016004c4a78017912e25bc0d38968802733d435f86250026005c4ef82f11345005e363868f0d8218fc2548d3f07660bc412840139526269c43189e280170ed44f34003802603fc01a800b002e002415b81d9049e000c00f8aed1b22058c23d83eb03fa06041ed828104260014029830d004e349c20c8567075a0ccc5a1818c804f049c1fa401f800600d400982b70096002c07f801f0f4a009c16c82810f9a001402983c703021b44337805907e9009e29480c10949007e01a8017056e002403380130006043403c83db001603f414080df0239000e28b801f0006004c01a8017056e002c07f84b507d6009c00283d100a6010e4a28213047a0e3c2858a76803f145c001800b0f4a005c01a801301fe010c029806d00c60f1c079838f0a162a1c00f8a7680db03cc02987a5094a171c2af806d06be29e2036c0530126142c0594043806a005c021800500c70adc0f0855f0b8e0fa4013846b06f234642e840438006002c0a8403b8abe0012001c035002e0adc03380090016004c080806300060d541a583db00860db420d838a8007004c01a8017056e018c0058101001210b400183db06da0862001c03b002e002c01a8101085a004c15b806301fa03dc1278009069e009c1208003070e0eba001c3a707560cac05c800280c71ac460040438202095418e833f063d00ee28b8017001600d415b80fd000a009e2af89710b960c74074831e802f002c00980ff002e00ec031818100da01dc0218095011205a401340898076018c00980ff006a002c00b806d00ee0222013c1f1004d025610789f081130ca404a4077800a05a41cd87a500ee090c206407786ce33d43608669109201dc28d892c80ef15642ad8a3080db145c031c03b002e002c01a801301fe018c0448077045e01b203bc005078e27ac4a989f513c226444ed810913ed01b60028b0b0086066407f81c100ee0a1c036407983c2081a03bc005078e24ac2d880e480db0f1c03685b1003e343c4b682f1134901b653489a112ce0aac0b8406380c601b403b81590086038c0e085b1019d01de2b5813c80db03fc0318043033203cc03689eb13c226444ed85b10fba14ea036cbb700c6096c02182a5033201e40c988f280c700142af813d03321e940318467054a318c2dc8ae3044a0692031c21508c6085467a86bf0d92189432380771af21c7c0a9855b00c500ee00b800b006a004c01d81a900da0bac083855915da025608381c701ee066407f8bb704760d6419683d3036202345d9406d802600d4005801700762bd424980050afa15740b7826b0502116c25b82210762166a031c1af07c900ee28b82a515ea043401d8005078e25141e4810700c6066c0e881de80c703fc5db839315d2057c1468ae080772bd413581e107b9005e005803b00c6005c05a80a6802f018c01d81990016004c07f806d000a01cc04a854f002d01ce002898913ee06dc478406d8aca0622031c03b0016004c576819901fe2edc0e1800503560dd4585807306b1005e1af804f002d00ee01d800b08ad00ee28b800b08b60d3c0b38013006a002c22d834f01fe2edc136806c8017002c01a823708a6023a005c035002600ec00482b70096114c1b4877300260e2401d800900ce00d415b81e108a6093c11a811501fe03dc00c80970752018c2b285c701ae002c5a18255034607fa031c91d00c5025e2af816507d20d5c234404f809e234204ac15b121901de48589031282218c47c403b846a00d400980ff176e00ec03b856505a6001418281ab06ea1acc04b8287013a0f9c115809504220654452409597a60254669409d99ba2f6404ac39504f101de5db80ff00da08cc2568491012a0d4c589845309ae00641c281d109e501b61528005078e2c2c0cc83050356024c1ba828f17b22b8413c8481019100ee2af82d30abe00d400982b707d2210c00c846907860f3c1814035802601b401a82c701a6096401d8163028a064422b87cd176e0ad407b80ff075e037c1c6802d045a06cc03b809d11f6250c4828893125e218415781ed035a) (q (ReplayFast.packedGroup 6 0x157c02b400b8016009c007800300162e7c09f849d0026098c4118d35177a043c0b582d905b6173417f823109ad004e28b800f8006002c5cf81e5001e14a42b2849d0312165a007c00b0d8a002c5de811108ae000c0058b9f177a0ad409f812303ca0a9452f81dd0372213420f855f09da0014578816d001e0b6c17f818f0c160ddc0358d1b197631140e580b100460c8c2c58012801f08a4057801480172ef4001800b006a003c105803100662e7a018c00f00062ef4018820a806b145c007c00b001e000c5de820b173e07541d08635046a115a019c2470af6023a018c1f9173d00be0178af0803f14a4411801f1a6a0754017c399029d008e4a181ed11f500861ee8516803f0b84066814e803700fc3d5400b8006213416382b70572096c105800b0036079410d824d048e168c00f82dd06020ec4047401f858e0ae40c180650c15006e00182c7056e0ae410581d500960b641d085650afa14541c183bd0b35002e16382b70016079428b400b80060b1c15b82b90416012c16c81d50742002c152825b070601a407c82dd0b96145414480b1002b346c305401384c20a2c42b8cdb17b20edc66f400b83aa012c426802f0705000e001801319f2002c25a851680270054001800b092e00d400940158006002c24b86370027000c0058497003e00c42e380210a8e008c0198039002a0f1c092803b175a006c081801300ce0abc0208ab7030a2a1c1ef8a76808314140f684dd030229c4541830b08621c4a01dc4970222055c0248333026a1de40ec83e1169606cc1d686951a0e004c28289bd130a250c15782e505a900e60198003001605ec28b40338006007c01584568063007c0018027858e021422b40238006002c24b80051046145c2af8460803f002c00184ad003e005c004401f8006002c163808504b60ae41ea84590842039c152860a8017000c0058cf90d8a145a00ec03112fd002e001802300160074004851701b2109420980d080270bcc55d400b8006008c00584570222128401580270072004c05681550375004e01980a08017002c0118003083e158c131849d037e004a005c0230006107c2a38245001212740df800b002e129c00f894d12be259c4b988fb12da0b9401d898904220e54149808b0d021a1407f869d0c7205cc29a81350b5100ee001841f0abe157428b401f8006008c0048017096612c409b801f05be07fc404401f8006002c01181bf093a00241228017094e00ec0cf8197003e2d8c17b82af117e140401e80410086011c26e8da1072a142c52d4047950e095c4424043910e095c54440419546142c54f403d94ca29ec53b8a2f016e29e201dc37f10cd00c64408a9914e2095c5414017826e06fc1ff84230842104401881a11aea17442c482a68017000c00584a30d960012005c02300120b3c0058005002e031a005c00b12f900ce0238778804f04841a24013844615dc36d8253007a01bc6ba82fb03e9002e0028027000600ac417801d018e002c0098c6f02c1002e063800a805704442508380804f000c01d841e802708540094023804e000c002802319f200ac01982c7010a0eec2808213030e006c11d82eb117e0dea019c027000600141638023010a33e40158263056e076415c80ff06f900ae00182c70046021401380050aca107c09d8141005a00ac103845c8047145c00182c7039e009c00e8bbd01fe001417480230085009e001802719f2208c2ae857d093a070c5cf8541048e02f2013c003177e115c00fc0030033107c2af8516802705842ad809a801714844dd40038006002c009801f0012009c3a6829d08f600cc00c83c7003601642bd805d055e0bcc26d8505150e29dc0c2817480670a742b4800903ca035c21d836109ed009e01380190016007c009800319fe09cc28b805317de0d341e3856d03ca045c169825f117e0204020804d09ba013c019896c809f13741578b5504d101364778885153e0b9c065404197de29dc53d85750185009e0098456803f004c0058003000a01c43a6847b0082007c4b3896d129a25e444d8953004e0a0c0ae4027800a259c4b68431078e0134007895f108a25fa00fc0030016004c0388041000a0f1c02680510506013c00f807300c605342a58077055e009a03bc5b1009a2294041899080c7000c005801300e201041138051800a0134007801b00a20bc41078348808300141e38cff03f6013c45f8073001e018c02e84db0b6201340208205055e01dc35189f50c660b2203bc2af0b6213740e986a30c4e19fc43189e5061e22c2020c99b119229544e88041147d01c6001800f0a2d00ce44d898b12be0f344b940138016000c08f801900e21d342b48aed1086124c01982cf002605342b98217040a0bcc28284db11de2a1c52a81ef153d00ce00180710e9a124c2b488430032047c019806380c626da038c00300db047c28b4053937a142c4e0401980160012009c5690012284c00984251bbe131c2e8400f858e0a42005c0030ac6002c00c82d300a61d342a1857d02d201b403b82ef0026003c026801b00a2019e4bf805d8a0a2612028c181055e01742dc82af00ce14144778051150d019e5178a6911a2062c4ed405d956e026402e89f0801f000c029856300321d3403b800b02d201b4169835b0a4e019c007851b0189004e0098008801f0bbc28d8bb519ea0abc2dc85ad0d82) (ReplayFast.packedGroup 5 0xc005877505f20004003824d048e2f441908bf106c603642e387750436087c17c8d33001e36342528d2d08da05da007c8430bd234b42c5810a800f0004001800b05f20aec0038ddf01ba09f2003c00b0006000415d800700be01b422b40078eea086c10f82f907ad0006001800b1a661dd400781d50002012c15a82d906d22c7403e855f0bd205fa000c0110006002c3ba800f05f22c3400080ab000e02b40ea8d330012115c1f781e900aa053a000c00b0006017c3ba800f00222c3417c8001003e13146c5400180160024001805f08a61dd400780111a620ae418d82851a6603ec0fb820d0cba0764009803101520054000812d0256254200ac0150a16296c0468948802b29540468942802704a4012816105da08fc3108b108023000c00582f90642000c005800f002234b45f88d330eea115c00984b908da01541c082d88027000c005800f0022115c17c877503aa071411480ab17e234cc31d80bb04ee171c0a7844504d9004617c84d10996171c05d8014801f000c00582f90eea002415b82bb001a003c0558011057e0a6403d82288023000c005800f05f20aec42680130262124c00881ff039a0b32008c00305761124005800f05f2002400680ab1a661dd41908d2d038a1ac400880eb045200b46d1401385f234cc0c1817f174a0c842e884470399003e001800b00120aec00684570006002c00482bb001a0be43ba8021001e15c42f4826707ad003e0f9800a801b0be4699805f030605fc05f80ad174a0c842e882a70afa114c1f1400b8006002c0a3800d08ae003c00584930e9a004a006c00f001600340fd8516801f003400780a2802b0b6c6ea85d0801f003c0068aed0a2d003e00680a30006002c098800d173e0484092865d07b606e40078005061a0d0402a82c705b20ae416d80ff05fe17342f482770ae21b840588b61060e346c1328359025e0cb40d88afd0045003e006800b000600542b1805b0036078c007401b808a0aea00ac0150aba004a00ac00300160b4c009857d01560bfc05e82a301da166a009c00d0a2d003e0018bf305b6172c2a0400d8016000c4268b9f03ca079c0078d350296074400984950ad60e741a3800c8027000c426800b173e07940078d35029607440028b0b0026006c2b28027002900c612e88f28037004c001884d00162e7c0f2800f1a6a052c00d80790bd2115200dcb9f03ca003c002800b000634d40a581e10806006a013c1e5054a079c052834109262f0c07f82b506b20e4c0e383770362324a009c00f173e0794001800b03720b4c2b28013002b0b1c0de4013854a114c16383270c15003e0018b9f03ce0784005884d00c2))) (q (ReplayFast.packedGroup 3 0x1d5c156854704922f6c07f82b5000e15c45b1800d000a13cc199809e801b000c000813f00160be46ba884d055a001c1228bcd0012005c25381bf093a001445f803d0a162a7c0238984800f000c00582f9000204fc6ba884d055a0062000c003001600040038cff02fa115a003c2f90eea001c57680e102c602ac13383e31ba60aea003c009000e003c15d800d08ad003e003877503aa003c22b401180ea18ea007c235053e017c017400785f234cc3ba8009109a18d41aa84530696364c24f80070226003c05f814907ad003e17c8183052a11c4007832104e2080c19c400f9ac61ac40e28208800f00241a580908003) (q (ReplayFast.packedGroup 2 0x9bc0a18365000e00a4699800900220cc41a18456800f107c1258d74800b000c005800105f22f34004800709461b146ce80ef006e09140df8017094e001400e40078006002c0008775000e115c004811100561de4573835105b1001e001800b1a66000417c8bcd027e03ec3ba8009109a107c12280171aea) (ReplayFast.packedGroup 0 0xc426800b00121dd417c8001027e001406a821b043a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21075 : (runProg 6 (evenMask 217) (s21075,get4 s21075 0) p21075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h108 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s21075 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4590 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 (R u20 Z977 20) 52),Z5665,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2044,Z7069,Z2044,Z2044⟩,Z3437⟩,⟨⟨Z247,(R (R Z4892 u76 76) u124 124),Z247,Z247⟩,⟨(R u71 Z1174 71),(R (R Z5802 u107 107) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2356 62),Z7334,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3738⟩,⟨⟨Z447,(R Z5230 u115 115),Z447,Z447⟩,⟨(R u127 Z1595 127),Z6748,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u52 Z2667 52),(R Z4018 u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R Z5499 u91 91) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1837 52),Z6894,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2855,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4654 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1062,(R Z5705 u124 124),Z1062,Z1062⟩,⟨Z2073,Z7177,Z2073,Z2073⟩,Z3534⟩,⟨⟨Z296,Z4973,Z296,Z296⟩,⟨Z1228,(R Z5833 u124 124),Z1228,Z1228⟩,⟨(R u126 Z2393 126),Z7492,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3805⟩,⟨⟨Z519,(R Z5266 u124 124),Z519,Z519⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6783 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u52 (R u20 Z2684 20) 52),Z4080⟩,⟨⟨(R u71 Z751 71),(R Z5549 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1914,Z6919,Z1914,Z1914⟩,(R (R Z2929 u116 116) u128 128),Z4428⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4698 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,Z5732,Z1100,Z1100⟩,⟨Z2161,(R Z7228 u28 28),Z2161,Z2161⟩,Z3615⟩,⟨⟨(R u71 Z331 71),Z5005,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z5864 u115 115) u124 124),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7591 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3859⟩,⟨⟨Z629,(R Z5304 u115 115),Z629,Z629⟩,⟨Z1739,Z6813,Z1739,Z1739⟩,(R (R Z2767 u113 113) u125 125),(R Z4196 u91 91)⟩,⟨⟨Z804,(R Z5584 u124 124),Z804,Z804⟩,⟨Z1953,Z6950,Z1953,Z1953⟩,(R u62 Z3193 62),Z4484⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4782 u76 76) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z5762,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,(R Z7297 u28 28),Z2310,Z2310⟩,Z3689⟩,⟨⟨(R u71 Z364 71),Z5039,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z6493 u28 28),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2560,Z7698,Z2560,Z2560⟩,(R Z3914 u91 91)⟩,⟨⟨Z663,(R Z5467 u91 91),Z663,Z663⟩,⟨Z1788,Z6858,Z1788,Z1788⟩,(R u126 Z2806 126),(R Z4248 u124 124)⟩,⟨⟨(R u90 Z899 90),(R (R Z5623 u107 107) u124 124),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1992 7),(R Z6996 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4608 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5683,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2054,Z7076,Z2054,Z2054⟩,Z3451⟩,⟨⟨Z265,(R (R Z4901 u76 76) u124 124),Z265,Z265⟩,⟨(R u20 Z1194 20),(R (R Z5812 u107 107) u124 124),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u62 Z2364 62),Z7365,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3756⟩,⟨⟨Z462,(R Z5242 u115 115),Z462,Z462⟩,⟨Z1614,Z6756,Z1614,Z1614⟩,(R u52 Z2672 52),(R (R Z4031 u76 76) u115 115)⟩,⟨⟨(R u7 Z722 7),(R (R Z5504 u91 91) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u108 Z1862 108),Z6900,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u127 Z2866 127),Z4382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4664,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,(R Z5712 u115 115),Z1072,Z1072⟩,⟨Z2078,Z7190,Z2078,Z2078⟩,Z3575⟩,⟨⟨(R u71 Z318 71),Z4983,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1232,(R Z5841 u124 124),Z1232,Z1232⟩,⟨Z2402,Z7513,Z2402,Z2402⟩,Z3818⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5273,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u1 Z1672 1),Z6790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2725,(R Z4088 u107 107)⟩,⟨⟨Z764,Z5562,Z764,Z764⟩,⟨Z1922,Z6923,Z1922,Z1922⟩,(R u57 Z2946 57),Z4448⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4703 u115 115) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5738 u115 115),Z1105,Z1105⟩,⟨(R u108 Z2177 108),(R Z7248 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3620⟩,⟨⟨(R u7 Z335 7),(R Z5010 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,Z6043,Z1447,Z1447⟩,⟨(R u108 Z2485 108),Z7607,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3864⟩,⟨⟨Z641,(R Z5310 u124 124),Z641,Z641⟩,⟨Z1746,Z6823,Z1746,Z1746⟩,(R u62 Z2774 62),Z4212⟩,⟨⟨Z808,Z5600,Z808,Z808⟩,⟨Z1966,(R Z6961 u28 28),Z1966,Z1966⟩,(R u127 (R u123 Z3254 123) 127),Z4502⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4832 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5772 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2321,Z7301,Z2321,Z2321⟩,Z3708⟩,⟨⟨(R u71 Z368 71),Z5044,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1515 62),Z6715,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u52 Z2576 52),(R Z7749 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,(R Z3974 u76 76)⟩,⟨⟨Z678,(R (R Z5475 u91 91) u107 107),Z678,Z678⟩,⟨(R (R Z1815 u107 107) u115 115),Z6866,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u126 Z2813 126),(R Z4328 u91 91)⟩,⟨⟨(R Z913 u84 84),Z5635,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2007 71),Z7038,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3375,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4624,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5693 u115 115),Z1032,Z1032⟩,⟨Z2061,Z7112,Z2061,Z2061⟩,Z3458⟩,⟨⟨Z269,(R Z4932 u115 115),Z269,Z269⟩,⟨(R u20 Z1201 20),(R Z5821 u124 124),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u126 Z2377 126),Z7428,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3763⟩,⟨⟨(R u90 Z485 90),Z5250,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6764,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u52 (R u20 Z2676 20) 52),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z5519 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1876,Z6904,Z1876,Z1876⟩,(R u52 Z2897 52),Z4392⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4675 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z5719 u107 107),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z7202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3591⟩,⟨⟨(R u71 Z322 71),(R Z4989 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1253 57),(R Z5850 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u127 Z2435 127),Z7549,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3830⟩,⟨⟨Z557,Z5286,Z557,Z557⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z6796 u28 28),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2741,Z4100⟩,⟨⟨Z777,(R Z5570 u124 124),Z777,Z777⟩,⟨Z1927,Z6934,Z1927,Z1927⟩,(R u62 (R u57 Z2971 57) 62),(R Z4462 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4716 u124 124),Z88,Z88⟩,⟨Z1115,(R Z5743 u115 115),Z1115,Z1115⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z7254 u28 28),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,Z3645⟩,⟨⟨(R u7 Z339 7),(R Z5019 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1470,Z6245,Z1470,Z1470⟩,⟨(R u108 Z2493 108),Z7635,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3874⟩,⟨⟨Z649,(R Z5439 u91 91),Z649,Z649⟩,⟨Z1753,(R Z6839 u28 28),Z1753,Z1753⟩,(R u62 Z2783 62),Z4224⟩,⟨⟨(R u1 Z823 1),(R Z5606 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1973,Z6971,Z1973,Z1973⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4856 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5777 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,(R Z7310 u28 28),Z2336,Z2336⟩,Z3715⟩,⟨⟨(R u1 Z392 1),(R Z5052 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,Z6724,Z1554,Z1554⟩,(R (R (R Z2608 u113 113) u116 116) u122 122),(R Z3994 u76 76)⟩,⟨⟨(R Z699 u94 94),(R Z5484 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1819,Z6886,Z1819,Z1819⟩,Z2821,(R Z4338 u91 91)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5641 u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2018 71),Z7044,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4640,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5699 u115 115),Z1046,Z1046⟩,⟨Z2068,Z7173,Z2068,Z2068⟩,Z3519⟩,⟨⟨Z288,(R Z4962 u91 91),Z288,Z288⟩,⟨Z1217,(R Z5826 u124 124),Z1217,Z1217⟩,⟨(R u126 Z2386 126),(R Z7450 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3780⟩,⟨⟨Z500,Z5262,Z500,Z500⟩,⟨Z1640,Z6770,Z1640,Z1640⟩,(R u52 Z2680 52),(R Z4064 u91 91)⟩,⟨⟨(R u71 Z745 71),(R Z5537 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,Z6911,Z1893,Z1893⟩,Z2920,(R Z4404 u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4686 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z5726,Z1082,Z1082⟩,⟨Z2136,(R Z7217 u28 28),Z2136,Z2136⟩,Z3596⟩,⟨⟨(R u71 Z327 71),(R Z4997 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5857,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2449 u107 107),Z7572,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3840⟩,⟨⟨Z609,(R Z5298 u115 115),Z609,Z609⟩,⟨Z1724,Z6807,Z1724,Z1724⟩,Z2749,Z4112⟩,⟨⟨Z794,(R Z5577 u115 115),Z794,Z794⟩,⟨Z1948,Z6939,Z1948,Z1948⟩,(R u62 (R u57 Z3131 57) 62),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4749 u76 76) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5748 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u107 107) 108) u124 124),Z7278,(R (R u108 (R (R Z2292 u76 76) u107 107) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u107 107) 108) u124 124)⟩,Z3672⟩,⟨⟨(R u7 Z344 7),Z5033,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1487,Z6415,Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z7661,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3878⟩,⟨⟨Z653,(R (R Z5452 u91 91) u124 124),Z653,Z653⟩,⟨Z1761,(R Z6845 u28 28),Z1761,Z1761⟩,(R u62 Z2790 62),(R Z4236 u115 115)⟩,⟨⟨Z864,(R Z5612 u115 115),Z864,Z864⟩,⟨(R u7 Z1981 7),(R Z6982 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3328,Z4530⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4881 u76 76) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5784 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7323,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3722⟩,⟨⟨(R u65 Z418 65),(R Z5219 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u127 Z1583 127),Z6740,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u52 Z2619 52),(R Z4008 u76 76)⟩,⟨⟨(R Z704 u94 94),(R (R Z5492 u91 91) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u52 Z1828 52),Z6890,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2848,(R (R Z4351 u91 91) u115 115)⟩,⟨⟨(R u20 Z971 20),(R Z5650 u124 124),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2023 71),Z7056,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422,Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4592 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5676 u107 107),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2047,Z7070,Z2047,Z2047⟩,Z3439⟩,⟨⟨Z261,(R (R Z4895 u76 76) u115 115),Z261,Z261⟩,⟨(R u71 Z1175 71),(R (R Z5805 u107 107) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2358 62),Z7337,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3739⟩,⟨⟨Z453,Z5232,Z453,Z453⟩,⟨(R Z1600 u91 91),Z6752,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u52 Z2668 52),(R Z4020 u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R Z5500 u91 91) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 Z1853 108),Z6895,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u127 Z2859 127),(R (R Z4362 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4655 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,Z5709,Z1064,Z1064⟩,⟨Z2074,(R Z7178 u28 28),Z2074,Z2074⟩,Z3545⟩,⟨⟨Z297,(R Z4974 u115 115),Z297,Z297⟩,⟨(R Z1229 u84 84),(R Z5835 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2394 126),Z7501,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3806⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5268 u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6785,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u52 (R u20 Z2685 20) 52),Z4082⟩,⟨⟨Z754,(R Z5553 u107 107),Z754,Z754⟩,⟨Z1919,Z6920,Z1919,Z1919⟩,(R (R Z2930 u116 116) u128 128),Z4432⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4699 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,(R Z5733 u115 115),Z1101,Z1101⟩,⟨(R Z2162 u44 44),Z7232,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3616⟩,⟨⟨(R u71 Z332 71),Z5006,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z5866 u115 115) u124 124),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7598,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3860⟩,⟨⟨Z631,(R (R Z5305 u115 115) u124 124),Z631,Z631⟩,⟨Z1740,Z6818,Z1740,Z1740⟩,(R Z2769 u125 125),Z4200⟩,⟨⟨(R Z805 u76 76),Z5590,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1961,Z6953,Z1961,Z1961⟩,(R (R u62 Z3194 62) u64 64),Z4490⟩⟩,⟨⟨⟨Z163,(R (R Z4809 u76 76) u91 91),Z163,Z163⟩,⟨(R u7 Z1137 7),(R Z5763 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2316,Z7298,Z2316,Z2316⟩,Z3691⟩,⟨⟨(R u71 Z365 71),(R Z5040 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1504 62),(R Z6495 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u52 Z2561 52),(R Z7741 u28 28),(R u52 Z2561 52),(R u52 Z2561 52)⟩,(R Z3955 u115 115)⟩,⟨⟨Z675,(R (R Z5468 u91 91) u115 115),Z675,Z675⟩,⟨Z1790,Z6860,Z1790,Z1790⟩,(R u126 Z2807 126),(R Z4316 u91 91)⟩,⟨⟨(R u90 Z907 90),Z5626,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1995 7),Z7003,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4610 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5684,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2055,Z7079,Z2055,Z2055⟩,Z3452⟩,⟨⟨Z266,Z4923,Z266,Z266⟩,⟨(R u20 Z1195 20),(R (R Z5814 u107 107) u124 124),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u62 Z2365 62),Z7399,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3758⟩,⟨⟨(R u90 Z472 90),Z5244,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6757,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u52 (R u20 Z2673 20) 52),(R (R Z4032 u76 76) u115 115)⟩,⟨⟨(R u7 Z723 7),(R (R Z5506 u91 91) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1867 u116 116),Z6901,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2874 u115 115),Z4384⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4666 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1073,Z5713,Z1073,Z1073⟩,⟨Z2079,(R Z7192 u28 28),Z2079,Z2079⟩,Z3578⟩,⟨⟨(R u71 Z319 71),Z4985,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1233 u84 84),(R Z5844 u115 115),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2426 u63 63),(R Z7523 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3823⟩,⟨⟨Z547,(R Z5275 u124 124),Z547,Z547⟩,⟨(R u65 Z1689 65),Z6793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2726,Z4090⟩,⟨⟨Z770,(R Z5564 u124 124),Z770,Z770⟩,⟨Z1923,Z6924,Z1923,Z1923⟩,(R (R u57 Z2948 57) u59 59),(R Z4450 u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4704 u115 115) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,Z5739,Z1106,Z1106⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7249 u28 28),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3633⟩,⟨⟨(R u7 Z336 7),Z5013,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,Z6051,Z1461,Z1461⟩,⟨(R u108 Z2487 108),Z7613,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3866⟩,⟨⟨Z644,(R Z5427 u91 91),Z644,Z644⟩,⟨Z1749,(R Z6829 u28 28),Z1749,Z1749⟩,(R u62 Z2777 62),Z4216⟩,⟨⟨(R Z809 u76 76),Z5602,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1968,Z6962,Z1968,Z1968⟩,(R u127 (R u123 Z3255 123) 127),(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4836 u76 76) u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5774 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2323,Z7307,Z2323,Z2323⟩,Z3710⟩,⟨⟨(R u71 Z369 71),(R Z5045 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1516 62),Z6716,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2585,(R Z7751 u28 28),Z2585,Z2585⟩,(R Z3976 u76 76)⟩,⟨⟨Z679,(R (R Z5477 u91 91) u107 107),Z679,Z679⟩,⟨(R (R Z1816 u107 107) u115 115),Z6868,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u126 Z2815 126),(R Z4330 u91 91)⟩,⟨⟨(R u20 Z919 20),(R Z5636 u124 124),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2012 71),Z7040,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4628,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,Z5695,Z1038,Z1038⟩,⟨Z2062,Z7145,Z2062,Z2062⟩,Z3471⟩,⟨⟨Z270,(R Z4935 u124 124),Z270,Z270⟩,⟨Z1206,(R Z5823 u115 115),Z1206,Z1206⟩,⟨(R u126 Z2380 126),(R Z7434 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3773⟩,⟨⟨(R u90 Z486 90),(R Z5253 u115 115),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6765,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u52 Z2677 52),(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z5527 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1877,Z6905,Z1877,Z1877⟩,Z2907,Z4396⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4676 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R Z5722 u107 107),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z7203,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3593⟩,⟨⟨(R u71 Z324 71),Z4992,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1254 57),(R Z5853 u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u127 Z2437 127),Z7567,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3833⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5290 u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1712,Z6797,Z1712,Z1712⟩,Z2743,(R Z4102 u115 115)⟩,⟨⟨Z779,(R Z5572 u115 115),Z779,Z779⟩,⟨Z1928,(R Z6936 u28 28),Z1928,Z1928⟩,(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4722 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5744 u115 115),Z1118,Z1118⟩,⟨(R u108 Z2279 108),(R Z7256 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3647⟩,⟨⟨(R u7 Z340 7),(R (R Z5027 u107 107) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1471,Z6299,Z1471,Z1471⟩,⟨Z2495,(R Z7646 u28 28),Z2495,Z2495⟩,Z3875⟩,⟨⟨Z650,(R (R Z5441 u91 91) u124 124),Z650,Z650⟩,⟨Z1754,(R Z6840 u28 28),Z1754,Z1754⟩,(R u62 Z2786 62),Z4228⟩,⟨⟨(R u65 Z840 65),(R Z5608 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1974,(R Z6972 u28 28),Z1974,Z1974⟩,Z3319,Z4522⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4857 u76 76) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5779 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7311,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3716⟩,⟨⟨(R u1 Z398 1),(R Z5054 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1579 u63 63),Z6731,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),(R Z3996 u76 76)⟩,⟨⟨(R Z701 u94 94),(R (R Z5486 u91 91) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u52 Z1821 52),Z6887,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2825,(R Z4340 u91 91)⟩,⟨⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z5644 u115 115),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R u71 Z2019 71),Z7050,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4642 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R (R Z5700 u115 115) u124 124),Z1051,Z1051⟩,⟨Z2069,Z7174,Z2069,Z2069⟩,Z3525⟩,⟨⟨Z293,(R (R Z4964 u91 91) u124 124),Z293,Z293⟩,⟨Z1222,(R Z5828 u115 115),Z1222,Z1222⟩,⟨(R u126 Z2388 126),Z7489,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3782⟩,⟨⟨Z503,(R Z5263 u115 115),Z503,Z503⟩,⟨Z1649,Z6772,Z1649,Z1649⟩,(R u52 (R u20 Z2681 20) 52),Z4068⟩,⟨⟨(R u71 Z746 71),(R Z5540 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1898,Z6912,Z1898,Z1898⟩,(R (R Z2925 u116 116) u128 128),Z4408⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4688 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,(R Z5727 u115 115),Z1086,Z1086⟩,⟨(R Z2157 u44 44),Z7218,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3610⟩,⟨⟨(R u71 Z328 71),Z4998,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5858 u124 124),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2454,(R Z7578 u28 28),Z2454,Z2454⟩,Z3841⟩,⟨⟨Z621,Z5299,Z621,Z621⟩,⟨Z1726,(R Z6808 u28 28),Z1726,Z1726⟩,Z2755,(R Z4114 u124 124)⟩,⟨⟨Z798,(R Z5578 u115 115),Z798,Z798⟩,⟨Z1949,Z6940,Z1949,Z1949⟩,(R u62 Z3182 62),Z4481⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4773 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5750 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u124 124),Z7294,(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u124 124)⟩,Z3675⟩,⟨⟨(R u71 Z361 71),(R Z5034 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z6423,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7689 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3879⟩,⟨⟨Z654,(R Z5458 u91 91),Z654,Z654⟩,⟨Z1762,Z6849,Z1762,Z1762⟩,(R u62 Z2792 62),Z4240⟩,⟨⟨(R u20 Z877 20),(R Z5615 u124 124),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1984 7),Z6983,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3337,Z4532⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4884 u76 76) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5786 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2348,Z7327,Z2348,Z2348⟩,Z3733⟩,⟨⟨(R u65 Z424 65),(R (R Z5220 u91 91) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 Z1588 127),Z6741,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u52 Z2620 52),(R Z4010 u76 76)⟩,⟨⟨Z705,(R (R Z5494 u91 91) u115 115),Z705,Z705⟩,⟨(R u52 Z1830 52),(R Z6891 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R Z2850 u63 63),(R Z4354 u91 91)⟩,⟨⟨(R u20 Z973 20),Z5655,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2030,(R Z7058 u28 28),Z2030,Z2030⟩,Z3425,Z4580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4602 u107 107) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z982 20),Z5680,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2052,(R Z7072 u28 28),Z2052,Z2052⟩,Z3441⟩,⟨⟨Z263,(R (R (R Z4896 u76 76) u115 115) u124 124),Z263,Z263⟩,⟨Z1182,(R (R Z5808 u107 107) u115 115),Z1182,Z1182⟩,⟨(R u62 Z2360 62),Z7338,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3741⟩,⟨⟨Z458,(R Z5233 u124 124),Z458,Z458⟩,⟨Z1606,(R Z6754 u28 28),Z1606,Z1606⟩,(R u52 (R u20 Z2670 20) 52),(R Z4028 u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5501 u91 91) u115 115) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 Z1855 108),Z6896,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u127 Z2860 127),(R (R Z4364 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4656 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,Z5710,Z1067,Z1067⟩,⟨Z2075,Z7179,Z2075,Z2075⟩,Z3572⟩,⟨⟨Z298,(R Z4977 u124 124),Z298,Z298⟩,⟨(R Z1230 u84 84),(R Z5838 u115 115),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2396,Z7503,Z2396,Z2396⟩,Z3808⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5271,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1659,Z6786,Z1659,Z1659⟩,(R u52 (R u20 Z2686 20) 52),Z4084⟩,⟨⟨Z758,(R (R Z5557 u107 107) u124 124),Z758,Z758⟩,⟨Z1920,Z6921,Z1920,Z1920⟩,(R u57 Z2943 57),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4700 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,Z5735,Z1102,Z1102⟩,⟨(R u108 Z2173 108),(R Z7238 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3618⟩,⟨⟨(R u71 Z333 71),(R Z5007 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z5869 u124 124),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u108 Z2481 108),Z7599,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3861⟩,⟨⟨Z632,Z5307,Z632,Z632⟩,⟨Z1741,Z6820,Z1741,Z1741⟩,(R (R Z2770 u113 113) u125 125),Z4204⟩,⟨⟨(R Z806 u76 76),Z5594,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1962,Z6959,Z1962,Z1962⟩,(R u126 Z3207 126),Z4492⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4811 u76 76) u91 91) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5766 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2318,Z7299,Z2318,Z2318⟩,Z3696⟩,⟨⟨(R u71 Z366 71),(R Z5042 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1509 62),Z6713,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u52 Z2563 52),(R Z7742 u28 28),(R u52 Z2563 52),(R u52 Z2563 52)⟩,(R Z3966 u124 124)⟩,⟨⟨Z676,(R Z5469 u91 91),Z676,Z676⟩,⟨Z1792,Z6863,Z1792,Z1792⟩,(R u126 Z2809 126),(R Z4322 u91 91)⟩,⟨⟨(R u90 Z908 90),(R Z5630 u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1996 7),Z7009,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3372,(R Z4546 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4614 u107 107) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5685 u124 124),Z1023,Z1023⟩,⟨Z2057,Z7095,Z2057,Z2057⟩,Z3454⟩,⟨⟨Z267,Z4924,Z267,Z267⟩,⟨Z1197,Z5817,Z1197,Z1197⟩,⟨(R u62 Z2367 62),(R Z7413 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3760⟩,⟨⟨(R u90 Z476 90),(R Z5245 u124 124),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6759,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u52 Z2674 52),(R Z4036 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5515,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z6902,Z1871,Z1871⟩,(R u52 Z2884 52),(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4668 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,Z5714,Z1074,Z1074⟩,⟨Z2080,Z7196,Z2080,Z2080⟩,Z3579⟩,⟨⟨(R u71 Z320 71),(R Z4986 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1234 u84 84),(R (R Z5845 u115 115) u124 124),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u127 Z2430 127),Z7539,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3824⟩,⟨⟨Z548,(R Z5279 u107 107),Z548,Z548⟩,⟨(R u65 Z1692 65),Z6794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,Z4092⟩,⟨⟨Z771,Z5566,Z771,Z771⟩,⟨Z1924,Z6925,Z1924,Z1924⟩,(R u62 (R u57 Z2966 57) 62),(R Z4451 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,Z5740,Z1109,Z1109⟩,⟨Z2207,(R Z7250 u28 28),Z2207,Z2207⟩,Z3642⟩,⟨⟨(R u7 Z337 7),Z5014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1464,(R Z6195 u28 28),Z1464,Z1464⟩,⟨Z2489,Z7615,Z2489,Z2489⟩,Z3868⟩,⟨⟨Z646,(R (R Z5429 u91 91) u124 124),Z646,Z646⟩,⟨Z1750,Z6830,Z1750,Z1750⟩,(R u62 Z2780 62),(R Z4218 u107 107)⟩,⟨⟨(R Z810 u76 76),(R Z5603 u115 115),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1971,Z6964,Z1971,Z1971⟩,(R u127 (R u123 Z3256 123) 127),(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4845 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z5775,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2325,Z7308,Z2325,Z2325⟩,Z3712⟩,⟨⟨(R u71 Z370 71),(R Z5048 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1520 62),Z6719,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2605,(R Z7754 u28 28),Z2605,Z2605⟩,(R Z3984 u76 76)⟩,⟨⟨Z683,(R (R (R Z5479 u91 91) u107 107) u124 124),Z683,Z683⟩,⟨(R (R Z1817 u107 107) u115 115),Z6884,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u126 Z2816 126),(R Z4332 u91 91)⟩,⟨⟨(R u20 Z926 20),(R Z5638 u115 115),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2013 71),Z7041,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4631 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,(R Z5696 u124 124),Z1041,Z1041⟩,⟨Z2064,Z7153,Z2064,Z2064⟩,Z3501⟩,⟨⟨Z271,(R Z4955 u91 91),Z271,Z271⟩,⟨Z1210,Z5824,Z1210,Z1210⟩,⟨(R u126 Z2382 126),(R Z7444 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3775⟩,⟨⟨(R Z488 u76 76),Z5254,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1637,Z6766,Z1637,Z1637⟩,(R u52 Z2678 52),Z4056⟩,⟨⟨(R u71 Z740 71),(R Z5530 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1879,(R Z6907 u28 28),Z1879,Z1879⟩,Z2908,Z4400⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z5723 u107 107) u124 124),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z7209,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3594⟩,⟨⟨(R u71 Z325 71),Z4994,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1328 90),(R Z5854 u115 115),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u127 Z2441 127),(R Z7568 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3835⟩,⟨⟨Z599,Z5295,Z599,Z599⟩,⟨Z1717,Z6798,Z1717,Z1717⟩,Z2744,(R Z4103 u115 115)⟩,⟨⟨Z787,Z5573,Z787,Z787⟩,⟨Z1931,Z6937,Z1931,Z1931⟩,(R u62 (R u57 Z3129 57) 62),Z4470⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4724 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z5745 u115 115) u124 124),Z1121,Z1121⟩,⟨(R (R u108 (R Z2289 u107 107) 108) u124 124),Z7266,(R (R u108 (R Z2289 u107 107) 108) u124 124),(R (R u108 (R Z2289 u107 107) 108) u124 124)⟩,Z3649⟩,⟨⟨(R u7 Z341 7),Z5029,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1472,(R Z6311 u28 28),Z1472,Z1472⟩,⟨(R u108 Z2498 108),(R Z7647 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3876⟩,⟨⟨Z651,(R Z5446 u91 91),Z651,Z651⟩,⟨Z1755,(R Z6841 u28 28),Z1755,Z1755⟩,(R u62 Z2787 62),Z4232⟩,⟨⟨(R u65 Z843 65),Z5609,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1975,Z6974,Z1975,Z1975⟩,Z3323,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4866 u76 76) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5780 u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7320,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3718⟩,⟨⟨(R u1 Z402 1),(R Z5216 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1581,Z6733,Z1581,Z1581⟩,(R (R Z2611 u113 113) u122 122),(R Z4002 u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z5488 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u52 Z1824 52),Z6888,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2826,(R Z4344 u91 91)⟩,⟨⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R (R Z5645 u115 115) u124 124),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨(R u71 Z2021 71),Z7053,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3390,(R Z4570 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4644 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,Z5702,Z1054,Z1054⟩,⟨Z2070,Z7175,Z2070,Z2070⟩,Z3528⟩,⟨⟨Z294,Z4966,Z294,Z294⟩,⟨Z1223,(R Z5829 u115 115),Z1223,Z1223⟩,⟨(R u126 Z2390 126),Z7490,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3801⟩,⟨⟨Z514,Z5264,Z514,Z514⟩,⟨(R (R Z1654 u94 94) u128 128),Z6780,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u52 (R u20 Z2682 20) 52),Z4072⟩,⟨⟨(R u71 Z748 71),Z5545,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,Z6917,Z1902,Z1902⟩,(R (R Z2926 u116 116) u128 128),Z4412⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4695 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5729,Z1088,Z1088⟩,⟨(R Z2159 u44 44),Z7220,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3613⟩,⟨⟨(R u71 Z329 71),Z5002,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5860 u124 124),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2463,Z7582,Z2463,Z2463⟩,Z3854⟩,⟨⟨Z625,(R Z5301 u124 124),Z625,Z625⟩,⟨Z1729,Z6810,Z1729,Z1729⟩,Z2761,(R Z4116 u124 124)⟩,⟨⟨Z799,(R (R Z5579 u115 115) u124 124),Z799,Z799⟩,⟨Z1951,Z6947,Z1951,Z1951⟩,(R u62 Z3183 62),Z4482⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5759 u107 107) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z7295,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,Z3677⟩,⟨⟨(R u71 Z362 71),Z5036,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z6431,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z7691 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3881⟩,⟨⟨Z655,(R (R Z5459 u91 91) u115 115),Z655,Z655⟩,⟨Z1763,Z6850,Z1763,Z1763⟩,(R u126 Z2800 126),Z4244⟩,⟨⟨(R u90 Z895 90),(R Z5617 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1986 7),(R Z6993 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3339,(R Z4535 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4887 u76 76) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5794 u107 107) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2351 62),Z7332,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3735⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5222,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u127 Z1589 127),Z6743,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u52 Z2623 52),(R Z4012 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5495 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,Z6892,Z1831,Z1831⟩,(R u127 Z2853 127),(R Z4356 u91 91)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R Z5658 u115 115),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2041,Z7059,Z2041,Z2041⟩,Z3427,(R Z4582 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4603 u107 107) u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5682 u115 115),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z2053,Z7073,Z2053,Z2053⟩,Z3446⟩,⟨⟨Z264,(R (R Z4899 u76 76) u124 124),Z264,Z264⟩,⟨(R u20 Z1193 20),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2362 62),(R Z7343 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3754⟩,⟨⟨(R Z461 u26 26),Z5241,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1609,Z6755,Z1609,Z1609⟩,(R u52 Z2671 52),(R (R Z4030 u76 76) u115 115)⟩,⟨⟨(R u7 Z720 7),(R Z5503 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 Z1859 108),Z6898,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u127 Z2865 127),Z4380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4660,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z5711,Z1070,Z1070⟩,⟨Z2076,Z7183,Z2076,Z2076⟩,Z3574⟩,⟨⟨(R u7 Z317 7),Z4980,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1231 u84 84),Z5840,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2401,Z7506,Z2401,Z2401⟩,Z3809⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5272 u115 115),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u1 Z1663 1),Z6788,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2719,(R Z4086 u107 107)⟩,⟨⟨Z761,Z5560,Z761,Z761⟩,⟨Z1921,(R Z6922 u28 28),Z1921,Z1921⟩,(R u57 Z2944 57),Z4440⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4702 u115 115) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5736 u124 124),Z1103,Z1103⟩,⟨(R u108 Z2175 108),Z7245,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3619⟩,⟨⟨Z334,Z5009,Z334,Z334⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),Z6041,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124)⟩,⟨Z2484,Z7605,Z2484,Z2484⟩,Z3863⟩,⟨⟨Z635,(R Z5308 u124 124),Z635,Z635⟩,⟨Z1744,Z6822,Z1744,Z1744⟩,Z2772,Z4206⟩,⟨⟨(R Z807 u76 76),(R Z5596 u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1963,Z6960,Z1963,Z1963⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4495 u115 115)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4824 u76 76) u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R Z5769 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2320,Z7300,Z2320,Z2320⟩,Z3707⟩,⟨⟨(R u71 Z367 71),Z5043,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1510 62),Z6714,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u52 Z2572 52),(R Z7743 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩,(R Z3967 u124 124)⟩,⟨⟨Z677,(R (R Z5471 u91 91) u124 124),Z677,Z677⟩,⟨(R Z1813 u107 107),Z6864,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z2812 126),(R Z4326 u91 91)⟩,⟨⟨(R u90 Z910 90),Z5632,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1997 7),Z7037,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3373,(R Z4548 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4616 u107 107) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,Z5689,Z1028,Z1028⟩,⟨Z2058,Z7107,Z2058,Z2058⟩,Z3456⟩,⟨⟨Z268,Z4931,Z268,Z268⟩,⟨(R u20 Z1200 20),(R Z5818 u115 115),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u62 Z2368 62),Z7416,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3762⟩,⟨⟨(R u90 Z483 90),Z5247,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1630 u64 64),Z6761,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u52 (R u20 Z2675 20) 52),(R Z4038 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5516 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1874,Z6903,Z1874,Z1874⟩,Z2888,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4674 u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z5715 u124 124),Z1075,Z1075⟩,⟨Z2081,Z7199,Z2081,Z2081⟩,Z3589⟩,⟨⟨(R u71 Z321 71),Z4988,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z5848 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2431,Z7541,Z2431,Z2431⟩,Z3825⟩,⟨⟨Z551,(R (R Z5283 u107 107) u124 124),Z551,Z551⟩,⟨(R u65 Z1698 65),Z6795,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2740,Z4096⟩,⟨⟨Z774,Z5569,Z774,Z774⟩,⟨Z1925,Z6926,Z1925,Z1925⟩,(R u62 (R u57 Z2970 57) 62),Z4460⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4714 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5741 u124 124),Z1114,Z1114⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z7252 u28 28),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3644⟩,⟨⟨(R u7 Z338 7),Z5015,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1469,Z6209,Z1469,Z1469⟩,⟨(R u108 Z2491 108),Z7634,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3873⟩,⟨⟨Z647,(R Z5437 u91 91),Z647,Z647⟩,⟨Z1752,Z6832,Z1752,Z1752⟩,(R u62 Z2781 62),(R Z4220 u107 107)⟩,⟨⟨(R u1 Z817 1),Z5605,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1972,Z6965,Z1972,Z1972⟩,(R u127 Z3257 127),Z4514⟩⟩,⟨⟨⟨Z194,(R Z4853 u76 76),Z194,Z194⟩,⟨(R u7 Z1149 7),Z5776,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2330,Z7309,Z2330,Z2330⟩,Z3713⟩,⟨⟨(R u1 Z389 1),(R (R Z5049 u115 115) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z6722,Z1553,Z1553⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),Z7798,(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨Z689,(R Z5482 u91 91),Z689,Z689⟩,⟨Z1818,Z6885,Z1818,Z1818⟩,(R u126 Z2818 126),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z943,Z5639,Z943,Z943⟩,⟨(R u71 Z2016 71),(R Z7043 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4636,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5698 u115 115),Z1044,Z1044⟩,⟨Z2067,Z7155,Z2067,Z2067⟩,Z3503⟩,⟨⟨Z287,(R Z4960 u91 91),Z287,Z287⟩,⟨Z1212,Z5825,Z1212,Z1212⟩,⟨(R u126 Z2384 126),(R Z7446 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3778⟩,⟨⟨Z493,Z5258,Z493,Z493⟩,⟨Z1638,Z6767,Z1638,Z1638⟩,(R u52 (R u20 Z2679 20) 52),(R Z4062 u91 91)⟩,⟨⟨(R u71 Z742 71),Z5536,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1888,Z6909,Z1888,Z1888⟩,Z2914,(R Z4403 u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1081,Z5725,Z1081,Z1081⟩,⟨(R u57 Z2099 57),Z7215,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3595⟩,⟨⟨(R u71 Z326 71),Z4995,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5855 u115 115) u124 124),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u127 Z2443 127),Z7569,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3837⟩,⟨⟨Z605,(R Z5296 u124 124),Z605,Z605⟩,⟨Z1723,Z6806,Z1723,Z1723⟩,Z2748,Z4108⟩,⟨⟨Z788,(R Z5575 u124 124),Z788,Z788⟩,⟨Z1937,Z6938,Z1937,Z1937⟩,(R u62 (R u57 Z3130 57) 62),Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4746 u76 76) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),Z5747,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u124 124),Z7267,(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u124 124),(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u124 124)⟩,Z3670⟩,⟨⟨(R u7 Z343 7),Z5030,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1473,Z6407,Z1473,Z1473⟩,⟨(R Z2504 u128 128),Z7654,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3877⟩,⟨⟨Z652,(R Z5450 u91 91),Z652,Z652⟩,⟨Z1760,(R Z6843 u28 28),Z1760,Z1760⟩,(R u62 Z2789 62),(R Z4235 u115 115)⟩,⟨⟨(R u65 Z849 65),Z5611,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1976,Z6976,Z1976,Z1976⟩,Z3325,Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5781 u115 115) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2345 u125 125),(R Z7322 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3719⟩,⟨⟨(R u65 Z415 65),(R Z5218 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1582,(R Z6738 u28 28),Z1582,Z1582⟩,(R (R Z2612 u116 116) u122 122),(R Z4006 u76 76)⟩,⟨⟨(R Z703 u94 94),(R Z5491 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1825,Z6889,Z1825,Z1825⟩,Z2829,(R Z4348 u91 91)⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z5648 u124 124),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u71 Z2022 71),Z7055,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3415,(R Z4571 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1058,(R Z5703 u124 124),Z1058,Z1058⟩,⟨Z2071,Z7176,Z2071,Z2071⟩,Z3531⟩,⟨⟨Z295,Z4968,Z295,Z295⟩,⟨Z1224,(R (R Z5830 u115 115) u124 124),Z1224,Z1224⟩,⟨(R u126 Z2391 126),(R Z7491 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3803⟩,⟨⟨Z515,Z5265,Z515,Z515⟩,⟨(R (R Z1655 u94 94) u128 128),Z6781,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u52 Z2683 52),Z4074⟩,⟨⟨(R u71 Z749 71),(R Z5546 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1905,Z6918,Z1905,Z1905⟩,(R Z2928 u128 128),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4696 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1098,(R Z5730 u124 124),Z1098,Z1098⟩,⟨(R Z2160 u44 44),Z7224,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3614⟩,⟨⟨(R u71 Z330 71),Z5004,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5863 u115 115),Z1358,Z1358⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7590 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3858⟩,⟨⟨Z628,(R Z5303 u115 115),Z628,Z628⟩,⟨Z1735,Z6811,Z1735,Z1735⟩,(R (R Z2766 u113 113) u125 125),(R Z4194 u91 91)⟩,⟨⟨Z800,(R Z5582 u124 124),Z800,Z800⟩,⟨Z1952,Z6948,Z1952,Z1952⟩,(R u62 Z3191 62),Z4483⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4781 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),Z5761,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2295,Z7296,Z2295,Z2295⟩,Z3679⟩,⟨⟨(R u71 Z363 71),(R Z5037 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6447,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2530,(R Z7692 u28 28),Z2530,Z2530⟩,Z3898⟩,⟨⟨Z657,(R (R Z5462 u91 91) u124 124),Z657,Z657⟩,⟨Z1787,Z6856,Z1787,Z1787⟩,(R u126 Z2803 126),(R Z4246 u124 124)⟩,⟨⟨Z897,(R Z5619 u107 107),Z897,Z897⟩,⟨(R u7 Z1990 7),(R Z6995 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3341,(R Z4536 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4891 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5800 u107 107) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2354 62),(R Z7333 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3737⟩,⟨⟨Z440,Z5229,Z440,Z440⟩,⟨(R u127 Z1594 127),Z6745,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2632,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R Z5497 u91 91) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1834 52),Z6893,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2854,(R Z4358 u91 91)⟩,⟨⟨(R u20 Z976 20),Z5659,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2042,Z7062,Z2042,Z2042⟩,Z3433,(R Z4584 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21075 ok21075)
